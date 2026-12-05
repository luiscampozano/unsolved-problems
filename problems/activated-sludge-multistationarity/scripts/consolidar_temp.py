"""Consolidación de las pruebas con temperatura que corren en GitHub Actions con el flujo tareas-lodos.yml.

Cada línea de scripts/tareas/<lista>.txt es un comando que certifica una subcaja (B9: fase13_*, B10: fase14_*).
Los registros (log_<trabajo>_<i>.txt) empiezan con el comando y terminan en "DEMOSTRADO" si la subcaja quedó
certificada sin celdas pendientes.

Uso:
  python3 consolidar_temp.py bajar RUN_ID [RUN_ID ...]   # baja los artefactos a datos/temp/<run>/
  python3 consolidar_temp.py estado                       # por lista: hechas, fallidas, pendientes
  python3 consolidar_temp.py refuerzo LISTA_NUEVA         # parte en 4 las tareas fallidas y escribe la lista nueva
  python3 consolidar_temp.py cobertura                    # comprueba que las listas cubren las cajas completas

Una tarea cuenta como hecha si algún registro con ese mismo comando dice DEMOSTRADO y "sin certificar: 0" (o, en la
monotonía, "sin certificar 0" en las dos partes). Una tarea fallida se reemplaza por sus 4 trozos (refuerzo); la
cobertura acepta una tarea hecha directamente o mediante todos sus trozos."""
import os, sys, glob, re, json, subprocess, io, zipfile, itertools
import numpy as np

AQUI = os.path.dirname(os.path.abspath(__file__))
TAREAS = os.path.join(AQUI, 'tareas'); DATOS = os.path.join(AQUI, 'datos', 'temp')
REPO = 'luiscampozano/unsolved-problems'


def bajar(runs):
    for run in runs:
        dest = os.path.join(DATOS, str(run)); os.makedirs(dest, exist_ok=True)
        page = 1
        while True:
            out = subprocess.run(['gh', 'api', f'repos/{REPO}/actions/runs/{run}/artifacts?per_page=100&page={page}'],
                                 capture_output=True, text=True, check=True).stdout
            arts = json.loads(out)['artifacts']
            if not arts: break
            for a in arts:
                marca = os.path.join(dest, f".{a['name']}")
                if os.path.exists(marca) or a['expired']: continue
                z = subprocess.run(['gh', 'api', f"repos/{REPO}/actions/artifacts/{a['id']}/zip"], capture_output=True, check=True).stdout
                zipfile.ZipFile(io.BytesIO(z)).extractall(os.path.join(dest, a['name']))
                open(marca, 'w').close()
            page += 1
        print(run, 'bajado')


def ok_log(t):
    if 'DEMOSTRADO' not in t: return False
    if 'monotonia' in t.split('\n', 1)[0]:
        return bool(re.search(r'sin certificar 0;.*sin certificar 0;', t))
    return 'sin certificar: 0;' in t


def registros():
    """comando → True (hecho) / False (terminó sin certificar o se cortó)."""
    st = {}
    for f in glob.glob(os.path.join(DATOS, '**', 'log_*.txt'), recursive=True):
        t = open(f, errors='replace').read()
        cmd = t.split('\n', 1)[0].strip()
        st[cmd] = st.get(cmd, False) or ok_log(t)
    return st


def listas():
    out = {}
    for f in sorted(glob.glob(os.path.join(TAREAS, '*.txt'))):
        o = os.path.join(TAREAS, 'orig', os.path.basename(f))   # lista original si se editó la cola en marcha
        out[os.path.basename(f)] = [l.strip() for l in open(o if os.path.exists(o) else f) if l.strip()]
    return out


def trozos(cmd):
    """Parte una tarea en 4: B9 (fase13) por TRS, B10 (fase14) por κ, monotonía por T, B8 (fase12) por TRS y S_S,in."""
    if 'fase12' in cmd:
        m = re.match(r'TEMPC=(\S+) CAJA=(\S+) (.*)$', cmd)
        T, caja, rest = m.groups(); o0, o1, t0, t1, s0, s1 = map(float, caja.split(','))
        tm, sm = (t0 * t1) ** 0.5, (s0 * s1) ** 0.5
        return [f"TEMPC={T} CAJA={o0:g},{o1:g},{a:.6g},{b:.6g},{c:.6g},{e:.6g} {rest}"
                for a, b in ((t0, tm), (tm, t1)) for c, e in ((s0, sm), (sm, s1))]
    pre, args = cmd.split('.py ', 1); a = args.split()
    if 'monotonia' in pre:   # prof O0 O1 TRS0 TRS1 s0 s1 T0 T1 → parte T
        T = np.linspace(float(a[7]), float(a[8]), 5)
        return [f"{pre}.py {' '.join(a[:7])} {T[i]:.6g} {T[i+1]:.6g}" for i in range(4)]
    if 'fase13v' in pre:     # prof O0 O1 TRS0 TRS1 s0 s1 v0 v1 T0 T1 → parte v (geométrico) y T (mitad)
        v = np.geomspace(float(a[7]), float(a[8]), 3); T0, T1 = float(a[9]), float(a[10]); Tm = (T0 + T1) / 2
        return [f"{pre}.py {' '.join(a[:7])} {v[i]:.6g} {v[i+1]:.6g} {b:.6g} {e:.6g}" for i in range(2) for b, e in ((T0, Tm), (Tm, T1))]
    if 'fase13' in pre:      # prof O0 O1 TRS0 TRS1 s0 s1 T0 T1 → parte TRS
        g = np.geomspace(float(a[3]), float(a[4]), 5)
        return [f"{pre}.py {' '.join(a[:3])} {g[i]:.6g} {g[i+1]:.6g} {' '.join(a[5:])}" for i in range(4)]
    if 'fase14' in pre:      # prof O0 O1 TRS0 TRS1 κ0 κ1 s0 s1 T0 T1 → parte κ
        g = np.geomspace(float(a[5]), float(a[6]), 5)
        return [f"{pre}.py {' '.join(a[:5])} {g[i]:.6g} {g[i+1]:.6g} {' '.join(a[7:])}" for i in range(4)]
    raise ValueError(cmd)


def hecha(cmd, st, prof=0):
    if st.get(cmd): return True
    if prof >= 4: return False
    return all(hecha(c, st, prof + 1) for c in trozos(cmd))


def estado():
    st = registros(); total = falt = 0
    for nombre, ls in listas().items():
        h = sum(hecha(c, st) for c in ls)
        fallidas = sum(1 for c in ls if not hecha(c, st) and c in st)
        print(f"{nombre}: {h}/{len(ls)} hechas, {fallidas} fallidas (terminaron sin certificar)")
        total += len(ls); falt += len(ls) - h
    print(f"TOTAL: {total - falt}/{total} hechas")
    return falt


def refuerzo(nueva):
    """Escribe en tareas/<nueva> los trozos de las tareas que terminaron sin certificar (y de sus trozos fallidos)."""
    st = registros(); out = []
    def pendientes(cmd, prof=0):
        if st.get(cmd): return []
        if cmd in st:                                  # corrió y falló: sus trozos
            return [x for c in trozos(cmd) for x in pendientes(c, prof + 1)]
        return [cmd] if prof > 0 else []               # trozo nunca corrido: lanzarlo
    for nombre, ls in listas().items():
        if nombre == nueva: continue
        for c in ls: out += pendientes(c)
    out = sorted(set(out))
    open(os.path.join(TAREAS, nueva), 'w').write('\n'.join(out) + ('\n' if out else ''))
    print(f"{len(out)} tareas en {nueva} ({(len(out) + 3) // 4} trabajos)")


def cobertura():
    """Las listas originales cubren: B9 O [0,003; 9] × TRS [3, 30] × s [0,25; 1,75] × T [10, 20] (y la monotonía
    igual); B10 O [0,003; 8,97] × TRS [3, 30] × κ [2, 400] × s [0,25; 1,75] × T [10, 20]. Se verifica con la rejilla
    de todos los extremos: cada celda de la rejilla debe estar dentro de alguna tarea."""
    L = listas()
    def cajas(pref, script):
        cs = []
        for n, ls in L.items():
            if not n.startswith(pref): continue
            for c in ls:
                if script not in c: continue
                a = list(map(float, c.split('.py ', 1)[1].split()[1:]))
                cs.append([(a[i], a[i + 1]) for i in range(0, len(a), 2)])
        return cs
    objetivos = {('b9t_', 'fase13_L24amon'): [(0.003, 9.0), (3, 30), (0.25, 1.75), (10, 20)],
                 ('b9t_', 'monotonia'): [(0.003, 9.0), (3, 30), (0.25, 1.75), (10, 20)],
                 ('b10t_', 'fase14'): [(0.003, 8.97), (3, 30), (2, 400), (0.25, 1.75), (10, 20)]}
    todo = True
    for (pref, script), obj in objetivos.items():
        cs = cajas(pref, script)
        if not cs: print(pref, script, 'sin tareas'); todo = False; continue
        nd = len(obj)
        cortes = [sorted({obj[i][0], obj[i][1]} | {c[i][0] for c in cs} | {c[i][1] for c in cs}) for i in range(nd)]
        cortes = [[x for x in cs_ if obj[i][0] - 1e-9 <= x <= obj[i][1] + 1e-9] for i, cs_ in enumerate(cortes)]
        # proyección por tramos: recorrer la rejilla (puede ser grande; las listas son productos casi regulares)
        falta = 0
        idx = [range(len(c) - 1) for c in cortes]
        arr = [np.array(c) for c in cortes]
        for cel in itertools.product(*idx):
            mid = [(arr[i][cel[i]] + arr[i][cel[i] + 1]) / 2 for i in range(nd)]
            if not any(all(c[i][0] - 1e-9 <= mid[i] <= c[i][1] + 1e-9 for i in range(nd)) for c in cs):
                falta += 1
                if falta <= 3: print('  sin cubrir:', mid)
        print(f"{pref}* ({script}): {len(cs)} tareas, rejilla {[len(c) - 1 for c in cortes]}, celdas sin cubrir: {falta}")
        todo &= falta == 0
    print('=> LISTAS CUBREN TODO' if todo else '=> FALTAN PIEZAS')


if __name__ == '__main__':
    cmd = sys.argv[1] if len(sys.argv) > 1 else 'estado'
    if cmd == 'bajar': bajar(sys.argv[2:])
    elif cmd == 'estado': estado()
    elif cmd == 'refuerzo': refuerzo(sys.argv[2])
    elif cmd == 'cobertura': cobertura()
