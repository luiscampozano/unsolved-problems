"""Núcleos insatisfacibles (unsat cores) de las instancias de TKP para modelos de 2 a 4 mundos (diario §20).
Muestra qué instancias de TKP chocan en modelos chicos. Los núcleos crecen con el número de mundos,
lo que sugiere un obstáculo de tamaño finito y no una inconsistencia general [interpretación]."""
import sys; import pathlib; sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
import tennant_z3 as TZ, tennant_sintactico as T
from z3 import *
def run(n):
    S=range(n); rk=[[Bool(f"rk_{a}_{b}") for b in S] for a in S]; rm=[[Bool(f"rm_{a}_{b}") for b in S] for a in S]
    s=Solver(); s.set(unsat_core=True); s.add([rk[a][a] for a in S]); var={}; c=[0]
    def d(f):
        if f in var: return var[f]
        t=f[0]
        if t=="p": v=[Bool(f"p_{w}") for w in S]
        else:
            c[0]+=1; v=[Bool(f"f{c[0]}_{w}") for w in S]
            if t=="neg": a=d(f[1]); s.add([v[w]==Not(a[w]) for w in S])
            elif t=="and": a,b=d(f[1]),d(f[2]); s.add([v[w]==And(a[w],b[w]) for w in S])
            elif t=="K": a=d(f[1]); s.add([v[w]==And([Implies(rk[w][u],a[u]) for u in S]) for w in S])
            else: a=d(f[1]); s.add([v[w]==Or([And(rm[w][u],a[u]) for u in S]) for w in S])
        var[f]=v; return v
    p,kp=d(("p",)),d(("K",("p",))); s.add(Or([And(p[w],Not(kp[w])) for w in S]))
    U=[(op,f) for f in TZ.F3 for op in ("neg","K","dia")]
    extra=[("and",("p",),("neg",("and",("K",("p",)),("dia",("p",))))), ("and",("neg",("K",("p",))),("neg",("K",("neg",("p",)))))]
    marcas={}
    for f in TZ.F3+U+extra:
        if TZ.cart(f):
            a=d(f); ka=d(("K",f)); b=Bool(f"t{len(marcas)}"); marcas[b]=f
            s.assert_and_track(And([Implies(a[w],Or([And(rm[w][u],ka[u]) for u in S])) for w in S]), b)
    r=s.check(); core=s.unsat_core() if r==unsat else []
    return r,[TZ.texto(marcas[b]) for b in core]
# v-auditoría: el veredicto (unsat) es determinista y va a resultados/tennant_nucleo_insat.txt;
# los núcleos mismos dependen de Z3 y van a resultados/no_deterministas/ (no se comparan).
salida, detalle = [], []
for n in (2,3,4):
    r,core=run(n)
    salida.append(f"{n} mundos: {r}")
    detalle.append(f"{n} mundos: {r}; núcleo de {len(core)} instancias: {core}")
base = pathlib.Path(__file__).resolve().parents[1] / "resultados"
(base / "tennant_nucleo_insat.txt").write_text("\n".join(salida) + "\n")
(base / "no_deterministas").mkdir(exist_ok=True)
(base / "no_deterministas" / "tennant_nucleo_insat.txt").write_text("\n".join(detalle) + "\n")
print("\n".join(detalle))
