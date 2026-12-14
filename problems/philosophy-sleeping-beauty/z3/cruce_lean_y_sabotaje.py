"""F6 (parte automática): ¿dicen lo mismo Lean y Z3? ¿detectan un error sembrado?

1. Cruce: lee los modelos-testigo de lean/SleepingBeauty/Principios.lean
   (definiciones `noncomputable def X : Cred`) y evalúa con las restricciones
   de Z3 qué principios cumplen. Compara con lo que afirma el teorema
   `X_coherente` de Lean. Si las dos codificaciones difieren, falla.
2. Sabotaje: siembra errores típicos de codificación en Z3 (signo, denominador,
   principio vaciado) y comprueba que algún chequeo del pre-registro cambia.
   Si un sabotaje pasa inadvertido, la batería de chequeos es débil: falla.
Lección de Oppenheimer y Zalta (2011 → 2017): una codificación errada puede
"probar" cosas falsas; por eso se cruzan dos herramientas y se sabotea.
"""
import importlib.util, json, os, re, sys
from fractions import Fraction
from z3 import Solver, And, Q, RealVal, substitute, simplify, is_true, is_false

AQUI = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('mapa', os.path.join(AQUI, 'mapa_principios.py'))
M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
LEAN = open(os.path.join(AQUI, '..', 'lean', 'SleepingBeauty', 'Principios.lean'), encoding='utf-8').read()
L2Z = {'AZAR': 'AZAR', 'NADA_NUEVO': 'NADA-NUEVO', 'NADA_SUENO': 'NADA-SUEÑO', 'MITAD': 'MITAD',
       'IND': 'IND', 'SUENO_IND': 'SUEÑO-IND', 'SUENO_INDEP': 'SUEÑO-INDEP', 'SUENO_H2': 'SUEÑO-H2>0',
       'T2_POS': 'T2>0', 'COND_L': 'COND-L', 'E1': 'E1', 'COND_D': 'COND-D'}
VARS = {'pm': M.Pm, 'pp': M.Pp, 'dh1': M.DH1, 'dh2': M.DH2, 'dt1': M.DT1, 'dt2': M.DT2,
        'wh1': M.WH1, 'wt1': M.WT1, 'wt2': M.WT2}

def evalua(expr, valores):
    e = simplify(substitute(expr, *[(VARS[k], RealVal(str(v))) for k, v in valores.items()]))
    assert is_true(e) or is_false(e), e
    return is_true(e)

fallos = []
# --- 1. cruce ---
cruce = {}
for nombre, cuerpo in re.findall(r'noncomputable def (\w+) : Cred where\n(.*?)\n  pm_nn', LEAN, re.S):
    valores = {k: Fraction(v) for k, v in re.findall(r'(\w+) := (\d+/\d+|\d+)', cuerpo)}
    assert set(valores) == set(VARS), (nombre, valores)
    assert evalua(M.AXIOMAS, valores), f'{nombre}: viola los axiomas en Z3'
    teo = re.search(rf'theorem {nombre}_coherente :\n(.*?) := by', LEAN, re.S).group(1)
    afirma = re.findall(r'(¬ )?([A-Z][A-Z0-9_]+) ' + nombre + r'\b', teo)
    detalle = {}
    for neg, p in afirma:
        z = evalua(M.PRINCIPIOS[L2Z[p]][0], valores)
        esperado = not bool(neg)
        detalle[('¬' if neg else '') + L2Z[p]] = (not z) if neg else z  # valor de la afirmación tal como la escribe Lean
        if z != esperado:
            fallos.append(f'cruce {nombre}: Lean afirma {"¬" if neg else ""}{p}, Z3 evalúa {z}')
    cruce[nombre] = {'valores': {k: str(v) for k, v in valores.items()}, 'principios': detalle}

# --- 2. sabotaje ---
def chequeos(P):
    orig = M.PRINCIPIOS; M.PRINCIPIOS = P
    try:
        WH = M.WH1
        return {
            'elga_tercio': M.implica(['IND', 'COND-L', 'E1'], WH == Q(1, 3)),
            'choque_A': M.estado(['MITAD', 'IND', 'COND-L', 'E1']) == 'unsat',
            "choque_A'": M.estado(['MITAD', 'T2>0', 'COND-L', 'E1']) == 'unsat',
            'lewis_2/3': M.implica(['MITAD', 'IND', 'COND-L'], M.Pp == Q(2, 3)),
            'ackermans_<1/2': M.implica(['AZAR', 'NADA-SUEÑO', 'SUEÑO-H2>0', 'COND-D'], WH < Q(1, 2)),
            'ackermans_sin_azar': M.estado(['NADA-NUEVO', 'NADA-SUEÑO', 'SUEÑO-H2>0', 'T2>0', 'COND-D']) == 'unsat',
            'ackermans_1/3': M.implica(['AZAR', 'NADA-SUEÑO', 'SUEÑO-IND', 'COND-D'], WH == Q(1, 3)),
            'indep_redundante': M.implica(['SUEÑO-IND'], M.PRINCIPIOS['SUEÑO-INDEP'][0]),
            'escape_H2=0': M.implica(['AZAR', 'NADA-SUEÑO', 'COND-D', 'MITAD'], M.DH2 == 0),
            # agregados tras la primera corrida: el sabotaje del denominador de COND-D pasaba inadvertido
            'cond_d_valores': M.implica(['COND-D'], M.Implies(And(M.DH1 == Q(1, 2), M.DH2 == Q(1, 4)), WH == Q(2, 3))),
            'cond_d_no_fuerza_simetria': M.estado(['COND-D'], M.DH1 != M.DH2) == 'sat',
            'tercerista_coherente': M.estado([n for n in M.NOMBRES if n not in ('NADA-NUEVO', 'MITAD')]) == 'sat',
        }
    finally:
        M.PRINCIPIOS = orig

base = chequeos(M.PRINCIPIOS)
if not all(base.values()):
    fallos.append(f'chequeos base fallan: {base}')
S = M
sabotajes = {
    'COND-D con denominador (1 - P*(H1))': ('COND-D', And(S.DH1 < 1, S.WH1 * (1 - S.DH1) == S.DH1, S.WT1 * (1 - S.DH1) == S.DT1, S.WT2 * (1 - S.DH1) == S.DT2)),
    'COND-L condiciona en H1 ∨ T2': ('COND-L', And(S.WH1 + S.WT2 > 0, S.Pp * (S.WH1 + S.WT2) == S.WH1)),
    'E1 = 1/3': ('E1', S.Pp == Q(1, 3)),
    'IND invertida P(T1)=2·P(T2)': ('IND', S.WT1 == 2 * S.WT2),
    'NADA-SUEÑO usa solo H1': ('NADA-SUEÑO', S.DH1 == S.Pm),
    'SUEÑO-IND solo en caras': ('SUEÑO-IND', S.DH1 == S.DH2),
    'SUEÑO-H2>0 vaciado (≥0)': ('SUEÑO-H2>0', S.DH2 >= 0),
    'AZAR = 1/3': ('AZAR', S.Pm == Q(1, 3)),
}
detectados = {}
for nombre, (clave, nueva) in sabotajes.items():
    P = dict(M.PRINCIPIOS); P[clave] = (nueva, 'SABOTAJE')
    r = chequeos(P)
    cambian = [k for k in r if r[k] != base[k]]
    detectados[nombre] = cambian
    if not cambian:
        fallos.append(f'sabotaje no detectado: {nombre}')

salida = {'cruce_lean_z3': cruce, 'chequeos_base': base, 'sabotajes_detectados_por': detectados, 'fallos': fallos}
os.makedirs(os.path.join(AQUI, '..', 'resultados'), exist_ok=True)
json.dump(salida, open(os.path.join(AQUI, '..', 'resultados', 'f6_cruce_sabotaje.json'), 'w'), ensure_ascii=False, indent=1)
print(json.dumps({'chequeos_base': base, 'sabotajes_detectados_por': detectados, 'fallos': fallos}, ensure_ascii=False, indent=1))
for n, d in cruce.items():
    print(n, d['principios'])
sys.exit(1 if fallos else 0)
