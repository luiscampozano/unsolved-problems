"""F3 (ii): menú de piezas de la paradoja de Fitch (semántica S2, pre-registro §11.1, hipótesis H3 y H4).

Piezas (textos/citas.md, sección 1):
  A  : K(x∧y) ≤ Kx ∧ Ky        (distribución)
  B  : Kx ≤ x                  (factividad)
  C  : □⊤ = ⊤                  (necesitación, en la forma que usa la prueba)
  D  : □¬x ≤ ¬◇x
  KP : x ≤ ◇Kx                 (cognoscibilidad)
  CL : el álgebra es de Boole  (sin CL: cualquier álgebra de Heyting de la lista)

Para cada uno de los 64 subconjuntos, Z3 busca un contramodelo finito: un álgebra con
operaciones K, □ y ◇ arbitrarias donde se cumplen las piezas del subconjunto y la
omnisciencia (x ≤ Kx para todo x) FALLA.
- Si lo halla, ese subconjunto no basta para la paradoja.
- Si no lo halla en ningún álgebra de la lista, queda "sin contramodelo pequeño". Eso NO es
  una prueba: la prueba de suficiencia la da Lean (Fitch/General.lean).

Salida: resultados/menu_piezas.json y lean/Fitch/Contramodelos.lean (certificados con `decide`).
"""
import itertools, json, pathlib
from z3 import Solver, Int, Function, IntSort, BoolSort, And, Or, Not, sat, set_param

set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parents[1]
PIEZAS = ["A", "B", "C", "D", "KP", "CL"]


def booleana(k):
    n = 2 ** k
    return dict(nombre=f"Boole 2^{k}", tipo="boole", N=n,
                le=lambda x, y: (x & y) == x, meet=lambda x, y: x & y,
                neg=lambda x: (n - 1) ^ x, top=n - 1, bot=0)


def cadena(n):
    return dict(nombre=f"Heyting cadena {n}", tipo="cadena", N=n,
                le=lambda x, y: x <= y, meet=min,
                neg=lambda x: n - 1 if x == 0 else 0, top=n - 1, bot=0)


ALGEBRAS = [booleana(1), booleana(2), booleana(3), cadena(3), cadena(4)]


def buscar(sub, alg):
    N = alg["N"]
    s = Solver()
    le = Function("le", IntSort(), IntSort(), BoolSort())
    meet = Function("meet", IntSort(), IntSort(), IntSort())
    neg = Function("neg", IntSort(), IntSort())
    K, Bx, Dx = (Function(n, IntSort(), IntSort()) for n in ("K", "Bx", "Dx"))
    E = range(N)
    for i in E:
        s.add(neg(i) == alg["neg"](i))
        for f in (K, Bx, Dx):
            s.add(f(i) >= 0, f(i) < N)
        for j in E:
            s.add(le(i, j) == alg["le"](i, j), meet(i, j) == alg["meet"](i, j))
    if "A" in sub:
        s.add([le(K(meet(x, y)), meet(K(x), K(y))) for x in E for y in E])
    if "B" in sub:
        s.add([le(K(x), x) for x in E])
    if "C" in sub:
        s.add(Bx(alg["top"]) == alg["top"])
    if "D" in sub:
        s.add([le(Bx(neg(x)), neg(Dx(x))) for x in E])
    if "KP" in sub:
        s.add([le(x, Dx(K(x))) for x in E])
    s.add(Or([Not(le(x, K(x))) for x in E]))        # la omnisciencia falla
    if s.check() != sat:
        return None
    m = s.model()
    tab = lambda f: [m.eval(f(i)).as_long() for i in E]
    return dict(algebra=alg["nombre"], tipo=alg["tipo"], N=N, K=tab(K), Bx=tab(Bx), Dx=tab(Dx))


def main():
    filas = []
    for r in range(len(PIEZAS) + 1):
        for sub in itertools.combinations(PIEZAS, r):
            algs = [a for a in ALGEBRAS if a["tipo"] == "boole" or "CL" not in sub]
            cm = None
            for a in algs:
                cm = buscar(sub, a)
                if cm:
                    break
            filas.append(dict(piezas=list(sub), contramodelo=cm))
    sin = [f["piezas"] for f in filas if f["contramodelo"] is None]
    minimos = [p for p in sin if not any(set(q) < set(p) for q in sin)]
    out = dict(piezas=PIEZAS, algebras=[a["nombre"] for a in ALGEBRAS], subconjuntos=filas,
               sin_contramodelo_pequeno=sin, minimos_sin_contramodelo=minimos)
    (R / "resultados").mkdir(exist_ok=True)
    (R / "resultados" / "menu_piezas.json").write_text(json.dumps(out, indent=1, ensure_ascii=False))
    print("Subconjuntos sin contramodelo pequeño:", sin)
    print("Mínimos:", minimos)
    # quitar una pieza a la vez del conjunto completo: contramodelos a certificar en Lean
    completos = {tuple(f["piezas"]): f["contramodelo"] for f in filas}
    certs = []
    for p in PIEZAS:
        sub = tuple(x for x in PIEZAS if x != p)
        cm = completos[sub]
        print(f"Sin {p}:", "contramodelo en " + cm["algebra"] if cm else "NINGUNO")
        if cm:
            certs.append((p, sub, cm))
    escribir_lean(certs)


def escribir_lean(certs):
    L = ["/-!",
         "# F3 (iii) — Certificados de los contramodelos hallados por Z3 (`z3/menu_piezas.py`)",
         "",
         "ARCHIVO GENERADO por `z3/menu_piezas.py`; no editar a mano.",
         "",
         "Cada contramodelo es un álgebra finita con tablas para K, □ y ◇. Lean comprueba con `decide`",
         "que se cumplen todas las piezas menos una y que la omnisciencia falla.",
         "* Álgebras de Boole 2^k: los elementos son máscaras de bits (subconjuntos de k átomos).",
         "* Cadenas de Heyting de n elementos: 0 < 1 < … < n−1, con ¬x = ⊤ si x = 0 y ¬x = 0 si no.",
         "-/", "", "namespace Fitch.Contramodelos", "",
         "structure Modelo where",
         "  N : Nat", "  boole : Bool", "  K : List Nat", "  Bx : List Nat", "  Dx : List Nat", "",
         "def Modelo.le (m : Modelo) (x y : Nat) : Bool := if m.boole then (x &&& y) == x else decide (x ≤ y)",
         "def Modelo.meet (m : Modelo) (x y : Nat) : Nat := if m.boole then x &&& y else min x y",
         "def Modelo.neg (m : Modelo) (x : Nat) : Nat := if m.boole then (m.N - 1) ^^^ x else (if x = 0 then m.N - 1 else 0)",
         "def Modelo.k (m : Modelo) (x : Nat) : Nat := m.K.getD x 0",
         "def Modelo.bx (m : Modelo) (x : Nat) : Nat := m.Bx.getD x 0",
         "def Modelo.dx (m : Modelo) (x : Nat) : Nat := m.Dx.getD x 0",
         "def Modelo.todos (m : Modelo) (P : Nat → Bool) : Bool := (List.range m.N).all P", "",
         "def Modelo.A (m : Modelo) : Bool := m.todos fun x => m.todos fun y => m.le (m.k (m.meet x y)) (m.meet (m.k x) (m.k y))",
         "def Modelo.B (m : Modelo) : Bool := m.todos fun x => m.le (m.k x) x",
         "def Modelo.C (m : Modelo) : Bool := m.bx (m.N - 1) == m.N - 1",
         "def Modelo.D (m : Modelo) : Bool := m.todos fun x => m.le (m.bx (m.neg x)) (m.neg (m.dx x))",
         "def Modelo.KP (m : Modelo) : Bool := m.todos fun x => m.le x (m.dx (m.k x))",
         "def Modelo.CL (m : Modelo) : Bool := m.boole",
         "/-- La omnisciencia falla: algún x no está por debajo de Kx. -/",
         "def Modelo.noOmni (m : Modelo) : Bool := !(m.todos fun x => m.le x (m.k x))",
         "/-- Las tablas tienen valores dentro del álgebra. -/",
         "def Modelo.bien (m : Modelo) : Bool := m.K.length == m.N && m.Bx.length == m.N && m.Dx.length == m.N &&",
         "  (m.K ++ m.Bx ++ m.Dx).all (· < m.N)", ""]
    nombres = []
    for p, sub, cm in certs:
        n = f"sin_{p}"
        nombres.append(n)
        L.append(f"/-- Contramodelo sin la pieza {p} ({cm['algebra']}). -/")
        L.append(f"def {n} : Modelo := ⟨{cm['N']}, {'true' if cm['tipo'] == 'boole' else 'false'}, {cm['K']}, {cm['Bx']}, {cm['Dx']}⟩")
        conds = " && ".join(f"{n}.{x}" for x in sub)
        L.append(f"theorem cert_{n} : {n}.bien && {conds} && {n}.noOmni = true := by decide")
        L.append("")
    L.append("end Fitch.Contramodelos")
    (R / "lean" / "Fitch" / "Contramodelos.lean").write_text("\n".join(L) + "\n")
    (R / "resultados" / "contramodelos_certificados.txt").write_text("\n".join(f"Fitch.Contramodelos.cert_{n}" for n in nombres) + "\n")


if __name__ == "__main__":
    main()
