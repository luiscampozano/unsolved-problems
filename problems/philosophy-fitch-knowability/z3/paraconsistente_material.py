"""P3 (diario §27): salida paraconsistente con la implicación leída como MATERIAL.

Igual que z3/paraconsistente.py (cadenas involutivas de N valores, designados x ≥ d, piezas A–D en
el orden de verdad), salvo KP: en vez de x ≤ ◇Kx (implicación como orden), se pide que
¬x ∨ ◇Kx sea DESIGNADO para todo x, es decir, máx(¬x, ◇Kx) ≥ d.
Respuesta a la auditoría de Gemini (F8).

Preguntas para cada cadena con gluts (N = 3..9):
 M1: ¿hay una verdad NO contradictoria (x ≥ d, ¬x < d) que no se sabe (Kx < d)?
 M2: ¿hay una verdad CONTRADICTORIA (x ≥ d, ¬x ≥ d) que no se sabe (Kx < d)?
Los veredictos van a resultados/paraconsistente_material.json. El primer modelo SAT de cada
pregunta se escribe en lean/Fitch/ParaconsistenteMaterial.lean para certificarlo con decide.
"""
import json, pathlib
from z3 import Solver, Function, IntSort, If, And, Or, sat, set_param

set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parents[1]


def run(N, d, pregunta):
    E = range(N); top = N - 1
    s = Solver()
    K, Bx, Dx = (Function(n, IntSort(), IntSort()) for n in ("K", "Bx", "Dx"))
    mn = lambda a, b: If(a <= b, a, b)
    mx = lambda a, b: If(a >= b, a, b)
    for i in E:
        for f in (K, Bx, Dx):
            s.add(f(i) >= 0, f(i) < N)
    s.add([K(min(x, y)) <= mn(K(x), K(y)) for x in E for y in E])   # A
    s.add([K(x) <= x for x in E])                                     # B
    s.add(Bx(top) == top)                                             # C
    s.add([Bx(top - x) <= top - Dx(x) for x in E])                    # D
    s.add([mx(top - x, Dx(K(x))) >= d for x in E])                    # KP material
    if pregunta == "M1":
        s.add(Or([And(x >= d, top - x < d, K(x) < d) for x in E]))
    else:
        s.add(Or([And(x >= d, top - x >= d, K(x) < d) for x in E]))
    if s.check() != sat:
        return None
    m = s.model()
    return {f: [m.eval(g(i)).as_long() for i in E] for f, g in (("K", K), ("Bx", Bx), ("Dx", Dx))}


def lean_bloque(nombre, N, d, f, objetivo):
    return [f"namespace {nombre}", "",
            f"def N : Nat := {N}", f"def d : Nat := {d}",
            f"def Kt : List Nat := {f['K']}", f"def Bt : List Nat := {f['Bx']}", f"def Dt : List Nat := {f['Dx']}",
            "def k (x : Nat) : Nat := Kt.getD x 0", "def bx (x : Nat) : Nat := Bt.getD x 0",
            "def dx (x : Nat) : Nat := Dt.getD x 0", "def ng (x : Nat) : Nat := (N - 1) - x",
            "def todos (P : Nat → Bool) : Bool := (List.range N).all P",
            "def alguno (P : Nat → Bool) : Bool := (List.range N).any P",
            "def A : Bool := todos fun x => todos fun y => decide (k (min x y) ≤ min (k x) (k y))",
            "def B : Bool := todos fun x => decide (k x ≤ x)",
            "def C : Bool := bx (N - 1) == N - 1",
            "def D : Bool := todos fun x => decide (bx (ng x) ≤ ng (dx x))",
            "/-- KP material: ¬x ∨ ◇Kx designado. -/",
            "def KPm : Bool := todos fun x => decide (d ≤ max (ng x) (dx (k x)))",
            f"def objetivo : Bool := alguno fun x => {objetivo}",
            "def bien : Bool := Kt.length == N && Bt.length == N && Dt.length == N && (Kt ++ Bt ++ Dt).all (· < N)", "",
            "theorem cert : (bien && A && B && C && D && KPm && objetivo) = true := by decide", "",
            f"end {nombre}", ""]


def main():
    filas, primero = [], {}
    for N in range(3, 10):
        for d in range(1, N):
            if d <= (N - 1) / 2:
                r = {q: run(N, d, q) for q in ("M1", "M2")}
                filas.append(dict(N=N, d=d, M1="SAT" if r["M1"] else "unsat", M2="SAT" if r["M2"] else "unsat"))
                print(N, d, "M1:", filas[-1]["M1"], " M2:", filas[-1]["M2"])
                for q in r:
                    if r[q] and q not in primero:
                        primero[q] = (N, d, r[q])
    (R / "resultados" / "paraconsistente_material.json").write_text(json.dumps(filas, indent=1))
    L = ["/-! ARCHIVO GENERADO por `z3/paraconsistente_material.py`; no editar a mano.",
         "Salida paraconsistente con KP material (diario §27, P3). -/", "",
         "namespace Fitch.ParaconsistenteMaterial", ""]
    objetivos = {"M1": "decide (d ≤ x) && decide (ng x < d) && decide (k x < d)",
                 "M2": "decide (d ≤ x) && decide (d ≤ ng x) && decide (k x < d)"}
    for q in ("M1", "M2"):
        if q in primero:
            N, d, f = primero[q]
            L.append(f"-- Primer modelo SAT de {q}: cadena de {N} valores, designados ≥ {d}.")
            L += lean_bloque(q, N, d, f, objetivos[q])
    L += ["end Fitch.ParaconsistenteMaterial"]
    (R / "lean" / "Fitch" / "ParaconsistenteMaterial.lean").write_text("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
