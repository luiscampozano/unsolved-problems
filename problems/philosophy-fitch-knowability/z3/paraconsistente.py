"""F4 (S-PAR): salida paraconsistente (Beall 2000; SEP §3.5) [INDIRECTA].

Álgebras: cadenas involutivas de N valores 0 < 1 < … < N−1, con ∧ = mín y ¬x = (N−1) − x.
Designados (cuentan como verdaderos): x ≥ d. Hay "gluts" (verdadero y falso a la vez) si d ≤ (N−1)/2.
* N = 3, d = 1 es la Lógica de la Paradoja (LP) estándar de Priest.
Piezas A, B, C, D y KP como en S2 (z3/menu_piezas.py), en el orden de verdad.

Preguntas:
 P1 (no omnisciencia fuerte): ¿hay una verdad NO contradictoria (x designado, ¬x no designado)
    cuyo conocimiento no es designado (Kx < d)?
 P2 (no omnisciencia débil): ¿falla x ≤ Kx para algún x?
Se recorren las cadenas de N = 3 a 9 con gluts. Resultado en resultados/paraconsistente.json.
El primer modelo SAT de P1 se escribe en lean/Fitch/Paraconsistente.lean para certificarlo.
"""
import json, pathlib
from z3 import Solver, Function, IntSort, If, And, Or, Not, sat, set_param

set_param("smt.random_seed", 0)
R = pathlib.Path(__file__).resolve().parents[1]


def run(N, d, fuerte):
    E = range(N); top = N - 1
    s = Solver()
    K, Bx, Dx = (Function(n, IntSort(), IntSort()) for n in ("K", "Bx", "Dx"))
    mn = lambda a, b: If(a <= b, a, b)
    for i in E:
        for f in (K, Bx, Dx):
            s.add(f(i) >= 0, f(i) < N)
    s.add([K(min(x, y)) <= mn(K(x), K(y)) for x in E for y in E])
    s.add([K(x) <= x for x in E])
    s.add(Bx(top) == top)
    s.add([Bx(top - x) <= top - Dx(x) for x in E])
    s.add([x <= Dx(K(x)) for x in E])
    if fuerte:
        s.add(Or([And(x >= d, top - x < d, K(x) < d) for x in E]))
    else:
        s.add(Or([Not(x <= K(x)) for x in E]))
    if s.check() != sat:
        return None
    m = s.model()
    return {f: [m.eval(g(i)).as_long() for i in E] for f, g in (("K", K), ("Bx", Bx), ("Dx", Dx))}


def main():
    filas, primero = [], None
    for N in range(3, 10):
        for d in range(1, N):
            if d <= (N - 1) / 2:
                f = run(N, d, True); w = run(N, d, False)
                filas.append(dict(N=N, d=d, fuerte=f, debil=w))
                print(N, d, "P1:", "SAT" if f else "unsat", " P2:", "SAT" if w else "unsat")
                if f and not primero:
                    primero = (N, d, f)
    (R / "resultados").mkdir(exist_ok=True)
    (R / "resultados" / "paraconsistente.json").write_text(json.dumps(filas, indent=1))
    N, d, f = primero
    L = ["/-! ARCHIVO GENERADO por `z3/paraconsistente.py`; no editar a mano.",
         f"Modelo paraconsistente: cadena involutiva de {N} valores, designados ≥ {d}. -/", "",
         "namespace Fitch.Paraconsistente", "",
         f"def N : Nat := {N}", f"def d : Nat := {d}",
         f"def Kt : List Nat := {f['K']}", f"def Bt : List Nat := {f['Bx']}", f"def Dt : List Nat := {f['Dx']}",
         "def k (x : Nat) : Nat := Kt.getD x 0", "def bx (x : Nat) : Nat := Bt.getD x 0", "def dx (x : Nat) : Nat := Dt.getD x 0",
         "def ng (x : Nat) : Nat := (N - 1) - x",
         "def todos (P : Nat → Bool) : Bool := (List.range N).all P",
         "def alguno (P : Nat → Bool) : Bool := (List.range N).any P", "",
         "def A : Bool := todos fun x => todos fun y => decide (k (min x y) ≤ min (k x) (k y))",
         "def B : Bool := todos fun x => decide (k x ≤ x)",
         "def C : Bool := bx (N - 1) == N - 1",
         "def D : Bool := todos fun x => decide (bx (ng x) ≤ ng (dx x))",
         "def KP : Bool := todos fun x => decide (x ≤ dx (k x))",
         "/-- Hay gluts: algún x designado con ¬x designado. -/",
         "def gluts : Bool := alguno fun x => decide (d ≤ x) && decide (d ≤ ng x)",
         "/-- Una verdad no contradictoria que no se sabe. -/",
         "def verdadNoSabida : Bool := alguno fun x => decide (d ≤ x) && decide (ng x < d) && decide (k x < d)",
         "def bien : Bool := Kt.length == N && Bt.length == N && Dt.length == N && (Kt ++ Bt ++ Dt).all (· < N)", "",
         "theorem cert_paraconsistente : (bien && A && B && C && D && KP && gluts && verdadNoSabida) = true := by decide",
         "", "end Fitch.Paraconsistente"]
    (R / "lean" / "Fitch" / "Paraconsistente.lean").write_text("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
