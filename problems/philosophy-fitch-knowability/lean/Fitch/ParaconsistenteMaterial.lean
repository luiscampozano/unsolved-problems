/-! ARCHIVO GENERADO por `z3/paraconsistente_material.py`; no editar a mano.
Salida paraconsistente con KP material (diario §27, P3). -/

namespace Fitch.ParaconsistenteMaterial

-- Primer modelo SAT de M1: cadena de 5 valores, designados ≥ 2.
namespace M1

def N : Nat := 5
def d : Nat := 2
def Kt : List Nat := [0, 0, 1, 1, 2]
def Bt : List Nat := [0, 0, 0, 0, 4]
def Dt : List Nat := [0, 2, 2, 0, 0]
def k (x : Nat) : Nat := Kt.getD x 0
def bx (x : Nat) : Nat := Bt.getD x 0
def dx (x : Nat) : Nat := Dt.getD x 0
def ng (x : Nat) : Nat := (N - 1) - x
def todos (P : Nat → Bool) : Bool := (List.range N).all P
def alguno (P : Nat → Bool) : Bool := (List.range N).any P
def A : Bool := todos fun x => todos fun y => decide (k (min x y) ≤ min (k x) (k y))
def B : Bool := todos fun x => decide (k x ≤ x)
def C : Bool := bx (N - 1) == N - 1
def D : Bool := todos fun x => decide (bx (ng x) ≤ ng (dx x))
/-- KP material: ¬x ∨ ◇Kx designado. -/
def KPm : Bool := todos fun x => decide (d ≤ max (ng x) (dx (k x)))
def objetivo : Bool := alguno fun x => decide (d ≤ x) && decide (ng x < d) && decide (k x < d)
def bien : Bool := Kt.length == N && Bt.length == N && Dt.length == N && (Kt ++ Bt ++ Dt).all (· < N)

theorem cert : (bien && A && B && C && D && KPm && objetivo) = true := by decide

end M1

-- Primer modelo SAT de M2: cadena de 3 valores, designados ≥ 1.
namespace M2

def N : Nat := 3
def d : Nat := 1
def Kt : List Nat := [0, 0, 2]
def Bt : List Nat := [0, 0, 2]
def Dt : List Nat := [0, 0, 1]
def k (x : Nat) : Nat := Kt.getD x 0
def bx (x : Nat) : Nat := Bt.getD x 0
def dx (x : Nat) : Nat := Dt.getD x 0
def ng (x : Nat) : Nat := (N - 1) - x
def todos (P : Nat → Bool) : Bool := (List.range N).all P
def alguno (P : Nat → Bool) : Bool := (List.range N).any P
def A : Bool := todos fun x => todos fun y => decide (k (min x y) ≤ min (k x) (k y))
def B : Bool := todos fun x => decide (k x ≤ x)
def C : Bool := bx (N - 1) == N - 1
def D : Bool := todos fun x => decide (bx (ng x) ≤ ng (dx x))
/-- KP material: ¬x ∨ ◇Kx designado. -/
def KPm : Bool := todos fun x => decide (d ≤ max (ng x) (dx (k x)))
def objetivo : Bool := alguno fun x => decide (d ≤ x) && decide (d ≤ ng x) && decide (k x < d)
def bien : Bool := Kt.length == N && Bt.length == N && Dt.length == N && (Kt ++ Bt ++ Dt).all (· < N)

theorem cert : (bien && A && B && C && D && KPm && objetivo) = true := by decide

end M2

end Fitch.ParaconsistenteMaterial
