/-! ARCHIVO GENERADO por `z3/paraconsistente.py`; no editar a mano.
Modelo paraconsistente: cadena involutiva de 5 valores, designados ≥ 2. -/

namespace Fitch.Paraconsistente

def N : Nat := 5
def d : Nat := 2
def Kt : List Nat := [0, 1, 1, 1, 4]
def Bt : List Nat := [0, 0, 0, 0, 4]
def Dt : List Nat := [0, 3, 0, 0, 4]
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
def KP : Bool := todos fun x => decide (x ≤ dx (k x))
/-- Hay gluts: algún x designado con ¬x designado. -/
def gluts : Bool := alguno fun x => decide (d ≤ x) && decide (d ≤ ng x)
/-- Una verdad no contradictoria que no se sabe. -/
def verdadNoSabida : Bool := alguno fun x => decide (d ≤ x) && decide (ng x < d) && decide (k x < d)
def bien : Bool := Kt.length == N && Bt.length == N && Dt.length == N && (Kt ++ Bt ++ Dt).all (· < N)

theorem cert_paraconsistente : (bien && A && B && C && D && KP && gluts && verdadNoSabida) = true := by decide

end Fitch.Paraconsistente
