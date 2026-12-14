/-!
# F3 (iii) — Certificados de los contramodelos hallados por Z3 (`z3/menu_piezas.py`)

ARCHIVO GENERADO por `z3/menu_piezas.py`; no editar a mano.

Cada contramodelo es un álgebra finita con tablas para K, □ y ◇. Lean comprueba con `decide`
que se cumplen todas las piezas menos una y que la omnisciencia falla.
* Álgebras de Boole 2^k: los elementos son máscaras de bits (subconjuntos de k átomos).
* Cadenas de Heyting de n elementos: 0 < 1 < … < n−1, con ¬x = ⊤ si x = 0 y ¬x = 0 si no.
-/

namespace Fitch.Contramodelos

structure Modelo where
  N : Nat
  boole : Bool
  K : List Nat
  Bx : List Nat
  Dx : List Nat

def Modelo.le (m : Modelo) (x y : Nat) : Bool := if m.boole then (x &&& y) == x else decide (x ≤ y)
def Modelo.meet (m : Modelo) (x y : Nat) : Nat := if m.boole then x &&& y else min x y
def Modelo.neg (m : Modelo) (x : Nat) : Nat := if m.boole then (m.N - 1) ^^^ x else (if x = 0 then m.N - 1 else 0)
def Modelo.k (m : Modelo) (x : Nat) : Nat := m.K.getD x 0
def Modelo.bx (m : Modelo) (x : Nat) : Nat := m.Bx.getD x 0
def Modelo.dx (m : Modelo) (x : Nat) : Nat := m.Dx.getD x 0
def Modelo.todos (m : Modelo) (P : Nat → Bool) : Bool := (List.range m.N).all P

def Modelo.A (m : Modelo) : Bool := m.todos fun x => m.todos fun y => m.le (m.k (m.meet x y)) (m.meet (m.k x) (m.k y))
def Modelo.B (m : Modelo) : Bool := m.todos fun x => m.le (m.k x) x
def Modelo.C (m : Modelo) : Bool := m.bx (m.N - 1) == m.N - 1
def Modelo.D (m : Modelo) : Bool := m.todos fun x => m.le (m.bx (m.neg x)) (m.neg (m.dx x))
def Modelo.KP (m : Modelo) : Bool := m.todos fun x => m.le x (m.dx (m.k x))
def Modelo.CL (m : Modelo) : Bool := m.boole
/-- La omnisciencia falla: algún x no está por debajo de Kx. -/
def Modelo.noOmni (m : Modelo) : Bool := !(m.todos fun x => m.le x (m.k x))
/-- Las tablas tienen valores dentro del álgebra. -/
def Modelo.bien (m : Modelo) : Bool := m.K.length == m.N && m.Bx.length == m.N && m.Dx.length == m.N &&
  (m.K ++ m.Bx ++ m.Dx).all (· < m.N)

/-- Contramodelo sin la pieza A (Boole 2^2). -/
def sin_A : Modelo := ⟨4, true, [0, 1, 2, 1], [3, 0, 0, 3], [0, 3, 2, 0]⟩
theorem cert_sin_A : sin_A.bien && sin_A.B && sin_A.C && sin_A.D && sin_A.KP && sin_A.CL && sin_A.noOmni = true := by decide

/-- Contramodelo sin la pieza B (Boole 2^2). -/
def sin_B : Modelo := ⟨4, true, [0, 2, 1, 3], [0, 2, 0, 3], [0, 3, 1, 3]⟩
theorem cert_sin_B : sin_B.bien && sin_B.A && sin_B.C && sin_B.D && sin_B.KP && sin_B.CL && sin_B.noOmni = true := by decide

/-- Contramodelo sin la pieza C (Boole 2^1). -/
def sin_C : Modelo := ⟨2, true, [0, 0], [1, 0], [1, 0]⟩
theorem cert_sin_C : sin_C.bien && sin_C.A && sin_C.B && sin_C.D && sin_C.KP && sin_C.CL && sin_C.noOmni = true := by decide

/-- Contramodelo sin la pieza D (Boole 2^1). -/
def sin_D : Modelo := ⟨2, true, [0, 0], [0, 1], [1, 0]⟩
theorem cert_sin_D : sin_D.bien && sin_D.A && sin_D.B && sin_D.C && sin_D.KP && sin_D.CL && sin_D.noOmni = true := by decide

/-- Contramodelo sin la pieza KP (Boole 2^1). -/
def sin_KP : Modelo := ⟨2, true, [0, 0], [1, 1], [0, 0]⟩
theorem cert_sin_KP : sin_KP.bien && sin_KP.A && sin_KP.B && sin_KP.C && sin_KP.D && sin_KP.CL && sin_KP.noOmni = true := by decide

/-- Contramodelo sin la pieza CL (Heyting cadena 3). -/
def sin_CL : Modelo := ⟨3, false, [0, 1, 1], [0, 0, 2], [0, 2, 1]⟩
theorem cert_sin_CL : sin_CL.bien && sin_CL.A && sin_CL.B && sin_CL.C && sin_CL.D && sin_CL.KP && sin_CL.noOmni = true := by decide

end Fitch.Contramodelos
