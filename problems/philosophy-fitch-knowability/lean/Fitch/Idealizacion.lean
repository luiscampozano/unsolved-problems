/-! Certificados de los modelos de `resultados/idealizacion.json` (hallados por `z3/idealizacion.py`), transcritos con un script de un solo uso. Las pruebas de Lean no dependen de la transcripción: verifican estos valores tal cual.
# D8 (idealización, Florio y Murzi 2009): ¿la bloquean LSK (Wójcik) y Fan?
Un agente; `I` = idealizado. En el estado 0: q verdadera y desconocida, sabible desde 0, el agente
no está idealizado en 0, y (2): en todo v posible desde 0, si se sabe q en v, el agente está idealizado.
Si la salida se cumple a la vez, bloquea la venganza. -/

namespace Fitch.Idealizacion

abbrev P3 := Fin 3 → Bool
def deL (l : List Bool) : P3 := fun a => l.getD a.val false
def eqP (p q : P3) : Bool := (List.finRange 3).all fun a => p a == q a
/-- Las 8 proposiciones sobre 3 estados. -/
def todas : List P3 := (List.range 8).map fun m => fun a => (m >>> a.val) % 2 == 1
def kR (r : Fin 3 → Fin 3 → Bool) (p : P3) : P3 := fun a => (List.finRange 3).all fun b => !r a b || p b
def diaR (r : Fin 3 → Fin 3 → Bool) (p : P3) : P3 := fun a => (List.finRange 3).any fun b => r a b && p b
def boxR (r : Fin 3 → Fin 3 → Bool) (p : P3) : P3 := fun a => (List.finRange 3).all fun b => !r a b || p b
def z : Fin 3 := ⟨0, by decide⟩

/-- Premisas de la venganza en el estado 0, para un marco dado. -/
def premisas (rK rM : Fin 3 → Fin 3 → Bool) (I q : P3) : Bool :=
  (List.finRange 3).all (fun a => rK a a) && q z && !kR rK q z && diaR rM (kR rK q) z && !I z &&
  (List.finRange 3).all (fun v => !rM z v || !kR rK q v || I v) &&
  (List.finRange 3).all (fun a => (List.finRange 3).any fun b => rM a b)

def rK_lsk (a b : Fin 3) : Bool := (a.val == 0 && b.val == 0) || (a.val == 0 && b.val == 2) || (a.val == 1 && b.val == 1) || (a.val == 2 && b.val == 2)
def rM_lsk (a b : Fin 3) : Bool := (a.val == 0 && b.val == 0) || (a.val == 0 && b.val == 1) || (a.val == 0 && b.val == 2) || (a.val == 1 && b.val == 0) || (a.val == 1 && b.val == 1) || (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 0) || (a.val == 2 && b.val == 1) || (a.val == 2 && b.val == 2)
def I_lsk : P3 := deL [false, true, false]
def q_lsk : P3 := deL [true, true, false]
theorem lsk_premisas : premisas rK_lsk rM_lsk I_lsk q_lsk = true := by decide
/-- LSK vale para TODAS las proposiciones y en todos los estados. -/
theorem lsk_todas : todas.all (fun p => (List.finRange 3).all fun a =>
    !(p a && diaR rM_lsk (boxR rM_lsk p) a) || diaR rM_lsk (kR rK_lsk p) a) = true := by decide

def rK_fan (a b : Fin 3) : Bool := (a.val == 0 && b.val == 0) || (a.val == 0 && b.val == 2) || (a.val == 1 && b.val == 1) || (a.val == 2 && b.val == 2)
def rM_fan (a b : Fin 3) : Bool := (a.val == 0 && b.val == 1) || (a.val == 0 && b.val == 2) || (a.val == 1 && b.val == 1) || (a.val == 1 && b.val == 2) || (a.val == 2 && b.val == 0) || (a.val == 2 && b.val == 1) || (a.val == 2 && b.val == 2)
def I_fan : P3 := deL [false, true, false]
def q_fan : P3 := deL [true, true, false]
theorem fan_premisas : premisas rK_fan rM_fan I_fan q_fan = true := by decide
def domF : List P3 := [deL [false, true, false], deL [true, true, false], deL [false, false, true], deL [true, false, true]]
def enF (q : P3) : Bool := domF.any (eqP q)
/-- q está en P; P cerrado bajo complemento y K; KP para P en todos los estados. -/
theorem fan_dominio : (enF q_fan && domF.all (fun p => enF (fun a => !p a) && enF (kR rK_fan p)) &&
    (List.finRange 3).all (fun a => domF.all fun p => !p a || diaR rM_fan (kR rK_fan p) a)) = true := by decide
/-- La conjunción "q y nadie está idealizado" no está en P: KP no se le aplica. -/
theorem fan_conj_fuera : !enF (fun a => q_fan a && !I_fan a) = true := by decide

end Fitch.Idealizacion
