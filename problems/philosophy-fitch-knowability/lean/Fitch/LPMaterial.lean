/-!
# P3 (diario §27): LP con KP material, para cadenas de cualquier largo

Si solo el valor más bajo (0) es no designado (d = 1, como en LP), con C (□⊤ = ⊤), D y KP material
(¬x ∨ ◇Kx designado), no hay una verdad NO contradictoria que no se sepa, en una cadena de
N + 1 valores para todo N (Z3 lo vio para N + 1 = 3..9; aquí vale para todos).
Los modelos con gluts no sabidos se certifican en `Fitch/ParaconsistenteMaterial.lean`.
-/

namespace Fitch.LPMaterial

/-- Cadena 0 < 1 < … < top, negación ¬x = top − x, designados x ≥ 1. -/
theorem lp_material_sin_verdad_desconocida (top : Nat) (k bx dx : Nat → Nat)
    (C : bx top = top)
    (D : ∀ x, x ≤ top → bx (top - x) ≤ top - dx x)
    (KPm : ∀ x, x ≤ top → 1 ≤ max (top - x) (dx (k x))) :
    ¬ ∃ x, x ≤ top ∧ 1 ≤ x ∧ top - x < 1 ∧ k x < 1 := by
  rintro ⟨x, hx, _, hnc, hk⟩
  have hk0 : k x = 0 := by omega
  have hd0 : dx 0 = 0 := by
    have := D 0 (Nat.zero_le _)
    rw [Nat.sub_zero, C] at this
    omega
  have := KPm x hx
  rw [hk0, hd0] at this
  omega

end Fitch.LPMaterial
