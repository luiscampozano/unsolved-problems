/-
Criterio de robustez (diario §22–23). ARCHIVO GENERADO por z3/gen_lean_robustez.py.
Ing. Luis Campozano, MBA; formalización con Claude (Anthropic).
-/
import Tranvia.Mapa

namespace Tranvia

/-! ## R-1: ningún principio distinto de DESVIO implica las 7 intuiciones en todas las lecturas -/

theorem no_robusto_CONS : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.CONS] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩

theorem no_robusto_DDE : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.DDE] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩

theorem no_robusto_DDA : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.DDA] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩

theorem no_robusto_MEDIO : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.MEDIO] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩

theorem no_robusto_MISMA : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.MISMA] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => false | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩

theorem no_robusto_DTE : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.DTE] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩

theorem no_robusto_PPH : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.PPH] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, false, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩

theorem no_robusto_NOIMPONER : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.NOIMPONER] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩

theorem no_robusto_FUERZA : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.FUERZA] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => false | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩

theorem no_robusto_SIMETRIA : ∃ L : Lectura, ∃ P : Caso → Bool,
    cumple L [.SIMETRIA] P todos = true ∧ cumple L intuiciones P todos = false :=
  ⟨⟨true, true, true, true, true⟩, (fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩

/-! ## R-3: con las 9 intuiciones (7 + plataforma y desprendimiento permitidos, Kamm 2007)
y las lecturas de Otsuka, ningún principio de los 11 las implica todas -/

theorem otsuka_no_implica_9_CONS : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.CONS] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_DDE : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.DDE] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_DDA : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.DDA] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩]

theorem otsuka_no_implica_9_MEDIO : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.MEDIO] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_DESVIO : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.DESVIO] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => false | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_MISMA : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.MISMA] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => false | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => false | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => false | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => false | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_DTE : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.DTE] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => true | .lazoAvalancha => false | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_PPH : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.PPH] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => true | .plataforma => true | .trampilla => false | .trasplante => false | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_NOIMPONER : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.NOIMPONER] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => false | .puente => false | .lazo => false | .lazoPiedra => false | .lazoAvalancha => false | .camion => false | .desprendimiento => false | .plataforma => false | .trampilla => false | .trasplante => false | .tresOpciones => false), by decide⟩]

theorem otsuka_no_implica_9_FUERZA : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.FUERZA] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => false | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => false | .trampilla => true | .trasplante => false | .tresOpciones => true), by decide⟩]

theorem otsuka_no_implica_9_SIMETRIA : ∀ l2 l4 : Bool, ∃ P : Caso → Bool,
    cumple ⟨true, l2, false, l4, true⟩ [.SIMETRIA] P todos = true ∧
    (cumple ⟨true, l2, false, l4, true⟩ intuiciones P todos && P .plataforma && P .desprendimiento) = false := by
  intro l2 l4
  cases l2 <;> cases l4
  exacts [⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩, ⟨(fun c => match c with | .conductor => true | .desvio => true | .puente => true | .lazo => true | .lazoPiedra => true | .lazoAvalancha => true | .camion => true | .desprendimiento => true | .plataforma => true | .trampilla => true | .trasplante => true | .tresOpciones => true), by decide⟩]

end Tranvia
