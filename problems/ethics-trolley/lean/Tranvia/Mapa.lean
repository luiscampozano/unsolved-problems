/-
Problema del tranvía — mapa completo de choques mínimos y posiciones coherentes.
ARCHIVO GENERADO por z3/gen_lean.py a partir de textos/fichas.md (no editar a mano).
Ing. Luis Campozano, MBA; formalización con Claude (Anthropic).

Fuentes de cada rasgo y principio: textos/fichas.md (autor, obra, página).
P c = true significa: está permitido actuar en el caso c (actuar deja 1 muerto en vez de 5).
-/
import Mathlib.Tactic

namespace Tranvia

inductive Caso | conductor | desvio | puente | lazo | lazoPiedra | lazoAvalancha | camion | desprendimiento | plataforma | trampilla | trasplante | tresOpciones
  deriving DecidableEq, Repr

def todos : List Caso := [.conductor, .desvio, .puente, .lazo, .lazoPiedra, .lazoAvalancha, .camion, .desprendimiento, .plataforma, .trampilla, .trasplante, .tresOpciones]

/-- Las cinco lecturas discutidas (fichas.md §2): L1 lazo-intención, L2 trampilla-derecho,
L3 casos dudosos de Kamm, L4 camión-derecho, L5 lazo-«para que». -/
structure Lectura where
  l1 : Bool
  l2 : Bool
  l3 : Bool
  l4 : Bool
  l5 : Bool

/-- No actuar = el agente mata a los cinco (T85 p. 1396). -/
def altMata (L : Lectura) : Caso → Bool
  | .conductor => true
  | .desvio => false
  | .puente => false
  | .lazo => false
  | .lazoPiedra => false
  | .lazoAvalancha => false
  | .camion => false
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => false
  | .trasplante => false
  | .tresOpciones => false

/-- Contrafáctico: sin la víctima no se salva a los cinco (T85 pp. 1401–1402; BB14 p. 256). -/
def necesita (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => true
  | .lazo => true
  | .lazoPiedra => false
  | .lazoAvalancha => false
  | .camion => false
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => false

/-- El daño se busca como medio — doble efecto (F67 p. 1; BB14 p. 262). -/
def intencion (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => true
  | .lazo => L.l1
  | .lazoPiedra => false
  | .lazoAvalancha => true
  | .camion => false
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => false

/-- Se actúa «para que» ocurra el daño — triple efecto (BB14 pp. 262–263). -/
def paraQue (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => true
  | .lazo => L.l5
  | .lazoPiedra => false
  | .lazoAvalancha => true
  | .camion => false
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => false

/-- Se introduce una amenaza nueva (BB14 p. 257; T85 p. 1402). -/
def nueva (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => false
  | .lazo => false
  | .lazoPiedra => false
  | .lazoAvalancha => false
  | .camion => false
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => false
  | .trasplante => true
  | .tresOpciones => false

/-- El medio mismo viola un derecho (T85 pp. 1408–1409; BB14 pp. 257–258). -/
def vulnera (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => true
  | .lazo => false
  | .lazoPiedra => false
  | .lazoAvalancha => false
  | .camion => L.l4
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => L.l2
  | .trasplante => true
  | .tresOpciones => false

/-- Fuerza personal (G09 p. 365). -/
def fuerza (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => true
  | .lazo => false
  | .lazoPiedra => false
  | .lazoAvalancha => false
  | .camion => false
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => false
  | .trasplante => true
  | .tresOpciones => false

/-- Pasa el principio del daño permisible de Kamm (BB14 p. 261, tabla 1). -/
def cadenaOK (L : Lectura) : Caso → Bool
  | .conductor => true
  | .desvio => true
  | .puente => false
  | .lazo => L.l3
  | .lazoPiedra => L.l3
  | .lazoAvalancha => false
  | .camion => L.l3
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => false
  | .trasplante => false
  | .tresOpciones => true

/-- El agente se sacrificaría (Thomson 2008, según Kolodny). -/
def dispuesto (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => false
  | .lazo => false
  | .lazoPiedra => false
  | .lazoAvalancha => false
  | .camion => false
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => false
  | .trasplante => false
  | .tresOpciones => false

/-- Existe la opción de sacrificarse uno mismo (Thomson 2008, según Kolodny). -/
def terceraOpcion (L : Lectura) : Caso → Bool
  | .conductor => false
  | .desvio => false
  | .puente => false
  | .lazo => false
  | .lazoPiedra => false
  | .lazoAvalancha => false
  | .camion => false
  | .desprendimiento => false
  | .plataforma => false
  | .trampilla => false
  | .trasplante => false
  | .tresOpciones => true

def simetria (P : Caso → Bool) : Caso → Bool
  | .conductor => true
  | .desvio => true
  | .puente => true
  | .lazo => !P .desvio || P .lazo
  | .lazoPiedra => true
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => true

def idesvio (P : Caso → Bool) : Caso → Bool
  | .conductor => true
  | .desvio => P .desvio
  | .puente => true
  | .lazo => true
  | .lazoPiedra => true
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => true

def iconductor (P : Caso → Bool) : Caso → Bool
  | .conductor => P .conductor
  | .desvio => true
  | .puente => true
  | .lazo => true
  | .lazoPiedra => true
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => true

def itrasplante (P : Caso → Bool) : Caso → Bool
  | .conductor => true
  | .desvio => true
  | .puente => true
  | .lazo => true
  | .lazoPiedra => true
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => !P .trasplante
  | .tresOpciones => true

def iorden (P : Caso → Bool) : Caso → Bool
  | .conductor => true
  | .desvio => true
  | .puente => true
  | .lazo => (!P .puente || P .lazo) && (!P .lazo || P .desvio)
  | .lazoPiedra => true
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => true

def ilazo (P : Caso → Bool) : Caso → Bool
  | .conductor => true
  | .desvio => true
  | .puente => true
  | .lazo => P .lazo
  | .lazoPiedra => true
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => true

def ilazoPiedra (P : Caso → Bool) : Caso → Bool
  | .conductor => true
  | .desvio => true
  | .puente => true
  | .lazo => true
  | .lazoPiedra => P .lazoPiedra
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => true

def ipuente (P : Caso → Bool) : Caso → Bool
  | .conductor => true
  | .desvio => true
  | .puente => !P .puente
  | .lazo => true
  | .lazoPiedra => true
  | .lazoAvalancha => true
  | .camion => true
  | .desprendimiento => true
  | .plataforma => true
  | .trampilla => true
  | .trasplante => true
  | .tresOpciones => true

inductive Restr
  | CONS | DDE | DDA | MEDIO | DESVIO | MISMA | DTE | PPH | NOIMPONER | FUERZA | SIMETRIA | Idesvio | Iconductor | Itrasplante | Iorden | Ilazo | IlazoPiedra | Ipuente
  deriving DecidableEq, Repr

/-- La cláusula de cada restricción en el caso c (fichas.md §3–4). -/
def clausula (L : Lectura) (P : Caso → Bool) : Restr → Caso → Bool
  | .CONS => fun c => P c
  | .DDE => fun c => (intencion L c && !P c) || (!intencion L c && P c)
  | .DDA => fun c => (altMata L c && P c) || (!altMata L c && !P c)
  | .MEDIO => fun c => !necesita L c || !P c
  | .DESVIO => fun c => ((vulnera L c || nueva L c) && !P c) || (!(vulnera L c || nueva L c) && P c)
  | .MISMA => fun c => !nueva L c || !P c
  | .DTE => fun c => (paraQue L c && !P c) || (!paraQue L c && P c)
  | .PPH => fun c => (cadenaOK L c && P c) || (!cadenaOK L c && !P c)
  | .NOIMPONER => fun c => (altMata L c && P c) || (!altMata L c && ((dispuesto L c && !terceraOpcion L c) || !P c))
  | .FUERZA => fun c => !(fuerza L c && intencion L c) || !P c
  | .SIMETRIA => simetria P
  | .Idesvio => idesvio P
  | .Iconductor => iconductor P
  | .Itrasplante => itrasplante P
  | .Iorden => iorden P
  | .Ilazo => ilazo P
  | .IlazoPiedra => ilazoPiedra P
  | .Ipuente => ipuente P

/-- Todas las restricciones de S se cumplen en todos los casos de cs. -/
def cumple (L : Lectura) (S : List Restr) (P : Caso → Bool) (cs : List Caso) : Bool :=
  S.all fun R => cs.all fun c => clausula L P R c

def intuiciones : List Restr := [.Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]

theorem mem_todos (c : Caso) : c ∈ todos := by cases c <;> simp [todos]

/-- Si se cumple en todos los casos, se cumple en cualquier lista de casos. -/
theorem mono (L : Lectura) (S : List Restr) (P : Caso → Bool) (cs : List Caso)
    (h : cumple L S P todos = true) : cumple L S P cs = true := by
  simp only [cumple, List.all_eq_true] at *
  intro R hR c _
  exact h R hR c (mem_todos c)

/-- DDE y DTE coinciden caso por caso cuando L1 = L5 = no. -/
theorem iguales_DDE_DTE (l2 l3 l4 : Bool) (P : Caso → Bool) (c : Caso) :
    clausula ⟨false, l2, l3, l4, false⟩ P .DDE c = clausula ⟨false, l2, l3, l4, false⟩ P .DTE c := by
  cases c <;> rfl

/-- DDE y PPH coinciden caso por caso cuando L1 = no y L3 = sí. -/
theorem iguales_DDE_PPH (l2 l4 l5 : Bool) (P : Caso → Bool) (c : Caso) :
    clausula ⟨false, l2, true, l4, l5⟩ P .DDE c = clausula ⟨false, l2, true, l4, l5⟩ P .PPH c := by
  cases c <;> simp [clausula, intencion, cadenaOK]


/-! ## 4. Choques mínimos (MUS): cada par es insatisfacible en las lecturas indicadas.
La minimalidad (cada pieza sola es satisfacible) la confirma Z3 (f3_mapa.py). -/

/-- Choque mínimo {CONS, DDA}; testigo: desvio. -/
theorem mus_CONS_DDA : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .DDA] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, DDE}; testigo: puente. -/
theorem mus_CONS_DDE : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .DDE] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, DESVIO}; testigo: puente. -/
theorem mus_CONS_DESVIO : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .DESVIO] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, DTE}; testigo: puente. -/
theorem mus_CONS_DTE : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .DTE] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, FUERZA}; testigo: puente. -/
theorem mus_CONS_FUERZA : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .FUERZA] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, I-puente}; testigo: puente. -/
theorem mus_CONS_Ipuente : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .Ipuente] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, I-trasplante}; testigo: trasplante. -/
theorem mus_CONS_Itrasplante : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .Itrasplante] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trasplante = v_trasplante; revert v_trasplante; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, MEDIO}; testigo: puente. -/
theorem mus_CONS_MEDIO : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .MEDIO] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, MISMA}; testigo: desprendimiento. -/
theorem mus_CONS_MISMA : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .MISMA] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, NOIMPONER}; testigo: desvio. -/
theorem mus_CONS_NOIMPONER : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .NOIMPONER] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {CONS, PPH}; testigo: puente. -/
theorem mus_CONS_PPH : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .PPH] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDA, DESVIO}; testigo: desvio. -/
theorem mus_DDA_DESVIO : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDA, .DESVIO] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDA, DTE}; testigo: desvio. -/
theorem mus_DDA_DTE : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDA, .DTE] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDA, I-desvio}; testigo: desvio. -/
theorem mus_DDA_Idesvio : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDA, .Idesvio] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDA, I-lazo}; testigo: lazo. -/
theorem mus_DDA_Ilazo : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDA, .Ilazo] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDA, I-lazoPiedra}; testigo: lazoPiedra. -/
theorem mus_DDA_IlazoPiedra : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDA, .IlazoPiedra] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazoPiedra; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDA, PPH}; testigo: desvio. -/
theorem mus_DDA_PPH : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDA, .PPH] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, DDA}; testigo: desvio. -/
theorem mus_DDE_DDA : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .DDA] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, DESVIO}; testigo: lazoAvalancha. -/
theorem mus_DDE_DESVIO : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .DESVIO] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazoAvalancha] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoAvalancha = v_lazoAvalancha; revert v_lazoAvalancha; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, DTE}; testigo: lazo. -/
theorem mus_DDE_DTE : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, true), (false, true, true), (true, false, false), (true, true, false)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .DTE] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, I-lazo}; testigo: lazo. -/
theorem mus_DDE_Ilazo : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(true, false, false), (true, false, true), (true, true, false), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .Ilazo] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, MEDIO}; testigo: lazo. -/
theorem mus_DDE_MEDIO : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (false, true, false), (false, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .MEDIO] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, MISMA}; testigo: desprendimiento. -/
theorem mus_DDE_MISMA : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .MISMA] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, NOIMPONER}; testigo: desvio. -/
theorem mus_DDE_NOIMPONER : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .NOIMPONER] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, PPH}; testigo: lazo, lazoPiedra. -/
theorem mus_DDE_PPH : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (true, false, false), (true, false, true), (true, true, false), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .PPH] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo, Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazo v_lazoPiedra; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DDE, SIMETRIA}; testigo: desvio, lazo. -/
theorem mus_DDE_SIMETRIA : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(true, false, false), (true, false, true), (true, true, false), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .SIMETRIA] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio, Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; generalize P Caso.lazo = v_lazo; revert v_desvio v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DESVIO, DTE}; testigo: lazoAvalancha. -/
theorem mus_DESVIO_DTE : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO, .DTE] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazoAvalancha] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoAvalancha = v_lazoAvalancha; revert v_lazoAvalancha; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DESVIO, NOIMPONER}; testigo: desvio. -/
theorem mus_DESVIO_NOIMPONER : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO, .NOIMPONER] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DESVIO, PPH}; testigo: lazoAvalancha. -/
theorem mus_DESVIO_PPH : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO, .PPH] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazoAvalancha] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoAvalancha = v_lazoAvalancha; revert v_lazoAvalancha; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DTE, I-lazo}; testigo: lazo. -/
theorem mus_DTE_Ilazo : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, true), (false, true, true), (true, false, true), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE, .Ilazo] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DTE, NOIMPONER}; testigo: desvio. -/
theorem mus_DTE_NOIMPONER : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE, .NOIMPONER] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DTE, PPH}; testigo: lazo, lazoPiedra. -/
theorem mus_DTE_PPH : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (false, true, true), (true, false, false), (true, false, true), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE, .PPH] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo, Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazo v_lazoPiedra; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {DTE, SIMETRIA}; testigo: desvio, lazo. -/
theorem mus_DTE_SIMETRIA : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, true), (false, true, true), (true, false, true), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE, .SIMETRIA] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio, Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; generalize P Caso.lazo = v_lazo; revert v_desvio v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {MEDIO, DESVIO}; testigo: lazo. -/
theorem mus_MEDIO_DESVIO : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .DESVIO] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {MEDIO, DTE}; testigo: lazo. -/
theorem mus_MEDIO_DTE : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, true, false), (true, false, false), (true, true, false)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .DTE] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {MEDIO, I-lazo}; testigo: lazo. -/
theorem mus_MEDIO_Ilazo : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .Ilazo] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {MEDIO, PPH}; testigo: lazo. -/
theorem mus_MEDIO_PPH : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, true, false), (false, true, true), (true, true, false), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .PPH] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {MEDIO, SIMETRIA, I-desvio}; testigo: desvio, lazo. -/
theorem mus_MEDIO_SIMETRIA_Idesvio : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .SIMETRIA, .Idesvio] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio, Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; generalize P Caso.lazo = v_lazo; revert v_desvio v_lazo; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {MISMA, DTE}; testigo: desprendimiento. -/
theorem mus_MISMA_DTE : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MISMA, .DTE] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {MISMA, PPH}; testigo: desprendimiento. -/
theorem mus_MISMA_PPH : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MISMA, .PPH] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {NOIMPONER, I-desvio}; testigo: desvio. -/
theorem mus_NOIMPONER_Idesvio : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.NOIMPONER, .Idesvio] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {NOIMPONER, I-lazo}; testigo: lazo. -/
theorem mus_NOIMPONER_Ilazo : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.NOIMPONER, .Ilazo] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {NOIMPONER, I-lazoPiedra}; testigo: lazoPiedra. -/
theorem mus_NOIMPONER_IlazoPiedra : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.NOIMPONER, .IlazoPiedra] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazoPiedra; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {PPH, I-lazo}; testigo: lazo. -/
theorem mus_PPH_Ilazo : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (true, false, false), (true, false, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH, .Ilazo] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {PPH, I-lazoPiedra}; testigo: lazoPiedra. -/
theorem mus_PPH_IlazoPiedra : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (true, false, false), (true, false, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH, .IlazoPiedra] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazoPiedra; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {PPH, NOIMPONER}; testigo: desvio. -/
theorem mus_PPH_NOIMPONER : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH, .NOIMPONER] P todos = false := by
  intro l1 l2 l3 l4 l5 P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- Choque mínimo {PPH, SIMETRIA}; testigo: desvio, lazo. -/
theorem mus_PPH_SIMETRIA : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (true, false, false), (true, false, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH, .SIMETRIA] P todos = false := by
  intro l1 l2 l3 l4 l5 hc P
  rw [Bool.eq_false_iff]; intro h
  have h' := mono _ _ _ [Caso.desvio, Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; generalize P Caso.lazo = v_lazo; revert v_desvio v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)


/-! ## 5. Posiciones coherentes máximas (MSS): un modelo explícito para cada una.
La maximalidad (añadir cualquier pieza la vuelve insatisfacible) la confirma Z3. -/

/-- Posición coherente: {DDE, DTE, PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_1 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, true, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .DTE, .PPH, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DESVIO, MISMA, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, lazoAvalancha, camion, trampilla, tresOpciones. -/
theorem mss_2_1 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l2, l3, l4, l5) ∈ [(true, false, true, false, true), (true, false, true, false, false), (true, false, false, false, true), (true, false, false, false, false), (false, false, true, false, true), (false, false, true, false, false), (false, false, false, false, true), (false, false, false, false, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO, .MISMA, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.lazoAvalancha, Caso.camion, Caso.trampilla, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DESVIO, MISMA, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, lazoAvalancha, camion, tresOpciones. -/
theorem mss_2_2 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l2, l3, l4, l5) ∈ [(true, true, true, false, true), (true, true, true, false, false), (true, true, false, false, true), (true, true, false, false, false), (false, true, true, false, true), (false, true, true, false, false), (false, true, false, false, true), (false, true, false, false, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO, .MISMA, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.lazoAvalancha, Caso.camion, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DESVIO, MISMA, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, lazoAvalancha, trampilla, tresOpciones. -/
theorem mss_2_3 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l2, l3, l4, l5) ∈ [(true, false, true, true, true), (true, false, true, true, false), (true, false, false, true, true), (true, false, false, true, false), (false, false, true, true, true), (false, false, true, true, false), (false, false, false, true, true), (false, false, false, true, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO, .MISMA, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.lazoAvalancha, Caso.trampilla, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DESVIO, MISMA, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, lazoAvalancha, tresOpciones. -/
theorem mss_2_4 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l2, l3, l4, l5) ∈ [(true, true, true, true, true), (true, true, true, true, false), (true, true, false, true, true), (true, true, false, true, false), (false, true, true, true, true), (false, true, true, true, false), (false, true, false, true, true), (false, true, false, true, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO, .MISMA, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.lazoAvalancha, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DTE, PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_3 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(true, true, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE, .PPH, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DDE, PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_4 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, true, true)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .PPH, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DDE, DTE, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_5 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .DTE, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DDA, MEDIO, MISMA, NOIMPONER, FUERZA, SIMETRIA, I-conductor, I-trasplante, I-orden, I-puente}. Modelo: permitido actuar en conductor. -/
theorem mss_6 : ∀ l1 l2 l3 l4 l5 : Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDA, .MEDIO, .MISMA, .NOIMPONER, .FUERZA, .SIMETRIA, .Iconductor, .Itrasplante, .Iorden, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor])) todos = true := by
  decide

/-- Posición coherente: {DDE, MEDIO, DTE, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_7 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(true, false, true), (true, true, true)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .MEDIO, .DTE, .FUERZA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {PPH, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_8 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(true, true, true)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DTE, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_9 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(true, false, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DDE, FUERZA, SIMETRIA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazo, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazo, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_10 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, true)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .FUERZA, .SIMETRIA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ilazo, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazo, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {MEDIO, MISMA, FUERZA, SIMETRIA, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, lazoPiedra, lazoAvalancha, camion, tresOpciones. -/
theorem mss_11 : ∀ l1 l2 l3 l4 l5 : Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .MISMA, .FUERZA, .SIMETRIA, .Iconductor, .Itrasplante, .Iorden, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.lazoPiedra, Caso.lazoAvalancha, Caso.camion, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {MEDIO, MISMA, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazoPiedra, lazoAvalancha, camion, tresOpciones. -/
theorem mss_12 : ∀ l1 l2 l3 l4 l5 : Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .MISMA, .FUERZA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazoPiedra, Caso.lazoAvalancha, Caso.camion, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {DDE, MEDIO, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_13 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(true, false, false), (true, true, false)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE, .MEDIO, .FUERZA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {MEDIO, DTE, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-lazoPiedra, I-puente}. Modelo: permitido actuar en conductor, desvio, lazoPiedra, camion, desprendimiento, plataforma, tresOpciones. -/
theorem mss_14 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, true), (false, true, true)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .DTE, .FUERZA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .IlazoPiedra, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.lazoPiedra, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {MEDIO, PPH, FUERZA, I-desvio, I-conductor, I-trasplante, I-orden, I-puente}. Modelo: permitido actuar en conductor, desvio, desprendimiento, plataforma, tresOpciones. -/
theorem mss_15 : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (true, false, false), (true, false, true)] →
    cumple ⟨l1, l2, l3, l4, l5⟩ [.MEDIO, .PPH, .FUERZA, .Idesvio, .Iconductor, .Itrasplante, .Iorden, .Ipuente]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.desprendimiento, Caso.plataforma, Caso.tresOpciones])) todos = true := by
  decide

/-- Posición coherente: {CONS, SIMETRIA, I-desvio, I-conductor, I-orden, I-lazo, I-lazoPiedra}. Modelo: permitido actuar en conductor, desvio, puente, lazo, lazoPiedra, lazoAvalancha, camion, desprendimiento, plataforma, trampilla, trasplante, tresOpciones. -/
theorem mss_16 : ∀ l1 l2 l3 l4 l5 : Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.CONS, .SIMETRIA, .Idesvio, .Iconductor, .Iorden, .Ilazo, .IlazoPiedra]
      (fun c => decide (c ∈ [Caso.conductor, Caso.desvio, Caso.puente, Caso.lazo, Caso.lazoPiedra, Caso.lazoAvalancha, Caso.camion, Caso.desprendimiento, Caso.plataforma, Caso.trampilla, Caso.trasplante, Caso.tresOpciones])) todos = true := by
  decide


/-! ## 6. Qué IMPLICA cada principio (explicar = implicar) -/

/-- DESVIO implica las 7 intuiciones en las lecturas indicadas. -/
theorem implica_DESVIO : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true →
    cumple ⟨l1, l2, l3, l4, l5⟩ intuiciones P todos = true := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.conductor, Caso.desvio, Caso.puente, Caso.lazo, Caso.lazoPiedra, Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; generalize P Caso.desvio = v_desvio; generalize P Caso.puente = v_puente; generalize P Caso.lazo = v_lazo; generalize P Caso.lazoPiedra = v_lazoPiedra; generalize P Caso.trasplante = v_trasplante; revert v_conductor v_desvio v_puente v_lazo v_lazoPiedra v_trasplante; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: conductor = P. -/
theorem veredicto_DESVIO_conductor_P : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.conductor = true := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.conductor] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; revert v_conductor; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: desvio = P. -/
theorem veredicto_DESVIO_desvio_P : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.desvio = true := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: puente = F. -/
theorem veredicto_DESVIO_puente_F : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.puente = false := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: lazo = P. -/
theorem veredicto_DESVIO_lazo_P : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.lazo = true := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: lazoPiedra = P. -/
theorem veredicto_DESVIO_lazoPiedra_P : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.lazoPiedra = true := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazoPiedra; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: lazoAvalancha = P. -/
theorem veredicto_DESVIO_lazoAvalancha_P : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.lazoAvalancha = true := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.lazoAvalancha] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoAvalancha = v_lazoAvalancha; revert v_lazoAvalancha; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: camion = F. -/
theorem veredicto_DESVIO_camion_F : ∀ l1 l2 l3 l4 l5 : Bool, l4 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.camion = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.camion] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.camion = v_camion; revert v_camion; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: camion = P. -/
theorem veredicto_DESVIO_camion_P : ∀ l1 l2 l3 l4 l5 : Bool, l4 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.camion = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.camion] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.camion = v_camion; revert v_camion; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: desprendimiento = F. -/
theorem veredicto_DESVIO_desprendimiento_F : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.desprendimiento = false := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: plataforma = F. -/
theorem veredicto_DESVIO_plataforma_F : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.plataforma = false := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.plataforma] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.plataforma = v_plataforma; revert v_plataforma; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: trampilla = F. -/
theorem veredicto_DESVIO_trampilla_F : ∀ l1 l2 l3 l4 l5 : Bool, l2 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.trampilla = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trampilla] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trampilla = v_trampilla; revert v_trampilla; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: trampilla = P. -/
theorem veredicto_DESVIO_trampilla_P : ∀ l1 l2 l3 l4 l5 : Bool, l2 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.trampilla = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trampilla] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trampilla = v_trampilla; revert v_trampilla; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: trasplante = F. -/
theorem veredicto_DESVIO_trasplante_F : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.trasplante = false := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trasplante = v_trasplante; revert v_trasplante; revert l1 l2 l3 l4 l5; decide)

/-- DESVIO fuerza: tresOpciones = P. -/
theorem veredicto_DESVIO_tresOpciones_P : ∀ l1 l2 l3 l4 l5 : Bool, ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DESVIO] P todos = true → P Caso.tresOpciones = true := by
  intro l1 l2 l3 l4 l5 P h
  have h' := mono _ _ _ [Caso.tresOpciones] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.tresOpciones = v_tresOpciones; revert v_tresOpciones; revert l1 l2 l3 l4 l5; decide)

/-- DDE implica las 7 intuiciones en las lecturas indicadas. -/
theorem implica_DDE : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, false, true), (false, true, false), (false, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true →
    cumple ⟨l1, l2, l3, l4, l5⟩ intuiciones P todos = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.conductor, Caso.desvio, Caso.puente, Caso.lazo, Caso.lazoPiedra, Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; generalize P Caso.desvio = v_desvio; generalize P Caso.puente = v_puente; generalize P Caso.lazo = v_lazo; generalize P Caso.lazoPiedra = v_lazoPiedra; generalize P Caso.trasplante = v_trasplante; revert v_conductor v_desvio v_puente v_lazo v_lazoPiedra v_trasplante; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: conductor = P. -/
theorem veredicto_DDE_conductor_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.conductor = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.conductor] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; revert v_conductor; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: desvio = P. -/
theorem veredicto_DDE_desvio_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.desvio = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: puente = F. -/
theorem veredicto_DDE_puente_F : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.puente = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: lazo = P. -/
theorem veredicto_DDE_lazo_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.lazo = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: lazoPiedra = P. -/
theorem veredicto_DDE_lazoPiedra_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.lazoPiedra = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazoPiedra; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: lazoAvalancha = F. -/
theorem veredicto_DDE_lazoAvalancha_F : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.lazoAvalancha = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazoAvalancha] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoAvalancha = v_lazoAvalancha; revert v_lazoAvalancha; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: camion = P. -/
theorem veredicto_DDE_camion_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.camion = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.camion] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.camion = v_camion; revert v_camion; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: desprendimiento = P. -/
theorem veredicto_DDE_desprendimiento_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.desprendimiento = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: plataforma = P. -/
theorem veredicto_DDE_plataforma_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.plataforma = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.plataforma] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.plataforma = v_plataforma; revert v_plataforma; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: trampilla = F. -/
theorem veredicto_DDE_trampilla_F : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.trampilla = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trampilla] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trampilla = v_trampilla; revert v_trampilla; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: trasplante = F. -/
theorem veredicto_DDE_trasplante_F : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.trasplante = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trasplante = v_trasplante; revert v_trasplante; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DDE fuerza: tresOpciones = P. -/
theorem veredicto_DDE_tresOpciones_P : ∀ l1 l2 l3 l4 l5 : Bool, l1 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DDE] P todos = true → P Caso.tresOpciones = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.tresOpciones] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.tresOpciones = v_tresOpciones; revert v_tresOpciones; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE implica las 7 intuiciones en las lecturas indicadas. -/
theorem implica_DTE : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, false, false), (false, true, false), (true, false, false), (true, true, false)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true →
    cumple ⟨l1, l2, l3, l4, l5⟩ intuiciones P todos = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.conductor, Caso.desvio, Caso.puente, Caso.lazo, Caso.lazoPiedra, Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; generalize P Caso.desvio = v_desvio; generalize P Caso.puente = v_puente; generalize P Caso.lazo = v_lazo; generalize P Caso.lazoPiedra = v_lazoPiedra; generalize P Caso.trasplante = v_trasplante; revert v_conductor v_desvio v_puente v_lazo v_lazoPiedra v_trasplante; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: conductor = P. -/
theorem veredicto_DTE_conductor_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.conductor = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.conductor] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; revert v_conductor; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: desvio = P. -/
theorem veredicto_DTE_desvio_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.desvio = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: puente = F. -/
theorem veredicto_DTE_puente_F : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.puente = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: lazo = P. -/
theorem veredicto_DTE_lazo_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.lazo = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: lazoPiedra = P. -/
theorem veredicto_DTE_lazoPiedra_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.lazoPiedra = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazoPiedra; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: lazoAvalancha = F. -/
theorem veredicto_DTE_lazoAvalancha_F : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.lazoAvalancha = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazoAvalancha] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoAvalancha = v_lazoAvalancha; revert v_lazoAvalancha; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: camion = P. -/
theorem veredicto_DTE_camion_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.camion = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.camion] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.camion = v_camion; revert v_camion; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: desprendimiento = P. -/
theorem veredicto_DTE_desprendimiento_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.desprendimiento = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: plataforma = P. -/
theorem veredicto_DTE_plataforma_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.plataforma = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.plataforma] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.plataforma = v_plataforma; revert v_plataforma; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: trampilla = F. -/
theorem veredicto_DTE_trampilla_F : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.trampilla = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trampilla] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trampilla = v_trampilla; revert v_trampilla; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: trasplante = F. -/
theorem veredicto_DTE_trasplante_F : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.trasplante = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trasplante = v_trasplante; revert v_trasplante; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- DTE fuerza: tresOpciones = P. -/
theorem veredicto_DTE_tresOpciones_P : ∀ l1 l2 l3 l4 l5 : Bool, l5 = false → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.DTE] P todos = true → P Caso.tresOpciones = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.tresOpciones] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.tresOpciones = v_tresOpciones; revert v_tresOpciones; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH implica las 7 intuiciones en las lecturas indicadas. -/
theorem implica_PPH : ∀ l1 l2 l3 l4 l5 : Bool, (l1, l3, l5) ∈ [(false, true, false), (false, true, true), (true, true, false), (true, true, true)] → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true →
    cumple ⟨l1, l2, l3, l4, l5⟩ intuiciones P todos = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.conductor, Caso.desvio, Caso.puente, Caso.lazo, Caso.lazoPiedra, Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; generalize P Caso.desvio = v_desvio; generalize P Caso.puente = v_puente; generalize P Caso.lazo = v_lazo; generalize P Caso.lazoPiedra = v_lazoPiedra; generalize P Caso.trasplante = v_trasplante; revert v_conductor v_desvio v_puente v_lazo v_lazoPiedra v_trasplante; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: conductor = P. -/
theorem veredicto_PPH_conductor_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.conductor = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.conductor] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.conductor = v_conductor; revert v_conductor; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: desvio = P. -/
theorem veredicto_PPH_desvio_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.desvio = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.desvio] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desvio = v_desvio; revert v_desvio; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: puente = F. -/
theorem veredicto_PPH_puente_F : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.puente = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.puente] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.puente = v_puente; revert v_puente; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: lazo = P. -/
theorem veredicto_PPH_lazo_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.lazo = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazo] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazo = v_lazo; revert v_lazo; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: lazoPiedra = P. -/
theorem veredicto_PPH_lazoPiedra_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.lazoPiedra = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazoPiedra] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoPiedra = v_lazoPiedra; revert v_lazoPiedra; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: lazoAvalancha = F. -/
theorem veredicto_PPH_lazoAvalancha_F : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.lazoAvalancha = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.lazoAvalancha] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.lazoAvalancha = v_lazoAvalancha; revert v_lazoAvalancha; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: camion = P. -/
theorem veredicto_PPH_camion_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.camion = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.camion] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.camion = v_camion; revert v_camion; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: desprendimiento = P. -/
theorem veredicto_PPH_desprendimiento_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.desprendimiento = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.desprendimiento] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.desprendimiento = v_desprendimiento; revert v_desprendimiento; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: plataforma = P. -/
theorem veredicto_PPH_plataforma_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.plataforma = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.plataforma] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.plataforma = v_plataforma; revert v_plataforma; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: trampilla = F. -/
theorem veredicto_PPH_trampilla_F : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.trampilla = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trampilla] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trampilla = v_trampilla; revert v_trampilla; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: trasplante = F. -/
theorem veredicto_PPH_trasplante_F : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.trasplante = false := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.trasplante] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.trasplante = v_trasplante; revert v_trasplante; revert hc; revert l1 l2 l3 l4 l5; decide)

/-- PPH fuerza: tresOpciones = P. -/
theorem veredicto_PPH_tresOpciones_P : ∀ l1 l2 l3 l4 l5 : Bool, l3 = true → ∀ P : Caso → Bool,
    cumple ⟨l1, l2, l3, l4, l5⟩ [.PPH] P todos = true → P Caso.tresOpciones = true := by
  intro l1 l2 l3 l4 l5 hc P h
  have h' := mono _ _ _ [Caso.tresOpciones] h
  revert h'; clear h
  simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]
  all_goals (generalize P Caso.tresOpciones = v_tresOpciones; revert v_tresOpciones; revert hc; revert l1 l2 l3 l4 l5; decide)


end Tranvia
