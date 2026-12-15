"""Genera lean/Tranvia/Mapa.lean a partir de resultados/f3_mapa.json y f3b_implica.json.

Lean es la TERCERA codificación (independiente de modelo.py y de la de Z3): define de nuevo
casos, rasgos, lecturas y cláusulas, y certifica:
  * cada choque mínimo (MUS) con una prueba de insatisfacibilidad, en las lecturas donde vale;
  * cada posición coherente máxima (MSS) con un modelo explícito;
  * qué intuiciones implica cada principio que las reproduce todas;
  * que DDE, DTE y PPH dan los mismos veredictos (en sus lecturas buenas);
  * los veredictos forzados de esos cuatro principios en los 12 casos.
El generador elige las pruebas; Lean las comprueba. Si el generador se equivocara, Lean no compila.
"""
import json, os, sys
from itertools import product
from collections import defaultdict
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from modelo import CASOS, LECTURAS, NOMBRES, nombre_lectura

AQUI = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(AQUI, "..", "resultados")
LEAN = os.path.join(AQUI, "..", "lean")
mapa = json.load(open(os.path.join(RES, "f3_mapa.json")))
impl = json.load(open(os.path.join(RES, "f3b_implica.json")))
INTU = ["I-desvio", "I-conductor", "I-trasplante", "I-orden", "I-lazo", "I-lazoPiedra", "I-puente"]
LN = lambda n: n.replace("-", "")  # nombre Lean del constructor de Restr

# ---- réplica en Python de la cláusula de Lean (para elegir testigos) ----
def rasg(L):
    L1, L2, L3, L4, L5 = L
    return dict(
        altMata={"conductor"}, necesita={"puente", "lazo", "trampilla", "trasplante"},
        intencion={"puente", "lazoAvalancha", "trampilla", "trasplante"} | ({"lazo"} if L1 else set()),
        paraQue={"puente", "lazoAvalancha", "trampilla", "trasplante"} | ({"lazo"} if L5 else set()),
        nueva={"desprendimiento", "plataforma", "trasplante"},
        vulnera={"puente", "trasplante"} | ({"trampilla"} if L2 else set()) | ({"camion"} if L4 else set()),
        fuerza={"puente", "trasplante"},
        cadenaOK={"conductor", "desvio", "desprendimiento", "plataforma", "tresOpciones"} | (
            {"lazo", "lazoPiedra", "camion"} if L3 else set()), terceraOpcion={"tresOpciones"})


def cl(L, P, R, c):
    r = rasg(L); p = P[c]
    return {
        "CONS": p, "DDE": (not p) if c in r["intencion"] else p,
        "DDA": p if c in r["altMata"] else not p, "MEDIO": c not in r["necesita"] or not p,
        "DESVIO": (not p) if (c in r["vulnera"] or c in r["nueva"]) else p,
        "MISMA": c not in r["nueva"] or not p, "DTE": (not p) if c in r["paraQue"] else p,
        "PPH": p if c in r["cadenaOK"] else not p, "NOIMPONER": p if c in r["altMata"] else not p,
        "FUERZA": not (c in r["fuerza"] and c in r["intencion"]) or not p,
        "SIMETRIA": c != "lazo" or (not P["desvio"] or P["lazo"]),
        "I-desvio": c != "desvio" or p, "I-conductor": c != "conductor" or p,
        "I-trasplante": c != "trasplante" or not p,
        "I-orden": c != "lazo" or ((not P["puente"] or P["lazo"]) and (not P["lazo"] or P["desvio"])),
        "I-lazo": c != "lazo" or p, "I-lazoPiedra": c != "lazoPiedra" or p, "I-puente": c != "puente" or not p,
    }[R]


TODAS = [dict(zip(CASOS, v)) for v in product([True, False], repeat=len(CASOS))]
cumple = lambda L, S, P, W: all(cl(L, P, R, c) for R in S for c in W)
LEC = {nombre_lectura(L): L for L in LECTURAS}


def vars_de(W, S):
    v = set(W)
    if "SIMETRIA" in S and "lazo" in W:
        v |= {"desvio", "lazo"}
    if "I-orden" in S and "lazo" in W:
        v |= {"puente", "lazo", "desvio"}
    return [c for c in CASOS if c in v]


def testigo(S, Ls):
    for k in (1, 2, 3):
        from itertools import combinations
        for W in combinations(CASOS, k):
            if all(not any(cumple(L, S, P, W) for P in TODAS) for L in Ls):
                return list(W)
    raise RuntimeError(S)


def cond_txt(Ls):
    tr = sorted({(L[0], L[2], L[4]) for L in Ls})
    if len(tr) == 8 and len(Ls) == 32:
        return None
    b = lambda x: "true" if x else "false"
    assert len(Ls) == 4 * len(tr), "la condición depende de L2/L4"
    return "(l1, l3, l5) ∈ [" + ", ".join(f"({b(a)}, {b(c)}, {b(e)})" for a, c, e in tr) + "]"


C = lambda c: f"Caso.{c}"
SIMP = ("simp only [cumple, List.all_cons, List.all_nil, Bool.and_true, clausula, altMata, necesita, "
        "intencion, paraQue, nueva, vulnera, fuerza, cadenaOK, dispuesto, terceraOpcion, simetria, intuiciones, idesvio, iconductor, itrasplante, iorden, ilazo, ilazoPiedra, ipuente, Bool.true_and]")


def cuerpo_prueba(W, S, conds, concl_tiene_P=False):
    vs = vars_de(W, S)
    gens = "; ".join(f"generalize P {C(c)} = v_{c}" for c in vs)
    rev = " ".join(f"v_{c}" for c in vs)
    hc = "hc; revert " if conds else ""
    return (f"  have h' := mono _ _ _ [{', '.join(C(c) for c in W)}] h\n"
            f"  revert h'; clear h\n  {SIMP}\n"
            f"  all_goals ({gens}; revert {rev}; revert {hc}l1 l2 l3 l4 l5; decide)\n")



def fn(n):
    return "simetria" if n == "SIMETRIA" else n[0].lower() + n[1:]


def cabecera():
    b = lambda x: "true" if x else "false"
    L0 = (True,)*5
    lineas = ["/-",
"Problema del tranvía — mapa completo de choques mínimos y posiciones coherentes.",
"ARCHIVO GENERADO por z3/gen_lean.py a partir de textos/fichas.md (no editar a mano).",
"Ing. Luis Campozano, MBA; formalización con Claude (Anthropic).",
"",
"Fuentes de cada rasgo y principio: textos/fichas.md (autor, obra, página).",
"P c = true significa: está permitido actuar en el caso c (actuar deja 1 muerto en vez de 5).",
"-/",
"import Mathlib.Tactic", "", "namespace Tranvia", "",
"inductive Caso | " + " | ".join(CASOS), "  deriving DecidableEq, Repr", "",
"def todos : List Caso := [" + ", ".join("." + c for c in CASOS) + "]", "",
"/-- Las cinco lecturas discutidas (fichas.md §2): L1 lazo-intención, L2 trampilla-derecho,",
"L3 casos dudosos de Kamm, L4 camión-derecho, L5 lazo-«para que». -/",
"structure Lectura where", "  l1 : Bool", "  l2 : Bool", "  l3 : Bool", "  l4 : Bool", "  l5 : Bool", ""]
    # rasgos: tabla completa; los que dependen de una lectura usan L.lk
    dep = {("intencion", "lazo"): "L.l1", ("paraQue", "lazo"): "L.l5", ("vulnera", "trampilla"): "L.l2",
           ("vulnera", "camion"): "L.l4", ("cadenaOK", "lazo"): "L.l3", ("cadenaOK", "lazoPiedra"): "L.l3",
           ("cadenaOK", "camion"): "L.l3"}
    docs = {"altMata": "No actuar = el agente mata a los cinco (T85 p. 1396)",
            "necesita": "Contrafáctico: sin la víctima no se salva a los cinco (T85 pp. 1401–1402; BB14 p. 256)",
            "intencion": "El daño se busca como medio — doble efecto (F67 p. 1; BB14 p. 262)",
            "paraQue": "Se actúa «para que» ocurra el daño — triple efecto (BB14 pp. 262–263)",
            "nueva": "Se introduce una amenaza nueva (BB14 p. 257; T85 p. 1402)",
            "vulnera": "El medio mismo viola un derecho (T85 pp. 1408–1409; BB14 pp. 257–258)",
            "fuerza": "Fuerza personal (G09 p. 365)",
            "cadenaOK": "Pasa el principio del daño permisible de Kamm (BB14 p. 261, tabla 1)",
            "dispuesto": "El agente se sacrificaría (Thomson 2008, según Kolodny)",
            "terceraOpcion": "Existe la opción de sacrificarse uno mismo (Thomson 2008, según Kolodny)"}
    r1 = rasg(L0)
    for nombre in ["altMata", "necesita", "intencion", "paraQue", "nueva", "vulnera", "fuerza", "cadenaOK", "dispuesto", "terceraOpcion"]:
        usaL = any(k[0] == nombre for k in dep)
        lineas.append(f"/-- {docs[nombre]}. -/")
        lineas.append(f"def {nombre} (L : Lectura) : Caso → Bool")
        for c in CASOS:
            v = dep.get((nombre, c)) or b(c in r1.get(nombre, set()) and (nombre, c) not in dep)
            lineas.append(f"  | .{c} => {v}")
        lineas.append("")
    # intuiciones: tabla completa
    intu = {"SIMETRIA": ("lazo", "!P .desvio || P .lazo"), "Idesvio": ("desvio", "P .desvio"), "Iconductor": ("conductor", "P .conductor"),
            "Itrasplante": ("trasplante", "!P .trasplante"),
            "Iorden": ("lazo", "(!P .puente || P .lazo) && (!P .lazo || P .desvio)"),
            "Ilazo": ("lazo", "P .lazo"), "IlazoPiedra": ("lazoPiedra", "P .lazoPiedra"), "Ipuente": ("puente", "!P .puente")}
    for n, (cc, e) in intu.items():
        lineas.append(f"def {fn(n)} (P : Caso → Bool) : Caso → Bool")
        for c in CASOS:
            lineas.append(f"  | .{c} => {e if c == cc else 'true'}")
        lineas.append("")
    lineas += ["inductive Restr", "  | " + " | ".join(LN(x) for x in NOMBRES), "  deriving DecidableEq, Repr", "",
"/-- La cláusula de cada restricción en el caso c (fichas.md §3–4). -/",
"def clausula (L : Lectura) (P : Caso → Bool) : Restr → Caso → Bool",
"  | .CONS => fun c => P c",
"  | .DDE => fun c => (intencion L c && !P c) || (!intencion L c && P c)",
"  | .DDA => fun c => (altMata L c && P c) || (!altMata L c && !P c)",
"  | .MEDIO => fun c => !necesita L c || !P c",
"  | .DESVIO => fun c => ((vulnera L c || nueva L c) && !P c) || (!(vulnera L c || nueva L c) && P c)",
"  | .MISMA => fun c => !nueva L c || !P c",
"  | .DTE => fun c => (paraQue L c && !P c) || (!paraQue L c && P c)",
"  | .PPH => fun c => (cadenaOK L c && P c) || (!cadenaOK L c && !P c)",
"  | .NOIMPONER => fun c => (altMata L c && P c) || (!altMata L c && ((dispuesto L c && !terceraOpcion L c) || !P c))",
"  | .FUERZA => fun c => !(fuerza L c && intencion L c) || !P c"] + [f"  | .{n} => {fn(n)} P" for n in intu] + ["",
"/-- Todas las restricciones de S se cumplen en todos los casos de cs. -/",
"def cumple (L : Lectura) (S : List Restr) (P : Caso → Bool) (cs : List Caso) : Bool :=",
"  S.all fun R => cs.all fun c => clausula L P R c", "",
"def intuiciones : List Restr := [" + ", ".join("." + n for n in intu if n != "SIMETRIA") + "]", "",
"theorem mem_todos (c : Caso) : c ∈ todos := by cases c <;> simp [todos]", "",
"/-- Si se cumple en todos los casos, se cumple en cualquier lista de casos. -/",
"theorem mono (L : Lectura) (S : List Restr) (P : Caso → Bool) (cs : List Caso)",
"    (h : cumple L S P todos = true) : cumple L S P cs = true := by",
"  simp only [cumple, List.all_eq_true] at *",
"  intro R hR c _",
"  exact h R hR c (mem_todos c)", "",
"/-- DDE y DTE coinciden caso por caso cuando L1 = L5 = no. -/",
"theorem iguales_DDE_DTE (l2 l3 l4 : Bool) (P : Caso → Bool) (c : Caso) :",
"    clausula ⟨false, l2, l3, l4, false⟩ P .DDE c = clausula ⟨false, l2, l3, l4, false⟩ P .DTE c := by",
"  cases c <;> rfl", "",
"/-- DDE y PPH coinciden caso por caso cuando L1 = no y L3 = sí. -/",
"theorem iguales_DDE_PPH (l2 l4 l5 : Bool) (P : Caso → Bool) (c : Caso) :",
"    clausula ⟨false, l2, true, l4, l5⟩ P .DDE c = clausula ⟨false, l2, true, l4, l5⟩ P .PPH c := by",
"  cases c <;> simp [clausula, intencion, cadenaOK]"]
    return "\n".join(lineas) + "\n"

out = [cabecera()]
nombres = []

# ---- MUS ----
musL = defaultdict(list)
for Ln, v in mapa.items():
    for m in v["MUS"]:
        musL[tuple(m)].append(LEC[Ln])
out.append("\n/-! ## 4. Choques mínimos (MUS): cada par es insatisfacible en las lecturas indicadas.\n"
           "La minimalidad (cada pieza sola es satisfacible) la confirma Z3 (f3_mapa.py). -/\n")
for S, Ls in sorted(musL.items()):
    W = testigo(list(S), Ls)
    cond = cond_txt(Ls)
    nm = "mus_" + "_".join(LN(x) for x in S)
    hip = f" {cond} →" if cond else ""
    hcn = " hc" if cond else ""
    out.append(f"/-- Choque mínimo {{{', '.join(S)}}}; testigo: {', '.join(W)}. -/\n"
               f"theorem {nm} : ∀ l1 l2 l3 l4 l5 : Bool,{hip} ∀ P : Caso → Bool,\n"
               f"    cumple ⟨l1, l2, l3, l4, l5⟩ [{', '.join('.' + LN(x) for x in S)}] P todos = false := by\n"
               f"  intro l1 l2 l3 l4 l5{hcn} P\n  rw [Bool.eq_false_iff]; intro h\n"
               + cuerpo_prueba(W, list(S), cond))
    nombres.append(nm)

# ---- MSS (modelos) ----
mssL = defaultdict(list)
for Ln, v in mapa.items():
    for m in v["MSS"]:
        mssL[tuple(m)].append(LEC[Ln])
out.append("\n/-! ## 5. Posiciones coherentes máximas (MSS): un modelo explícito para cada una.\n"
           "La maximalidad (añadir cualquier pieza la vuelve insatisfacible) la confirma Z3. -/\n")
for k, (S, Ls) in enumerate(sorted(mssL.items(), key=lambda x: -len(x[0])), 1):
    grupos = []
    pend = list(Ls)
    while pend:  # buscar un mismo modelo para el mayor número de lecturas
        mejor, cub = None, []
        for P in TODAS:
            c = [L for L in pend if cumple(L, S, P, CASOS)]
            if len(c) > len(cub):
                mejor, cub = P, c
        grupos.append((mejor, cub)); pend = [L for L in pend if L not in cub]
    for j, (P, cub) in enumerate(grupos):
        nm = f"mss_{k}" + (f"_{j+1}" if len(grupos) > 1 else "")
        perm = [c for c in CASOS if P[c]]
        cond = cond_txt(cub) if len(cub) % 4 == 0 and len({(L[1], L[3]) for L in cub}) == 4 else None
        if cond is None and len(cub) != 32:
            cond = "(l1, l2, l3, l4, l5) ∈ [" + ", ".join("(" + ", ".join("true" if x else "false" for x in L) + ")" for L in cub) + "]"
        hip = f" {cond} →" if cond else ""
        out.append(f"/-- Posición coherente: {{{', '.join(S)}}}. Modelo: permitido actuar en {', '.join(perm) or 'ningún caso'}. -/\n"
                   f"theorem {nm} : ∀ l1 l2 l3 l4 l5 : Bool,{hip}\n"
                   f"    cumple ⟨l1, l2, l3, l4, l5⟩ [{', '.join('.' + LN(x) for x in S)}]\n"
                   f"      (fun c => decide (c ∈ [{', '.join(C(c) for c in perm)}])) todos = true := by\n  decide\n")
        nombres.append(nm)

# ---- Implicación y veredictos de los cuatro principios que reproducen las 7 intuiciones ----
out.append("\n/-! ## 6. Qué IMPLICA cada principio (explicar = implicar) -/\n")
CASOS_I = ["conductor", "desvio", "puente", "lazo", "lazoPiedra", "trasplante"]
for X in ["DESVIO", "DDE", "DTE", "PPH"]:
    Ls = [LEC[Ln] for Ln, f in impl.items() if len(f[X]["implica"]) == 7]
    cond = cond_txt(Ls)
    hip = f" {cond} →" if cond else ""
    nm = f"implica_{X}"
    out.append(f"/-- {X} implica las 7 intuiciones en las lecturas indicadas. -/\n"
               f"theorem {nm} : ∀ l1 l2 l3 l4 l5 : Bool,{hip} ∀ P : Caso → Bool,\n"
               f"    cumple ⟨l1, l2, l3, l4, l5⟩ [.{X}] P todos = true →\n"
               f"    cumple ⟨l1, l2, l3, l4, l5⟩ intuiciones P todos = true := by\n"
               f"  intro l1 l2 l3 l4 l5{' hc' if cond else ''} P h\n"
               + cuerpo_prueba(CASOS_I, [X] + INTU, cond))
    nombres.append(nm)
    # veredictos forzados: un teorema por (caso, valor), con las lecturas donde vale
    for c in CASOS:
        grupos = defaultdict(list)
        for Ln, f in impl.items():
            if LEC[Ln] in Ls:
                grupos[f[X]["veredictos"][c]].append(LEC[Ln])
        for v, Lp in sorted(grupos.items()):
            if v == "—":
                continue
            fij = [k for k in range(5) if len({L[k] for L in Lp}) == 1]
            if len(Lp) == 32:
                condp = None
            elif len(Lp) == 2 ** (5 - len(fij)):
                condp = " ∧ ".join(f"l{k+1} = {'true' if Lp[0][k] else 'false'}" for k in fij)
            elif len(Lp) % 4 == 0 and all(((a, b2, c2, d, e) in Lp) for (a, _, c2, _, e) in Lp for b2 in (True, False) for d in (True, False) for b in [0]):
                condp = cond_txt(Lp)
            else:
                condp = "(l1, l2, l3, l4, l5) ∈ [" + ", ".join("(" + ", ".join("true" if x else "false" for x in L) + ")" for L in Lp) + "]"
            hip = f" {condp} →" if condp else ""
            nm = f"veredicto_{X}_{c}_{v}"
            out.append(f"/-- {X} fuerza: {c} = {v}. -/\n"
                       f"theorem {nm} : ∀ l1 l2 l3 l4 l5 : Bool,{hip} ∀ P : Caso → Bool,\n"
                       f"    cumple ⟨l1, l2, l3, l4, l5⟩ [.{X}] P todos = true → P {C(c)} = {'true' if v == 'P' else 'false'} := by\n"
                       f"  intro l1 l2 l3 l4 l5{' hc' if condp else ''} P h\n"
                       f"  have h' := mono _ _ _ [{C(c)}] h\n"
                       f"  revert h'; clear h\n  {SIMP}\n"
                       f"  all_goals (generalize P {C(c)} = v_{c}; revert v_{c}; revert {'hc; revert ' if condp else ''}l1 l2 l3 l4 l5; decide)\n")
            nombres.append(nm)

out.append("\nend Tranvia\n")
open(os.path.join(LEAN, "Tranvia", "Mapa.lean"), "w").write("\n".join(out))
open(os.path.join(LEAN, "teoremas.txt"), "w").write("Tranvia.prueba_entorno\nTranvia.mono\nTranvia.iguales_DDE_DTE\nTranvia.iguales_DDE_PPH\n"
                                                    + "\n".join("Tranvia." + n for n in nombres) + "\n")
print(len(nombres), "teoremas generados")
