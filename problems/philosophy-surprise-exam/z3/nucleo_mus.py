"""F3a — Núcleo y enumeración exhaustiva de MUS/MSS en Z3 (N = 1, 2, 3).

Implementa el pre-registro congelado (§11 del diario, commit 003bd2ad) con las
precisiones solicitadas por Luis para F3a:
  1. Declara explícitamente el alcance de cada pieza:
       - Hechos contingentes (E, S, K_Anuncio): siempre LOCALES en w0 = 0.
       - Reglas epistémicas (T, D, Cierre, Obs, Ret/Ret_ant, KK): evaluadas en
         Régimen G (GLOBALES: valen en todo w ∈ W), Régimen L (LOCALES en w0,
         manteniendo Cierre global cuando está activo) y Régimen M (sensibilidad
         mixta debilitando una regla a la vez de global a local).
  2. Motor de dos capas:
       - Capa 1 (cuando Cierre ∈ sub): marcos de Kripke (W, R_0, ..., R_{N-1}),
         equivalente exacto a operadores normales en P(W) (Jónsson-Tarski),
         con tamaños M = 1..5.
       - Capa 2 (cuando Cierre ∉ sub): operadores booleanos arbitrarios sobre
         P(W) (BitVec(M)), con tamaños M = 2..3.
     Incluye prueba cruzada interna Capa 1 vs. Capa 2 (con Cierre activado) y
     un verificador independiente en Python puro (sin Z3) para cada testigo SAT.
  3. Todo UNSAT de Z3 se etiqueta explícitamente como "acotado" (M ≤ M_max); no
     constituye prueba general para cardinalidad arbitraria ni todo N ≥ 1 (esa
     certificación corresponde a Lean 4 en F3b).
  4. Incluye demostración explícita de artefacto acotado en N = 1:
     {E, K_Anuncio, D, Cierre} es UNSAT para M ≤ 2 y SAT para M = 3.
  5. Incluye control obligatorio en N = 1: verifica que {E, S, K_Anuncio, Cierre}
     (sin T, D ni KK), {K_Anuncio, T, Cierre} y {K_Anuncio, D, Cierre, KK} son MUS.
  6. Enumera MUS/MSS para H1b (S_auto con predicado extensional Pr sobre P(W),
     M = 2..3), verificando que {Diag_global, R1_Pr, S_true} es MUS (es decir,
     K_Anuncio_Pr no es necesario para refutar S_true).

Salidas deterministas:
  - resultados/nucleo_mus.json
  - resultados/nucleo_mus.md

Uso desde problems/philosophy-surprise-exam/:
  python3 -I z3/nucleo_mus.py
"""
import itertools
import json
import pathlib
import time
from z3 import (
    And,
    BitVec,
    BitVecVal,
    Bool,
    Extract,
    If,
    Not,
    Or,
    Solver,
    get_version_string,
    sat,
    set_param,
)

set_param("smt.random_seed", 0)

ROOT = pathlib.Path(__file__).resolve().parents[1]
OUT_JSON = ROOT / "resultados" / "nucleo_mus.json"
OUT_MD = ROOT / "resultados" / "nucleo_mus.md"

PIEZAS_H1A = ["E", "S", "K_Anuncio", "T", "D", "Cierre", "Obs", "Ret", "KK"]
PIEZAS_H1A_ANT = ["E", "S", "K_Anuncio", "T", "D", "Cierre", "Obs", "Ret_ant", "KK"]
PIEZAS_H1B = [
    "S_true",
    "Diag_global",
    "Diag_local",
    "R1_Pr",
    "K_Pr",
    "4_Pr",
    "T_Pr",
    "Con_Pr",
    "K_Anuncio_Pr",
]

KRIPKE_M_RANGE = (1, 2, 3, 4, 5)
ALG_M_RANGE = (2, 3)


def bit(x, i):
    return (x >> i) & 1


def popcount(x):
    return x.bit_count()


def exact_one_exam_expr(e_bits, N):
    """Fórmula Z3: exactamente un día d ∈ {0..N-1} es verdadero en e_bits."""
    if N == 1:
        return e_bits[0]
    terms = []
    for d in range(N):
        others = [Not(e_bits[j]) for j in range(N) if j != d]
        terms.append(And(e_bits[d], *others))
    return Or(*terms)


def bv_lookup(tab, idx, U):
    """Consulta sin cuantificadores tab[idx] sobre una tabla de longitud U."""
    res = tab[0]
    for i in range(1, U):
        res = If(idx == i, tab[i], res)
    return res


def k_knows_bv(k_tab, x_bv, w, U):
    """Bit w de K(x) en álgebra P(W)."""
    return Extract(w, w, bv_lookup(k_tab, x_bv, U)) == BitVecVal(1, 1)


# ---------------------------------------------------------------------------
# Capa 1: Marcos de Kripke (Cierre ∈ sub)
# ---------------------------------------------------------------------------

def resolver_kripke(N, sub_set, scopes, M, ret_mode="Ret"):
    """Busca un modelo Kripke (M mundos, w0 = 0) para sub_set y devuelve testigo o None.

    scopes: dict con claves 'T', 'D', 'Obs', 'Ret', 'KK' -> 'global' | 'local'.
    ret_mode: 'Ret' (K_r φ → K_t φ: R_t ⊆ R_r) o 'Ret_ant' (K_r φ → K_r K_t φ: R_r;R_t ⊆ R_r).
    """
    s = Solver()
    W = range(M)
    E = [[Bool(f"E_{d}_{w}") for w in W] for d in range(N)]
    R = [[[Bool(f"R_{t}_{w}_{v}") for v in W] for w in W] for t in range(N)]

    def E_exacto(w):
        return exact_one_exam_expr([E[d][w] for d in range(N)], N)

    def S_val(w):
        clauses = []
        for d in range(N):
            knows_ed = And(*[Or(Not(R[d][w][v]), E[d][v]) for v in W])
            clauses.append(Or(Not(E[d][w]), Not(knows_ed)))
        return And(*clauses)

    # Hechos contingentes siempre locales en w0 = 0
    if "E" in sub_set:
        s.add(E_exacto(0))
    if "S" in sub_set:
        s.add(S_val(0))
    if "K_Anuncio" in sub_set:
        for v in W:
            s.add(Or(Not(R[0][0][v]), And(E_exacto(v), S_val(v))))

    # Reglas epistémicas según alcance global o local
    if "T" in sub_set:
        ws = W if scopes["T"] == "global" else (0,)
        for t in range(N):
            for w in ws:
                s.add(R[t][w][w])

    if "D" in sub_set:
        ws = W if scopes["D"] == "global" else (0,)
        for t in range(N):
            for w in ws:
                s.add(Or(*[R[t][w][v] for v in W]))

    if "Obs" in sub_set:
        ws = W if scopes["Obs"] == "global" else (0,)
        for t in range(1, N):
            for w in ws:
                no_prev_w = And(*[Not(E[j][w]) for j in range(t)])
                for v in W:
                    no_prev_v = And(*[Not(E[j][v]) for j in range(t)])
                    s.add(Or(Not(no_prev_w), Not(R[t][w][v]), no_prev_v))

    if "Ret" in sub_set or "Ret_ant" in sub_set:
        mode_eff = "Ret_ant" if "Ret_ant" in sub_set else ret_mode
        ws = W if scopes["Ret"] == "global" else (0,)
        for r in range(N):
            for t in range(r + 1, N):
                for w in ws:
                    if mode_eff == "Ret":
                        for v in W:
                            s.add(Or(Not(R[t][w][v]), R[r][w][v]))
                    elif mode_eff == "Ret_ant":
                        for u in W:
                            for v in W:
                                s.add(Or(Not(R[r][w][u]), Not(R[t][u][v]), R[r][w][v]))
                    else:
                        raise ValueError(f"ret_mode desconocido: {mode_eff}")

    if "KK" in sub_set:
        ws = W if scopes["KK"] == "global" else (0,)
        for t in range(N):
            for w in ws:
                for u in W:
                    for v in W:
                        s.add(Or(Not(R[t][w][u]), Not(R[t][u][v]), R[t][w][v]))

    if s.check() != sat:
        return None
    m = s.model()
    val = lambda b: bool(m.evaluate(b, model_completion=True))
    modelo = {
        "capa": "kripke",
        "N": N,
        "M": M,
        "w0": 0,
        "ret_mode": ret_mode,
        "E": [[val(E[d][w]) for w in W] for d in range(N)],
        "R": [[[val(R[t][w][v]) for v in W] for w in W] for t in range(N)],
    }
    return modelo


def verificar_kripke(modelo, sub_set, scopes):
    """Verificador independiente en Python puro (sin Z3) de un testigo Kripke."""
    N = modelo["N"]
    M = modelo["M"]
    E = modelo["E"]
    R = modelo["R"]
    ret_mode = modelo["ret_mode"]
    W = range(M)

    def E_ex(w):
        return sum(1 for d in range(N) if E[d][w]) == 1

    def S_v(w):
        for d in range(N):
            if E[d][w]:
                knows_ed = all(E[d][v] for v in W if R[d][w][v])
                if knows_ed:
                    return False
        return True

    if "E" in sub_set and not E_ex(0):
        return False, "falla E(w0)"
    if "S" in sub_set and not S_v(0):
        return False, "falla S(w0)"
    if "K_Anuncio" in sub_set:
        if not all(E_ex(v) and S_v(v) for v in W if R[0][0][v]):
            return False, "falla K_Anuncio(w0)"
    if "T" in sub_set:
        ws = W if scopes["T"] == "global" else (0,)
        for t in range(N):
            for w in ws:
                if not R[t][w][w]:
                    return False, f"falla T(t={t}, w={w})"
    if "D" in sub_set:
        ws = W if scopes["D"] == "global" else (0,)
        for t in range(N):
            for w in ws:
                if not any(R[t][w][v] for v in W):
                    return False, f"falla D(t={t}, w={w})"
    if "Obs" in sub_set:
        ws = W if scopes["Obs"] == "global" else (0,)
        for t in range(1, N):
            for w in ws:
                if all(not E[j][w] for j in range(t)):
                    for v in W:
                        if R[t][w][v] and not all(not E[j][v] for j in range(t)):
                            return False, f"falla Obs(t={t}, w={w}, v={v})"
    if "Ret" in sub_set or "Ret_ant" in sub_set:
        mode_eff = "Ret_ant" if "Ret_ant" in sub_set else ret_mode
        ws = W if scopes["Ret"] == "global" else (0,)
        for r in range(N):
            for t in range(r + 1, N):
                for w in ws:
                    if mode_eff == "Ret":
                        for v in W:
                            if R[t][w][v] and not R[r][w][v]:
                                return False, f"falla Ret(r={r}, t={t}, w={w}, v={v})"
                    else:
                        for u in W:
                            if R[r][w][u]:
                                for v in W:
                                    if R[t][u][v] and not R[r][w][v]:
                                        return False, f"falla Ret_ant(r={r}, t={t}, w={w}, u={u}, v={v})"
    if "KK" in sub_set:
        ws = W if scopes["KK"] == "global" else (0,)
        for t in range(N):
            for w in ws:
                for u in W:
                    if R[t][w][u]:
                        for v in W:
                            if R[t][u][v] and not R[t][w][v]:
                                return False, f"falla KK(t={t}, w={w}, u={u}, v={v})"
    return True, "OK"


# ---------------------------------------------------------------------------
# Capa 2: Operadores booleanos arbitrarios sobre P(W) (Cierre ∉ sub o cross-check)
# ---------------------------------------------------------------------------

def resolver_algebra(N, sub_set, scopes, M, ret_mode="Ret"):
    """Busca un modelo algebraico en P(W) (BitVec(M)) con operadores K_t arbitrarios."""
    s = Solver()
    U = 1 << M
    TOP = U - 1
    TOP_BV = BitVecVal(TOP, M)
    ZERO_BV = BitVecVal(0, M)
    ONE_1 = BitVecVal(1, 1)

    E = [BitVec(f"E_{d}", M) for d in range(N)]
    K = [[BitVec(f"K_{t}_{x}", M) for x in range(U)] for t in range(N)]

    # Máscara de existencia única E_mask
    e_terms = []
    for d in range(N):
        t_mask = E[d]
        for j in range(N):
            if j != d:
                t_mask = t_mask & (~E[j])
        e_terms.append(t_mask)
    E_mask = e_terms[0]
    for tm in e_terms[1:]:
        E_mask = E_mask | tm

    # Máscara de sorpresa S_mask
    S_mask = TOP_BV
    for d in range(N):
        k_ed = bv_lookup(K[d], E[d], U)
        S_mask = S_mask & ((~E[d]) | (~k_ed))

    Anun_mask = E_mask & S_mask

    # Hechos contingentes locales en w0 = 0
    if "E" in sub_set:
        s.add(Extract(0, 0, E_mask) == ONE_1)
    if "S" in sub_set:
        s.add(Extract(0, 0, S_mask) == ONE_1)
    if "K_Anuncio" in sub_set:
        s.add(k_knows_bv(K[0], Anun_mask, 0, U))

    # Cierre (operador modal normal exacto; solo para cross-check Capa 1 vs Capa 2)
    if "Cierre" in sub_set:
        for t in range(N):
            s.add(K[t][TOP] == TOP_BV)
            for x in range(U):
                for y in range(x, U):
                    s.add(K[t][x & y] == (K[t][x] & K[t][y]))

    if "T" in sub_set:
        if scopes["T"] == "global":
            for t in range(N):
                for x in range(U):
                    s.add((K[t][x] & (~BitVecVal(x, M))) == ZERO_BV)
        else:
            for t in range(N):
                for x in range(U):
                    if bit(x, 0) == 0:
                        s.add(Extract(0, 0, K[t][x]) == BitVecVal(0, 1))

    if "D" in sub_set:
        if scopes["D"] == "global":
            for t in range(N):
                for x in range(U):
                    s.add((K[t][x] & K[t][TOP ^ x]) == ZERO_BV)
        else:
            for t in range(N):
                for x in range(U):
                    s.add(
                        Or(
                            Extract(0, 0, K[t][x]) == BitVecVal(0, 1),
                            Extract(0, 0, K[t][TOP ^ x]) == BitVecVal(0, 1),
                        )
                    )

    if "Obs" in sub_set:
        for t in range(1, N):
            no_prev = ~E[0]
            for j in range(1, t):
                no_prev = no_prev & (~E[j])
            k_np = bv_lookup(K[t], no_prev, U)
            if scopes["Obs"] == "global":
                s.add((no_prev & (~k_np)) == ZERO_BV)
            else:
                s.add(
                    Or(
                        Extract(0, 0, no_prev) == BitVecVal(0, 1),
                        Extract(0, 0, k_np) == ONE_1,
                    )
                )

    if "Ret" in sub_set or "Ret_ant" in sub_set:
        mode_eff = "Ret_ant" if "Ret_ant" in sub_set else ret_mode
        for r in range(N):
            for t in range(r + 1, N):
                if mode_eff == "Ret":
                    if scopes["Ret"] == "global":
                        for x in range(U):
                            s.add((K[r][x] & (~K[t][x])) == ZERO_BV)
                    else:
                        for x in range(U):
                            s.add(
                                Or(
                                    Extract(0, 0, K[r][x]) == BitVecVal(0, 1),
                                    Extract(0, 0, K[t][x]) == ONE_1,
                                )
                            )
                elif mode_eff == "Ret_ant":
                    if scopes["Ret"] == "global":
                        for x in range(U):
                            kr_kt = bv_lookup(K[r], K[t][x], U)
                            s.add((K[r][x] & (~kr_kt)) == ZERO_BV)
                    else:
                        for x in range(U):
                            kr_kt = bv_lookup(K[r], K[t][x], U)
                            s.add(
                                Or(
                                    Extract(0, 0, K[r][x]) == BitVecVal(0, 1),
                                    Extract(0, 0, kr_kt) == ONE_1,
                                )
                            )
                else:
                    raise ValueError(f"ret_mode desconocido: {mode_eff}")

    if "KK" in sub_set:
        for t in range(N):
            if scopes["KK"] == "global":
                for x in range(U):
                    kt_kt = bv_lookup(K[t], K[t][x], U)
                    s.add((K[t][x] & (~kt_kt)) == ZERO_BV)
            else:
                for x in range(U):
                    kt_kt = bv_lookup(K[t], K[t][x], U)
                    s.add(
                        Or(
                            Extract(0, 0, K[t][x]) == BitVecVal(0, 1),
                            Extract(0, 0, kt_kt) == ONE_1,
                        )
                    )

    if s.check() != sat:
        return None
    m = s.model()
    modelo = {
        "capa": "algebra_pw",
        "N": N,
        "M": M,
        "w0": 0,
        "ret_mode": ret_mode,
        "E": [m.evaluate(E[d], model_completion=True).as_long() for d in range(N)],
        "K": [[m.evaluate(K[t][x], model_completion=True).as_long() for x in range(U)] for t in range(N)],
    }
    return modelo


def verificar_algebra(modelo, sub_set, scopes):
    """Verificador independiente en Python puro (sin Z3) de un testigo sobre P(W)."""
    N = modelo["N"]
    M = modelo["M"]
    U = 1 << M
    TOP = U - 1
    E = modelo["E"]
    K = modelo["K"]
    ret_mode = modelo["ret_mode"]

    E_mask = 0
    for d in range(N):
        tm = E[d]
        for j in range(N):
            if j != d:
                tm &= TOP ^ E[j]
        E_mask |= tm

    S_mask = TOP
    for d in range(N):
        S_mask &= (TOP ^ E[d]) | (TOP ^ K[d][E[d]])

    Anun_mask = E_mask & S_mask

    if "E" in sub_set and bit(E_mask, 0) != 1:
        return False, "falla E(w0)"
    if "S" in sub_set and bit(S_mask, 0) != 1:
        return False, "falla S(w0)"
    if "K_Anuncio" in sub_set and bit(K[0][Anun_mask], 0) != 1:
        return False, "falla K_Anuncio(w0)"
    if "Cierre" in sub_set:
        for t in range(N):
            if K[t][TOP] != TOP:
                return False, f"falla K_{t}(TOP)=TOP"
            for x in range(U):
                for y in range(U):
                    if K[t][x & y] != (K[t][x] & K[t][y]):
                        return False, f"falla Cierre(t={t}, x={x}, y={y})"
    if "T" in sub_set:
        for t in range(N):
            for x in range(U):
                if scopes["T"] == "global":
                    if (K[t][x] & (TOP ^ x)) != 0:
                        return False, f"falla T global(t={t}, x={x})"
                else:
                    if bit(K[t][x], 0) == 1 and bit(x, 0) != 1:
                        return False, f"falla T local(t={t}, x={x})"
    if "D" in sub_set:
        for t in range(N):
            for x in range(U):
                if scopes["D"] == "global":
                    if (K[t][x] & K[t][TOP ^ x]) != 0:
                        return False, f"falla D global(t={t}, x={x})"
                else:
                    if bit(K[t][x], 0) == 1 and bit(K[t][TOP ^ x], 0) == 1:
                        return False, f"falla D local(t={t}, x={x})"
    if "Obs" in sub_set:
        for t in range(1, N):
            no_prev = TOP
            for j in range(t):
                no_prev &= TOP ^ E[j]
            if scopes["Obs"] == "global":
                if (no_prev & (TOP ^ K[t][no_prev])) != 0:
                    return False, f"falla Obs global(t={t})"
            else:
                if bit(no_prev, 0) == 1 and bit(K[t][no_prev], 0) != 1:
                    return False, f"falla Obs local(t={t})"
    if "Ret" in sub_set or "Ret_ant" in sub_set:
        mode_eff = "Ret_ant" if "Ret_ant" in sub_set else ret_mode
        for r in range(N):
            for t in range(r + 1, N):
                for x in range(U):
                    rhs = K[t][x] if mode_eff == "Ret" else K[r][K[t][x]]
                    if scopes["Ret"] == "global":
                        if (K[r][x] & (TOP ^ rhs)) != 0:
                            return False, f"falla {mode_eff} global(r={r}, t={t}, x={x})"
                    else:
                        if bit(K[r][x], 0) == 1 and bit(rhs, 0) != 1:
                            return False, f"falla {mode_eff} local(r={r}, t={t}, x={x})"
    if "KK" in sub_set:
        for t in range(N):
            for x in range(U):
                rhs = K[t][K[t][x]]
                if scopes["KK"] == "global":
                    if (K[t][x] & (TOP ^ rhs)) != 0:
                        return False, f"falla KK global(t={t}, x={x})"
                else:
                    if bit(K[t][x], 0) == 1 and bit(rhs, 0) != 1:
                        return False, f"falla KK local(t={t}, x={x})"
    return True, "OK"


def resolver_h1a(N, sub_set, scopes, ret_mode="Ret", kripke_ms=KRIPKE_M_RANGE, alg_ms=ALG_M_RANGE):
    """Despacha Capa 1 (Cierre presente) o Capa 2 (Cierre ausente) y verifica en Python puro."""
    if "Cierre" in sub_set:
        for M in kripke_ms:
            mod = resolver_kripke(N, sub_set, scopes, M, ret_mode=ret_mode)
            if mod is not None:
                ok, msg = verificar_kripke(mod, sub_set, scopes)
                assert ok, f"Verificador Kripke falló en N={N}, sub={sorted(sub_set)}: {msg}"
                return mod
        return None
    else:
        for M in alg_ms:
            mod = resolver_algebra(N, sub_set, scopes, M, ret_mode=ret_mode)
            if mod is not None:
                ok, msg = verificar_algebra(mod, sub_set, scopes)
                assert ok, f"Verificador Álgebra falló en N={N}, sub={sorted(sub_set)}: {msg}"
                return mod
        return None


# ---------------------------------------------------------------------------
# Enumeración exacta de MUS/MSS con poda por monotonía + control de dualidad
# ---------------------------------------------------------------------------

def verificar_dualidad(piezas, mus_list, mss_list):
    """Comprueba que complementos de MSS son exactamente los hitting sets mínimos de MUS."""
    U = frozenset(piezas)
    mus_sets = [frozenset(m) for m in mus_list]
    mss_sets = [frozenset(s) for s in mss_list]

    # 1) Ningún MSS contiene ningún MUS
    for s in mss_sets:
        for m in mus_sets:
            assert not (m <= s), f"MSS {s} contiene MUS {m}"
    # 2) Todo complemento de MSS golpea todos los MUS y es mínimo por inclusión
    comp_mss = [U - s for s in mss_sets]
    for c in comp_mss:
        for m in mus_sets:
            assert len(c & m) >= 1, f"Complemento {c} no golpea MUS {m}"
        for x in c:
            c2 = c - {x}
            assert any(len(c2 & m) == 0 for m in mus_sets), f"Complemento {c} no es mínimo"
    # 3) Todo subconjunto no golpeado por algún MUS... (búsqueda exhaustiva sobre 2^|piezas|)
    for r in range(len(piezas) + 1):
        for comb in itertools.combinations(piezas, r):
            A = frozenset(comb)
            has_mus = any(m <= A for m in mus_sets)
            in_mss = any(A <= s for s in mss_sets)
            assert has_mus != in_mss, f"Desajuste de dualidad en {sorted(A)}: has_mus={has_mus}, in_mss={in_mss}"


def enumerar_mus_mss(piezas, solve_fn):
    """Enumera exhaustivamente MUS y MSS con poda descendente por monotonía."""
    sat_models = {}       # frozenset -> modelo testigo
    unsat_sets = set()    # frozensets conocidos UNSAT_ACOTADO
    z3_calls = 0

    for r in range(len(piezas), -1, -1):
        for comb in itertools.combinations(piezas, r):
            A = frozenset(comb)
            # Poda SAT: si existe B ⊇ A ya SAT, A hereda su modelo
            sup_sat = None
            for B in sat_models:
                if A < B:
                    sup_sat = B
                    break
            if sup_sat is not None:
                sat_models[A] = {"heredado_de": sorted(sup_sat)}
                continue
            # Poda UNSAT: si existe C ⊆ A ya UNSAT_ACOTADO, A también lo es
            if any(C < A for C in unsat_sets):
                unsat_sets.add(A)
                continue
            z3_calls += 1
            mod = solve_fn(A)
            if mod is not None:
                sat_models[A] = mod
            else:
                unsat_sets.add(A)

    mus_sets = sorted(
        [A for A in unsat_sets if not any(B < A for B in unsat_sets)],
        key=lambda s: (len(s), sorted(s)),
    )
    mss_sets = sorted(
        [A for A in sat_models if not any(A < B for B in sat_models)],
        key=lambda s: (len(s), sorted(s)),
    )
    verificar_dualidad(piezas, mus_sets, mss_sets)

    mss_out = []
    for s in mss_sets:
        mod = sat_models[s]
        assert "heredado_de" not in mod, "Un MSS no debería ser heredado"
        mss_out.append({"piezas": sorted(s), "testigo": mod})

    return {
        "z3_calls": z3_calls,
        "mus": [sorted(m) for m in mus_sets],
        "mss": mss_out,
        "total_sat": len(sat_models),
        "total_unsat_acotado": len(unsat_sets),
    }


# ---------------------------------------------------------------------------
# Núcleo H1b: S_auto con predicado extensional de demostrabilidad Pr sobre P(W)
# ---------------------------------------------------------------------------

def resolver_h1b(N, sub_set, M):
    """Busca un modelo booleano P(W) (M mundos) para el subconjunto de H1b."""
    s = Solver()
    U = 1 << M
    TOP = U - 1
    TOP_BV = BitVecVal(TOP, M)
    ZERO_BV = BitVecVal(0, M)
    ONE_1 = BitVecVal(1, 1)

    E = [BitVec(f"E_{d}", M) for d in range(N)]
    S = BitVec("S_auto", M)
    Pr = [BitVec(f"Pr_{x}", M) for x in range(U)]

    e_terms = []
    for d in range(N):
        tm = E[d]
        for j in range(N):
            if j != d:
                tm = tm & (~E[j])
        e_terms.append(tm)
    E_mask = e_terms[0]
    for tm in e_terms[1:]:
        E_mask = E_mask | tm

    # RHS de la equivalencia diagonal: E ∧ ∧_{d=0}^{N-1} (E_d → ¬Pr((S ∧ ∧_{j<d} ¬E_j) → E_d))
    rhs = E_mask
    for d in range(N):
        no_prev = TOP_BV
        for j in range(d):
            no_prev = no_prev & (~E[j])
        imp_d = (~(S & no_prev)) | E[d]
        pr_imp = bv_lookup(Pr, imp_d, U)
        rhs = rhs & ((~E[d]) | (~pr_imp))

    if "S_true" in sub_set:
        s.add(Extract(0, 0, S) == ONE_1)
    if "Diag_global" in sub_set:
        s.add(S == rhs)
    if "Diag_local" in sub_set:
        s.add(Extract(0, 0, S) == Extract(0, 0, rhs))
    if "R1_Pr" in sub_set:
        s.add(Pr[TOP] == TOP_BV)
    if "K_Pr" in sub_set:
        for x in range(U):
            for y in range(U):
                imp_xy = (TOP ^ x) | y
                s.add(((Pr[imp_xy] & Pr[x]) & (~Pr[y])) == ZERO_BV)
    if "4_Pr" in sub_set:
        for x in range(U):
            pr_pr_x = bv_lookup(Pr, Pr[x], U)
            s.add((Pr[x] & (~pr_pr_x)) == ZERO_BV)
    if "T_Pr" in sub_set:
        for x in range(U):
            s.add((Pr[x] & (~BitVecVal(x, M))) == ZERO_BV)
    if "Con_Pr" in sub_set:
        s.add(Pr[0] == ZERO_BV)
    if "K_Anuncio_Pr" in sub_set:
        pr_s = bv_lookup(Pr, S, U)
        s.add(Extract(0, 0, pr_s) == ONE_1)

    if s.check() != sat:
        return None
    m = s.model()
    modelo = {
        "capa": "h1b_pr_extensional",
        "N": N,
        "M": M,
        "w0": 0,
        "E": [m.evaluate(E[d], model_completion=True).as_long() for d in range(N)],
        "S": m.evaluate(S, model_completion=True).as_long(),
        "Pr": [m.evaluate(Pr[x], model_completion=True).as_long() for x in range(U)],
    }
    return modelo


def verificar_h1b(modelo, sub_set):
    """Verificador independiente en Python puro (sin Z3) de un testigo de H1b."""
    N = modelo["N"]
    M = modelo["M"]
    U = 1 << M
    TOP = U - 1
    E = modelo["E"]
    S = modelo["S"]
    Pr = modelo["Pr"]

    E_mask = 0
    for d in range(N):
        tm = E[d]
        for j in range(N):
            if j != d:
                tm &= TOP ^ E[j]
        E_mask |= tm

    rhs = E_mask
    for d in range(N):
        no_prev = TOP
        for j in range(d):
            no_prev &= TOP ^ E[j]
        imp_d = (TOP ^ (S & no_prev)) | E[d]
        rhs &= (TOP ^ E[d]) | (TOP ^ Pr[imp_d])

    if "S_true" in sub_set and bit(S, 0) != 1:
        return False, "falla S_true"
    if "Diag_global" in sub_set and S != rhs:
        return False, "falla Diag_global"
    if "Diag_local" in sub_set and bit(S, 0) != bit(rhs, 0):
        return False, "falla Diag_local"
    if "R1_Pr" in sub_set and Pr[TOP] != TOP:
        return False, "falla R1_Pr"
    if "K_Pr" in sub_set:
        for x in range(U):
            for y in range(U):
                imp_xy = (TOP ^ x) | y
                if (Pr[imp_xy] & Pr[x] & (TOP ^ Pr[y])) != 0:
                    return False, f"falla K_Pr(x={x}, y={y})"
    if "4_Pr" in sub_set:
        for x in range(U):
            if (Pr[x] & (TOP ^ Pr[Pr[x]])) != 0:
                return False, f"falla 4_Pr(x={x})"
    if "T_Pr" in sub_set:
        for x in range(U):
            if (Pr[x] & (TOP ^ x)) != 0:
                return False, f"falla T_Pr(x={x})"
    if "Con_Pr" in sub_set and Pr[0] != 0:
        return False, "falla Con_Pr"
    if "K_Anuncio_Pr" in sub_set and bit(Pr[S], 0) != 1:
        return False, "falla K_Anuncio_Pr"
    return True, "OK"


def resolver_h1b_acotado(N, sub_set):
    for M in ALG_M_RANGE:
        mod = resolver_h1b(N, sub_set, M)
        if mod is not None:
            ok, msg = verificar_h1b(mod, sub_set)
            assert ok, f"Verificador H1b falló en N={N}, sub={sorted(sub_set)}: {msg}"
            return mod
    return None


# ---------------------------------------------------------------------------
# Pruebas cruzadas, controles y generación de salidas
# ---------------------------------------------------------------------------

def ejecutar_crosscheck():
    """Prueba cruzada interna Capa 1 (Kripke) vs. Capa 2 (álgebra P(W) + Cierre)."""
    scopes_g = {k: "global" for k in ("T", "D", "Obs", "Ret", "KK")}
    muestra = [
        frozenset(["E", "S", "K_Anuncio", "Cierre"]),
        frozenset(["K_Anuncio", "T", "Cierre"]),
        frozenset(["K_Anuncio", "D", "Cierre", "KK"]),
        frozenset(["E", "K_Anuncio", "D", "Cierre"]),
        frozenset(["E", "S", "K_Anuncio", "T", "Cierre", "Obs", "Ret", "KK"]),
        frozenset(["E", "S", "K_Anuncio", "T", "Cierre", "Obs", "Ret"]),
    ]
    checks = []
    for N, M in [(1, 2), (1, 3), (2, 2)]:
        for sub in muestra:
            if N == 1 and ("Obs" in sub or "Ret" in sub):
                continue
            r1 = resolver_kripke(N, sub, scopes_g, M, ret_mode="Ret")
            r2 = resolver_algebra(N, sub, scopes_g, M, ret_mode="Ret")
            if r1 is not None:
                ok1, msg1 = verificar_kripke(r1, sub, scopes_g)
                assert ok1, msg1
            if r2 is not None:
                ok2, msg2 = verificar_algebra(r2, sub, scopes_g)
                assert ok2, msg2
            sat1 = r1 is not None
            sat2 = r2 is not None
            assert sat1 == sat2, f"Discrepancia Capa 1 vs Capa 2 en N={N}, M={M}, sub={sorted(sub)}: {sat1} vs {sat2}"
            checks.append({"N": N, "M": M, "sub": sorted(sub), "sat": sat1})
    return checks


def fmt_set(xs):
    return "{" + ", ".join(xs) + "}" if xs else "∅"


def escribir_markdown(data):
    art_t = data["artefacto_acotado_n1"]["testigo_m3"]
    art_e0 = ", ".join(str(w) for w, flag in enumerate(art_t["E"][0]) if flag)
    art_no_e0 = ", ".join(str(w) for w, flag in enumerate(art_t["E"][0]) if not flag)
    art_edges = ", ".join(
        f"{w} → {v}"
        for w in range(art_t["M"])
        for v in range(art_t["M"])
        if art_t["R"][0][w][v]
    )
    L = [
        "# F3a — Núcleo y enumeración de MUS/MSS en Z3 (`N = 1, 2, 3`)",
        "",
        "Archivo **generado automáticamente** por `z3/nucleo_mus.py` (no editar a mano).",
        "",
        f"- **Versión de Z3:** `{data['meta']['z3_version']}` (semilla fija `0`).",
        f"- **Tiempo total de ejecución:** `{data['meta']['tiempo_total_s']:.3f} s`.",
        f"- **Alcance acotado:** Capa 1 (Kripke, `Cierre ∈ sub`) con `M = 1..5`; Capa 2 (álgebra `P(W)`, `Cierre ∉ sub`) con `M = 2..3`; `H1b` (`Pr` extensional sobre `P(W)`) con `M = 2..3`.",
        "- **`N = 5`:** diferido para después según lo aprobado por Luis (F3b demostrará el caso general `N ≥ 1` en Lean 4).",
        "",
        "> **Advertencia de rigor:** todo **`UNSAT`** reportado en este archivo es **`acotado (M ≤ M_max)`**: significa que Z3 no encontró ningún modelo finito dentro del límite de mundos explorado, **no** constituye una prueba general. Cada **`SAT`** sí incluye un testigo finito concreto verificado por un evaluador independiente en Python puro (sin Z3).",
        "",
        "## 1. Alcance declarado de cada pieza (Global vs. Local)",
        "",
        "| Pieza | Significado | Alcance en Régimen G | Alcance en Régimen L |",
        "|---|---|---|---|",
        "| `E` | Existencia única del examen en `{0, …, N−1}` | Local en `w0` | Local en `w0` |",
        "| `S` | Sorpresa no autorreferencial (`∧_d (E_d → ¬K_d E_d)`) | Local en `w0` | Local en `w0` |",
        "| `K_Anuncio` | Conocimiento inicial del anuncio (`K_0(E ∧ S)`) | Local en `w0` | Local en `w0` |",
        "| `T` | Factividad (`K_t φ → φ`) | Global (`∀w ∈ W`) | Local en `w0` |",
        "| `D` | Consistencia doxástica (`K_t φ → ¬K_t ¬φ`) | Global (`∀w ∈ W`) | Local en `w0` |",
        "| `Cierre` | Operador normal (Capa 1 Kripke) | Global (ley de marco) | Global si está activo (ley de marco) |",
        "| `Obs` | Observación de días pasados sin examen | Global (`∀w ∈ W`) | Local en `w0` |",
        "| `Ret` | Retención simple (`K_r φ → K_t φ`, `r < t`) | Global (`∀w ∈ W`) | Local en `w0` |",
        "| `Ret_ant` | Anticipación Binkley `A5b` (`K_r φ → K_r K_t φ`, `r < t`) | Global en tabla §4 | No aplica |",
        "| `KK` | Introspección positiva (`K_t φ → K_t K_t φ`) | Global (`∀w ∈ W`) | Local en `w0` |",
        "",
        "## 2. Controles obligatorios y ejemplo de artefacto acotado",
        "",
        f"- **Prueba cruzada interna Capa 1 vs. Capa 2 (`Cierre` activo):** `{len(data['crosscheck'])}/{len(data['crosscheck'])}` coincidencias exactas.",
        f"- **Control de Luis en `N = 1`:** `{fmt_set(data['control_luis_n1']['sin_t'])}` (sin `T`, `D` ni `KK`) es MUS exacto tanto en Régimen G (`{data['control_luis_n1']['en_G']}`) como en Régimen L (`{data['control_luis_n1']['en_L']}`). También aparecen `{{K_Anuncio, T, Cierre}}` y `{{K_Anuncio, D, Cierre, KK}}`.",
        f"- **Ejemplo explícito de `UNSAT acotado`:** en `N = 1`, `{{E, K_Anuncio, D, Cierre}}` da **`UNSAT` acotado para `M ≤ 2`**, pero **`SAT` para `M = 3`** (testigo real verificado en `nucleo_mus.json`: `E_0 = {{{art_e0}}}`, `¬E_0 = {{{art_no_e0}}}`, `R_0 = {{{art_edges}}}`). Por esto ningún `UNSAT` de Z3 se trata como prueba general.",
        "",
        "## 3. MUS y MSS de `H1a` / `H2` (Regímenes G y L)",
        "",
        "| Régimen | `N` | Llamadas Z3 | MUS (`UNSAT acotado`) | MSS (`SAT` verificado) |",
        "|---|---|---|---|---|",
    ]
    for reg_key, reg_lbl in [("G", "G (global)"), ("L", "L (local `w0`)")]:
        for N_str in ("1", "2", "3"):
            r = data["h1a"][reg_key][N_str]
            mus_s = "; ".join(f"`{fmt_set(m)}`" for m in r["mus"]) if r["mus"] else "*ninguno (conjunto completo SAT)*"
            mss_s = "; ".join(f"`{fmt_set(x['piezas'])}` (`{x['testigo']['capa']}`, `M={x['testigo']['M']}`)" for x in r["mss"])
            L.append(f"| {reg_lbl} | `{N_str}` | `{r['z3_calls']}` | {mus_s} | {mss_s} |")

    L.extend([
        "",
        "**Lectura de la diferencia G vs. L:** en `N = 1`, G y L coinciden exactamente (no hacen falta `Obs` ni `Ret` en otros mundos). En `N = 2` y `N = 3`, en el **Régimen L** el conjunto completo de las 9 piezas resulta **`SAT`** (testigos verificados), confirmando que el choque de varios días exige que las reglas intertemporales valgan en otros mundos accesibles (es decir, que el alumno también las *sepa*).",
        "",
        "## 4. Sensibilidad mixta (Régimen M) y `Ret` vs. `Ret_ant` (Binkley `A5b`)",
        "",
        "### 4.1 Debilitar una sola regla de global → local en `w0` (sobre el conjunto completo de 9 piezas, `Cierre` global)",
        "",
        "| `N` | Regla debilitada a local (`w0`) | Estado (`M ≤ 5`) | Testigo si `SAT` |",
        "|---|---|---|---|",
    ])
    for N_str in ("2", "3"):
        for fila in data["regimen_m"][N_str]:
            est = "**SAT**" if fila["sat"] else "UNSAT acotado (`M ≤ 5`)"
            t = f"`M={fila['M']}`" if fila["sat"] else "—"
            L.append(f"| `{N_str}` | `{fila['regla_local']}` | {est} | {t} |")

    L.extend([
        "",
        "**Lectura de §4.1 (Régimen M):** tanto en `N = 2` como en `N = 3`, debilitar individualmente `T`, `D` o **`KK`** a alcance local (`w0`) mantiene el conjunto completo en `UNSAT acotado (M ≤ 5)`. En cambio, debilitar **solo `Obs`** (`SAT`, `M = 2`) o **solo `Ret`** (`SAT`, `M = 3`) a local vuelve satisfacible las 9 piezas. Dicho en lenguaje sencillo: en el núcleo con `Ret` simple (`A5a`), el choque exige que el alumno sepa `Obs` y `Ret` (validez global), mientras que basta con que `T`, `D` y `KK` valgan en el mundo real `w0`.",
        "",
        "### 4.2 Sustituir `Ret` simple (`A5a`: `K_r φ → K_t φ`) por `Ret_ant` (`A5b`: `K_r φ → K_r K_t φ`) en Régimen G",
        "",
        "| `N` | Llamadas Z3 | MUS (`UNSAT acotado`) con `Ret_ant` |",
        "|---|---|---|",
    ])
    for N_str in ("2", "3"):
        r = data["ret_ant"][N_str]
        mus_s = "; ".join(f"`{fmt_set(m)}`" for m in r["mus"])
        L.append(f"| `{N_str}` | `{r['z3_calls']}` | {mus_s} |")

    L.extend([
        "",
        "**Lectura de §4.2 (`Ret` vs. `Ret_ant`):** con `Ret` simple (`A5a`, §3) aparecen **3 MUS** y todos incluyen `KK`. Con `Ret_ant` (`A5b`, Binkley) quedan **2 MUS**: `{Cierre, K_Anuncio, Obs, Ret_ant, T}` —donde `Ret_ant` absorbe `KK`— y `{Cierre, D, KK, K_Anuncio, Obs, Ret_ant}` —que aún requiere `KK` en `t = 0`—. En cambio, `{Cierre, E, KK, K_Anuncio, Obs, Ret_ant, S}` (sin `T` ni `D`) resulta **`SAT`**, porque sin reflexividad en `w0`, `R_0 ∘ R_1 ⊆ R_0` no implica `R_1(w0, u) → R_0(w0, u)`.",
        "",
        "## 5. Núcleo `H1b` (`S_auto` con predicado extensional `Pr`, `M = 2..3`)",
        "",
        "| `N` | Llamadas Z3 | MUS (`UNSAT acotado`, `M ≤ 3`) | `¿K_Anuncio_Pr necesario para refutar S_true?` |",
        "|---|---|---|---|",
    ])
    for N_str in ("1", "2", "3"):
        r = data["h1b"][N_str]
        mus_s = "; ".join(f"`{fmt_set(m)}`" for m in r["mus"])
        necesita_ka = any("S_true" in m and "K_Anuncio_Pr" in m for m in r["mus"])
        L.append(f"| `{N_str}` | `{r['z3_calls']}` | {mus_s} | `{'SÍ' if necesita_ka else 'NO'}` |")

    L.extend([
        "",
        "*Nota metodológica sobre `H1b`:* en la semántica booleana extensional sobre `P(W)` (`S == rhs`), la condición `S ⊆ E_mask` hace que `(S ∧ ∧_{j<d} ¬E_j) → E_d` sea la tautología `⊤` en inducción descendente, de modo que `{Diag_global, R1_Pr, S_true}` ya resulta `UNSAT acotado` sin usar `K_Anuncio_Pr`, `K_Pr`, `4_Pr`, `T_Pr` ni `Con_Pr`. Cuando se omite `S_true`, aparecen dos MUS secundarios con `K_Anuncio_Pr` (`{Con_Pr, Diag_global, K_Anuncio_Pr, R1_Pr}` y `{Diag_global, K_Anuncio_Pr, R1_Pr, T_Pr}`): como `Diag_global + R1_Pr` fuerza `S = ⊥`, exigir `Pr(S)` en `w0` equivale a `Pr(⊥)` y choca con `Con_Pr` (`¬Pr(⊥)`) o con `T_Pr` (`Pr(⊥) → ⊥`). [Corrección 2026-12-21, F4b/F4c]: la formalización sintáctica en Lean 4 (`SurpriseExam.Familia1.F1FB_H1b_minimo`) confirmó la conjetura propuesta por la sesión coordinadora (Claude) y aprobada por Luis de que lógica proposicional clásica, el lema diagonal y la regla `R1` bastan para derivar `⊢ ¬S` para todo `N ≥ 1` **sin** `K_Pr`, `4_Pr`, `Löb` ni `K_Anuncio`. Novedad: Breitner (2016, AFP `Surprise_Paradox`, pp. 4–5, Lemas 7, 8, 10–13) ya usa solo `R1` (`proved-imp-proved-PfP`) con 2 días; lo que se agrega en F4b es la prueba para todo `N ≥ 1` y los contramodelos de minimalidad. Esta versión extensional sobre `P(W)` en Z3 se conserva solo como exploración acotada, no como resultado principal.",
        "",
    ])
    OUT_MD.write_text("\n".join(L), encoding="utf-8")


def main():
    t0 = time.perf_counter()
    print(f"Z3 version: {get_version_string()}")

    # 1. Prueba cruzada Capa 1 vs Capa 2
    cc = ejecutar_crosscheck()
    print(f"Cross-check Capa 1 vs Capa 2: {len(cc)}/{len(cc)} OK")

    # 2. Demostración explícita de artefacto acotado en N = 1
    scopes_g = {k: "global" for k in ("T", "D", "Obs", "Ret", "KK")}
    scopes_l = {k: "local" for k in ("T", "D", "Obs", "Ret", "KK")}
    art_sub = frozenset(["E", "K_Anuncio", "D", "Cierre"])
    art_m12 = resolver_h1a(1, art_sub, scopes_g, ret_mode="Ret", kripke_ms=(1, 2))
    art_m3 = resolver_h1a(1, art_sub, scopes_g, ret_mode="Ret", kripke_ms=(3,))
    assert art_m12 is None and art_m3 is not None, "Falló la demostración de artefacto acotado M<=2 vs M=3"
    print("Artefacto acotado {E, K_Anuncio, D, Cierre} (N=1): UNSAT en M<=2, SAT en M=3 OK")

    # 3. Enumeración H1a / H2 en Regímenes G y L para N = 1, 2, 3
    h1a = {"G": {}, "L": {}}
    for reg_key, sc in [("G", scopes_g), ("L", scopes_l)]:
        for N in (1, 2, 3):
            res = enumerar_mus_mss(
                PIEZAS_H1A,
                lambda sub, N=N, sc=sc: resolver_h1a(N, sub, sc, ret_mode="Ret"),
            )
            h1a[reg_key][str(N)] = res
            print(f"H1a Régimen {reg_key} N={N}: {len(res['mus'])} MUS, {len(res['mss'])} MSS ({res['z3_calls']} llamadas Z3)")
            for m in res["mus"]:
                print(f"  MUS: {fmt_set(m)}")

    # 4. Control obligatorio de Luis en N = 1
    m_sin_t = ["Cierre", "E", "K_Anuncio", "S"]
    m_kt = ["Cierre", "K_Anuncio", "T"]
    m_dkk = ["Cierre", "D", "KK", "K_Anuncio"]
    for reg_key in ("G", "L"):
        mus_n1 = h1a[reg_key]["1"]["mus"]
        assert m_sin_t in mus_n1, f"Falta control {m_sin_t} en Régimen {reg_key}"
        assert m_kt in mus_n1, f"Falta {m_kt} en Régimen {reg_key}"
        assert m_dkk in mus_n1, f"Falta {m_dkk} en Régimen {reg_key}"
    print("Control de Luis en N=1 (G y L): {E, S, K_Anuncio, Cierre}, {K_Anuncio, T, Cierre}, {K_Anuncio, D, Cierre, KK} OK")

    # 5. Análisis de sensibilidad mixto (Régimen M): debilitar una sola regla a local en w0
    regimen_m = {}
    full_h1a = frozenset(PIEZAS_H1A)
    for N in (2, 3):
        filas = []
        for regla in ("T", "D", "Obs", "Ret", "KK"):
            sc = dict(scopes_g)
            sc[regla] = "local"
            mod = resolver_h1a(N, full_h1a, sc, ret_mode="Ret")
            filas.append({
                "regla_local": regla,
                "sat": mod is not None,
                "M": mod["M"] if mod is not None else None,
                "testigo": mod,
            })
            print(f"Régimen M N={N} solo {regla} local: {'SAT M=' + str(mod['M']) if mod else 'UNSAT acotado'}")
        regimen_m[str(N)] = filas

    # 6. Comparación Ret simple (A5a) vs Ret_ant (A5b) en Régimen G para N = 2, 3
    ret_ant = {}
    for N in (2, 3):
        res = enumerar_mus_mss(
            PIEZAS_H1A_ANT,
            lambda sub, N=N: resolver_h1a(N, sub, scopes_g, ret_mode="Ret_ant"),
        )
        ret_ant[str(N)] = res
        print(f"Ret_ant (A5b) Régimen G N={N}: {len(res['mus'])} MUS, {len(res['mss'])} MSS ({res['z3_calls']} llamadas Z3)")
        for m in res["mus"]:
            print(f"  MUS: {fmt_set(m)}")

    # 7. Núcleo H1b (S_auto con Pr extensional) para N = 1, 2, 3
    h1b = {}
    for N in (1, 2, 3):
        res = enumerar_mus_mss(
            PIEZAS_H1B,
            lambda sub, N=N: resolver_h1b_acotado(N, sub),
        )
        assert ["Diag_global", "R1_Pr", "S_true"] in res["mus"], f"Falta MUS {{Diag_global, R1_Pr, S_true}} en H1b N={N}"
        assert not any("S_true" in m and "K_Anuncio_Pr" in m for m in res["mus"]), (
            f"K_Anuncio_Pr apareció en un MUS junto a S_true en H1b N={N}"
        )
        h1b[str(N)] = res
        print(f"H1b N={N}: {len(res['mus'])} MUS, {len(res['mss'])} MSS ({res['z3_calls']} llamadas Z3)")
        for m in res["mus"]:
            print(f"  MUS: {fmt_set(m)}")

    dt = time.perf_counter() - t0
    data = {
        "meta": {
            "z3_version": get_version_string(),
            "seed": 0,
            "kripke_m_range": list(KRIPKE_M_RANGE),
            "alg_m_range": list(ALG_M_RANGE),
            "n_evaluados": [1, 2, 3],
            "n_5_estado": "diferido (aprobado por Luis; F3b demuestra todo N >= 1 en Lean 4)",
            "nota_unsat": "todo UNSAT de Z3 es acotado (M <= M_max) y no constituye prueba general",
            "tiempo_total_s": round(dt, 4),
        },
        "piezas_h1a": PIEZAS_H1A,
        "piezas_h1b": PIEZAS_H1B,
        "crosscheck": cc,
        "artefacto_acotado_n1": {
            "sub": sorted(art_sub),
            "sat_en_m_le_2": False,
            "sat_en_m_3": True,
            "testigo_m3": art_m3,
        },
        "control_luis_n1": {
            "sin_t": ["E", "S", "K_Anuncio", "Cierre"],
            "en_G": True,
            "en_L": True,
            "otros_mus_confirmados": [m_kt, m_dkk],
        },
        "h1a": h1a,
        "regimen_m": regimen_m,
        "ret_ant": ret_ant,
        "h1b": h1b,
    }

    (ROOT / "resultados").mkdir(exist_ok=True)
    OUT_JSON.write_text(json.dumps(data, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    escribir_markdown(data)
    print(f"OK: escritos {OUT_JSON.name} y {OUT_MD.name} en {dt:.3f} s")


if __name__ == "__main__":
    main()
