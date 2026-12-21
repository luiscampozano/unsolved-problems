"""F2b: write lean/CSTR/Families.lean (weights for the 7 maximal networks) and lean/CSTR/Unique4.lean (one theorem for
each of the 76 four-reaction networks with at most one positive steady state).  The weights are those of f2b_coefs.py;
every coefficient is written as a product of factors that are >= 0 in its region, and Lean checks both facts."""
import json, sys, sympy as sp
sys.path.insert(0, "scripts")
import classify as C
from f0_certs7 import NETS, V
from f0_classify import show, tup
from f2b_rays import cons, l, m
from f2b_coefs import W
vec = lambda y: "![" + ", ".join(map(str, C.counts(y, 2))) + "]"
rx = lambda n: [(V[u], V[v]) for u, v in (q.split("-") for q in n.split())]
DOC = lambda r: show([tuple(map(tuple, e)) for e in r])
# nonnegative factors by region: name -> expression
FACT = {"l>=m>=1": dict(hl=l-1, hm=m-1, hlm=l-m, hll=l**2-m), "m>=l>=1": dict(hl=l-1, hm=m-1, hlm=m-l, hmm=m**2-l),
        "l>1>m": dict(hl=l-1, hm=1-m, hlm=l-m, hll=l**2-m, hmm=l-m**2), "lm>=1": dict(hl=l-1, hm=1-m, hlm=l-m, hp=l*m-1), "lm<1": dict(hl=l-1, hm=1-m, hlm=l-m, hp=1-l*m)}
SOS = {"sos1": m*(l-1)**2 + l*(m-1)**2, "sos2": (l-m)**2 + m*(l-1)**2, "sos3": (l-m)**2 + l*(m-1)**2}  # sums of squares, used in F3
lean = lambda e: str(e).replace("**", "^")
def nonneg(c, reg):
    """(expression, proof) of c as a product of nonnegative factors."""
    c = sp.sympify(c)
    if c == 0: return "0", "(le_refl (0:ℝ))"
    k, fs = sp.factor_list(c); ex, pr = [], []
    for f, e in fs:
        if f in (l, m): n = "l0.le" if f == l else "m0.le"; g = f
        else:
            hit = [(n, g, s) for n, g in [*FACT[reg].items(), *((f"({k} l0 m0)", sp.expand(g)) for k, g in SOS.items())] for s in (1, -1) if sp.expand(f - s * g) == 0]; assert hit, (c, f, reg)
            n, g, s = hit[0]; k *= s ** e
        if e == 1: ex.append(f"({lean(g)})"); pr.append(n)
        else: assert e == 2 or f in (l, m); ex.append(f"({lean(g)})^{e}"); pr.append(f"(pow_nonneg {n} {e})")
    assert k > 0 and k.is_Integer, (c, reg)
    E, P = str(k), f"(Nat.cast_nonneg {k} : (0:ℝ) ≤ ({k} : ℕ))"
    P = f"(by norm_num : (0:ℝ) ≤ {k})"
    for a, p in zip(ex, pr): E, P = f"{E} * {a}", f"(mul_nonneg {P} {p})"
    return E, P
def region(d, reg, p):
    cs, _ = cons(d); ev = lambda c: sp.expand(sum(a * b for a, b in zip(c, p)))
    out = [f"refine ⟨{', '.join(lean(x) for x in p)}, ?_, ?_, ?_, ?_, ?_, ?_⟩"]
    for i in (0, 2, 1, 3):  # inflow A, inflow B, outflow A, outflow B  (order of `Weights`)
        E, P = nonneg(ev(cs[{0: 0, 2: 2, 1: 1, 3: 3}[i]]), reg); out.append(f"· refine sub_nonneg.1 (le_of_le_of_eq {P} ?_); ring1")
    out.append("· STRICT")
    items = [nonneg(ev(c), reg)[1] for c in cs[4:]]
    out.append("· simp only [NAME, List.forall_mem_cons, coef_mk]\n  refine ⟨" + ",\n    ".join(
        f"le_of_le_of_eq {P} (by push_cast; ring1)" for P in items) + ", fun _ h => absurd h List.not_mem_nil⟩")
    return out
# strict inequality: which alternative of `Weights` holds
ST = {
 (0, "l>=m>=1"): "rcases hm.lt_or_eq with h | h\n· left; linarith\n· right; right; left; nlinarith", (0, "m>=l>=1"): "rcases hl.lt_or_eq with h | h\n· left; linarith\n· right; right; right; rcases hs with h' | h' <;> nlinarith",
}
def strict(j, reg, p):
    A, B = (sp.expand(p[0] - p[2]), sp.expand(p[1] - p[3]))
    if (j, reg) in ST: return ST[j, reg]
    if j == 1: return ("rcases hs with h | ⟨h, h'⟩\n· left; have := mul_pos m0 (mul_pos (sub_pos.2 h) (sub_pos.2 h)); linarith\n"
                       "· right; left; have := mul_pos l0 (mul_pos (sub_pos.2 h') (sub_pos.2 h')); linarith")
    if reg in ("lm>=1",): return "right; right; left; nlinarith [mul_pos l0 (sub_pos.2 hm')]"
    if reg == "lm<1": return "right; left; linarith"
    if p[:3:2] == (l, sp.Integer(1)) and p[1] == 0: return "left; linarith"
    if p[0] == 0 and p[1] == m: return "right; left; rcases hs with h | ⟨-, h⟩ <;> linarith"
    if p[0] == l: return "rcases hl.lt_or_eq with h | h\n· left; linarith\n· right; right; right; rcases hs with h' | h' <;> nlinarith"
    if p[0] == 2 * m: return "rcases hm.lt_or_eq with h | h\n· left; linarith\n· right; right; left; nlinarith"
    raise SystemExit((j, reg, p))
PRE = {"l>=m>=1": ("have hll : 0 ≤ l ^ 2 - m := by nlinarith\n",), "m>=l>=1": ("have hmm : 0 ≤ m ^ 2 - l := by nlinarith\n",)}
def ind(s, n): return "\n".join(" " * n + x if x else x for x in s.split("\n"))
def family(j):
    r = rx(NETS[j]); d = C.directed({"n": 2, "reactions": [list(map(list, e)) for e in r]}); w = W[j]
    return family_of(f"R{j+1}", f"weights{j+1}", f"Family {j+1}: {DOC(r)}.", d, w, {g: strict(j, g, p) for g, p in w.items()})
def family_of(n, th, doc, d, w, st):
    o = [f"/-- {doc} -/\ndef {n} : List (Cx × Cx) :=\n  [" + ",\n   ".join(", ".join(f"({vec(a)}, {vec(b)})" for a, b in d[i:i+4]) for i in range(0, len(d), 4)) + "]\n"]
    def body(reg):
        L = [x.replace("NAME", n) for x in region(d, reg, w[reg])]; s = st[reg]; L = [x if x != "· STRICT" else "· " + ind(s, 2).lstrip() for x in L]
        T = "\n".join(L)
        if reg == "l>1>m": T = "".join(h for k, h in (("hll", "have hll : 0 ≤ l ^ 2 - m := by nlinarith\n"), ("hmm", "have hmm : 0 ≤ l - m ^ 2 := by nlinarith\n")) if k in T) + T
        return "".join(PRE.get(reg, ())) + T
    o.append(f"theorem {th} : HasWeights {n} := by\n  intro l m l0 m0 hs\n  have hl : 0 ≤ l - 1 := by rcases hs with h | ⟨h, -⟩ <;> linarith\n"
             "  rcases le_or_gt 1 m with hm' | hm'\n  · have hm : 0 ≤ m - 1 := by linarith\n    rcases le_total m l with h1 | h1\n"
             f"    · have hlm : 0 ≤ l - m := by linarith\n      have hs : 1 < l := by\n        rcases hs with h | ⟨-, h⟩ <;> linarith\n{ind(body('l>=m>=1').replace('rcases hs with h | ⟨h, ', 'rcases Or.inl (b := l = 1 ∧ 1 < m) hs with h | ⟨h, '), 6)}\n"
             f"    · have hlm : 0 ≤ m - l := by linarith\n{ind(body('m>=l>=1'), 6)}\n"
             "  · have hm : 0 ≤ 1 - m := by linarith\n    have hlm : 0 ≤ l - m := by linarith\n    have hs : 1 < l := by\n      rcases hs with h | ⟨-, h⟩ <;> linarith\n"
             + (ind(body("l>1>m").replace('rcases hs with h | ⟨h, ', 'rcases Or.inl (b := l = 1 ∧ 1 < m) hs with h | ⟨h, '), 4) if "l>1>m" in w else
                f"    rcases le_or_gt 1 (l * m) with hp' | hp'\n    · have hp : 0 ≤ l * m - 1 := by linarith\n{ind(body('lm>=1'), 6)}\n    · have hp : 0 ≤ 1 - l * m := by linarith\n{ind(body('lm<1'), 6)}") + "\n")
    return "\n".join(o)
if __name__ == "__main__":
    open("lean/CSTR/Families.lean", "w").write("import CSTR.TwoTanks\n\n/-!\n# Weights for the 7 maximal networks without a minimal multistationary network\n\n"
        "Generated by scripts/f2b_lean.py.  In each region of the ratios `(l, m)` the weights are explicit and every\ncoefficient is a product of nonnegative factors, checked by `ring1`.\n-/\n\n"
        "set_option linter.unusedVariables false\n\nnamespace CSTR.TwoTanks\n\n" + "\n".join(family(j) for j in range(7)) + "\nend CSTR.TwoTanks\n")
    # the 76 four-reaction networks with at most one positive steady state
    swc = lambda y: tuple(sorted(1 - s for s in y)); key = lambda r: frozenset(frozenset((tuple(a), tuple(b))) for a, b in r)
    fams = [key(rx(n)) for n in NETS]
    nets = [e for e in json.load(open("catalog/f0_classification.json")) if e["class"] != "inherited"]; assert len(nets) == 76, len(nets)
    o = ["import CSTR.Families\n\n/-!\n# The 76 four-reaction networks with at most one positive steady state\n\nGenerated by scripts/f2b_lean.py: one statement for each network of the catalog, "
         "with its reactions written out.\nEach one lies inside one of the 7 families of `Families.lean`, up to exchanging `A` and `B`.\n-/\n\nnamespace CSTR.Unique4\n\nopen CSTR.TwoTanks\n"]
    use = {}
    for e in nets:
        r = tup(e); d = C.directed({"n": 2, "reactions": r}); k = len(d)
        hit = [(j, s) for s in (0, 1) for j, f in enumerate(fams) if key([(swc(a), swc(b)) for a, b in r] if s else r) <= f]; assert hit, e["id"]
        j, s = hit[0]; use[j + 1, s] = use.get((j + 1, s), 0) + 1
        A = "![" + ", ".join(vec(a) for a, b in d) + "]"; B = "![" + ", ".join(vec(b) for a, b in d) + "]"
        o.append(f"/-- Network 4.{e['id']}: {show(r)}. -/\ntheorem atmostone_4_{e['id']} (k : Fin {k} → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i)\n"
                 "    (hd : ∀ i, 0 < d i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)\n"
                 + "".join(f"    (hf{p} : ∀ i, CSTR.F.field ({A} : Fin {k} → Fin 2 → ℕ)\n      {B} k u d {p} i = 0)\n" for p in "xy")
                 + f"    : x = y :=\n  unique_of_weights{'_sw' if s else ''} weights{j+1} (by decide) (fun q => (hk q).le) hu hd hx hy hfx hfy\n")
    open("lean/CSTR/Unique4.lean", "w").write("\n".join(o) + "\nend CSTR.Unique4\n"); print("networks", len(nets), "by (family, swapped):", use)
