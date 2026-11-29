"""Lean proofs of 'at most one positive steady state' for two-species networks from the exact
certificates (catalog/classification_r3_n2_certk.json). See README for the statement.

In a sign case, with y_i = z_i x_i (z_i := 1 when y_i = x_i) and kp_r = k_r x^a_r, the field
equations give, by linear_combination (pure ring identities):
    N_i(z, kp) = d_i x_i (z_i - 1),    U_i(z, kp) = u_i (z_i - 1),
where N_i = sum_r S_ir kp_r (z^a_r - 1), U_i = sum_r S_ir kp_r (z^a_r - z_i). Hence p_i N_i > 0 and
p_i U_i > 0 (or N_i = 0 when p_i = 0). The certificate is an identity among products of these
positive facts (and of z_i > 0, p_i (z_i - 1) > 0, kp_r > 0, s*g > 0) and zero facts; each product
is built with mul_pos / mul_eq_zero_of_right and linarith derives 0 < 0."""
import json, sys
import sympy as sp
sys.path.insert(0, "scripts")
import classify as C
import cert_k as CK, cert_flux as CF, cert_fluxm as CM

Zs = sp.symbols("y0:2", positive=True)          # certificate variables (z)
def L(e, kp):
    """Lean string of a sympy expression in the certificate variables."""
    e = sp.expand(sp.sympify(e).subs(kp))
    s = sp.sstr(e).replace("**", "^")
    s = s.replace("y0", "z0").replace("y1", "z1")
    for r in range(11, -1, -1): s = s.replace(f"K{r}", f"k {r}")
    s = s.replace("X0", "x 0").replace("X1", "x 1")
    return "((" + s + ") : ℝ)"

def block_generic(terms, rowfacts, genfacts, symmap, pre, hgnames, pat, gens_, zq, method=None, Q=None, D_=0):
    def prod(facts):
        t = facts[0]
        for f in facts[1:]: t = f"(mul_pos {t} {f})"
        return t
    loc = {"y0": Zs[0], "y1": Zs[1]}
    lines = list(pre); used = []
    for j, t in enumerate(terms):
        kind = t[0]
        if kind == "row":
            lines.append(f"have t{j} := {prod([genfacts[g_] for g_ in t[2]] + [rowfacts[t[1]]])}"); used.append(f"t{j}")
        elif kind == "k":
            kn = t[1] if isinstance(t[1], int) else int(str(t[1])[1:])
            lines.append(f"have t{j} := {prod([genfacts[g_] for g_ in t[2]] + [f'hkp{kn}'])}"); used.append(f"t{j}")
        elif kind == "eq":
            # cert_k equality term: t = ["eq", i, monomial index, coef]; monomials in the nonzero z's up to D
            import itertools as _it
            zs = [Zs[i] for i in range(2) if pat[i] != 0]
            ymon = [sp.Mul(*c) for d_ in range(D_ + 1) for c in _it.combinations_with_replacement(zs, d_)] if zs else [sp.Integer(1)]
            zi = [i for i in range(2) if pat[i] == 0][t[1]]
            mexpr = sp.sympify(t[2], locals={"y0": Zs[0], "y1": Zs[1]}) if isinstance(t[2], str) else ymon[t[2]]
            lines.append(f"have t{j} := mul_eq_zero_of_right {L(mexpr, symmap)} zN{zi}"); used.append(f"t{j}")
        elif kind == "eq":
            import itertools as _it
            zs = [Zs[i] for i in range(2) if pat[i] != 0]
            ymon = [sp.Mul(*c) for d_ in range(D_ + 1) for c in _it.combinations_with_replacement(zs, d_)] if zs else [sp.Integer(1)]
            zi = [i for i in range(2) if pat[i] == 0][t[1]]
            mexpr = sp.sympify(t[2], locals={"y0": Zs[0], "y1": Zs[1]}) if isinstance(t[2], str) else ymon[t[2]]
            lines.append(f"have t{j} := mul_eq_zero_of_right {L(mexpr, symmap)} zN{zi}"); used.append(f"t{j}")
        elif kind == "eqN":
            zi = [i for i in range(2) if pat[i] == 0][t[1]]
            lines.append(f"have t{j} := mul_eq_zero_of_right {L(sp.sympify(t[2], locals=loc), symmap)} zN{zi}"); used.append(f"t{j}")
        elif kind == "eqg":
            if method == "flux": q, vname, mstr = Q[0], t[1], t[2]
            else: q, vname, mstr = t[1], t[2], t[3]
            v = sp.Symbol(vname, positive=True) if vname.startswith("k") else sp.Symbol(vname)
            m = sp.sympify(mstr, locals=loc) * v
            lines.append(f"have t{j} := mul_eq_zero_of_right {L(m, symmap)} {hgnames[q]}"); used.append(f"t{j}")
    if zq:
        for j, t in enumerate(terms):
            if t[0] in ("row", "eqN"):
                m = sp.Mul(*[gens_[g_] for g_ in t[2]]) if t[0] == "row" else sp.sympify(t[2], locals=loc)
                for q in zq:
                    lines.append(f"have c{j}_{q} := mul_eq_zero_of_right {L(m * sp.Symbol(f'k{q}', positive=True), symmap)} {hgnames[q]}"); used.append(f"c{j}_{q}")
    lines.append(f"linarith [{', '.join(used)}]")
    return lines

def lean_network(net, certs, A, B):
    nid = net["id"]; R = C.directed(net); r = len(R)
    S = [[B[q][i] - A[q][i] for q in range(r)] for i in range(2)]
    Kx = [sp.Symbol(f"K{q}") * sp.Symbol("X0") ** A[q][0] * sp.Symbol("X1") ** A[q][1] for q in range(r)]   # kp_r in Lean terms
    kp = {sp.Symbol(f"k{q}", positive=True): Kx[q] for q in range(r)}
    lit = lambda M: "![" + ", ".join("![" + ", ".join(map(str, row)) + "]" for row in M) + "]"
    AL, BL = lit(A), lit(B)
    hyps = (f"(k : Fin {r} → ℝ) (u d x y : Fin 2 → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) "
            f"(hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, field ({AL} : Fin {r} → Fin 2 → ℕ) {BL} k u d x i = 0) "
            f"(hfy : ∀ i, field ({AL} : Fin {r} → Fin 2 → ℕ) {BL} k u d y i = 0)")
    args = "k u d x y hk hu hd hx hy hfx hfy"; sargs = "k u d y x hk hu hd hy hx hfy hfx"
    out = []
    names = {(-1, -1): "mm", (-1, 0): "m0", (-1, 1): "mp", (0, -1): "zm"}
    # explicit field polynomials, in variables x, y (Lean strings)
    def fpoly(i, v):
        t = f"u {i} - d {i} * {v} {i}"
        for q in range(r):
            c = S[i][q]
            if c: t += f" + ({c}) * k {q} * {v} 0 ^ {A[q][0]} * {v} 1 ^ {A[q][1]}"
        return t
    for pat, nm in names.items():
        cert = certs[str(pat)]
        rel = lambda i: ("<" if pat[i] < 0 else "=") if pat[i] <= 0 else ">"
        hcase = " ".join(f"(h{i} : y {i} {'<' if pat[i] < 0 else '='} x {i})" if pat[i] <= 0 else f"(h{i} : x {i} < y {i})" for i in range(2))
        b = [f"set_option maxHeartbeats 20000000 in", f"theorem case_{nid}_{nm} {hyps} {hcase} : False := by"]
        b.append("  have := hk 0; have := hx 0; have := hx 1; have := hy 0; have := hy 1")
        for i in range(2):
            b.append(f"  have Ex{i} : {fpoly(i, 'x')} = 0 := by have h := hfx {i}; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith")
            b.append(f"  have Ey{i} : {fpoly(i, 'y')} = 0 := by have h := hfy {i}; simp [field, mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linarith")
        zval = {}
        def contains(eqi, j):
            return eqi == j or any(S[eqi][q] != 0 and A[q][j] > 0 for q in range(r))
        for i in range(2):
            tgt = [f"Ey{e}" for e in range(2) if contains(e, i)]
            if pat[i] == 0:
                if tgt: b.append(f"  rw [h{i}] at {' '.join(tgt)}")
                zval[i] = sp.Integer(1)
            else:
                b.append(f"  obtain ⟨z{i}, hz{i}⟩ : ∃ z, y {i} = z * x {i} := ⟨y {i} / x {i}, by field_simp⟩")
                b.append(f"  rw [hz{i}] at {' '.join(tgt + [f'h{i}'])}")
                b.append(f"  have hzp{i} : 0 < z{i} := by by_contra hc; push_neg at hc; nlinarith [hy {i}, hx {i}, hz{i}]")
                sgn = "1 - z{0}".format(i) if pat[i] < 0 else "z{0} - 1".format(i)
                b.append(f"  have hs{i} : 0 < {pat[i]} * (z{i} - 1) := by nlinarith [hx {i}]")
        # z-expressions
        zz = [Zs[i] if pat[i] != 0 else sp.Integer(1) for i in range(2)]
        mono = lambda a: zz[0] ** a[0] * zz[1] ** a[1]
        Nexp = [sum(S[i][q] * sp.Symbol(f"k{q}", positive=True) * (mono(A[q]) - 1) for q in range(r)) for i in range(2)]
        Uexp = [sum(S[i][q] * sp.Symbol(f"k{q}", positive=True) * (mono(A[q]) - zz[i]) for q in range(r)) for i in range(2)]
        for q in range(r):
            b.append(f"  have hkp{q} : 0 < {L(sp.Symbol(f'k{q}', positive=True), kp)} := by have := hk {q}; positivity")
        for i in range(2):
            if pat[i] != 0:
                b.append(f"  have eN{i} : {L(Nexp[i], kp)} = d {i} * x {i} * (z{i} - 1) := by linear_combination Ey{i} - Ex{i}")
                b.append(f"  have eU{i} : {L(Uexp[i], kp)} = u {i} * (z{i} - 1) := by linear_combination Ey{i} - z{i} * Ex{i}")
                b.append(f"  have hN{i} : 0 < {pat[i]} * {L(Nexp[i], kp)} := by rw [eN{i}]; have := mul_pos (mul_pos (hd {i}) (hx {i})) hs{i}; linarith")
                b.append(f"  have hU{i} : 0 < {pat[i]} * {L(Uexp[i], kp)} := by rw [eU{i}]; have := mul_pos (hu {i}) hs{i}; linarith")
            else:
                b.append(f"  have zN{i} : {L(Nexp[i], kp)} = 0 := by linear_combination Ey{i} - Ex{i}")
        rowfacts = [f for i in range(2) if pat[i] != 0 for f in (f"hN{i}", f"hU{i}")]
        genfacts = [f for i in range(2) if pat[i] != 0 for f in (f"hzp{i}", f"hs{i}")]
        zerof = [f"zN{i}" for i in range(2) if pat[i] == 0]
        def prod(facts):
            if not facts: return None
            t = facts[0]
            for f in facts[1:]: t = f"(mul_pos {t} {f})"
            return t
        def block(cert, rowfacts, genfacts, extra_tactics, g=None, s=0, q=None):
            lines = list(extra_tactics); used = []
            for j, t in enumerate(cert["terms"]):
                kind, coef = t[0], t[-1]
                if kind == "row":
                    pf = prod([genfacts[g_] for g_ in t[2]] + [rowfacts[t[1]]])
                    lines.append(f"  have t{j} := {pf}"); used.append(f"t{j}")
                elif kind == "k":
                    pf = prod([genfacts[g_] for g_ in t[2]] + [f"hkp{t[1]}" if isinstance(t[1], int) else f"hkp{t[1][1:]}"])
                    lines.append(f"  have t{j} := {pf}"); used.append(f"t{j}")
                elif kind == "eqN":
                    zi = [i for i in range(2) if pat[i] == 0][t[1]]
                    lines.append(f"  have t{j} := mul_eq_zero_of_right {L(sp.sympify(t[2], locals={'y0': Zs[0], 'y1': Zs[1]}), kp)} zN{zi}"); used.append(f"t{j}")
                elif kind == "eqg":
                    v = sp.Symbol(t[1], positive=True) if t[1] != "phi" else sp.Symbol("phi")
                    m = sp.sympify(t[2], locals={'y0': Zs[0], 'y1': Zs[1]}) * v
                    lines.append(f"  have t{j} := mul_eq_zero_of_right {L(m, kp_flux)} hg"); used.append(f"t{j}")
            if s == 0 and g is not None:
                # rows were used with psi := phi z^b; corrections m * kp_q * g = 0 for every row multiplier
                for j, t in enumerate(cert["terms"]):
                    if t[0] in ("row", "eqN"):
                        m = sp.Mul(*[gens_[g_] for g_ in t[2]]) if t[0] == "row" else sp.sympify(t[2], locals={'y0': Zs[0], 'y1': Zs[1]})
                        lines.append(f"  have c{j} := mul_eq_zero_of_right {L(m * sp.Symbol(f'k{q}', positive=True), kp)} hg"); used.append(f"c{j}")
            lines.append(f"  linarith [{', '.join(used)}]")
            return lines
        if cert.get("method") not in ("flux", "fluxm", "split"):
            gens_ = CK.case(net, pat)[4]
            b += ["  " + l for l in block_generic(cert["terms"], rowfacts, genfacts, kp, [], {}, pat, gens_, None, D_=cert["D"])]
        else:
            Hs = []
            if cert["method"] == "flux":
                Q = [cert["pair"]]; subs = {(sc["gsign"],): sc for sc in cert["subcases"]}
            elif cert["method"] == "fluxm":
                Q = cert["Q"]; subs = {tuple(sc["S"]): sc for sc in cert["subcases"]}
            else:
                Q = cert["Q"]; Hs = [sp.sympify(h, locals={"y0": Zs[0], "y1": Zs[1]}) for h in cert["H"]]
                subs = {tuple(sc["S"]) + tuple(sc["HS"]): sc for sc in cert["subcases"]}
            gL = {}
            symmap = dict(kp)
            for q in Q:
                a_, b_ = A[q], B[q]
                gL[q] = L(mono(a_) - mono(b_), kp)
                phi = Kx[q] - Kx[q + 1]; psi = Kx[q] * mono(a_) - Kx[q + 1] * mono(b_)
                for nm in (f"phi{q}", "phi") if cert["method"] == "flux" else (f"phi{q}",):
                    symmap[sp.Symbol(nm)] = phi
                for nm in (f"psi{q}", "psi") if cert["method"] == "flux" else (f"psi{q}",):
                    symmap[sp.Symbol(nm)] = psi
            hL = [L(h, kp) for h in Hs]
            splits = [f"rcases lt_trichotomy {gL[q]} 0 with hg{q} | hg{q} | hg{q}" for q in Q] + [f"rcases lt_trichotomy {hL[t]} 0 with hh{t} | hh{t} | hh{t}" for t in range(len(Hs))]
            b.append("  " + " <;> ".join(splits))
            import itertools as it
            for SS in it.product((-1, 0, 1), repeat=len(Q) + len(Hs)):
                S_, HS_ = SS[:len(Q)], SS[len(Q):]
                sc = subs[SS]
                if cert["method"] == "flux": gens_ = CF.build(net, pat, Q[0], S_[0])[5]
                elif cert["method"] == "fluxm": gens_ = CM.build(net, pat, Q, S_)[5]
                else: gens_ = CM.build(net, pat, Q, S_, Hs, HS_)[5]
                gf = list(genfacts); rf = list(rowfacts); pre = []
                for q, s_ in zip(Q, S_):
                    if s_ != 0:
                        pre.append(f"have hgs{q} : 0 < {s_} * {gL[q]} := by linarith")
                        gf.append(f"hgs{q}")
                for q, s_ in zip(Q, S_):
                    if s_ != 0:
                        pre.append(f"have hP{q}a := mul_pos hkp{q} hgs{q}")
                        pre.append(f"have hP{q}b := mul_pos hkp{q + 1} hgs{q}")
                        rf += [f"hP{q}a", f"hP{q}b"]
                for t, hs_ in enumerate(HS_):
                    if hs_ != 0:
                        pre.append(f"have hhs{t} : 0 < {hs_} * {hL[t]} := by linarith")
                        gf.append(f"hhs{t}")
                zq = [q for q, s_ in zip(Q, S_) if s_ == 0]
                hgn = {q: f"hg{q}" for q in zq}
                hgn.update({f"h{t}": f"hh{t}" for t, hs_ in enumerate(HS_) if hs_ == 0})
                lines = block_generic(sc["terms"], rf, gf, symmap, pre, hgn, pat, gens_, zq, method=cert["method"], Q=Q)
                b.append("  · " + "\n    ".join(l.strip() for l in lines))
        out.append("\n".join(b))
    # main theorem
    m = [f"theorem atmostone_{nid} {hyps} : x = y := by",
         "  rcases lt_trichotomy (y 0) (x 0) with h0 | h0 | h0 <;> rcases lt_trichotomy (y 1) (x 1) with h1 | h1 | h1",
         f"  · exact (case_{nid}_mm {args} h0 h1).elim",
         f"  · exact (case_{nid}_m0 {args} h0 h1).elim",
         f"  · exact (case_{nid}_mp {args} h0 h1).elim",
         f"  · exact (case_{nid}_zm {args} h0 h1).elim",
         "  · funext i; fin_cases i <;> simp [h0, h1]",
         f"  · exact (case_{nid}_zm {sargs} h0.symm h1).elim",
         f"  · exact (case_{nid}_mp {sargs} h0 h1).elim",
         f"  · exact (case_{nid}_m0 {sargs} h0 h1.symm).elim",
         f"  · exact (case_{nid}_mm {sargs} h0 h1).elim"]
    out.append("\n".join(m))
    return "\n\n".join(out)

if __name__ == "__main__":
    certs = json.load(open("catalog/classification_r3_n2_certk.json"))
    nets = {str(e["id"]): e for e in json.load(open("catalog/classification_r3_n2.json"))}
    ids = sys.argv[2:] or list(certs)
    body = []; skipped = []
    for i in ids:
        if any(c is None for c in certs[i].values()): skipped.append(i); continue
        net = nets[i]; R = C.directed(net)
        A = [C.counts(a, 2) for a, b in R]; B = [C.counts(b, 2) for a, b in R]
        body.append(lean_network(net, certs[i], A, B))
    head = ["import CSTR.Injective", "", "/-!", "# At most one positive steady state: two-species three-reaction networks", "",
            "Certificates of infeasibility found by linear programming and checked here by the kernel", "(scripts/lean_certs2.py). No SMT solver is trusted.", "-/", "",
            "namespace CSTR.Cert2", "", "open CSTR.Inj", ""]
    open(sys.argv[1], "w").write("\n".join(head) + "\n\n".join(body) + "\n\nend CSTR.Cert2\n")
    print("networks", len(body), "skipped", skipped)
