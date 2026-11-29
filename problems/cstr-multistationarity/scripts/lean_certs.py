"""Lean proofs of 'at most one positive steady state' for networks on n species from the exact
certificates (cert_k / cert_flux / cert_fluxm / split). Generic in n; light imports (CSTR.Field).

Statement: for all positive k, u, d and positive x, y with field x = 0 and field y = 0, x = y.
Proof: case split on the sign of each y_i - x_i; cases whose first nonzero sign is + are the
representative case of the opposite pattern with x and y swapped. In a representative case
(y_i = z_i x_i, kp_r = k_r x^a_r) the rows p_i N_i, p_i U_i > 0 follow from the equations by
linear_combination; each certificate term is built with mul_pos (positive) or
mul_eq_zero_of_right (zero); the final step is one linear_combination with the exact rational
coefficients, all of them recomputed and checked here by exact polynomial arithmetic first."""
import itertools, json, sys
import sympy as sp
sys.path.insert(0, "scripts")
import classify as C
import cert_k as CK, cert_flux as CF, cert_fluxm as CM
from z3_split import patterns

def setup(net):
    n = net["n"]; R = C.directed(net); r = len(R)
    A = [C.counts(a, n) for a, b in R]; B = [C.counts(b, n) for a, b in R]
    S = [[B[q][i] - A[q][i] for q in range(r)] for i in range(n)]
    return n, R, r, A, B, S

def gen(net, certs, nid):
    n, R, r, A, B, S = setup(net)
    Zs = sp.symbols(f"y0:{n}", positive=True)              # certificate's variables (= z)
    zl = sp.symbols(f"z0:{n}")                             # Lean z's
    xl = sp.symbols(f"X0:{n}"); kl = sp.symbols(f"K0:{r}")
    kpL = [kl[q] * sp.Mul(*[xl[j] ** A[q][j] for j in range(n)]) for q in range(r)]
    loc = {str(Zs[i]): Zs[i] for i in range(n)}
    def lean(e):
        s = sp.sstr(sp.expand(e)).replace("**", "^")
        for q in range(r - 1, -1, -1): s = s.replace(f"K{q}", f"k {q}")
        for i in range(n - 1, -1, -1): s = s.replace(f"X{i}", f"x {i}")
        return "((" + s + ") : ℝ)"
    def frac(c):
        c = sp.Rational(c); return f"({c.p}/{c.q} : ℝ)" if c.q != 1 else f"({c.p} : ℝ)"
    lit = lambda M: "![" + ", ".join("![" + ", ".join(map(str, row)) + "]" for row in M) + "]"
    AL, BL = lit(A), lit(B)
    fld = lambda v, i: f"CSTR.F.field ({AL} : Fin {r} → Fin {n} → ℕ) {BL} k u d {v} {i}"
    hyps = (f"(k : Fin {r} → ℝ) (u d x y : Fin {n} → ℝ) (hk : ∀ q, 0 < k q) (hu : ∀ i, 0 < u i) (hd : ∀ i, 0 < d i) "
            f"(hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hfx : ∀ i, {fld('x', 'i')} = 0) (hfy : ∀ i, {fld('y', 'i')} = 0)")
    def fpoly(i, v):
        t = f"u {i} - d {i} * {v} {i}"
        for q in range(r):
            if S[i][q]: t += f" + ({S[i][q]}) * k {q}" + "".join(f" * {v} {j} ^ {A[q][j]}" for j in range(n))
        return t
    def contains(e, j): return e == j or any(S[e][q] != 0 and A[q][j] > 0 for q in range(r))
    reps = list(patterns(n)); names = {p: "c" + "".join({-1: "m", 0: "z", 1: "p"}[s] for s in p) for p in reps}
    out = []
    for pat in reps:
        cert = certs[str(pat)]
        b = ["set_option maxHeartbeats 40000000 in", "set_option maxRecDepth 200000 in",
             f"theorem case_{nid}_{names[pat]} {hyps} " + " ".join(
                 (f"(h{i} : y {i} < x {i})" if pat[i] < 0 else f"(h{i} : y {i} = x {i})" if pat[i] == 0 else f"(h{i} : x {i} < y {i})") for i in range(n)) + " : False := by"]
        b.append("  have := hk 0; " + "; ".join(f"have := hx {i}; have := hy {i}" for i in range(n)))
        for i in range(n):
            for v, H in (("x", "hfx"), ("y", "hfy")):
                b.append(f"  have E{v}{i} : {fpoly(i, v)} = 0 := by have h := {H} {i}; simp [CSTR.F.field, CSTR.F.mono, Fin.sum_univ_succ, Fin.prod_univ_succ] at h; linear_combination h")
        for i in range(n):
            tgt = [f"Ey{e}" for e in range(n) if contains(e, i)]
            if pat[i] == 0:
                if tgt: b.append(f"  rw [h{i}] at {' '.join(tgt)}")
            else:
                b.append(f"  obtain ⟨z{i}, hz{i}, hzp{i}⟩ : ∃ z, y {i} = z * x {i} ∧ 0 < z := ⟨y {i} / x {i}, by field_simp, div_pos (hy {i}) (hx {i})⟩")
                b.append(f"  rw [hz{i}] at {' '.join(tgt + [f'h{i}'])}")
                if pat[i] < 0:
                    b.append(f"  have hs{i} : 0 < {pat[i]} * (z{i} - 1) := by have := lt_of_mul_lt_mul_right (show z{i} * x {i} < 1 * x {i} by linarith) (le_of_lt (hx {i})); linarith")
                else:
                    b.append(f"  have hs{i} : 0 < {pat[i]} * (z{i} - 1) := by have := lt_of_mul_lt_mul_right (show 1 * x {i} < z{i} * x {i} by linarith) (le_of_lt (hx {i})); linarith")
        zz = [zl[i] if pat[i] != 0 else sp.Integer(1) for i in range(n)]
        mono = lambda a: sp.Mul(*[zz[j] ** a[j] for j in range(n)])
        N = [sum(S[i][q] * kpL[q] * (mono(A[q]) - 1) for q in range(r)) for i in range(n)]
        U = [sum(S[i][q] * kpL[q] * (mono(A[q]) - zz[i]) for q in range(r)) for i in range(n)]
        for q in range(r): b.append(f"  have hkp{q} : 0 < {lean(kpL[q])} := by have := hk {q}; positivity")
        posval = {}   # fact name -> polynomial (Lean variables)
        for q in range(r): posval[f"hkp{q}"] = kpL[q]
        for i in range(n):
            if pat[i] != 0:
                b.append(f"  have eN{i} : {lean(N[i])} = d {i} * x {i} * (z{i} - 1) := by linear_combination Ey{i} - Ex{i}")
                b.append(f"  have eU{i} : {lean(U[i])} = u {i} * (z{i} - 1) := by linear_combination Ey{i} - z{i} * Ex{i}")
                b.append(f"  have hN{i} : 0 < {lean(pat[i] * N[i])} := by have := mul_pos (mul_pos (hd {i}) (hx {i})) hs{i}; linear_combination this + ({-pat[i]} : ℝ) * eN{i}")
                b.append(f"  have hU{i} : 0 < {lean(pat[i] * U[i])} := by have := mul_pos (hu {i}) hs{i}; linear_combination this + ({-pat[i]} : ℝ) * eU{i}")
                posval[f"hN{i}"] = pat[i] * N[i]; posval[f"hU{i}"] = pat[i] * U[i]
                posval[f"hzp{i}"] = zl[i]; posval[f"hs{i}"] = pat[i] * (zl[i] - 1)
            else:
                b.append(f"  have zN{i} : {lean(N[i])} = 0 := by linear_combination Ey{i} - Ex{i}")
        rowf = [f for i in range(n) if pat[i] != 0 for f in (f"hN{i}", f"hU{i}")]
        genf = [f for i in range(n) if pat[i] != 0 for f in (f"hzp{i}", f"hs{i}")]
        tosub = {Zs[i]: zz[i] for i in range(n)}
        def zpoly(e): return sp.expand(sp.sympify(e, locals=loc).subs(tosub))
        def finish(terms, rf, gf, zero_avail, extra_pos, pre):
            """terms: certificate terms; returns tactic lines. zero_avail: list of (name, proof, poly)."""
            lines = list(pre); pos = []   # (name, coef, poly)
            for j, t in enumerate(terms):
                kind, coef = t[0], sp.Rational(t[-1])
                if kind in ("row", "k"):
                    facts = [gf[g_] for g_ in t[2]] + ([rf[t[1]]] if kind == "row" else [f"hkp{t[1] if isinstance(t[1], int) else int(str(t[1])[1:])}"])
                    if len(t) == 5: facts += [f"hkp{s_}" for s_ in t[3]]   # cert_kk: extra rate-constant factors
                    if any(f in NONNEG for f in facts):   # cert_kk2 chains: some factors are only >= 0
                        le = lambda f: f if f in NONNEG else f"(le_of_lt {f})"
                        pf = le(facts[0])
                        for f in facts[1:]: pf = f"(mul_nonneg {pf} {le(f)})"
                    else:
                        pf = facts[0]
                        for f in facts[1:]: pf = f"(mul_pos {pf} {f})"
                    lines.append(f"have t{j} := {pf}")
                    pos.append((f"t{j}", coef, sp.expand(sp.Mul(*[allpos[f] for f in facts]))))
            # zero facts: solve for their coefficients exactly
            total = sp.expand(sum(c * p for _, c, p in pos))
            Fz = [(nm, pf, sp.expand(poly)) for nm, pf, poly in zero_avail]
            lam = sp.symbols(f"l0:{len(Fz)}") if Fz else []
            expr = sp.expand(total + sum(l * f for l, (_, _, f) in zip(lam, Fz)))
            vars_ = sorted(expr.free_symbols - set(lam), key=str)
            if lam and sp.expand(expr.subs({l: 0 for l in lam})) == 0 and sp.expand(total) == 0:
                lam_zero = True
            else:
                lam_zero = False
            if lam and lam_zero:
                sol = {l: 0 for l in lam}
            elif lam:
                eqs = sp.Poly(expr, *vars_).coeffs() if vars_ else [expr]
                sol = sp.solve(eqs, lam, dict=True)
                if not sol:
                    if __import__("os").environ.get("DBG"): print("RESIDUAL", sp.factor(total), "| zero facts:", [str(f) for _, _, f in Fz][:6])
                    raise ValueError("no zero-fact combination")
                sol = {l: sp.sympify(sol[0].get(l, 0)).subs({l2: 0 for l2 in lam}) for l in lam}
            else:
                if expr != 0: raise ValueError("certificate does not close")
                sol = {}
            check = sp.expand(total + sum(sol[l] * f for l, (_, _, f) in zip(lam, Fz)))
            assert check == 0, "identity check failed"
            used = []
            for l, (nm, pf, f) in zip(lam, Fz):
                if sol[l] != 0:
                    lines.append(f"have {nm} := {pf}"); used.append((nm, -sol[l]))
            comb = " + ".join([f"{frac(c)} * {nm}" for nm, c, _ in pos] + [f"{frac(c)} * {nm}" for nm, c in used])
            lines.append(f"have key : (0:ℝ) < 0 := by linear_combination {comb}")
            lines.append("exact absurd key (lt_irrefl 0)")
            return lines
        allpos = dict(posval); NONNEG = set(); pre_lemmas = []
        method = cert.get("method")
        zero_base = []
        if method == "kkchain":
            # Each cell is a separate lemma over plain reals (z's and abstract rate constants K q):
            # the polynomials stay small and Lean checks one cell at a time.
            nzi = [i for i in range(n) if pat[i] != 0]
            pl = lambda e: "((" + sp.sstr(sp.expand(e)).replace("**", "^") + ") : ℝ)"
            NK = [sum(S[i][q] * kl[q] * (mono(A[q]) - 1) for q in range(r)) for i in range(n)]
            UK = [sum(S[i][q] * kl[q] * (mono(A[q]) - zz[i]) for q in range(r)) for i in range(n)]
            lpos = {f"hkp{q}": kl[q] for q in range(r)}
            lhyp = [f"(hkp{q} : 0 < K{q})" for q in range(r)]
            for i in nzi:
                lpos.update({f"hzp{i}": zl[i], f"hs{i}": pat[i] * (zl[i] - 1), f"hN{i}": pat[i] * NK[i], f"hU{i}": pat[i] * UK[i]})
                lhyp += [f"(hzp{i} : 0 < z{i})", f"(hs{i} : 0 < {pat[i]} * (z{i} - 1))", f"(hN{i} : 0 < {pl(pat[i] * NK[i])})", f"(hU{i} : 0 < {pl(pat[i] * UK[i])})"]
            binders = "(" + " ".join(f"z{i}" for i in nzi) + " " + " ".join(f"K{q}" for q in range(r)) + " : ℝ)"
            callargs = " ".join(f"z{i}" for i in nzi) + " " + " ".join(f"{lean(kpL[q])}" for q in range(r)) + " " + " ".join(f"hkp{q}" for q in range(r))
            for i in nzi: callargs += f" hzp{i} hs{i} (by linear_combination hN{i}) (by linear_combination hU{i})"
            lcall = " ".join(f"z{i}" for i in nzi) + " " + " ".join(f"K{q}" for q in range(r)) + " " + " ".join(f"hkp{q}" for q in range(r))
            for i in nzi: lcall += f" hzp{i} hs{i} hN{i} hU{i}"
            lines_all, ng = [], []
            saved = dict(allpos)
            for c_i, cell in enumerate(cert["cells"]):
                last = c_i == len(cert["cells"]) - 1
                gfc = list(genf); extra_h, extra_a = [], ""
                cellpos = dict(lpos)
                if not last:
                    h = zpoly(cell["HG"][0])
                    gfc.append(f"hc{c_i}"); cellpos[f"hc{c_i}"] = h; extra_h.append(f"(hc{c_i} : 0 < {lean(h)})"); extra_a += f" hc{c_i}"
                for t_, g in enumerate(ng):
                    gfc.append(f"hn{t_}"); cellpos[f"hn{t_}"] = g; extra_h.append(f"(hn{t_} : 0 ≤ {lean(g)})"); extra_a += f" hn{t_}"
                    NONNEG.add(f"hn{t_}")
                allpos.clear(); allpos.update(cellpos)
                body = finish(cell["cert"]["terms"], rowf, gfc, [], None, [])
                lem = f"cell_{nid}_{names[pat]}_{c_i}"
                pre_lemmas.append("set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 200000 in\n" +
                                  f"theorem {lem} {binders} " + " ".join(lhyp + extra_h) + " : False := by\n" + "\n".join("  " + l for l in body))
                ind = "  " * c_i
                call = f"exact {lem} {lcall}{extra_a}"
                if not last:
                    lines_all.append(ind + f"  rcases lt_or_ge 0 {lean(h)} with hc{c_i} | hc{c_i}")
                    lines_all.append(ind + "  · " + call)
                    lines_all.append(ind + f"  · have hn{c_i} : 0 ≤ {lean(-h)} := by linarith")
                    ng.append(-h)
                else:
                    lines_all.append(ind + "  " + call)
            # the chain itself is a lemma over plain reals too; the case converts each row once
            chain = f"chain_{nid}_{names[pat]}"
            pre_lemmas.append("set_option maxHeartbeats 40000000 in\nset_option maxRecDepth 200000 in\n" +
                              f"theorem {chain} {binders} " + " ".join(lhyp) + " : False := by\n" + "\n".join(lines_all))
            lines_all = [f"  exact {chain} {callargs}"]
            allpos.clear(); allpos.update(saved)
            b += lines_all
        elif method is None or method == "kk":
            terms = cert["terms"]
            zav = []
            ymon_terms = [t for t in terms if t[0] == "eq"]
            for t in ymon_terms:
                zi = [i for i in range(n) if pat[i] == 0][t[1]]
                m = zpoly(t[2]) if isinstance(t[2], str) else None
                zav.append((f"q{len(zav)}", f"mul_eq_zero_of_right {lean(m)} zN{zi}", m * N[zi]))
            b += ["  " + l for l in finish(terms, rowf, genf, zav, None, [])]
        else:
            if method == "flux": Q = [cert["pair"]]; subs = {(sc["gsign"],): sc for sc in cert["subcases"]}; Hs = []
            elif method == "fluxm": Q = cert["Q"]; subs = {tuple(sc["S"]): sc for sc in cert["subcases"]}; Hs = []
            elif method == "tree": Q = cert["Q"]; Hs = []
            else:
                Q = cert["Q"]; Hs = [zpoly(h) for h in cert["H"]]
                subs = {tuple(sc["S"]) + tuple(sc["HS"]): sc for sc in cert["subcases"]}
            g = {q: sp.expand(mono(A[q]) - mono(B[q])) for q in Q}
            phi = {q: kpL[q] - kpL[q + 1] for q in Q}
            psi = {q: kpL[q] * mono(A[q]) - kpL[q + 1] * mono(B[q]) for q in Q}
            def cell(S_, HS_, Hs, Hstr, sc):
                if method == "flux": built = CF.build(net, pat, Q[0], S_[0])
                elif method == "fluxm": built = CM.build(net, pat, Q, S_)
                else: built = CM.build(net, pat, Q, S_, [sp.sympify(h, locals=loc) for h in Hstr], HS_)
                rows_c = built[3]; nposrows = len(rowf)
                rf = list(rowf); gf = list(genf); pre = []
                allpos.clear(); allpos.update(posval)
                for q, s_ in zip(Q, S_):
                    if s_ != 0:
                        pre.append(f"have hgs{q} : 0 < {lean(s_ * g[q])} := by linear_combination ({-s_} : ℝ) * hg{q}" if False else f"have hgs{q} : 0 < {lean(s_ * g[q])} := by linarith"); gf.append(f"hgs{q}"); allpos[f"hgs{q}"] = s_ * g[q]
                for t, hs_ in enumerate(HS_):
                    if hs_ != 0:
                        pre.append(f"have hhs{t} : 0 < {lean(hs_ * Hs[t])} := by linarith"); gf.append(f"hhs{t}"); allpos[f"hhs{t}"] = hs_ * Hs[t]
                for q, s_ in zip(Q, S_):
                    if s_ != 0:
                        pre.append(f"have hP{q}a := mul_pos hkp{q} hgs{q}"); pre.append(f"have hP{q}b := mul_pos hkp{q + 1} hgs{q}")
                        rf += [f"hP{q}a", f"hP{q}b"]; allpos[f"hP{q}a"] = kpL[q] * s_ * g[q]; allpos[f"hP{q}b"] = kpL[q + 1] * s_ * g[q]
                # zero facts available: multiples of zN (zero coords), and of g_q = 0 / h_t = 0
                zav = []
                zq = [q for q, s_ in zip(Q, S_) if s_ == 0]; zh = [t for t, hs_ in enumerate(HS_) if hs_ == 0]
                mons = set()
                for t in sc["terms"]:
                    if t[0] in ("row", "k"):
                        mons.add(sp.expand(sp.Mul(*[allpos[gf[g_]] for g_ in t[2]])))
                    elif t[0] in ("eqN", "eq"):
                        mons.add(zpoly(t[2]) if isinstance(t[2], str) else sp.Integer(1))
                    elif t[0] == "eqg":
                        mons.add(zpoly(t[3] if method != "flux" else t[2]))
                linv = [kpL[q] for q in range(r)]
                for zi in [i for i in range(n) if pat[i] == 0]:
                    for m in mons:
                        zav.append((f"q{len(zav)}", f"mul_eq_zero_of_right {lean(m)} zN{zi}", m * N[zi]))
                for q in zq:
                    for m in mons:
                        for v in linv:
                            zav.append((f"q{len(zav)}", f"mul_eq_zero_of_right {lean(m * v)} hg{q}", m * v * g[q]))
                for t_ in zh:
                    for m in mons:
                        for v in linv:
                            zav.append((f"q{len(zav)}", f"mul_eq_zero_of_right {lean(m * v)} hh{t_}", m * v * Hs[t_]))
                # exact free terms of the certificate (variable values: kp, phi, psi)
                def val(vn):
                    vn = str(vn)
                    if vn.startswith("k"): return kpL[int(vn[1:])]
                    if vn.startswith("phi"): return phi[int(vn[3:]) if vn[3:] else Q[0]]
                    if vn.startswith("psi"): return psi[int(vn[3:]) if vn[3:] else Q[0]]
                    raise ValueError(vn)
                for t in sc["terms"]:
                    if t[0] == "eqg":
                        if method == "flux": key, vn, ms = Q[0], t[1], t[2]
                        else: key, vn, ms = t[1], t[2], t[3]
                        mm = zpoly(ms) * val(vn)
                        if isinstance(key, str) and key.startswith("h"):
                            tt = int(key[1:]); zav.append((f"q{len(zav)}", f"mul_eq_zero_of_right {lean(mm)} hh{tt}", mm * Hs[tt]))
                        else:
                            zav.append((f"q{len(zav)}", f"mul_eq_zero_of_right {lean(mm)} hg{key}", mm * g[key]))
                return finish(sc["terms"], rf, gf, zav, None, pre)
            def bullet(lines): return ["· " + lines[0]] + ["  " + l for l in lines[1:]]
            def emit(node, S_, Hstr, HS_):
                if "leaf" in node: return cell(S_, tuple(HS_), [zpoly(h) for h in Hstr], list(Hstr), node["leaf"])
                t = len(Hstr); h = node["split"]
                out_ = [f"rcases lt_trichotomy {lean(zpoly(h))} 0 with hh{t} | hh{t} | hh{t}"]
                for s in (-1, 0, 1): out_ += bullet(emit(node["subs"][str(s)], S_, Hstr + [h], HS_ + [s]))
                return out_
            if method == "tree":
                if Q: b.append("  " + " <;> ".join(f"rcases lt_trichotomy {lean(g[q])} 0 with hg{q} | hg{q} | hg{q}" for q in Q))
                for S_ in itertools.product((-1, 0, 1), repeat=len(Q)):
                    lines = emit(cert["tree"][str(S_)], S_, [], [])
                    b.append("\n".join("  " + l for l in (bullet(lines) if Q else lines)))
            else:
                splits = [f"rcases lt_trichotomy {lean(g[q])} 0 with hg{q} | hg{q} | hg{q}" for q in Q] + [f"rcases lt_trichotomy {lean(h)} 0 with hh{t} | hh{t} | hh{t}" for t, h in enumerate(Hs)]
                b.append("  " + " <;> ".join(splits))
                for SS in itertools.product((-1, 0, 1), repeat=len(Q) + len(Hs)):
                    S_, HS_ = SS[:len(Q)], SS[len(Q):]
                    lines = cell(S_, HS_, Hs, cert.get("H", []), subs[SS])
                    b.append("  · " + "\n    ".join(lines))
        out.extend(pre_lemmas); out.append("\n".join(b))
    # main theorem
    args = "k u d x y hk hu hd hx hy hfx hfy"; sargs = "k u d y x hk hu hd hy hx hfy hfx"
    m = [f"theorem atmostone_{nid} {hyps} : x = y := by",
         "  " + " <;> ".join(f"rcases lt_trichotomy (y {i}) (x {i}) with h{i} | h{i} | h{i}" for i in range(n))]
    for combo in itertools.product((-1, 0, 1), repeat=n):
        if all(c == 0 for c in combo):
            m.append("  · funext i; fin_cases i <;> simp [" + ", ".join(f"h{i}" for i in range(n)) + "]")
            continue
        first = next(c for c in combo if c != 0)
        if first < 0:
            hs = " ".join(f"h{i}" for i in range(n))
            m.append(f"  · exact (case_{nid}_{names[combo]} {args} {hs}).elim")
        else:
            rep = tuple(-c for c in combo)
            hs = " ".join((f"h{i}.symm" if combo[i] == 0 else f"h{i}") for i in range(n))
            m.append(f"  · exact (case_{nid}_{names[rep]} {sargs} {hs}).elim")
    out.append("\n".join(m))
    return "\n\n".join(out)

if __name__ == "__main__":
    src, cf, dst, ns = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    ids = sys.argv[5:]
    nets = {str(e["id"]): e for e in json.load(open(src))}
    certs = json.load(open(cf))
    body, skipped = [], []
    for i in ids:
        if i not in certs or any(c is None for c in certs[i].values()): skipped.append(i); continue
        body.append(gen(nets[i], certs[i], i))
    head = ["import CSTR.Field", "", "/-!", "# At most one positive steady state, by certificates", "",
            "Generated by scripts/lean_certs.py from exact certificates of infeasibility; no SMT solver", "is trusted. The field is `CSTR.F.field` (= `CSTR.Inj.field`, see `Bridge.lean`).", "-/", "",
            f"namespace {ns}", ""]
    open(dst, "w").write("\n".join(head) + "\n\n".join(body) + f"\n\nend {ns}\n")
    print("networks", len(body), "skipped", skipped)
