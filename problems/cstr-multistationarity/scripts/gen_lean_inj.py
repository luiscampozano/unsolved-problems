"""Write Lean proofs that networks passing the Jacobian criterion have at most one steady state.

For each "injective" network with at most MAXN species, the generated theorem states: for all
positive rate constants, two positive steady states coincide.  The proof applies
CSTR.Inj.injective_of_det_ne_zero; the determinant condition is closed by expanding det M(κ, δ)
into a polynomial whose coefficients all have the same sign (`ring_nf`, then `positivity`).

Usage: python3 gen_lean_inj.py src.json dst.lean Namespace MAXN [ids...]
"""
import json, sys

def vec(y, n):
    v = [0] * n
    for i in y:
        v[i] += 1
    return v

def mat(rows):
    return "![" + ", ".join("![" + ", ".join(map(str, r)) + "]" for r in rows) + "]"

DET = {1: "Matrix.det_unique", 2: "Matrix.det_fin_two", 3: "Matrix.det_fin_three"}

def main(src, dst, ns, maxn, only=None):
    data = json.load(open(src))
    out = ["import CSTR.Injective", "", "/-!", "# At most one steady state: networks that pass the Jacobian criterion", "",
           "Each theorem: for all positive rate constants (reactions, inflows, outflows), two positive",
           "steady states of the fully open CFSTR are equal.", "-/", "", "namespace " + ns, "",
           "open CSTR.Inj", ""]
    count = 0
    for r in data:
        if r["status"] != "injective" or r["n"] > maxn:
            continue
        if only and r["id"] not in only:
            continue
        n = r["n"]
        rx = []
        for a, b in r["reactions"]:
            rx += [(a, b), (b, a)]
        A = [vec(a, n) for a, _ in rx]
        B = [vec(b, n) for _, b in rx]
        rr = len(rx)
        import sympy as sp
        K = sp.symbols(f"k0:{rr}"); D = sp.symbols(f"d0:{n}")
        Ms = sp.Matrix(n, n, lambda i, j: sum(K[q] * (B[q][i] - A[q][i]) * A[q][j] for q in range(rr)) - (D[i] if i == j else 0))
        Q = sp.expand((-Ms).det())
        terms = sp.Poly(Q, *K, *D).terms()
        assert terms and all(c > 0 for _, c in terms), r["id"]
        def lean_expr(e):
            s2 = sp.sstr(e)
            for q in range(rr - 1, -1, -1):
                s2 = s2.replace(f"k{q}", f"κ {q}")
            for q in range(n - 1, -1, -1):
                s2 = s2.replace(f"d{q}", f"δ {q}")
            return s2.replace("**", "^")
        def mono(m, c):
            parts = [str(c)] if c != 1 else []
            for var, e in zip(list(K) + list(D), m):
                if e:
                    v = lean_expr(var)
                    parts.append(f"({v})" + (f" ^ {e}" if e > 1 else ""))
            return " * ".join(parts) if parts else "1"
        Qs = " + ".join(mono(m, c) for m, c in terms)
        ent = [[lean_expr(Ms[i, j]) for j in range(n)] for i in range(n)]
        if n == 1:
            lit = f"!![{ent[0][0]}]"
        elif n >= 4:
            lit = "!![" + "; ".join(", ".join(row) for row in ent) + "]"
        else:
            lit = "!![" + "; ".join(", ".join(row) for row in ent) + "]"
        detlemma = {1: "Matrix.det_unique", 2: "Matrix.det_fin_two_of", 3: "Matrix.det_fin_three", 4: "Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove", 5: "Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove"}.get(n, "Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove")
        sgn = "" if n % 2 == 0 else "-"
        out += [f"theorem det_{r['id']} (κ : Fin {rr} → ℝ) (δ : Fin {n} → ℝ) (hκ : ∀ ρ, 0 < κ ρ) (hδ : ∀ i, 0 < δ i) :",
                f"    (M ({mat(A)} : Fin {rr} → Fin {n} → ℕ) {mat(B)} κ δ).det ≠ 0 := by",
                "  " + " ".join(f"have := hκ {j};" for j in range(rr)) + " " + " ".join(f"have := hδ {j};" for j in range(n)),
                f"  have hM : M ({mat(A)} : Fin {rr} → Fin {n} → ℕ) {mat(B)} κ δ = {lit} := by",
                "    ext i j; fin_cases i <;> fin_cases j <;> simp [M, Fin.sum_univ_succ] <;> ring",
                f"  have hdet : (M ({mat(A)} : Fin {rr} → Fin {n} → ℕ) {mat(B)} κ δ).det = {sgn}({Qs}) := by",
                f"    rw [hM]; simp [{detlemma}]; ring",
                f"  have hQ : 0 < {Qs} := by positivity",
                "  rw [hdet]; intro h0; linarith",
                "",
                f"theorem unique_{r['id']} (k : Fin {rr} → ℝ) (u d : Fin {n} → ℝ) (hk : ∀ ρ, 0 < k ρ) (hd : ∀ i, 0 < d i)",
                f"    (x y : Fin {n} → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)",
                f"    (hxy : field ({mat(A)} : Fin {rr} → Fin {n} → ℕ) {mat(B)} k u d x = field {mat(A)} {mat(B)} k u d y) : x = y :=",
                f"  injective_of_det_ne_zero _ _ (det_{r['id']}) k u d hk hd x y hx hy hxy", ""]
        count += 1
    out.append("end " + ns)
    open(dst, "w").write("\n".join(out) + "\n")
    print("theorems", count)

if __name__ == "__main__":
    only = set(map(int, sys.argv[5:])) or None
    main(sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), only)
