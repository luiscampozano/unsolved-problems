"""Estabilidad EXACTA (aritmética racional) de los testigos L1.3 b (ASM1) y ASM3 b, y del testigo Haldane L1.2.

Los equilibrios testigo son racionales, así que el jacobiano también lo es. Se calcula el polinomio característico
exacto y los menores de Hurwitz exactos:
  * todos > 0  ⇒ todos los autovalores con parte real negativa ⇒ localmente asintóticamente estable;
  * det(J) con el signo de (−1)^n·(algo negativo) ⇒ número impar de autovalores reales positivos ⇒ silla (inestable).
Sin redondeo: es una prueba (salvo la corrección de SymPy al derivar).
"""
import sympy as sp
R = sp.Rational


def classify(f, xs, point, label):
    J = sp.Matrix(f).jacobian(xs).subs(dict(zip(xs, point)))
    J = J.applyfunc(sp.nsimplify)
    n = J.shape[0]
    lam = sp.symbols('lam')
    cp = sp.Poly(J.charpoly(lam).as_expr(), lam)
    a = cp.all_coeffs()                      # [1, a1, ..., an]
    H = sp.zeros(n, n)
    for i in range(n):
        for j in range(n):
            k = 2 * (j + 1) - (i + 1)
            if 0 <= k <= n:
                H[i, j] = a[k]
    minors = [H[:m, :m].det() for m in range(1, n + 1)]
    stable = all(mm > 0 for mm in minors)
    detJ = J.det()
    saddle = (detJ * (-1) ** n) < 0          # producto de autovalores con signo "imposible" para estable
    ev = [complex(e) for e in sp.Poly(cp).nroots()]
    print(f"{label}: Hurwitz {'TODOS > 0 → ESTABLE' if stable else 'no todos > 0'}; "
          f"det(J)·(−1)^n {'< 0 → autovalor real positivo → SILLA' if saddle else '> 0'}; "
          f"autovalores ≈ {[round(e.real, 5) if abs(e.imag) < 1e-12 else (round(e.real, 5), round(e.imag, 5)) for e in ev]}")
    return stable, saddle


# ---------- L1.3 b (ASM1 heterótrofos + muerte–regeneración + hidrólisis), testigo de L13Witness.lean ----------
S, Xs, X = sp.symbols('S Xs X')
muH, KS, b, Y, fP, kh, KX = 6, 20, R(31, 50), R(67, 100), R(2, 25), 3, R(3, 100)
D, d, Sin, Xsin = 4, R(1, 10), 0, R(351986711, 2109250)
mu = muH * S / (KS + S); hyd = kh * Xs * X / (KX * X + Xs)
f13 = [D * (Sin - S) - mu * X / Y + hyd, D * Xsin - d * Xs + (1 - fP) * b * X - hyd, (mu - b - d) * X]
print("== L1.3 b (ASM1)")
classify(f13, [S, Xs, X], [R(30, 11), R(185590, 8437), R(185590, 143)], "  X ≈ 1297,8")
classify(f13, [S, Xs, X], [R(30, 11), R(2512205543203212, 384279406225), R(6699694480, 1182398173)], "  X ≈ 5,67")

# ---------- ASM3 b, testigo de ASM3Witness.lean ----------
S, Xs, Xsto, XH = sp.symbols('S Xs Xsto XH')
kH, KX3, kSTO, KS3, KSTO, muH3, bH, bSTO, YSTO, YH = 3, 1, 5, 2, 1, 2, R(1, 5), R(1, 5), R(85, 100), R(63, 100)
D3, d3, Sin3, Xsin3 = 4, R(1, 10), 0, R(602118653661, 4086004600)
H = kH * Xs * XH / (KX3 * XH + Xs); s = S / (KS3 + S); g = Xsto / (KSTO * XH + Xsto)
f3 = [D3 * (Sin3 - S) + H - kSTO * s * XH, D3 * Xsin3 - d3 * Xs - H,
      YSTO * kSTO * s * XH - muH3 * g * XH / YH - (bSTO + d3) * Xsto, (muH3 * g - bH - d3) * XH]
print("== ASM3 b")
classify(f3, [S, Xs, Xsto, XH], [R(7556, 26567), R(24315867261, 102150115), R(3269360304, 20430023), R(18526375056, 20430023)], "  X_H ≈ 906,8")
classify(f3, [S, Xs, Xsto, XH], [R(7556, 26567), R(90313468529307009, 15359189141285), R(3373488279, 39945875530), R(19116433581, 39945875530)], "  X_H ≈ 0,479")

# ---------- L1.2 Haldane, testigo de L12Haldane.lean ----------
S, X = sp.symbols('S X')
muh = R(124, 100) * S / (20 + S + S ** 2 / 100); Dh, mh, Yh, Sinh = 4, R(4, 10), R(6, 10), 300
fh = [Dh * (Sinh - S) - muh * X / Yh, (muh - mh) * X]
print("== L1.2 Haldane")
classify(fh, [S, X], [10, Yh * Dh * (Sinh - 10) / mh], "  S = 10")
classify(fh, [S, X], [200, Yh * Dh * (Sinh - 200) / mh], "  S = 200")
classify(fh, [S, X], [Sinh, 0], "  lavado")
