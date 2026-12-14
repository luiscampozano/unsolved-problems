"""F4 (S-CART fiel, versión ACOTADA): restricción cartesiana de Tennant con sintaxis.

TKP (SEP §5.1): φ → ◇Kφ, solo si φ es cartesiana, es decir, si "Kφ no es demostrablemente inconsistente".
Aquí "no demostrablemente inconsistente" se aproxima por "Kφ es satisfacible en algún modelo de
Kripke con K reflexivo (factivo) y ◇ cualquiera, de a lo sumo S mundos". La fusión KT ⊗ K tiene
la propiedad de modelo finito (Wójcik 2026, §3, corrección y completitud), así que la aproximación
mejora al subir S, pero con S fijo es solo una COTA.

Pregunta D1: ¿existe un modelo M con una verdad desconocida (p ∧ ¬Kp en algún mundo) donde TKP valga
para TODAS las fórmulas cartesianas de profundidad ≤ D, con una sola letra p?

Esto es evidencia acotada, no una prueba: deja fuera las fórmulas más profundas y las
satisfacibles solo en modelos más grandes. Resultado: resultados/tennant_sintactico.json.
"""
import itertools, json, pathlib, sys

R = pathlib.Path(__file__).resolve().parents[1]


def formulas(D):
    capas = [[("p",)]]
    todas = [("p",)]
    for _ in range(D):
        nuevas = []
        for f in capas[-1]:
            nuevas += [("neg", f), ("K", f), ("dia", f)]
        for f in todas:
            for g in capas[-1]:
                nuevas.append(("and", f, g))
        capas.append(nuevas)
        todas = todas + nuevas
    return todas


def modelos(n, reflexivo=True):
    pares = [(a, b) for a in range(n) for b in range(n)]
    for rk_bits in itertools.product([0, 1], repeat=n * n):
        rk = [0] * n
        for (a, b), x in zip(pares, rk_bits):
            if x:
                rk[a] |= 1 << b
        if reflexivo and any(not (rk[a] >> a) & 1 for a in range(n)):
            continue
        for rm_bits in itertools.product([0, 1], repeat=n * n):
            rm = [0] * n
            for (a, b), x in zip(pares, rm_bits):
                if x:
                    rm[a] |= 1 << b
            for v in range(2 ** n):
                yield (n, tuple(rk), tuple(rm), v)


def ev(f, M, memo):
    if f in memo:
        return memo[f]
    n, rk, rm, v = M
    full = (1 << n) - 1
    t = f[0]
    if t == "p":
        r = v
    elif t == "neg":
        r = full & ~ev(f[1], M, memo)
    elif t == "and":
        r = ev(f[1], M, memo) & ev(f[2], M, memo)
    elif t == "K":
        x = ev(f[1], M, memo)
        r = sum(1 << w for w in range(n) if rk[w] & ~x == 0)
    else:
        x = ev(f[1], M, memo)
        r = sum(1 << w for w in range(n) if rm[w] & x)
    memo[f] = r
    return r


def main(D=2, S=2, NM=3):
    F = formulas(D)
    pool = [M for n in range(1, S + 1) for M in modelos(n)]
    cart = {}
    for f in F:
        Kf = ("K", f)
        cart[f] = any(ev(Kf, M, {}) for M in pool)
    nc = sum(cart.values())
    print(f"D={D}: {len(F)} fórmulas, {nc} cartesianas (modelos de ≤{S} mundos)")
    hallado = None
    for n in range(1, NM + 1):
        for M in modelos(n):
            memo = {}
            pm = ev(("p",), M, memo)
            if pm & ~ev(("K", ("p",)), M, memo) == 0:
                continue                      # sin verdad desconocida
            ok = True
            for f in F:
                if cart[f]:
                    x = ev(f, M, memo)
                    if x & ~ev(("dia", ("K", f)), M, memo):
                        ok = False
                        break
            if ok:
                hallado = M
                break
        print(f"  modelos de {n} mundos:", "HALLADO" if hallado else "ninguno")
        if hallado:
            break
    return dict(D=D, S=S, NM=NM, formulas=len(F), cartesianas=nc,
                modelo=None if not hallado else dict(n=hallado[0], rk=hallado[1], rm=hallado[2], p=hallado[3]))


if __name__ == "__main__":
    res = [main(D=1, S=2, NM=3), main(D=2, S=2, NM=3), main(D=3, S=2, NM=3)]
    (R / "resultados").mkdir(exist_ok=True)
    (R / "resultados" / "tennant_sintactico.json").write_text(json.dumps(res, indent=1))
    print(json.dumps(res))


def profundidad4(D3pool_S=2):
    """Añadido el 14-dic, ~19:00, después de ver que una fórmula de profundidad 4 construida a mano,
    ¬K¬p ∧ ◇¬Kp, es cartesiana y viola TKP en el modelo hallado (ver diario §19).
    Toma TODOS los modelos de 3 mundos que pasan la prueba de profundidad 3 y los prueba contra
    todas las fórmulas de profundidad 4: unarias (¬, K, ◇) de una de profundidad 3, y conjunciones
    de dos de profundidad ≤ 3. Para la conjunción usa que, en Kripke, K(α∧β) = Kα ∧ Kβ, de modo
    que α∧β es cartesiana si Kα y Kβ valen en un mismo mundo de algún modelo del pool.
    Más modelos en el pool agregan fórmulas cartesianas, es decir, más exigencias: si con el pool
    chico no sobrevive ninguno, con uno mayor tampoco."""
    F3 = formulas(3)
    pool = [M for n in range(1, D3pool_S + 1) for M in modelos(n)]
    cart3 = {f: any(ev(("K", f), N, {}) for N in pool) for f in F3}
    cands = []
    for M in modelos(3):
        m = {}
        if ev(("p",), M, m) & ~ev(("K", ("p",)), M, m) == 0:
            continue
        if all(not cart3[f] or not (ev(f, M, m) & ~ev(("dia", ("K", f)), M, m)) for f in F3):
            cands.append(M)
    KS = []
    for f in F3:
        s_ = 0
        for i, N in enumerate(pool):
            s_ |= ev(("K", f), N, {}) << (2 * i)
        KS.append(s_)
    U = [(op, f) for f in F3 for op in ("neg", "K", "dia")]
    cartU = {g: any(ev(("K", g), N, {}) for N in pool) for g in U}
    sobrev = []
    ejemplo = None
    for M in cands:
        n, rk, rm, v = M
        Kt = [sum(1 << w for w in range(n) if rk[w] & ~x == 0) for x in range(1 << n)]
        Dt = [sum(1 << w for w in range(n) if rm[w] & x) for x in range(1 << n)]
        falla = any(cartU[g] and (ev(g, M, {}) & ~Dt[Kt[ev(g, M, {})]]) for g in U)
        if not falla:
            den = [ev(f, M, {}) for f in F3]
            grupos = {}
            for i, x in enumerate(den):
                grupos.setdefault(x, []).append(i)
            for a in grupos:
                for b in grupos:
                    x = a & b
                    if x & ~Dt[Kt[x]] and any(KS[i] & KS[j] for i in grupos[a] for j in grupos[b]):
                        falla = True
                        break
                if falla:
                    break
        if not falla:
            sobrev.append(M)
    phi = ("and", ("neg", ("K", ("neg", ("p",)))), ("dia", ("neg", ("K", ("p",)))))
    M0 = (3, (1, 2, 6), (1, 3, 5), 5)
    ejemplo = dict(formula="¬K¬p ∧ ◇¬Kp", denotacion_en_M=ev(phi, M0, {}),
                   dia_K_en_M=ev(("dia", ("K", phi)), M0, {}),
                   cartesiana=any(ev(("K", phi), N, {}) for N in pool))
    return dict(candidatos_prof3_3mundos=len(cands), sobreviven_prof4=len(sobrev), ejemplo=ejemplo)


def robustez(D, Mdict, S2=3):
    """Para el modelo hallado: las fórmulas que violan TKP en M (no cartesianas con S=2), ¿siguen
    sin ser cartesianas si se buscan modelos de hasta S2 mundos?"""
    F = formulas(D)
    M = (Mdict["n"], tuple(Mdict["rk"]), tuple(Mdict["rm"]), Mdict["p"])
    memo = {}
    viol = [f for f in F if ev(f, M, memo) & ~ev(("dia", ("K", f)), M, memo)]
    pend = set(viol)
    for n in range(1, S2 + 1):
        for N in modelos(n):
            if not pend:
                break
            mm = {}
            for f in list(pend):
                if ev(("K", f), N, mm):
                    pend.discard(f)
    return dict(D=D, violadas_en_M=len(viol), cartesianas_con_modelos_mayores=len(viol) - len(pend))


if __name__ == "__main__":
    rob = [robustez(r["D"], r["modelo"]) for r in res if r["modelo"]]
    print("robustez:", rob)
    p4 = profundidad4()
    print("profundidad 4:", p4)
    (R / "resultados" / "tennant_sintactico.json").write_text(
        json.dumps(dict(busqueda=res, robustez=rob, profundidad4=p4), indent=1, ensure_ascii=False))
