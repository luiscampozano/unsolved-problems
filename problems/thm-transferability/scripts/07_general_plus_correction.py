#!/usr/bin/env python3
"""
07_general_plus_correction.py
Fórmula general + factor de corrección por planta.

Pregunta: si una empresa usa una fórmula general (ajustada con OTRAS empresas) y la
corrige con k muestras propias, ¿cuánto baja el error y cuántas muestras necesita?

Modelo (escala logarítmica):
    ln THM_ij = f(x_ij) + b_j + e_ij
    f: log-lineal de 7 variables (TOC, UV254, dosis Cl2, tiempo, T, pH, Br), ajustado
       sin la empresa j (validación dejando fuera cada empresa).
    b_j: factor propio de la empresa j (desplazamiento), estimado con k muestras locales.
    Corrección multiplicativa en µg/L: THM = exp(f(x)) * F_j, con F_j = exp(b_j).

Dos estimadores de b_j con k muestras (residuos r_1..r_k de la fórmula general):
    ingenuo:   b = media(r)
    contraído: b = suma(r) / (k + lambda), lambda = s2_e / s2_u   (BLUP / Bayes empírico)
    s2_e y s2_u se estiman (ANOVA) solo con las empresas de entrenamiento.
Retransformación log-normal: THM = exp(f + b + V/2), V = s2_e + var_post(b).

Variante cronológica: se calibra con las primeras k muestras (por período) y se predicen
las posteriores a la 5.ª, igual para todo k.
Evaluación: empresas con >= 5 muestras. Para cada muestra de prueba j de una empresa,
se calibra con k = 0..4 muestras distintas de la misma empresa (R sorteos al azar), y se
predice j. Mismo conjunto de prueba para todo k. IC 95 % por bootstrap de empresas.
"""
import json
from pathlib import Path
import numpy as np
import pandas as pd
from sklearn.linear_model import LinearRegression

IN_DATA = Path("data/icr_sds_clean.csv")
OUT_JSON = Path("results/07_general_plus_correction.json")
FEATS = ["ln_TOC", "ln_UV254", "ln_Cl2Dose", "ln_t", "ln_T", "ln_pH", "ln_Br"]
KMAX, R, NMIN, NBOOT, SEED = 4, 50, 5, 2000, 20261202


def load() -> pd.DataFrame:
    df = pd.read_csv(IN_DATA, low_memory=False)
    free = df[df["IS_FREE_CL2"]].copy()
    free["BR_EFF"] = np.where(free["BR_RAW_MGL"].notna(), free["BR_RAW_MGL"],
                              np.where(free["BR_RAW_ND"] == True, 0.01, np.nan))
    req = ["TTHM_SDS", "TOC_FIN", "UV254_FIN", "PH_SDS", "TEMP_SDS", "DSCNT_TM", "CL2_DOSE_PLANT", "BR_EFF"]
    s = free.dropna(subset=req).copy()
    s = s[(s["TTHM_SDS"] > 0) & (s["TOC_FIN"] > 0) & (s["UV254_FIN"] > 0) & (s["PH_SDS"] > 2.6)
          & (s["TEMP_SDS"] > 0) & (s["DSCNT_TM"] > 0) & (s["CL2_DOSE_PLANT"] > 0)].copy()
    s["ln_TOC"], s["ln_UV254"] = np.log(s["TOC_FIN"]), np.log(s["UV254_FIN"])
    s["ln_Cl2Dose"], s["ln_t"] = np.log(s["CL2_DOSE_PLANT"]), np.log(s["DSCNT_TM"])
    s["ln_T"], s["ln_pH"], s["ln_Br"] = np.log(s["TEMP_SDS"]), np.log(s["PH_SDS"]), np.log(s["BR_EFF"] + 0.01)
    s["ln_y"] = np.log(s["TTHM_SDS"])
    return s.reset_index(drop=True)


def var_components(resid: np.ndarray, groups: np.ndarray) -> tuple[float, float]:
    """ANOVA de efectos aleatorios (desbalanceado): s2_e dentro, s2_u entre empresas."""
    d = pd.DataFrame({"r": resid, "g": groups})
    sizes = d.groupby("g")["r"].size()
    d = d[d["g"].isin(sizes[sizes >= 2].index)]
    g = d.groupby("g")["r"]
    n_i, m_i = g.size().to_numpy(), g.mean().to_numpy()
    N, a = n_i.sum(), len(n_i)
    ssw = float(((d["r"] - g.transform("mean")) ** 2).sum())
    ssb = float((n_i * (m_i - d["r"].mean()) ** 2).sum())
    msw, msb = ssw / (N - a), ssb / (a - 1)
    n0 = (N - (n_i ** 2).sum() / N) / (a - 1)
    return msw, max((msb - msw) / n0, 1e-6)


def main() -> None:
    rng = np.random.default_rng(SEED)
    s = load()
    counts = s["ICRPWSID"].value_counts()
    eval_utils = counts[counts >= NMIN].index.to_list()
    X, y = s[FEATS].to_numpy(), s["ln_y"].to_numpy()

    rows, factors, lambdas, chrono = [], {}, [], []
    for u in eval_utils:
        m = (s["ICRPWSID"] == u).to_numpy()
        reg = LinearRegression().fit(X[~m], y[~m])
        s2e, s2u = var_components(y[~m] - reg.predict(X[~m]), s.loc[~m, "ICRPWSID"].to_numpy())
        lam = s2e / s2u
        lambdas.append(lam)
        idx = np.flatnonzero(m)
        f_u, y_u = reg.predict(X[idx]), y[idx]
        r_u = y_u - f_u
        b_all = r_u.sum() / (len(r_u) + lam)
        order = np.argsort(s.loc[idx, "SAMP_PER"].to_numpy(), kind="stable")
        test_c = order[KMAX:]  # mismas muestras de prueba (las posteriores) para todo k
        for k in range(KMAX + 1):
            rk = r_u[order[:k]]
            b = rk.sum() / (k + lam) if k else 0.0
            v = s2e + s2e / (k + lam) if k else s2e + s2u
            for jpos in test_c:
                chrono.append((u, k, float(np.exp(y_u[jpos])), float(np.exp(f_u[jpos] + b + v / 2))))
        factors[u] = {"n": int(len(idx)), "F_shrunk_all": float(np.exp(b_all)), "F_naive_all": float(np.exp(r_u.mean()))}
        for jpos in range(len(idx)):
            others = np.delete(np.arange(len(idx)), jpos)
            obs = float(np.exp(y_u[jpos]))
            for k in range(KMAX + 1):
                draws = [np.array([], dtype=int)] if k == 0 else [rng.choice(others, k, replace=False) for _ in range(R)]
                for cal in draws:
                    rk = r_u[cal]
                    b_sh = rk.sum() / (k + lam) if k else 0.0
                    v_sh = s2e + s2e / (k + lam) if k else s2e + s2u
                    b_nv = rk.mean() if k else 0.0
                    v_nv = s2e + (s2e / k if k else s2u)
                    rows.append((u, jpos, k, obs,
                                 float(np.exp(f_u[jpos] + b_sh + v_sh / 2)),
                                 float(np.exp(f_u[jpos] + b_nv + v_nv / 2))))

    d = pd.DataFrame(rows, columns=["u", "j", "k", "obs", "pred_shrunk", "pred_naive"])
    d["se_sh"], d["se_nv"] = (d["pred_shrunk"] - d["obs"]) ** 2, (d["pred_naive"] - d["obs"]) ** 2
    d["e_sh"], d["e_nv"] = d["pred_shrunk"] - d["obs"], d["pred_naive"] - d["obs"]
    # promedio sobre sorteos -> una cifra por (empresa, muestra de prueba, k)
    pt = d.groupby(["u", "j", "k"], as_index=False)[["se_sh", "se_nv", "e_sh", "e_nv"]].mean()

    def summary(frame: pd.DataFrame) -> dict:
        out = {}
        for k, g in frame.groupby("k"):
            out[int(k)] = {"rmse_shrunk": float(np.sqrt(g["se_sh"].mean())), "rmse_naive": float(np.sqrt(g["se_nv"].mean())),
                           "bias_shrunk": float(g["e_sh"].mean()), "bias_naive": float(g["e_nv"].mean())}
        return out

    res = summary(pt)
    # bootstrap por empresa: RMSE(k) y cambio relativo vs k=0
    per_u = pt.groupby(["u", "k"]).agg(sse_sh=("se_sh", "sum"), sse_nv=("se_nv", "sum"), n=("se_sh", "size")).reset_index()
    wide = {k: per_u[per_u["k"] == k].set_index("u") for k in range(KMAX + 1)}
    us = np.array(eval_utils)
    boot = {k: {"rmse_sh": [], "rel_sh": [], "rel_nv": []} for k in range(KMAX + 1)}
    for _ in range(NBOOT):
        pick = rng.choice(us, len(us), replace=True)
        base = wide[0].loc[pick]
        r0 = np.sqrt(base["sse_sh"].sum() / base["n"].sum())
        for k in range(KMAX + 1):
            w = wide[k].loc[pick]
            rs, rn = np.sqrt(w["sse_sh"].sum() / w["n"].sum()), np.sqrt(w["sse_nv"].sum() / w["n"].sum())
            boot[k]["rmse_sh"].append(rs)
            boot[k]["rel_sh"].append((rs - r0) / r0 * 100)
            boot[k]["rel_nv"].append((rn - r0) / r0 * 100)
    for k in range(KMAX + 1):
        res[k]["rmse_shrunk_ci95"] = [float(np.percentile(boot[k]["rmse_sh"], q)) for q in (2.5, 97.5)]
        res[k]["change_vs_k0_shrunk_pct"] = float(np.mean(boot[k]["rel_sh"]))
        res[k]["change_vs_k0_shrunk_ci95"] = [float(np.percentile(boot[k]["rel_sh"], q)) for q in (2.5, 97.5)]
        res[k]["change_vs_k0_naive_ci95"] = [float(np.percentile(boot[k]["rel_nv"], q)) for q in (2.5, 97.5)]

    c = pd.DataFrame(chrono, columns=["u", "k", "obs", "pred"])
    c["se"] = (c["pred"] - c["obs"]) ** 2
    chrono_res = {int(k): float(np.sqrt(g["se"].mean())) for k, g in c.groupby("k")}
    cu = c.groupby(["u", "k"]).agg(sse=("se", "sum"), n=("se", "size")).reset_index()
    cw = {k: cu[cu["k"] == k].set_index("u") for k in range(KMAX + 1)}
    chrono_ci = {k: [] for k in range(1, KMAX + 1)}
    for _ in range(NBOOT):
        pick = rng.choice(us, len(us), replace=True)
        r0 = np.sqrt(cw[0].loc[pick, "sse"].sum() / cw[0].loc[pick, "n"].sum())
        for k in range(1, KMAX + 1):
            rk_ = np.sqrt(cw[k].loc[pick, "sse"].sum() / cw[k].loc[pick, "n"].sum())
            chrono_ci[k].append((rk_ - r0) / r0 * 100)

    reg_all = LinearRegression().fit(X, y)
    s2e_all, s2u_all = var_components(y - reg_all.predict(X), s["ICRPWSID"].to_numpy())
    Fs = np.array([v["F_shrunk_all"] for v in factors.values()])
    out = {
        "n_samples_total": int(len(s)), "n_utilities_total": int(s["ICRPWSID"].nunique()),
        "n_utilities_eval": len(eval_utils), "n_test_samples": int(pt[pt["k"] == 0].shape[0]),
        "draws_per_k": R, "seed": SEED,
        "general_formula_all_data": {
            "ln_THM = c0 + sum(ci * ln xi)": {"c0": float(reg_all.intercept_), **dict(zip(FEATS, map(float, reg_all.coef_)))},
            "x_units": "TOC mg/L, UV254 1/cm, dosis Cl2 mg/L, t h, T °C, pH, Br mg/L (+0.01)",
            "s2_within": s2e_all, "s2_between": s2u_all, "lambda": s2e_all / s2u_all,
        },
        "chronological_first_k_predict_later": {
            "n_test_samples": int(c[c["k"] == 0].shape[0]),
            "rmse_by_k": chrono_res,
            "change_vs_k0_pct_ci95": {k: [float(np.percentile(v, 2.5)), float(np.mean(v)), float(np.percentile(v, 97.5))] for k, v in chrono_ci.items()},
        },
        "lambda_range_louo": [float(min(lambdas)), float(max(lambdas))],
        "by_k": res,
        "utility_factor_F_shrunk_all_samples": {"p10": float(np.percentile(Fs, 10)), "median": float(np.median(Fs)), "p90": float(np.percentile(Fs, 90)),
                                                "min": float(Fs.min()), "max": float(Fs.max())},
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, ensure_ascii=False))
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
