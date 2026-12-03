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
Nivel del factor: PLANTA (ICRPWSID + ICRWTPID). La fórmula general y lambda se ajustan
siempre sin NINGUNA planta de la empresa evaluada (evita fuga entre plantas hermanas).
Se reporta también el nivel EMPRESA y variantes de robustez (sin el atípico, NMIN 4 y 6).
v2 (tras revisión de Gemini Hydrogen): corregido el signo de la varianza del estimador
ingenuo (V = s2_e - s2_e/k), orden determinista, cambio puntual en vez de media bootstrap.
Evaluación: unidades (plantas) con >= 5 muestras. Para cada muestra de prueba j de una empresa,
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
OUTLIER_PWSID = "IL0195300960916082928"  # F ≈ 0,03: THM 1–2 µg/L con TOC 1–2 mg/L y Cl2 ≈ 5 mg/L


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


def run(s: pd.DataFrame, level: str, nmin: int, kmax: int, exclude: tuple = ()) -> dict:
    rng = np.random.default_rng(SEED)
    s = s[~s["ICRPWSID"].isin(exclude)].reset_index(drop=True)
    unit = (s["ICRPWSID"] + "|" + s["ICRWTPID"].astype(str)) if level == "plant" else s["ICRPWSID"].copy()
    s = s.assign(UNIT=unit)
    counts = s.groupby("UNIT").size()
    eval_units = sorted(counts[counts >= nmin].index.to_list())  # orden determinista
    X, y = s[FEATS].to_numpy(), s["ln_y"].to_numpy()

    rows, Fs, lambdas, chrono = [], [], [], []
    for u in eval_units:
        mu = (s["UNIT"] == u).to_numpy()
        pws = s.loc[mu, "ICRPWSID"].iloc[0]
        m = (s["ICRPWSID"] == pws).to_numpy()  # fuera toda la empresa al ajustar
        reg = LinearRegression().fit(X[~m], y[~m])
        s2e, s2u = var_components(y[~m] - reg.predict(X[~m]), s.loc[~m, "UNIT"].to_numpy())
        lam = s2e / s2u
        lambdas.append(lam)
        sub = s[mu].sort_values(["SAMP_PER", "EVENT_ID"], kind="stable")
        idx = sub.index.to_numpy()
        f_u, y_u = reg.predict(X[idx]), y[idx]
        r_u = y_u - f_u
        Fs.append(float(np.exp(r_u.sum() / (len(r_u) + lam))))
        for k in range(kmax + 1):  # cronológica: primeras k calibran, desde la posición kmax se prueba
            rk = r_u[:k]
            b = rk.sum() / (k + lam) if k else 0.0
            v = s2e + s2e / (k + lam) if k else s2e + s2u
            for jpos in range(kmax, len(idx)):
                chrono.append((u, k, float(np.exp(y_u[jpos])), float(np.exp(f_u[jpos] + b + v / 2))))
        for jpos in range(len(idx)):
            others = np.delete(np.arange(len(idx)), jpos)
            obs = float(np.exp(y_u[jpos]))
            for k in range(kmax + 1):
                draws = [np.array([], dtype=int)] if k == 0 else [rng.choice(others, k, replace=False) for _ in range(R)]
                for cal in draws:
                    rk = r_u[cal]
                    b_sh = rk.sum() / (k + lam) if k else 0.0
                    v_sh = s2e + s2e / (k + lam) if k else s2e + s2u
                    b_nv = rk.mean() if k else 0.0
                    v_nv = s2e - s2e / k if k else s2e + s2u  # E[exp(media)] = exp(u + s2e/2k): se resta
                    rows.append((u, jpos, k, obs, float(np.exp(f_u[jpos] + b_sh + v_sh / 2)),
                                 float(np.exp(f_u[jpos] + b_nv + v_nv / 2))))

    d = pd.DataFrame(rows, columns=["u", "j", "k", "obs", "psh", "pnv"])
    d["se_sh"], d["se_nv"] = (d["psh"] - d["obs"]) ** 2, (d["pnv"] - d["obs"]) ** 2
    d["e_sh"], d["e_nv"] = d["psh"] - d["obs"], d["pnv"] - d["obs"]
    pt = d.groupby(["u", "j", "k"], as_index=False)[["se_sh", "se_nv", "e_sh", "e_nv"]].mean()
    c = pd.DataFrame(chrono, columns=["u", "k", "obs", "p"])
    c["se_sh"] = (c["p"] - c["obs"]) ** 2

    def table(frame: pd.DataFrame, cols: list) -> dict:
        per = frame.groupby(["u", "k"]).agg(n=("se_sh", "size"), **{f"sse_{x}": (f"se_{x}", "sum") for x in cols}).reset_index()
        w = {k: per[per["k"] == k].set_index("u") for k in range(kmax + 1)}
        us = np.array(eval_units)
        rm = lambda ww, x: float(np.sqrt(ww[f"sse_{x}"].sum() / ww["n"].sum()))
        out = {}
        r0 = rm(w[0], "sh")
        boot = {k: {x: [] for x in cols} for k in range(1, kmax + 1)}
        for _ in range(NBOOT):
            pick = rng.choice(us, len(us), replace=True)
            b0 = rm(w[0].loc[pick], "sh")
            for k in range(1, kmax + 1):
                for x in cols:
                    boot[k][x].append((rm(w[k].loc[pick], x) - b0) / b0 * 100)
        for k in range(kmax + 1):
            row = {"n_test": int(w[k]["n"].sum())}
            for x in cols:
                rk = rm(w[k], x)
                row[f"rmse_{x}"] = rk
                if k:
                    row[f"change_{x}_pct"] = (rk - r0) / r0 * 100  # cambio puntual
                    row[f"change_{x}_ci95"] = [float(np.percentile(boot[k][x], q)) for q in (2.5, 97.5)]
            out[k] = row
        return out

    rnd = table(pt, ["sh", "nv"])
    for k, g in pt.groupby("k"):
        rnd[int(k)]["bias_sh"], rnd[int(k)]["bias_nv"] = float(g["e_sh"].mean()), float(g["e_nv"].mean())
    Fs = np.array(Fs)
    return {"level": level, "nmin": nmin, "kmax": kmax, "excluded": list(exclude),
            "n_units_eval": len(eval_units), "n_utilities_eval": int(s[s["UNIT"].isin(eval_units)]["ICRPWSID"].nunique()),
            "lambda_range_louo": [float(min(lambdas)), float(max(lambdas))],
            "random_calibration": rnd, "chronological": table(c, ["sh"]),
            "F_shrunk_all": {"p10": float(np.percentile(Fs, 10)), "median": float(np.median(Fs)),
                             "p90": float(np.percentile(Fs, 90)), "min": float(Fs.min()), "max": float(Fs.max())}}


def main() -> None:
    s = load()
    X, y = s[FEATS].to_numpy(), s["ln_y"].to_numpy()
    reg_all = LinearRegression().fit(X, y)
    plant = s["ICRPWSID"] + "|" + s["ICRWTPID"].astype(str)
    s2e_all, s2u_all = var_components(y - reg_all.predict(X), plant.to_numpy())
    configs = {
        "main_plant_nmin5": ("plant", 5, 4, ()),
        "plant_no_outlier": ("plant", 5, 4, (OUTLIER_PWSID,)),
        "plant_nmin4": ("plant", 4, 3, ()),
        "plant_nmin6": ("plant", 6, 4, ()),
        "utility_nmin5": ("utility", 5, 4, ()),
        "utility_no_outlier": ("utility", 5, 4, (OUTLIER_PWSID,)),
    }
    out = {
        "version": 2, "seed": SEED, "draws_per_k": R, "n_boot": NBOOT,
        "n_samples_total": int(len(s)), "n_utilities_total": int(s["ICRPWSID"].nunique()), "n_plants_total": int(plant.nunique()),
        "general_formula_all_data": {
            "ln_THM = c0 + sum(ci * ln xi)": {"c0": float(reg_all.intercept_), **dict(zip(FEATS, map(float, reg_all.coef_)))},
            "x_units": "TOC mg/L, UV254 1/cm, dosis Cl2 mg/L, t h, T °C, pH, Br mg/L (se suma 0,01 mg/L)",
            "s2_within_plant": s2e_all, "s2_between_plant": s2u_all, "lambda": s2e_all / s2u_all,
        },
        "runs": {name: run(s, *cfg) for name, cfg in configs.items()},
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, ensure_ascii=False))
    print(json.dumps(out, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
