#!/usr/bin/env python3
"""
04_kinetic_model.py
Paso (c): Validación fuera de muestra (LOUO y SW -> GW) de modelos con base
cinética (con y sin FCL2_SDS) frente a Amy log-lineal y HGBR.
Incluye bootstrap por empresa (IC 95 %) para SW -> GW, estimador ANOVA de
efectos aleatorios + bootstrap por empresa para heterogeneidad entre plantas,
y prueba de anclaje con 1 muestra local.
"""
import json
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.optimize import least_squares
from sklearn.ensemble import HistGradientBoostingRegressor
from sklearn.linear_model import Ridge
from sklearn.metrics import mean_absolute_error, mean_squared_error, r2_score

IN_DATA = Path("data/icr_sds_clean.csv")
OUT_JSON = Path("results/04_kinetic_model.json")
OUT_PRED_CSV = Path("results/04_predictions_louo.csv")


def metrics(y_true: np.ndarray, y_pred: np.ndarray) -> dict:
    return {
        "n": int(len(y_true)),
        "r2": float(r2_score(y_true, y_pred)),
        "rmse_ug_l": float(np.sqrt(mean_squared_error(y_true, y_pred))),
        "mae_ug_l": float(mean_absolute_error(y_true, y_pred)),
        "mape_pct": float(np.mean(np.abs((y_true - y_pred) / np.maximum(y_true, 1.0))) * 100.0),
        "bias_ug_l": float(np.mean(y_pred - y_true)),
    }


def prepare_data() -> pd.DataFrame:
    df = pd.read_csv(IN_DATA, low_memory=False)
    free = df[df["IS_FREE_CL2"]].copy()
    free["BR_EFF"] = np.where(free["BR_RAW_MGL"].notna(), free["BR_RAW_MGL"], np.where(free["BR_RAW_ND"] == True, 0.01, np.nan))
    free["DCL2_TOT"] = np.maximum(free["CL2_DOSE_PLANT"] - free["FCL2_SDS"], 0.05)
    req = ["TTHM_SDS", "TOC_FIN", "UV254_FIN", "PH_SDS", "TEMP_SDS", "DSCNT_TM", "CL2_DOSE_PLANT", "FCL2_SDS", "BR_EFF"]
    sub = free.dropna(subset=req).copy()
    sub = sub[(sub["TTHM_SDS"] > 0) & (sub["TOC_FIN"] > 0) & (sub["UV254_FIN"] > 0) & (sub["PH_SDS"] > 2.6) & (sub["TEMP_SDS"] > 0) & (sub["DSCNT_TM"] > 0) & (sub["CL2_DOSE_PLANT"] > 0)].reset_index(drop=True)
    sub["SUVA_FIN"] = (sub["UV254_FIN"] / sub["TOC_FIN"]) * 100.0
    sub["BR_TOC_RATIO"] = sub["BR_EFF"] / sub["TOC_FIN"]
    sub["CL2_TOC_RATIO"] = sub["CL2_DOSE_PLANT"] / sub["TOC_FIN"]
    sub["INV_TEMP_K"] = 1.0 / (sub["TEMP_SDS"] + 273.15) - 1.0 / 293.15
    sub["F_AROM"] = np.clip(sub["SUVA_FIN"] / 5.0, 0.05, 0.95)
    sub["TOC_FAST"] = sub["TOC_FIN"] * sub["F_AROM"]
    sub["TOC_SLOW"] = sub["TOC_FIN"] * (1.0 - sub["F_AROM"])
    return sub


def fit_pred_amy(tr: pd.DataFrame, te: pd.DataFrame) -> np.ndarray:
    def X_fn(d: pd.DataFrame) -> np.ndarray:
        return np.column_stack([np.log(d["TOC_FIN"]), np.log(d["UV254_FIN"]), np.log(d["CL2_DOSE_PLANT"]), np.log(d["DSCNT_TM"]), np.log(d["TEMP_SDS"]), np.log(d["PH_SDS"]), np.log(d["BR_EFF"] + 0.01)])
    y_tr = np.log(tr["TTHM_SDS"].to_numpy())
    reg = Ridge(alpha=1e-4).fit(X_fn(tr), y_tr)
    smear = float(np.mean(np.exp(y_tr - reg.predict(X_fn(tr)))))
    return np.exp(reg.predict(X_fn(te))) * smear


def fit_pred_kinetic_log(tr: pd.DataFrame, te: pd.DataFrame, use_fcl2_sds: bool = True) -> np.ndarray:
    cl_col = "DCL2_TOT" if use_fcl2_sds else "CL2_DOSE_PLANT"
    def X_fn(d: pd.DataFrame) -> np.ndarray:
        return np.column_stack([np.log(d[cl_col]), np.log(d["TOC_FIN"]), np.log(d["SUVA_FIN"]), np.log(d["DSCNT_TM"]), d["INV_TEMP_K"].to_numpy(), d["PH_SDS"].to_numpy() - 7.0, np.log(d["BR_EFF"] + 0.01), np.log(d["BR_TOC_RATIO"] + 0.005)])
    y_tr = np.log(tr["TTHM_SDS"].to_numpy())
    reg = Ridge(alpha=1.0).fit(X_fn(tr), y_tr)
    smear = float(np.mean(np.exp(y_tr - reg.predict(X_fn(tr)))))
    return np.exp(reg.predict(X_fn(te))) * smear


def fit_pred_twophase(tr: pd.DataFrame, te: pd.DataFrame) -> np.ndarray:
    def forward(params, d: pd.DataFrame) -> np.ndarray:
        y_fast, y_slow, k_fast, k_slow, a_cl, b_t, c_ph, d_br = params
        dcl2, t_fast, t_slow, t, temp, ph, br = d["DCL2_TOT"].to_numpy(), d["TOC_FAST"].to_numpy(), d["TOC_SLOW"].to_numpy(), d["DSCNT_TM"].to_numpy(), d["TEMP_SDS"].to_numpy(), d["PH_SDS"].to_numpy(), d["BR_EFF"].to_numpy()
        fast_term = y_fast * t_fast * (1.0 - np.exp(-k_fast * t))
        slow_term = y_slow * t_slow * (1.0 - np.exp(-k_slow * t))
        return (dcl2 ** a_cl) * (fast_term + slow_term) * np.exp(b_t * (temp - 20.0)) * np.exp(c_ph * (ph - 7.0)) * (1.0 + d_br * br)
    y_tr = tr["TTHM_SDS"].to_numpy()
    res = least_squares(lambda p: forward(p, tr) - y_tr, np.array([15.0, 5.0, 0.5, 0.03, 0.3, 0.03, 0.15, 1.0]), bounds=(np.array([0.0, 0.0, 0.01, 0.001, 0.0, -0.05, -0.5, 0.0]), np.array([200.0, 200.0, 5.0, 0.5, 1.5, 0.15, 1.0, 20.0])), loss="soft_l1", f_scale=10.0, max_nfev=400)
    return np.maximum(forward(res.x, te), 0.1)


def fit_pred_hgbr(tr: pd.DataFrame, te: pd.DataFrame) -> np.ndarray:
    cols = ["TOC_FIN", "UV254_FIN", "SUVA_FIN", "CL2_DOSE_PLANT", "FCL2_SDS", "DCL2_TOT", "DSCNT_TM", "TEMP_SDS", "PH_SDS", "BR_EFF", "BR_TOC_RATIO", "CL2_TOC_RATIO", "TOC_RAW", "UV254_RAW", "ALK_RAW", "PH_RAW", "CLD"]
    y_tr = np.log(tr["TTHM_SDS"].to_numpy())
    model = HistGradientBoostingRegressor(max_iter=150, max_depth=4, min_samples_leaf=15, learning_rate=0.05, l2_regularization=2.0, random_state=42).fit(tr[cols].to_numpy(), y_tr)
    smear = float(np.mean(np.exp(y_tr - model.predict(tr[cols].to_numpy()))))
    return np.exp(model.predict(te[cols].to_numpy())) * smear


def run_louo(sub: pd.DataFrame, fn) -> np.ndarray:
    pred = np.zeros(len(sub))
    for pws in sub["ICRPWSID"].unique():
        m = (sub["ICRPWSID"] == pws).to_numpy()
        pred[m] = fn(sub.loc[~m], sub.loc[m])
    return pred


def anova_icc(df_g: pd.DataFrame, col: str = "RESID_HGBR", group_col: str = "ICRPWSID") -> float:
    groups = [g[col].to_numpy() for _, g in df_g.groupby(group_col) if len(g) >= 2]
    k = len(groups)
    ns = np.array([len(g) for g in groups], dtype=float)
    N = ns.sum()
    grand_mean = np.concatenate(groups).mean()
    ss_between = sum(len(g) * (g.mean() - grand_mean) ** 2 for g in groups)
    ss_within = sum(((g - g.mean()) ** 2).sum() for g in groups)
    ms_between = ss_between / (k - 1)
    ms_within = ss_within / (N - k)
    n0 = (N - (ns ** 2).sum() / N) / (k - 1)
    var_between = max(0.0, (ms_between - ms_within) / n0)
    return float(var_between / (var_between + ms_within)) if (var_between + ms_within) > 0 else 0.0


def main() -> None:
    sub = prepare_data()
    y_true = sub["TTHM_SDS"].to_numpy()
    p_amy = run_louo(sub, fit_pred_amy)
    p_kin = run_louo(sub, lambda tr, te: fit_pred_kinetic_log(tr, te, use_fcl2_sds=True))
    p_kin_apriori = run_louo(sub, lambda tr, te: fit_pred_kinetic_log(tr, te, use_fcl2_sds=False))
    p_2ph = run_louo(sub, fit_pred_twophase)
    p_hgbr = run_louo(sub, fit_pred_hgbr)

    sw, gw = sub[sub["MSRC_CAT"] == "SW"].copy(), sub[sub["MSRC_CAT"] == "GW"].copy()
    gw_amy, gw_kin = fit_pred_amy(sw, gw), fit_pred_kinetic_log(sw, gw, use_fcl2_sds=True)
    gw_kin_apriori, gw_2ph, gw_hgbr = fit_pred_kinetic_log(sw, gw, use_fcl2_sds=False), fit_pred_twophase(sw, gw), fit_pred_hgbr(sw, gw)

    rng = np.random.default_rng(42)
    gw_eval = gw[["ICRPWSID", "TTHM_SDS"]].copy()
    gw_eval["AMY"], gw_eval["KIN"] = gw_amy, gw_kin
    gw_groups = [g for _, g in gw_eval.groupby("ICRPWSID")]
    pct_diffs, kin_wins = [], 0
    for _ in range(2000):
        idx = rng.integers(0, len(gw_groups), size=len(gw_groups))
        boot = pd.concat([gw_groups[i] for i in idx], ignore_index=True)
        r_amy = np.sqrt(mean_squared_error(boot["TTHM_SDS"], boot["AMY"]))
        r_kin = np.sqrt(mean_squared_error(boot["TTHM_SDS"], boot["KIN"]))
        pct_diffs.append(((r_kin - r_amy) / r_amy) * 100.0)
        if r_kin < r_amy:
            kin_wins += 1

    sub["PRED_AMY"], sub["PRED_KIN"], sub["PRED_2PH"], sub["PRED_HGBR"] = p_amy, p_kin, p_2ph, p_hgbr
    sub["RESID_HGBR"] = sub["TTHM_SDS"] - sub["PRED_HGBR"]

    multi = sub.groupby("ICRPWSID").filter(lambda g: len(g) >= 2).copy()
    anch_obs, anch_un, anch_1 = [], [], []
    for _, g in multi.groupby("ICRPWSID"):
        g = g.sort_values("SAMP_PER")
        ratio = np.clip(g["TTHM_SDS"].iloc[0] / max(g["PRED_KIN"].iloc[0], 1.0), 0.25, 4.0)
        for i in range(1, len(g)):
            anch_obs.append(g["TTHM_SDS"].iloc[i]); anch_un.append(g["PRED_KIN"].iloc[i]); anch_1.append(g["PRED_KIN"].iloc[i] * ratio)

    g3 = sub.groupby("ICRPWSID").filter(lambda g: len(g) >= 3).copy()
    icc_anova = anova_icc(g3)
    g3_groups = [g for _, g in g3.groupby("ICRPWSID")]
    icc_boots = []
    for _ in range(1000):
        idx = rng.integers(0, len(g3_groups), size=len(g3_groups))
        boot = pd.concat([g3_groups[i].assign(_grp_id=j) for j, i in enumerate(idx)], ignore_index=True)
        icc_boots.append(anova_icc(boot, group_col="_grp_id"))

    results = {
        "n_total": int(len(sub)), "n_utilities": int(sub["ICRPWSID"].nunique()),
        "louo_comparison": {"amy_loglinear": metrics(y_true, p_amy), "kinetic_dcl2_log": metrics(y_true, p_kin), "kinetic_apriori_no_fcl2sds": metrics(y_true, p_kin_apriori), "twophase_nonlinear": metrics(y_true, p_2ph), "hgbr_all_features": metrics(y_true, p_hgbr)},
        "sw_to_gw_comparison": {"n_gw_utilities": int(gw["ICRPWSID"].nunique()), "amy_loglinear": metrics(gw["TTHM_SDS"].to_numpy(), gw_amy), "kinetic_dcl2_log_with_fcl2sds": metrics(gw["TTHM_SDS"].to_numpy(), gw_kin), "kinetic_apriori_no_fcl2sds": metrics(gw["TTHM_SDS"].to_numpy(), gw_kin_apriori), "twophase_nonlinear": metrics(gw["TTHM_SDS"].to_numpy(), gw_2ph), "hgbr_all_features": metrics(gw["TTHM_SDS"].to_numpy(), gw_hgbr), "kinetic_vs_amy_bootstrap_pct_diff": {"ci95_low": float(np.percentile(pct_diffs, 2.5)), "ci95_high": float(np.percentile(pct_diffs, 97.5)), "prob_kinetic_better": float(kin_wins / 2000.0)}},
        "one_sample_local_anchoring": {"n_eval_samples": int(len(anch_obs)), "unanchored_kinetic": metrics(np.array(anch_obs), np.array(anch_un)), "anchored_1sample_kinetic": metrics(np.array(anch_obs), np.array(anch_1))},
        "between_utility_heterogeneity_anova": {"n_samples_ge3": int(len(g3)), "n_utilities_ge3": int(g3["ICRPWSID"].nunique()), "icc_anova": icc_anova, "icc_ci95_low": float(np.percentile(icc_boots, 2.5)), "icc_ci95_high": float(np.percentile(icc_boots, 97.5))},
    }
    OUT_JSON.write_text(json.dumps(results, indent=2))
    sub.to_csv(OUT_PRED_CSV, index=False)


if __name__ == "__main__":
    main()
