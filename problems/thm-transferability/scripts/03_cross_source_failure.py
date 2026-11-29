#!/usr/bin/env python3
"""
03_cross_source_failure.py
Paso (b): Medición rigurosa del fallo al trasladar modelos empíricos tipo Amy
entre distintas fuentes y sistemas de agua potable (Leave-One-Utility-Out,
Superficial <-> Subterránea, y diagnóstico físico de residuos).
"""
import json
from pathlib import Path
import numpy as np
import pandas as pd
from scipy.stats import spearmanr
from sklearn.linear_model import LinearRegression
from sklearn.metrics import mean_absolute_error, mean_squared_error, r2_score
from sklearn.model_selection import KFold

IN_DATA = Path("data/icr_sds_clean.csv")
OUT_JSON = Path("results/03_cross_source_failure.json")
OUT_UTIL_CSV = Path("results/03_utility_errors.csv")


def metrics(y_true: np.ndarray, y_pred: np.ndarray) -> dict:
    return {
        "n": int(len(y_true)),
        "r2": float(r2_score(y_true, y_pred)),
        "rmse_ug_l": float(np.sqrt(mean_squared_error(y_true, y_pred))),
        "mae_ug_l": float(mean_absolute_error(y_true, y_pred)),
        "mape_pct": float(np.mean(np.abs((y_true - y_pred) / np.maximum(y_true, 1.0))) * 100.0),
        "bias_ug_l": float(np.mean(y_pred - y_true)),
    }


def build_X_amy(df_in: pd.DataFrame) -> np.ndarray:
    return np.column_stack([
        np.log(df_in["TOC_FIN"].to_numpy()), np.log(df_in["UV254_FIN"].to_numpy()),
        np.log(df_in["CL2_DOSE_PLANT"].to_numpy()), np.log(df_in["DSCNT_TM"].to_numpy()),
        np.log(df_in["TEMP_SDS"].to_numpy()), np.log(df_in["PH_SDS"].to_numpy()),
        np.log(df_in["BR_EFF"].to_numpy() + 0.01),
    ])


def fit_predict_log(train_df: pd.DataFrame, test_df: pd.DataFrame) -> np.ndarray:
    X_tr, y_tr = build_X_amy(train_df), np.log(train_df["TTHM_SDS"].to_numpy())
    reg = LinearRegression().fit(X_tr, y_tr)
    smear = float(np.mean(np.exp(y_tr - reg.predict(X_tr))))
    return np.exp(reg.predict(build_X_amy(test_df))) * smear


def main() -> None:
    df = pd.read_csv(IN_DATA, low_memory=False)
    free = df[df["IS_FREE_CL2"]].copy()
    free["BR_EFF"] = np.where(free["BR_RAW_MGL"].notna(), free["BR_RAW_MGL"], np.where(free["BR_RAW_ND"] == True, 0.01, np.nan))
    req = ["TTHM_SDS", "TOC_FIN", "UV254_FIN", "PH_SDS", "TEMP_SDS", "DSCNT_TM", "CL2_DOSE_PLANT", "BR_EFF"]
    sub = free.dropna(subset=req).copy()
    sub = sub[(sub["TTHM_SDS"] > 0) & (sub["TOC_FIN"] > 0) & (sub["UV254_FIN"] > 0) & (sub["PH_SDS"] > 2.6) & (sub["TEMP_SDS"] > 0) & (sub["DSCNT_TM"] > 0) & (sub["CL2_DOSE_PLANT"] > 0)].reset_index(drop=True)

    y_true = sub["TTHM_SDS"].to_numpy()
    kf = KFold(n_splits=5, shuffle=True, random_state=42)
    pred_random = np.zeros(len(sub))
    for tr_idx, te_idx in kf.split(sub):
        pred_random[te_idx] = fit_predict_log(sub.iloc[tr_idx], sub.iloc[te_idx])

    pred_louo = np.zeros(len(sub))
    for pws in sub["ICRPWSID"].unique():
        mask = (sub["ICRPWSID"] == pws).to_numpy()
        pred_louo[mask] = fit_predict_log(sub.loc[~mask], sub.loc[mask])

    sub["PRED_LOUO"], sub["RESID_LOUO"] = pred_louo, pred_louo - sub["TTHM_SDS"]
    sub["ABS_ERR_LOUO"] = np.abs(sub["RESID_LOUO"])

    util_stats = []
    for pws, g in sub.groupby("ICRPWSID"):
        if len(g) >= 3:
            util_stats.append({
                "ICRPWSID": pws, "UTILNAME": g["UTILNAME"].iloc[0], "MSRC_CAT": g["MSRC_CAT"].iloc[0],
                "EPAREG": g["EPAREG"].iloc[0], "n": len(g), "mean_tthm": float(g["TTHM_SDS"].mean()),
                "rmse_ug_l": float(np.sqrt(np.mean(g["RESID_LOUO"] ** 2))),
                "mae_ug_l": float(g["ABS_ERR_LOUO"].mean()), "bias_ug_l": float(g["RESID_LOUO"].mean()),
            })
    util_df = pd.DataFrame(util_stats).sort_values("rmse_ug_l", ascending=False)
    util_df.to_csv(OUT_UTIL_CSV, index=False)

    sw, gw = sub[sub["MSRC_CAT"] == "SW"].copy(), sub[sub["MSRC_CAT"] == "GW"].copy()
    diag = {}
    for col in ["SUVA_FIN", "SUVA_RAW", "BR_EFF", "ALK_RAW", "CLD", "DCL2_SDS", "TOC_FIN", "UV254_FIN", "DSCNT_TM"]:
        valid = sub[[col, "RESID_LOUO", "ABS_ERR_LOUO"]].dropna()
        if len(valid) >= 20:
            r_abs, p_abs = spearmanr(valid[col], valid["ABS_ERR_LOUO"])
            r_sig, p_sig = spearmanr(valid[col], valid["RESID_LOUO"])
            diag[col] = {"n": int(len(valid)), "spearman_abs_err": float(r_abs), "p_abs_err": float(p_abs), "spearman_signed_resid": float(r_sig), "p_signed_resid": float(p_sig)}

    OUT_JSON.write_text(json.dumps({
        "random_5fold_mixed_utilities": metrics(y_true, pred_random),
        "leave_one_utility_out": metrics(y_true, pred_louo),
        "utility_rmse_quantiles_n_ge_3": {
            "n_utilities": int(len(util_df)), "median_rmse": float(util_df["rmse_ug_l"].median()),
            "p75_rmse": float(util_df["rmse_ug_l"].quantile(0.75)), "p90_rmse": float(util_df["rmse_ug_l"].quantile(0.90)),
            "max_rmse": float(util_df["rmse_ug_l"].max()),
        },
        "sw_to_gw_transfer": metrics(gw["TTHM_SDS"].to_numpy(), fit_predict_log(sw, gw)),
        "gw_to_sw_transfer": metrics(sw["TTHM_SDS"].to_numpy(), fit_predict_log(gw, sw)),
        "residual_spearman_diagnostics": diag,
    }, indent=2))


if __name__ == "__main__":
    main()
