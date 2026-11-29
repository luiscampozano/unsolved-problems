#!/usr/bin/env python3
"""
02_reproduce_amy.py
Paso (a): Reproducción de modelos empíricos publicados:
- Amy et al. (1987) en umol/L convertido a ug/L (masa molar CHCl3 = 119.38 g/mol)
- Amy et al. (1998) según manual oficial EPA WTP Model v2.0 (exponente t^0.263)
- Sohn et al. (2004) variante UV254
- Ajuste log-lineal en Región EPA 4 evaluado con LOUO dentro de la región vs. traslado a otras regiones.
"""
import json
from pathlib import Path
import numpy as np
import pandas as pd
from sklearn.linear_model import LinearRegression
from sklearn.metrics import mean_absolute_error, mean_squared_error, r2_score

IN_DATA = Path("data/icr_sds_clean.csv")
OUT_JSON = Path("results/02_reproduce_amy.json")


def metrics(y_true: np.ndarray, y_pred: np.ndarray) -> dict:
    return {
        "n": int(len(y_true)),
        "r2": float(r2_score(y_true, y_pred)),
        "rmse_ug_l": float(np.sqrt(mean_squared_error(y_true, y_pred))),
        "mae_ug_l": float(mean_absolute_error(y_true, y_pred)),
        "mape_pct": float(np.mean(np.abs((y_true - y_pred) / np.maximum(y_true, 1.0))) * 100.0),
        "bias_ug_l": float(np.mean(y_pred - y_true)),
    }


def build_X(df_in: pd.DataFrame) -> np.ndarray:
    return np.column_stack([
        np.log(df_in["TOC_FIN"].to_numpy()),
        np.log(df_in["UV254_FIN"].to_numpy()),
        np.log(df_in["CL2_DOSE_PLANT"].to_numpy()),
        np.log(df_in["DSCNT_TM"].to_numpy()),
        np.log(df_in["TEMP_SDS"].to_numpy()),
        np.log(df_in["PH_SDS"].to_numpy()),
        np.log(df_in["BR_EFF"].to_numpy() + 0.01),
    ])


def main() -> None:
    df = pd.read_csv(IN_DATA, low_memory=False)
    free = df[df["IS_FREE_CL2"]].copy()
    free["BR_EFF"] = np.where(free["BR_RAW_MGL"].notna(), free["BR_RAW_MGL"], np.where(free["BR_RAW_ND"] == True, 0.01, np.nan))
    req = ["TTHM_SDS", "TOC_FIN", "UV254_FIN", "PH_SDS", "TEMP_SDS", "DSCNT_TM", "CL2_DOSE_PLANT", "BR_EFF"]
    sub = free.dropna(subset=req).copy()
    sub = sub[(sub["TTHM_SDS"] > 0) & (sub["TOC_FIN"] > 0) & (sub["UV254_FIN"] > 0) & (sub["PH_SDS"] > 2.6) & (sub["TEMP_SDS"] > 0) & (sub["DSCNT_TM"] > 0) & (sub["CL2_DOSE_PLANT"] > 0)].copy()

    y, toc, uv, d, t, temp, ph, br_mgl = (
        sub["TTHM_SDS"].to_numpy(), sub["TOC_FIN"].to_numpy(), sub["UV254_FIN"].to_numpy(),
        sub["CL2_DOSE_PLANT"].to_numpy(), sub["DSCNT_TM"].to_numpy(), sub["TEMP_SDS"].to_numpy(),
        sub["PH_SDS"].to_numpy(), sub["BR_EFF"].to_numpy()
    )

    pred_amy87_umol = 0.0031 * ((uv * toc) ** 0.44) * (d ** 0.409) * (t ** 0.265) * (temp ** 1.06) * ((ph - 2.6) ** 0.715) * ((br_mgl + 1.0) ** 0.0358)
    pred_amy87_ugl = pred_amy87_umol * 119.38

    pred_amy98_ugl = 0.04121 * (toc ** 1.098) * (d ** 0.152) * ((br_mgl * 1000.0) ** 0.068) * (temp ** 0.609) * (ph ** 1.601) * (t ** 0.263)
    pred_amy98_mgl = 0.04121 * (toc ** 1.098) * (d ** 0.152) * (br_mgl ** 0.068) * (temp ** 0.609) * (ph ** 1.601) * (t ** 0.263)
    pred_sohn_uv_ugl = 0.42 * (uv ** 0.482) * (d ** 0.339) * ((br_mgl * 1000.0) ** 0.023) * (temp ** 0.617) * (ph ** 1.609) * (t ** 0.26)

    sw = sub[sub["MSRC_CAT"] == "SW"].copy()
    top_reg = int(sw["EPAREG"].value_counts().index[0])
    hom = sw[sw["EPAREG"] == top_reg].reset_index(drop=True)

    X_hom, y_hom_log = build_X(hom), np.log(hom["TTHM_SDS"].to_numpy())
    reg = LinearRegression().fit(X_hom, y_hom_log)
    smear = float(np.mean(np.exp(y_hom_log - reg.predict(X_hom))))
    pred_hom_insample = np.exp(reg.predict(X_hom)) * smear

    pred_hom_louo = np.zeros(len(hom))
    for pws in hom["ICRPWSID"].unique():
        m = (hom["ICRPWSID"] == pws).to_numpy()
        r_loc = LinearRegression().fit(X_hom[~m], y_hom_log[~m])
        sm_loc = float(np.mean(np.exp(y_hom_log[~m] - r_loc.predict(X_hom[~m]))))
        pred_hom_louo[m] = np.exp(r_loc.predict(X_hom[m])) * sm_loc

    other_reg = sw[sw["EPAREG"] != top_reg].copy()
    pred_other_reg = np.exp(reg.predict(build_X(other_reg))) * smear

    m_louo_in = metrics(hom["TTHM_SDS"].to_numpy(), pred_hom_louo)
    m_other = metrics(other_reg["TTHM_SDS"].to_numpy(), pred_other_reg)
    degrad_pct = ((m_other["rmse_ug_l"] - m_louo_in["rmse_ug_l"]) / m_louo_in["rmse_ug_l"]) * 100.0

    results = {
        "n_total_usable": int(len(sub)),
        "n_utilities": int(sub["ICRPWSID"].nunique()),
        "published_off_the_shelf": {
            "amy_1987_umol_to_ugl": metrics(y, pred_amy87_ugl),
            "amy_1998_br_mgl_t0263": metrics(y, pred_amy98_mgl),
            "amy_1998_br_ugl_t0263": metrics(y, pred_amy98_ugl),
            "sohn_2004_uv_ugl": metrics(y, pred_sohn_uv_ugl),
        },
        "homogeneous_subset_fit": {
            "epa_region": top_reg,
            "n_utilities_hom": int(hom["ICRPWSID"].nunique()),
            "in_region_insample_metrics": metrics(hom["TTHM_SDS"].to_numpy(), pred_hom_insample),
            "in_region_louo_metrics": m_louo_in,
            "transferred_to_other_regions_sw": m_other,
            "cross_region_rmse_degradation_vs_louo_pct": float(degrad_pct),
            "smearing_factor": smear,
            "intercept": float(reg.intercept_),
            "coefficients": dict(zip(["ln_TOC", "ln_UV254", "ln_Cl2Dose", "ln_t", "ln_T", "ln_pH", "ln_Br"], [float(c) for c in reg.coef_])),
        },
    }
    OUT_JSON.write_text(json.dumps(results, indent=2))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
