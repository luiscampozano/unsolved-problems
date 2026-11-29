#!/usr/bin/env python3
"""
06_published_equations_verified.py
Published THM equations evaluated off the shelf, with units checked against sources:

- Amy, Chadik & Chowdhury (1987), JAWWA 79(7):89-97, as tabulated in Rodriguez, Serodes & Morin (2000),
  J. Water Supply Res. Technol.-AQUA 49(2):57-73, Table 1: TTHM in umol/L, bromide in ug/L, UV in 1/cm,
  TOC in mg/L, time in h. Converted to ug/L with each sample's measured THM molar mass (median where
  species are missing).
- Amy et al. (1998), raw-water equation, EPA WTP Model v2.0 User's Manual (2001), Eq. 5-130, p. 91.
- Amy et al. (1998), coagulated/treated-water equation, same manual, Eq. 5-138, p. 95.
Both 1998 equations take bromide in ug/L (range 7-600) and time in hours. The share of samples inside
the calibration bounds stated in the manual is reported.
"""
import json
from pathlib import Path
import numpy as np
import pandas as pd
from sklearn.metrics import r2_score

IN_DATA = Path("data/icr_sds_clean.csv")
OUT_JSON = Path("results/06_published_equations_verified.json")
MW = {"CHCL3": 119.38, "BDCM": 163.83, "DBCM": 208.28, "CHBR3": 252.73}


def metrics(y, p):
    return {"n": int(len(y)), "r2": float(r2_score(y, p)), "rmse_ug_l": float(np.sqrt(np.mean((p - y) ** 2))),
            "mae_ug_l": float(np.mean(np.abs(p - y))), "bias_ug_l": float(np.mean(p - y))}


def main() -> None:
    df = pd.read_csv(IN_DATA, low_memory=False)
    f = df[df["IS_FREE_CL2"]].copy()
    f["BR_EFF"] = np.where(f["BR_RAW_MGL"].notna(), f["BR_RAW_MGL"], np.where(f["BR_RAW_ND"] == True, 0.01, np.nan))
    req = ["TTHM_SDS", "TOC_FIN", "UV254_FIN", "PH_SDS", "TEMP_SDS", "DSCNT_TM", "CL2_DOSE_PLANT", "BR_EFF"]
    s = f.dropna(subset=req)
    s = s[(s["TTHM_SDS"] > 0) & (s["TOC_FIN"] > 0) & (s["UV254_FIN"] > 0) & (s["PH_SDS"] > 2.6) & (s["TEMP_SDS"] > 0)
          & (s["DSCNT_TM"] > 0) & (s["CL2_DOSE_PLANT"] > 0)].copy()
    y = s["TTHM_SDS"].to_numpy()
    toc, uv, d, t = s["TOC_FIN"], s["UV254_FIN"], s["CL2_DOSE_PLANT"], s["DSCNT_TM"]
    temp, ph, br_ug = s["TEMP_SDS"], s["PH_SDS"], s["BR_EFF"] * 1000.0

    sp = s[list(MW)].apply(pd.to_numeric, errors="coerce")
    mol = sum(sp[k].clip(lower=0) / MW[k] for k in MW)
    mw = (sp.clip(lower=0).sum(axis=1) / mol).where((mol > 0) & sp.notna().all(axis=1))
    mw_used = mw.fillna(mw.median()).to_numpy()

    amy87_umol = (0.0031 * (uv * toc) ** 0.44 * d ** 0.409 * t ** 0.265 * temp ** 1.06 * (ph - 2.6) ** 0.715 * (br_ug + 1.0) ** 0.0358).to_numpy()
    amy98_raw = (4.121e-2 * toc ** 1.098 * d ** 0.152 * br_ug ** 0.068 * temp ** 0.609 * ph ** 1.601 * t ** 0.263).to_numpy()
    amy98_trt = (23.9 * (toc * uv) ** 0.403 * d ** 0.225 * br_ug ** 0.141 * 1.156 ** (ph - 7.5) * 1.0263 ** (temp - 20.0) * t ** 0.264).to_numpy()

    inb = ((toc >= 1.2) & (toc <= 10.6) & (d >= 1.51) & (d <= 33.55) & (br_ug >= 7) & (br_ug <= 600) & (temp >= 15) & (temp <= 25)
           & (ph >= 6.5) & (ph <= 8.5) & (t >= 2) & (t <= 168)).to_numpy()
    out = {
        "n": int(len(s)), "n_utilities": int(s["ICRPWSID"].nunique()),
        "thm_molar_mass": {"median_g_mol": float(mw.median()), "share_samples_with_all_species": float(mw.notna().mean())},
        "amy_1987_umol_to_ugl_sample_mw": metrics(y, amy87_umol * mw_used),
        "amy_1987_umol_to_ugl_chcl3_only": metrics(y, amy87_umol * MW["CHCL3"]),
        "amy_1998_raw_eq5_130": metrics(y, amy98_raw),
        "amy_1998_treated_eq5_138": metrics(y, amy98_trt),
        "share_within_wtp_manual_bounds": float(inb.mean()),
        "within_bounds": {"amy_1998_raw_eq5_130": metrics(y[inb], amy98_raw[inb]),
                          "amy_1998_treated_eq5_138": metrics(y[inb], amy98_trt[inb])},
    }
    OUT_JSON.write_text(json.dumps(out, indent=2))
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
