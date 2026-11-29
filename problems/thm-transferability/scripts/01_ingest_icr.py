#!/usr/bin/env python3
"""
01_ingest_icr.py
Ingesta, limpieza y auditoría de la base de datos pública US EPA ICR Auxiliary 1
(DBPICR_Aux1.accdb exportada a CSV) para modelado de formación de THM.
"""
import json
from pathlib import Path
import numpy as np
import pandas as pd

DATA_DIR = Path("data/csv")
OUT_DATA = Path("data/icr_sds_clean.csv")
OUT_JSON = Path("results/01_audit_summary.json")
OUT_JSON.parent.mkdir(parents=True, exist_ok=True)


def clean_sentinels(df: pd.DataFrame, cols: list[str]) -> pd.DataFrame:
    df = df.copy()
    for c in cols:
        if c in df.columns:
            s = pd.to_numeric(df[c], errors="coerce")
            df[f"{c}_is_nd"] = (s == -999.0) | (s == -333.0)
            s = s.where(s >= 0, np.nan)
            df[c] = s
    return df


def main() -> None:
    sample = pd.read_csv(DATA_DIR / "TUXSAMPLE.csv", low_memory=False)
    wqp = pd.read_csv(DATA_DIR / "TUXWQP.csv", low_memory=False)
    dbp = pd.read_csv(DATA_DIR / "TUXDBP.csv", low_memory=False)
    disf = pd.read_csv(DATA_DIR / "TUXDISFRES.csv", low_memory=False)
    pltmon = pd.read_csv(DATA_DIR / "TUXPLTMON.csv", low_memory=False)
    utdes = pd.read_csv(DATA_DIR / "TUXUTDES.csv", low_memory=False)
    unpro = pd.read_csv(DATA_DIR / "TUXUNPRO.csv", low_memory=False)

    wqp = clean_sentinels(wqp, ["PH", "ALK", "TURB", "TEMP", "CA_HARD", "T_HARD", "TOC", "UV_254", "BROMIDE", "NH3_N"])
    dbp = clean_sentinels(dbp, ["CHCL3", "BDCM", "DBCM", "CHBR3", "TTHM", "HAA5"])
    disf = clean_sentinels(disf, ["FCL2RES", "TCL2RES"])

    cl2_unpro = unpro[unpro["DIS_NAME"].isin(["CL2", "CL2_ODD"])].copy()
    cl2_unpro["DIS_DOSE"] = pd.to_numeric(cl2_unpro["DIS_DOSE"], errors="coerce")
    cl2_dose = (
        cl2_unpro.groupby(["ICRPWSID", "ICRWTPID", "SAMP_PER"], as_index=False)["DIS_DOSE"]
        .sum()
        .rename(columns={"DIS_DOSE": "CL2_DOSE_PLANT"})
    )

    pltmon_key = ["ICRPWSID", "ICRWTPID", "SAMP_PER"]
    plt_sub = pltmon[pltmon_key + ["MSRC_CAT", "WTP_DIS", "DS_DIS", "CLD", "AL_DOSE", "FE_DOSE"]].drop_duplicates(pltmon_key)
    plt_sub["CLD"] = pd.to_numeric(plt_sub["CLD"], errors="coerce")
    ut_sub = utdes[["ICRPWSID", "PWSID", "UTILNAME", "EPAREG"]].drop_duplicates("ICRPWSID")

    inf = (
        sample[sample["EVNTTYPE"] == "INFLUENT"][["EVENT_ID"] + pltmon_key]
        .merge(wqp[["EVENT_ID", "TOC", "UV_254", "BROMIDE", "BROMIDE_is_nd", "PH", "TEMP", "ALK", "NH3_N"]], on="EVENT_ID", how="left")
        .sort_values("EVENT_ID").drop_duplicates(pltmon_key)
        .rename(columns={"TOC": "TOC_RAW", "UV_254": "UV254_RAW", "BROMIDE": "BR_RAW_MGL", "BROMIDE_is_nd": "BR_RAW_ND", "PH": "PH_RAW", "TEMP": "TEMP_RAW", "ALK": "ALK_RAW", "NH3_N": "NH3_RAW"})
        .drop(columns=["EVENT_ID"])
    )

    fin = (
        sample[sample["EVNTTYPE"] == "FINISH"][["EVENT_ID"] + pltmon_key]
        .merge(wqp[["EVENT_ID", "TOC", "UV_254", "PH", "TEMP"]], on="EVENT_ID", how="left")
        .merge(dbp[["EVENT_ID", "TTHM", "CHCL3", "BDCM", "DBCM", "CHBR3"]], on="EVENT_ID", how="left")
        .merge(disf[["EVENT_ID", "FCL2RES", "TCL2RES"]], on="EVENT_ID", how="left")
        .sort_values("EVENT_ID").drop_duplicates(pltmon_key)
        .rename(columns={"TOC": "TOC_FIN", "UV_254": "UV254_FIN", "PH": "PH_FIN", "TEMP": "TEMP_FIN", "TTHM": "TTHM_FIN", "CHCL3": "CHCL3_FIN", "BDCM": "BDCM_FIN", "DBCM": "DBCM_FIN", "CHBR3": "CHBR3_FIN", "FCL2RES": "FCL2_FIN", "TCL2RES": "TCL2_FIN"})
        .drop(columns=["EVENT_ID"])
    )

    sds = (
        sample[sample["EVNTTYPE"] == "SDS"][["EVENT_ID", "ICRPWSID", "ICRWTPID", "SAMP_PER", "SAMP_QTR", "DSCNT_TM"]]
        .merge(wqp[["EVENT_ID", "PH", "TEMP"]], on="EVENT_ID", how="left")
        .merge(dbp[["EVENT_ID", "TTHM", "TTHM_is_nd", "CHCL3", "BDCM", "DBCM", "CHBR3"]], on="EVENT_ID", how="left")
        .merge(disf[["EVENT_ID", "FCL2RES", "TCL2RES"]], on="EVENT_ID", how="left")
        .rename(columns={"PH": "PH_SDS", "TEMP": "TEMP_SDS", "TTHM": "TTHM_SDS", "TTHM_is_nd": "TTHM_SDS_ND", "FCL2RES": "FCL2_SDS", "TCL2RES": "TCL2_SDS"})
    )

    df = sds.merge(fin, on=pltmon_key, how="left").merge(inf, on=pltmon_key, how="left").merge(plt_sub, on=pltmon_key, how="left").merge(cl2_dose, on=pltmon_key, how="left").merge(ut_sub, on="ICRPWSID", how="left")
    df["DSCNT_TM"] = pd.to_numeric(df["DSCNT_TM"], errors="coerce")
    df["SUVA_FIN"] = np.where(df["TOC_FIN"] > 0, (df["UV254_FIN"] / df["TOC_FIN"]) * 100.0, np.nan)
    df["SUVA_RAW"] = np.where(df["TOC_RAW"] > 0, (df["UV254_RAW"] / df["TOC_RAW"]) * 100.0, np.nan)
    df["DCL2_SDS"] = df["FCL2_FIN"] - df["FCL2_SDS"]
    df["DTHM_SDS"] = df["TTHM_SDS"] - df["TTHM_FIN"]
    df["IS_FREE_CL2"] = (df["WTP_DIS"] == "CL2") & (df["DS_DIS"] == "CL2")
    df.to_csv(OUT_DATA, index=False)

    free = df[df["IS_FREE_CL2"]].copy()
    complete_core = free.dropna(subset=["TTHM_SDS", "TOC_FIN", "UV254_FIN", "PH_SDS", "TEMP_SDS", "DSCNT_TM", "CL2_DOSE_PLANT"])
    complete_br = complete_core.dropna(subset=["BR_RAW_MGL"])
    complete_dcl2 = complete_core.dropna(subset=["FCL2_FIN", "FCL2_SDS"])

    summary = {
        "total_sds_rows": int(len(df)),
        "free_cl2_sds_rows": int(len(free)),
        "free_cl2_utilities": int(free["ICRPWSID"].nunique()),
        "free_cl2_plants": int(free[["ICRPWSID", "ICRWTPID"]].drop_duplicates().shape[0]),
        "free_cl2_by_source": {str(k): int(v) for k, v in free["MSRC_CAT"].value_counts(dropna=False).to_dict().items()},
        "complete_core_rows": int(len(complete_core)),
        "complete_core_utilities": int(complete_core["ICRPWSID"].nunique()),
        "complete_core_by_source": {str(k): int(v) for k, v in complete_core["MSRC_CAT"].value_counts(dropna=False).to_dict().items()},
        "complete_with_bromide_rows": int(len(complete_br)),
        "complete_with_bromide_utilities": int(complete_br["ICRPWSID"].nunique()),
        "complete_with_dcl2_rows": int(len(complete_dcl2)),
        "complete_with_dcl2_utilities": int(complete_dcl2["ICRPWSID"].nunique()),
        "positive_dcl2_rows": int((complete_dcl2["DCL2_SDS"] > 0).sum()),
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2))
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
