# Does ISO 9223 work in Ecuador? Validating the dose–response functions and reanalysis climate against published atmospheric-corrosion measurements

**Ing. Luis Campozano, MBA** — ORCID 0009-0008-4424-9090

*Working draft, 2026-12-09. External audit pending; do not publish yet. The Spanish draft (`borrador-es.md`) is the master version.*

## Abstract

ISO 9223:2012 lets engineers estimate the atmospheric corrosivity category (C1–CX) without exposing specimens. The estimate uses dose–response functions (DRFs) of temperature, relative humidity (RH), SO₂ deposition and chloride deposition. In Ecuador this estimate is used to specify corrosion protection, but it had never been checked against Ecuadorian measurements.

We compiled every open Ecuadorian dataset with complete environmental data:
- the five MICAT stations of 1993–94 (Quito Toro, 1994), transcribed and verified;
- the Puerto López coastal gradient of 2016–17 (Guerra-Mera et al., 2024), with chloride values digitized from a figure.

We also evaluated reanalysis climate (ERA5 and ERA5-Land) against 36 NOAA ISD surface stations, matched hour by hour.

**Results:**
- The carbon-steel DRF got the category right at 4 of the 5 MICAT stations and missed the whole Puerto López transect (6 sites within 1 km that count as one locality): 4 of 6 independent localities. It errs in both directions:
  - it underestimated the industrial site of Esmeraldas by a factor of 3;
  - it overestimated the humid Manabí coast by a factor of 1.8–2.9.
- This performance does not differ from that on 54 other MICAT site-years: 61 % correct categories, a median error of a factor of 1.5, and one in four errors larger than a factor of 2.
- The zinc DRF doubled the measured loss on average.
- ERA5 is 6–7 RH points wetter than the stations in the Andes, because it does not dry out enough in the afternoon. This inflates the time of wetness (TOW). An hour-by-hour correction, validated with the whole target cell left out, reduces the error to about 8 %.
- On the dry coast (Guayaquil, Salinas) the reanalysis doubles the wet hours, and no regional correction fixes it.
- Away from the sea and from industry, climate alone puts the coast and the Andes in C2 for steel, consistent with the measurements in Quito, Guayaquil and Riobamba. For the Amazon, with no measurements, the DRF also gives C2, but this is an extrapolation that contrasts with the C3 that the standard's own informative Table C.1 suggests for low-pollution tropical zones.

**Conclusions:** in Ecuador, **corrosivity is set by chlorides and SO₂, not by climate**. The desk estimate is not enough to specify protection on the coast or near industrial sources. All calculations are reproducible with public scripts.

## 1. Introduction

Atmospheric corrosion of carbon steel and galvanized steel is one of the largest maintenance costs of metal infrastructure. Protection choices (zinc thickness, paint system) start from the site's **corrosivity category**, which ISO 9223:2012 defines from C1 (very low) to CX (extreme).

The standard offers two routes:
- **Determination:** expose standard specimens for one year and measure their mass loss.
- **Estimation:** compute the first-year loss with DRFs from mean temperature, mean humidity, and SO₂ and chloride deposition.

The standard itself warns that the estimate is much more uncertain (−33 % to +50 % for steel) and that its functions were fitted with data from other regions. Even so, estimation is the usual route in practice, because it does not require waiting a year.

**Ecuador:**
- The country took part in the Ibero-American Atmospheric Corrosivity Map (MICAT), with five stations in 1993–94 (Quito Toro, 1994). Those data are not part of the integrated worldwide database used today to fit damage functions (Chico et al., 2017).
- Later local studies covered Quito and Esmeraldas (Cadena et al., 2014) and the Manabí coast (Guerra et al., 2018; Guerra-Mera et al., 2024).
- Between 2017 and 2021 an EPN project (PIJ-17-02, F. Cadena) ran exposure stations in nine cities, with categories from C2 to C4, and proposed a "Mapa de corrosividad atmosférica del Ecuador" (atmospheric corrosivity map of Ecuador) that, according to its closing record, was submitted for funding. We found no published map.
- To our knowledge, **no one had compared the ISO 9223 estimate with Ecuadorian measurements**, nor checked whether reanalysis climate (ERA5), the natural basis for a national map, reproduces the variables the standard needs.

**This work answers three questions:**
1. How wrong is the ISO 9223 DRF at Ecuadorian sites with complete data?
2. Can ERA5 provide the TOW and humidity the standard uses, and can it be corrected with stations?
3. What does this imply for specifying and auditing corrosion protection in the country?

## 2. Data

| Dataset | Content | Script or check |
|---|---|---|
| MICAT Ecuador 1993–94 | 5 stations: T, RH, TOW, SO₂, Cl, steel and zinc loss (3 specimens) | `data/micat_ecuador_1993_94.csv`, `v01` |
| Puerto López 2016–17 | 7 sites: steel (Table 5) and dry-plate chloride (Fig. 3, digitized) | `f10a`, `f10b` |
| MICAT, other countries | 54 steel site-years (Chico et al. 2017, Table 6) | `v03` (against the Europe PMC XML) |
| ERA5 0.25° hourly | 1993–94 and 2015–24, Ecuador box, NCAR mirror on AWS | `f1`, `f8a`, `f13a`, `f13c` |
| ERA5-Land 0.1° | 5 MICAT stations, via Open-Meteo | `f2c` |
| NOAA ISD-Lite | 80 Ecuadorian stations, hourly or synoptic | `f7a`–`f7d` |
| Chloride inventory | 28 published Ecuadorian chloride measurements | `data/inventario_cloruros_ecuador.csv` |
| ISO 9223:2012 | Equations (1) and (2); Tables 2, 3, A.1, B.1, B.3 and B.4 | `src/iso9223.py`, `v02` |

## 3. Methods

**DRF test:**
- **Test A:** equations (1), for steel, and (2), for zinc, evaluated with the **measured** variables at each site and compared with the measured first-year loss (mean of three specimens).
- **Test B:** the same with reanalysis T and RH. T was corrected for elevation at 6.5 K/km.
- At Puerto López, SO₂ was not measured; we assumed Pd = 1.5 mg/m²·d, with sensitivity runs from 0.7 to 5. Dry-plate chloride was used as measured and also converted to wet-candle equivalent with the factor 2.40, the ratio measured on the same coast (CENIC, 2016).
- **Metrics:** the DRF/measured ratio (geometric mean and the spread of its log) and category agreement according to Table 2.
- **Context:** the same test was applied to 54 MICAT site-years from other countries.
- A Monte Carlo with typical input measurement errors separated measurement error from function error.

**Climate:**
- TOW is the number of hours with RH > 80 % and T > 0 °C (ISO 9223, Annex B). It was computed from hourly ERA5 at 0.25° (Hersbach et al., 2020), read from the public NSF NCAR mirror. At the MICAT stations we also used ERA5-Land at 0.1° (Muñoz-Sabater et al., 2021).
- Validation used 80 Ecuadorian stations from the NOAA Integrated Surface Database (Smith et al., 2011), compared with ERA5 **at the same hours**.
- Correction: four models of the RH bias (none, regional median, linear in the elevation difference, both), validated by leaving out **the whole ERA5 cell** of the target station. Then a correction by local hour and region.
- The corrected TOW was validated against hourly stations (2015–2024) and against the MICAT thesis TOW (1993–94).

**Baseline category:**
- DRF with the corrected 2015–2024 climate and background pollution of Pd = 1.5 and Sd = 2 mg/m²·d, the values MICAT measured inland.
- Uncertainty band from Table A.1 of the standard.

**Reproducibility:** all heavy computing ran on GitHub Actions, with at most 8 machines. Every number is regenerated by a script in the repository.

## 4. Results

### 4.1 Steel DRF versus measurements

| Group | n | DRF/measured ratio (geometric mean) | Correct category |
|---|---|---|---|
| Ecuador MICAT 1993–94 | 5 | 0.87 | 4/5 |
| Ecuador Puerto López (dry-plate Cl) | 6 sites, 1 transect | 1.76 | 0/6 (0/1 locality) |
| MICAT, other countries | 54 | 0.79 | 33/54 |

Among the other MICAT countries the median error is a factor of 1.5 and 26 % of measurements are off by more than a factor of 2. Input measurement errors explain only about 6 % of the variance (F14), so **the error is structural to the function**. Figure 1: `results/f11/fdr_vs_medido.png`.

### 4.2 Zinc DRF

DRF/measured ratio: 2.08 (geometric mean, n = 5). The MICAT zinc specimen was galvanized steel, not pure zinc.

### 4.3 Reanalysis versus stations

**TOW in the MICAT period:**

| Site | Thesis | ISD airport | ERA5, same hours |
|---|---|---|---|
| Guayaquil | 2,800 h | 3,042 h | 5,268 h |

**Median RH bias of ERA5:** Andes +6.5 points; coast −2.4 points (range −6 to +7).

**Diurnal cycle:** in the Andes, ERA5 is 12–19 points too wet in the afternoon. Figure 2: `results/f12/ciclo_diario_2020.png`.

### 4.4 Correction and TOW map

**Mean absolute TOW error** (9 validation sites):

| Correction | Andes | Coast |
|---|---|---|
| None | 782 h | 1,708 h |
| Constant | 486 h | 1,708 h |
| Hourly | **385 h** | 2,312 h (worse) |

Figure 3: `results/f13/mapa_tow_final.png`.

### 4.5 Baseline category and the role of chlorides

- Steel: C2 in all 373 mainland cells, in 15 of 16 background-pollution scenarios (F9b). Measurements support it on the coast and in the Andes; in the Amazon (119 cells) it is an unmeasured DRF extrapolation, and the standard's informative Table C.1 assigns C3 to low-pollution tropical zones.
- Zinc: the category depends on the assumed background; in the Amazon the DRF gives C3 in 101 of 119 cells.
- DRF chloride thresholds on the coast: C3 from about 16 mg/m²·d, C4 from about 59 and C5 from about 133.

## 5. Discussion

**The desk estimate is not enough to specify protection.**
- The steel DRF got 4 of 6 independent Ecuadorian localities right: 4 of 5 MICAT stations and none of the 6 Puerto López sites, which share climate, year and assumptions and therefore count as one locality.
- Its error has no fixed sign: it underestimates where industrial pollution is not captured by the measured SO₂ (in Esmeraldas, matching would require 17 times the measured SO₂) and overestimates on the very humid Manabí coast.
- The pattern matches the rest of MICAT.

**Climate does not separate categories in Ecuador.**
- Inland, the corrected climate leaves steel in C2, as measured in Quito, Guayaquil and Riobamba. The Amazon has no measurements, and the standard's informative Table C.1 would suggest C3 there: it needs field data.
- TOW is almost always τ4–τ5, with the boundary between them inside the uncertainty band.
- Categories are set by **chloride deposition** on the coast and by **SO₂ and other pollutants** near industry. A useful national map must above all be a chloride map.
- It requires 12-month measurements: short exposures of 12–17 days (Monge, 1990) gave values 12–43 times the MICAT annual means at the same places.
- Year-to-year climate variability (2015–2024) changes the estimate by only 2–4 % (F15).

**Reanalysis needs correction.**
- ERA5 captures the humid Andean nights but not the afternoon drying: its diurnal humidity cycle has about half the real amplitude, which inflates TOW.
- An hourly regional correction transfers between Andean stations.
- On the coast the error changes sign between nearby sites (Guayaquil versus Manta and Salinas), because the 0.25° cell mixes ocean, coastal desert and estuary. No regional correction is possible there without local stations.

**Limitations:**
- Few complete sites (11), each with a single year of exposure.
- Galvanized MICAT zinc specimens.
- Dry-plate chloride and unmeasured SO₂ at Puerto López. Its single area-wide RH of 92 % is near the top of the fitting range (93 %); an RH of 71–81 % would make the DRF match the measurement, and the ERA5 cell gives 84.5 %. The transect result is sensitive to that value.
- Daytime-only ISD stations.
- Some choices (the Andes elevation threshold, two excluded stations) were made after seeing the data and are declared in the journal.

**Audit implications** (`GUIA-AUDITORIA.md`):
- Do not accept a C2 justified only by the DRF or a climate map within about 1 km of the sea or near industry.
- When the decision depends on the category, measure: one-year specimens, or at least 12 months of chloride and SO₂ deposition.

## 6. Conclusions

1. The ISO 9223 steel DRF gets the category right at 4 of 6 Ecuadorian localities with complete data and errs in both directions (it underestimates industrial Esmeraldas and overestimates the humid Manabí coast). Across Ibero-America it is right 61 % of the time, with a median error of a factor of 1.5 and one in four measurements off by more than a factor of 2.
2. The zinc DRF tends to double the measured loss.
3. ERA5 is too wet in the Andes, especially in the afternoon. A validated hourly correction reduces the TOW error to about 8 %. No regional correction works on the dry coast.
4. Away from the sea and from industry, the coast and the Andes are C2 for steel; the Amazon still has to be measured. **Chlorides and SO₂ set the country's corrosivity.** The next scientific step is a coastal chloride-deposition map (`PLAN-CAMPANA-CLORUROS.md`).

## Contributions and use of AI

- **Ing. Luis Campozano, MBA:** problem definition, engineering and audit judgment, sources (Quito Toro thesis, ISO 9223 copy), scope decisions and review.
- **Claude (Anthropic, Opus 5.5):** literature search and reading, data transcription and verification, code, GitHub Actions computing and drafting.
- **Gemini Hydrogen (Google):** independent audit *(pending)*.

The author is responsible for the content.

## Data and code availability

Repository `luiscampozano/unsolved-problems`, folder `problems/atmospheric-corrosivity-ecuador/`. ISO 9223 is not redistributed.

## References

Same list as `borrador-es.md` (15 references, all checked by DOI or link).
