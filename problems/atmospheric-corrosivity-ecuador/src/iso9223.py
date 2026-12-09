"""Funciones de la ISO 9223:2012 usadas en este problema.

Fuente: ISO 9223:2012(E), "Corrosion of metals and alloys - Corrosivity of
atmospheres - Classification, determination and estimation".
  - Tabla 2: velocidades de corrosión del primer año por categoría (µm/a).
  - Cláusula 8.2, ecuaciones (1) acero al carbono y (2) zinc: funciones
    dosis-respuesta (FDR). r_corr en µm/a; T en °C (media anual);
    RH en % (media anual); Pd = depósito de SO2 y Sd = depósito de Cl-,
    ambos en mg/(m²·d) (medias anuales).
  - Tabla 3: intervalos de los datos con que se ajustaron las FDR.
  - Tabla A.1: incertidumbre de la estimación por FDR: -33 % a +50 %
    (acero y zinc).
  - Tabla B.1: niveles de tiempo de humectación tau1..tau5 (h/año).
  - Tablas B.3 y B.4: niveles de SO2 (P0..P3) y de cloruros (S0..S3).
La norma es de pago; aquí solo se transcriben las ecuaciones y los
límites, con su cita. La norma no se incluye en el repositorio.
"""
import math

# Tabla 2 (µm/a): límites superiores de C1..CX
LIM_ACERO = [1.3, 25, 50, 80, 200, 700]
LIM_ZINC = [0.1, 0.7, 2.1, 4.2, 8.4, 25]
CATS = ["C1", "C2", "C3", "C4", "C5", "CX"]

# Tabla 3: intervalos de ajuste de las FDR
RANGO_FDR = {"T": (-17.1, 28.7), "RH": (34, 93), "Pd": (0.7, 150.4), "Sd": (0.4, 760.5)}

# Tabla A.1: incertidumbre de la estimación (factor multiplicativo)
INC_EST = (1 - 0.33, 1 + 0.50)


def r_acero(T, RH, Pd, Sd):
    """Ec. (1) ISO 9223:2012, acero al carbono, µm/a."""
    f = 0.150 * (T - 10) if T <= 10 else -0.054 * (T - 10)
    return (1.77 * Pd ** 0.52 * math.exp(0.020 * RH + f)
            + 0.102 * Sd ** 0.62 * math.exp(0.033 * RH + 0.040 * T))


def r_zinc(T, RH, Pd, Sd):
    """Ec. (2) ISO 9223:2012, zinc, µm/a."""
    f = 0.038 * (T - 10) if T <= 10 else -0.071 * (T - 10)
    return (0.0129 * Pd ** 0.44 * math.exp(0.046 * RH + f)
            + 0.0175 * Sd ** 0.57 * math.exp(0.008 * RH + 0.085 * T))


def categoria(r, metal):
    """Categoría C1..CX a partir de r_corr (µm/a), Tabla 2."""
    lim = LIM_ACERO if metal == "acero" else LIM_ZINC
    for c, l in zip(CATS, lim):
        if r <= l:
            return c
    return ">CX"


def nivel_tow(h):
    """Tabla B.1: nivel de tiempo de humectación (h/año)."""
    for n, l in (("t1", 10), ("t2", 250), ("t3", 2500), ("t4", 5500)):
        if h <= l:
            return n
    return "t5"


def nivel_so2(Pd):
    """Tabla B.3 (deposición, mg/(m²·d))."""
    for n, l in (("P0", 4), ("P1", 24), ("P2", 80), ("P3", 200)):
        if Pd <= l:
            return n
    return ">P3"


def nivel_cl(Sd):
    """Tabla B.4 (deposición, mg/(m²·d))."""
    for n, l in (("S0", 3), ("S1", 60), ("S2", 300), ("S3", 1500)):
        if Sd <= l:
            return n
    return ">S3"


def fuera_de_rango(T, RH, Pd, Sd):
    """Lista de variables fuera del intervalo de ajuste (Tabla 3)."""
    v = {"T": T, "RH": RH, "Pd": Pd, "Sd": Sd}
    return [k for k, (a, b) in RANGO_FDR.items() if not (a <= v[k] <= b)]


def rh_magnus(T_K, Td_K):
    """Humedad relativa (%) desde T y punto de rocío (K), fórmula de
    saturación sobre agua del IFS de ECMWF (Tetens, a1=611.21 Pa,
    a3=17.502, a4=32.19 K, T0=273.16 K). Acepta arreglos numpy."""
    import numpy as np
    es = lambda t: 611.21 * np.exp(17.502 * (t - 273.16) / (t - 32.19))
    return 100.0 * es(Td_K) / es(T_K)
