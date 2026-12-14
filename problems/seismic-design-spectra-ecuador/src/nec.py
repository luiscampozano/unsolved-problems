"""NEC-SE-DS (2015, vigente) transcrita a código.

Fuente oficial leída: copia publicada por el Ministerio de Infraestructura y Transporte (2026),
https://www.mit.gob.ec/wp-content/uploads/downloads/2026/03/2.-NEC-SE-DS-Peligro-Sismico-Diseno-sismorresistente.pdf
(SHA-256 del PDF en data/catalog/nec_fuente.json).  Es idéntica en contenido técnico a la edición
expedida por Acuerdos Ministeriales 0028 y 0047 de 2014.

Tablas transcritas: Tabla 1 (Z), Tablas 3-5 (Fa, Fd, Fs), sección 3.3.1 (espectro), Tabla 15/16 (R),
sección 6.3.3 (Ct, alfa), Tabla 19 (Z por población, solo las poblaciones de las estaciones usadas).

Borrador NEC-SE-DS 2024 (no oficial): Sa = 2.4 Z Fa, Tc = 0.45 Fs Fd / Fa, según la tesis UPS
Guayaquil 2026 (UPS-GT007485).  Se incluye solo como curva de sensibilidad, marcada como no oficial.
"""
import numpy as np

ZONAS = ["I", "II", "III", "IV", "V", "VI"]
Z_ZONA = {"I": 0.15, "II": 0.25, "III": 0.30, "IV": 0.35, "V": 0.40, "VI": 0.50}

# Tablas 3, 4, 5: filas por tipo de suelo, columnas por zona I..VI
FA = {"A": [0.9] * 6, "B": [1.0] * 6,
      "C": [1.4, 1.3, 1.25, 1.23, 1.2, 1.18],
      "D": [1.6, 1.4, 1.3, 1.25, 1.2, 1.12],
      "E": [1.8, 1.4, 1.25, 1.1, 1.0, 0.85]}
FD = {"A": [0.9] * 6, "B": [1.0] * 6,
      "C": [1.36, 1.28, 1.19, 1.15, 1.11, 1.06],
      "D": [1.62, 1.45, 1.36, 1.28, 1.19, 1.11],
      "E": [2.1, 1.75, 1.7, 1.65, 1.6, 1.5]}
FS = {"A": [0.75] * 6, "B": [0.75] * 6,
      "C": [0.85, 0.94, 1.02, 1.06, 1.11, 1.23],
      "D": [1.02, 1.06, 1.11, 1.19, 1.28, 1.40],
      "E": [1.5, 1.6, 1.7, 1.8, 1.9, 2.0]}

ETA = {"costa": 1.80, "sierra": 2.48, "esmeraldas": 2.48, "galapagos": 2.48, "oriente": 2.60}

# R (Tablas 15-16) para acero
R_ACERO = {"porticos_especiales_acero_laminado": 8.0, "acero_conformado_frio_2pisos": 2.5}
# Periodo aproximado Ta = Ct * hn**alfa (sección 6.3.3)
CT_ALFA = {"acero_sin_arriostrar": (0.072, 0.8), "acero_arriostrado": (0.073, 0.75)}


def zona_de_Z(Z):
    for k, v in Z_ZONA.items():
        if abs(v - Z) < 1e-9:
            return k
    if Z >= 0.5:
        return "VI"
    raise ValueError(f"Z={Z} no corresponde a una zona")


def clase_suelo(vs30):
    """Tabla 2 por Vs30 (m/s)."""
    if vs30 >= 1500: return "A"
    if vs30 >= 760: return "B"
    if vs30 >= 360: return "C"
    if vs30 >= 180: return "D"
    return "E"


def coeficientes(Z, suelo):
    i = ZONAS.index(zona_de_Z(Z))
    return FA[suelo][i], FD[suelo][i], FS[suelo][i]


def espectro_nec15(T, Z, suelo, region, rama_t0=False):
    """Espectro elástico de diseño NEC-15 (fracción de g), 5 % de amortiguamiento.

    Por defecto, techo plano desde T = 0 (modo fundamental, sección 3.3.1).  La NEC define además una
    rama ascendente Sa = Z Fa [1 + (eta-1) T/T0] para T <= T0 = 0.10 Fs Fd/Fa, pero "para análisis
    dinámico y, únicamente para evaluar la respuesta de los modos de vibración diferentes al modo
    fundamental".  rama_t0=True la aplica (análisis de sensibilidad pedido por la auditoría)."""
    T = np.asarray(T, dtype=float)
    Fa, Fd, Fs = coeficientes(Z, suelo)
    eta = ETA[region]
    r = 1.5 if suelo == "E" else 1.0
    Tc = 0.55 * Fs * Fd / Fa
    Sa = np.where(T <= Tc, eta * Z * Fa, eta * Z * Fa * (Tc / np.maximum(T, 1e-9)) ** r)
    if rama_t0:
        T0 = 0.10 * Fs * Fd / Fa
        Sa = np.where(T <= T0, Z * Fa * (1 + (eta - 1) * T / T0), Sa)
    return Sa


def espectro_borrador24(T, Z, suelo):
    """Borrador NEC-SE-DS 2024 (NO OFICIAL) según tesis UPS 2026: Sa=2.4 Z Fa; Tc=0.45 Fs Fd/Fa.
    Se asume que Z, Fa, Fd, Fs no cambian (no se dispone del texto del borrador)."""
    T = np.asarray(T, dtype=float)
    Fa, Fd, Fs = coeficientes(Z, suelo)
    r = 1.5 if suelo == "E" else 1.0
    Tc = 0.45 * Fs * Fd / Fa
    return np.where(T <= Tc, 2.4 * Z * Fa, 2.4 * Z * Fa * (Tc / np.maximum(T, 1e-9)) ** r)


def periodo_aprox(hn, tipo):
    ct, a = CT_ALFA[tipo]
    return ct * hn ** a


# Estaciones con registros públicos (IRIS). Población de la Tabla 19 más cercana y la línea
# del texto extraído (pdftotext -layout) donde aparece; región para eta por provincia.
ESTACIONES_NEC = {
    "EC.ARNL": dict(poblacion="ARENILLAS (El Oro)", Z=0.40, region="costa", linea_tabla19=5176),
    "EC.SALI": dict(poblacion="SALINAS (Santa Elena)", Z=0.50, region="costa", linea_tabla19=5903),
    "EC.COHC": dict(poblacion="LA TRONCAL (Cañar)", Z=0.40, region="sierra", linea_tabla19=4881),
    "EC.MCRA": dict(poblacion="MACARA (Loja)", Z=0.35, region="sierra", linea_tabla19=5455),
    "EC.ZUMB": dict(poblacion="ZUMBA (Zamora Chinchipe)", Z=0.25, region="oriente", linea_tabla19=6103),
    "EC.BOSC": dict(poblacion="GRAL. LEONIDAS PLAZA, Limón Indanza (Morona Santiago); la más cercana listada",
                    Z=0.30, region="oriente", linea_tabla19=5672),
    "IU.OTAV": dict(poblacion="OTAVALO (Imbabura)", Z=0.40, region="sierra", linea_tabla19=5433),
    # CM.TUM y CM.FLO2 están en Colombia: no se comparan con la NEC (sí entran a residuos de GMPE).
}
