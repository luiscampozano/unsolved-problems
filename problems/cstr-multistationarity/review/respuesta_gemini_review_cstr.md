# Respuesta a la revisión de Gemini (gemini_review_cstr.md)

Fecha: 2026-12-02.

| Observación | Gravedad | Estado | Corrección |
|---|---|---|---|
| `CSTR.Cert3_1` no está importado en `lean/CSTR.lean` (redes 16, 25, 28, 37, 38, 44, 46, 57, 64, 79) | Alta | RESUELTA | Importado en `lean/CSTR.lean`; el módulo compila (235 s) y entra en la compilación completa. |
| Redes 911 y 1103 sin testigo en Lean | Alta | RESUELTA | Testigos racionales explícitos en `lean/CSTR/Catalog3ThreeLast.lean` (`net_911`, `net_1103`), comprobados con `decide +kernel`; solo axiomas estándar. Se hallaron con un programa lineal en (k, u, d) para puntos fijos x ≠ y (`scripts/hand_witness/`). En la 1103, A está desacoplada, así que los dos estados comparten A. |
| README dice que las 557 por certificados están todas en el chequeo completo | Media | RESUELTA | Con `Cert3_1` importado es cierto; la tabla de 3 especies ahora atribuye los 758 heredados a sus módulos. |
| `jac` y `detL` sin puente formal a `Matrix.det` | Baja | RESUELTA | `CSTR.detL_eq_det` (detL = `Matrix.det`), `CSTR.jac_is_jacobian` (cada entrada de `jac` es la derivada parcial `HasDerivAt` del campo real) y `CSTR.NondegMultistationary.real` (`NondegBridge.lean`, `NondegBridge2.lean`). |
| `unique_<id>` sin `hu` | Informativa | Sin cambio | Enunciado más fuerte, como señala la revisión. |

Comprobación de cobertura después de las correcciones: los 1.360 módulos alcanzables desde `CSTR.lean` contienen un teorema para cada una de las 1.863 redes (1.022 testigos de multiestacionariedad, el resto pruebas de unicidad).
