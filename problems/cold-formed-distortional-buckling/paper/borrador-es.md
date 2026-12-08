# BORRADOR (no publicar): efecto de las tolerancias dimensionales de la NTE INEN 1623 en la resistencia al pandeo distorsional de perfiles G conformados en frío

**Autor:** Ing. Luis Campozano, MBA (ORCID 0009-0008-4424-9090)
**Estado:** borrador interno del 2026-12-08. Falta la auditoría independiente de Gemini y la versión en inglés. Los números salen de los scripts de `problems/cold-formed-distortional-buckling/` y su respaldo está en `REVIEW.md`.

## Resumen
Los perfiles G (canal con labios) conformados en frío se fabrican y certifican en Ecuador según la NTE INEN 1623:2015. Esta norma admite tolerancias **absolutas** en altura, ala y pestaña (±1,5 mm), de ±5 % en el espesor, un radio interior entre 1e y 3e, y ±2° en los ángulos entre caras.

Para los 88 perfiles G del Anexo A calculamos el efecto de cada tolerancia en la resistencia nominal al pandeo distorsional, según el Método de Resistencia Directa (DSM) de AISI S100. Las cargas críticas elásticas se obtuvieron por franjas finitas (pyCUFSM) y el método se validó contra los ejemplos publicados de la AISI DSM Design Guide.

**Compresión pura:**
- El pandeo distorsional controla en 69 de 88 perfiles.
- La combinación más desfavorable de tolerancias que la norma acepta reduce la resistencia entre 8 y 16 % (media 12,7 %).

**Flexión:**
- Controla en 17 perfiles, con reducciones de 13 a 15 %.

**Hallazgos generales:**
- Los efectos de cada tolerancia se combinan casi linealmente: el error (lineal − real)/real va de −1,5 % a +0,5 %. Eso permite un criterio de auditoría simple, basado en las medidas promedio del lote.
- Si la producción está centrada en el nominal, la variabilidad por tolerancias (coeficiente de variación de 0,02 a 0,04) queda dentro del 0,05 que supone la AISI. **El riesgo está en el sesgo sistemático**, sobre todo del espesor, no en la amplitud de las tolerancias.

## 1. Introducción
- Qué es el pandeo distorsional y por qué importa en correas y montantes. Referencias: Lau & Hancock 1987; Schafer & Peköz 1999; Schafer 2002, 2008.
- El DSM y el cálculo de la carga crítica por franjas finitas (Ádány & Schafer 2006). Qué pasa cuando el modo distorsional no se distingue (DSM Design Guide, sec. 3.3.2).
- **Antecedentes sobre tolerancias:**
  - Sadovský et al. 2012 y Sadovský & Kriváček 2017: imperfecciones de forma, una sola sección.
  - Yao 2017: un factor geométrico agregado.
  - Fischer & Schafer 2016: Monte Carlo con tolerancias de EE. UU. sobre 3 secciones, sin criterio de inspección.
  - Aktepe & Guldur Erkal 2023: revisión.
- **Lo que aporta este trabajo:**
  1. las tolerancias de la NTE INEN 1623 sobre todo su Anexo A;
  2. el ángulo y el radio incluidos;
  3. la superposición lineal comprobada;
  4. herramientas de auditoría por lote.

## 2. Método
- **Geometría:** línea media con radios interiores y desvíos angulares simétricos (`nodos_g`). Se corrigió un defecto de pyCUFSM 0.2.0 que acortaba el labio superior.
- **Carga crítica distorsional:** primer modo de franjas finitas evaluado en la media onda Lcr de la solución a mano de Schafer, el método recomendado por la DSM Design Guide para modos no nítidos.
  - La solución a mano se verificó contra los 21 valores intermedios publicados.
  - En los 65 perfiles con mínimo nítido, los dos métodos coinciden en 0,15 % de media. Los otros 23 no tienen mínimo nítido, y por eso se usa Lcr_mano.
- **Resistencia:** curvas DSM de columna y viga (AISI S100), verificadas con los ejemplos 8.1-1, 8.1-4 y 8.2-1. Material: E = 200 GPa, ν = 0,3, fy = 250 MPa; control adicional con 340 MPa.
- **Variantes:** cada tolerancia de la §6.1 en su límite (15 variantes por perfil) y la esquina más desfavorable. Cálculo en GitHub Actions; reproducible con los scripts del repositorio.

## 3. Validación
| Prueba | Publicado | Este trabajo |
|---|---|---|
| Pcrl/Py, 9CS2.5x059 | 0,12 | 0,1215 |
| Pcrd/Py en Lcr_mano | 0,27 | 0,2745 |
| Mcrd/My y Mcrl/My | 0,85 y 0,67 | 0,851 y 0,668 |
| Pnd, Mnd (DSM) | 19,6 kip; 93 y 103 kip-in | 19,58; 93,0 y 103,1 |
| Euler global (L ≥ 400 in) | analítico | error ≤ 0,13 % |

**Ensayos de Santos (2017):** 23 columnas con falla distorsional. La carga crítica en ANSYS queda entre nuestras idealizaciones de apoyo simple y de empotramiento. El DSM sobrestima esas columnas (Pu/Pnd = 0,79), así que los resultados se presentan como **cambios relativos**.

## 4. Resultados
![Peor esquina](fig_esquina_es.png)

**Una tolerancia a la vez, compresión (69 perfiles):**
- espesor −5 %: 0,920 a 0,950;
- pestaña −1,5 mm: 0,951 a 0,989;
- R = 3e: hasta 0,960;
- ala −1,5 mm: hasta 0,977;
- ángulos ala-alma ±2°: despreciables.

**Esquina más desfavorable:**
- compresión: 0,841 a 0,920 (media 0,873);
- flexión: 0,850 a 0,870;
- con Grado 340 (estimación lineal): 0,839 a 0,907.

**Hallazgo lateral:** en perfiles pequeños y gruesos la esquina reduce el módulo resistente, y por tanto My, hasta un 23 %. Lo confirma un cálculo independiente con el polígono de la sección.

**Sesgos reales publicados:** aplicamos al catálogo los sesgos medidos con láser en perfiles C de EE. UU. (Zhao & Schafer 2016, 2017): radios mayores, alas más cortas y labios cerrados unos 10°. Pnd cambia entre −2,6 % y +6,1 %; el labio cerrado compensa. El espesor no se midió en esas fuentes y es la variable más influyente. Por eso el control prioritario es el espesor del metal base por lote.

## 5. Criterio de auditoría
- **Tabla por perfil** de pendientes de la resistencia: %/mm de pestaña, ala y altura; % por cada 1 % de espesor; %/grado; y el efecto del radio. Archivos `results/f4*/`.
- **Evaluador de lote:** el auditor ingresa las medidas promedio que pide la §6.1.14 y obtiene la resistencia relativa al nominal. Si además ingresa la fluencia real del lote, ve su efecto por separado.
- **No se fija un umbral.** La pérdida admisible debe confirmarse con ensayos de columna corta de los perfiles más sensibles (G200×50×15×2 y serie ×89×20) en su versión nominal y en su peor esquina.
- **Recomendaciones al comité de la NTE INEN 1623 para evaluar:**
  1. tolerancia de la pestaña proporcional a su longitud;
  2. espesor medio del lote no menor que el nominal;
  3. relacionar las tolerancias con la resistencia, como las "tolerancias esenciales" de EN 1090-2.

## 6. Limitaciones
- Solo compresión pura y flexión pura, con apoyos simples. No se modelaron el paralelismo asimétrico entre alas (§6.1.9) ni las flechas o el torcimiento (§6.1.11–6.1.13).
- La plancha de techo se modeló solo con cotas (exploratorio).
- Las distribuciones de fabricación son supuestas.
- No hay ensayos de perfiles nacionales.
- Las propiedades tabuladas en la norma difieren de las calculadas hasta en un 8,5 % en Ix, con un método de cálculo no declarado en la norma.

## 7. Conclusiones
[Redactar después de la auditoría.]

## Uso de IA
El planteamiento, el código, los cálculos y este borrador se hicieron con Claude (Anthropic). La auditoría independiente la hará Gemini (Google). El autor definió el problema, aportó la norma y el contexto de auditoría, y es responsable del contenido.

## Datos y código
github.com/luiscampozano/unsolved-problems, carpeta `problems/cold-formed-distortional-buckling/`. Los informes de auditoría de empresas **no** se incluyen.

## Referencias (DOI verificados en Crossref; ver diario del 2026-12-03)
[Lista completa en `journal/2026-12-03-pandeo-distorsional.md`. Agregar: Fischer & Schafer 2016 (SSRC); Santos 2017 (tesis COPPE/UFRJ); AISI DSM Design Guide CF06-1 (2006); NTE INEN 1623:2015; AISI S100 (2016); AISI S240 y ASTM C955; EN 1090-2; Zhao & Schafer 2016 (CCFSS) y 2017 (SSRC), con título y URL; Zeinoddini & Schafer; Sadovský & Kriváček 2017 (10.1016/j.jcsr.2016.10.006); Aktepe & Guldur Erkal 2023 (10.1016/j.jcsr.2023.107942).]
