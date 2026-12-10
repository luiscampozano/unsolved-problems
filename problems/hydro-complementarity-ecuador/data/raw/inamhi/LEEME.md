# Anuarios Hidrológicos del INAMHI (oficiales)

Fuente: https://www.inamhi.gob.ec/biblioteca/ → Publicaciones Hidrológicas → Anuarios Hidrológicos.
Cada enlace del sitio redirige a un archivo público de Google Drive del INAMHI.
`catalogo.csv` guarda id del INAMHI, id de Drive, bytes, SHA-256, páginas y si el PDF trae texto.
Los PDF (~700 MB) y su texto NO se guardan en git: `python scripts/f7a_inamhi_anuarios.py 1963 2016` los vuelve a bajar
(se puede comprobar que son los mismos con el SHA-256 del catálogo).

- 1993–2013: PDF con texto → caudal medio mensual extraído (`f7b`, results/inamhi_caudal_mensual.csv).
- 1963–1992: escaneados (impresión matricial); OCR pendiente (prueba directa con Tesseract ilegible).
- 2014–2016: anuario de estaciones automáticas, formato distinto, aún no extraído.
