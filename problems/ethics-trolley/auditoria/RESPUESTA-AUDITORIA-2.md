# Respuesta a la segunda auditoría de Gemini Hydrogen (F6–F8)

Las afirmaciones del auditor se verificaron antes de aceptarlas. Las que no pude comprobar se marcan como "según el auditor".

| # | Observación | Decisión | Qué se hizo |
|---|---|---|---|
| 1 | Lean no se compiló en la VM del auditor | Tomada en cuenta | La CI de GitHub sí lo compila: corrida 49455312477 en verde, ahora 157 teoremas |
| 2 | Otsuka n. 26: con la meta "minimizar muertes", "sirve" deja de bastar, pero M con grano resultado sigue funcionando | **Aceptada y verificada** | `f7_intencion.py` (`variante_n26`: sirve = False, MIT_resultado = True, MIT_suceso = True) y teoremas Lean `n26_sirve_no_basta` y `n26_mit_resultado`. Corregidos fichas.md y papers |
| 3 | El principio M lo formula Otsuka; Kamm usa la intuición, pero su teoría no se reduce a M | **Aceptada** | Papers y fichas: M se atribuye a Otsuka (n. 25), inspirado en la fiesta de Kamm. F7 y F8 valen "para la familia de criterios basados en M" |
| 4 | `G3` prueba unicidad solo entre los 3 granos modelados | **Aceptada** | El paper dice ahora que el teorema no excluye granos intermedios no modelados. El grano alternativo que propone el auditor ("amenaza existente frente a problema secundario") queda como "según el auditor", sin formalizar |
| 5 | "La carga de la prueba recae en el grano fino" no es neutral | **Aceptada** | Sustituida en los dos papers por: "la postura de Kamm exige un supuesto adicional de individuación por trayectoria que la de Otsuka no necesita". El diario §26 no se reescribe; se corrige en el §30 |
| 6 | *Lazy Susan* está en el cuerpo del texto, no en la "n. 10" | **Aceptada, comprobada en el extracto** (líneas 175–184 del texto extraído) | Cita corregida en fichas.md y en el diario §20 |
| 7 | F6 favorece estructuralmente a DESVIO: L2 y L4 no tocan las 7 intuiciones | **Aceptada; es cierto por construcción** | Nueva limitación en los papers |
| 8 | Versiones no modeladas: DPP de Kamm, Wedgwood 2011, Liao et al. 2012, FitzPatrick 2009 | **Aceptada en parte** | Liao et al. 2012: verificado, con DOI 10.1080/09515089.2011.627536. Wedgwood 2011: verificado en *Ratio* 24(4): 384–401, DOI no confirmado y por eso se cita sin DOI. FitzPatrick 2009: **no pude verificarlo**; no se cita. Los DOI de Kamm 2016 y Wedgwood quedan "según el auditor" |
| 9 | Pre-registro, reporte de K-3, sabotaje y testigos de Otsuka | Sin cambios | El auditor confirma la cronología y la detección del sabotaje |
