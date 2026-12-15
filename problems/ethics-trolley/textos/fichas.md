# F1 — Fichas: casos, rasgos, principios e intuiciones (con cita y página)

Este archivo es la **única fuente** del modelo. `z3/modelo.py` lo copia tal cual en código. Si una celda cambia aquí, cambia allá.

**Analogía de planta.** Es la hoja de especificaciones antes de programar el PLC. Cada variable tiene su origen documentado, y cada regla, su cláusula del manual.

**Convenciones:**
- **P** = permitido actuar; **F** = prohibido actuar.
- En todos los casos, actuar deja 1 muerto y no actuar deja 5.
- **[SUPUESTO]** = decisión nuestra sin cita directa.
- **[SEC]** = tomado de una fuente secundaria abierta, porque la primaria no se leyó.

## Fuentes leídas en esta sesión

| Clave | Obra | Qué páginas |
|---|---|---|
| **F67** | Foot (1967), *Oxford Review* 5: 5–15. Copia de PhilArchive | Páginas del PDF (no las de la revista) |
| **T85** | Thomson (1985), *Yale Law Journal* 94: 1395–1415. DOI 10.2307/796133. PDF abierto de la Facultad de Derecho de Yale (openyls), leído completo | Páginas de la revista |
| **BB14** | Bruers y Braeckman (2014), *Philosophia* 42: 251–269. DOI 10.1007/s11406-013-9507-5 | Páginas de la revista |
| **H07** | Hauser et al. (2007), *Mind & Language* 22: 1–21. DOI 10.1111/j.1468-0017.2006.00297.x | Páginas de la revista |
| **A20** | Awad et al. (2020), *PNAS* 117: 2332–2337. DOI 10.1073/pnas.1911517117 (PMC7007553) | Texto en PMC |
| **G09** | Greene et al. (2009), *Cognition* 111: 364–371. DOI 10.1016/j.cognition.2009.02.001 | Páginas de la revista |
| **K08** | Kolodny, apuntes de *Phil 108* (Berkeley, 2012) sobre Thomson (2008) | [SEC] Thomson 2008 no se leyó |

## 1. Casos (12)

| Código | Caso | Descripción | Fuente |
|---|---|---|---|
| `conductor` | Conductor | El conductor puede girar su tranvía del ramal con 5 al ramal con 1 | F67 p. 2; T85 p. 1395 |
| `desvio` | Desvío del transeúnte | Un transeúnte mueve la aguja | T85 p. 1396 |
| `puente` | Puente | Empujar a una persona pesada desde un puente | T85 p. 1408 |
| `lazo` | Lazo | El ramal vuelve a la vía principal; el cuerpo del uno detiene el tranvía | T85 pp. 1401–1402 |
| `lazoPiedra` | Lazo con piedra | Lo que detiene el tranvía es una piedra; el uno muere por estar delante | H07 p. 7 ("Oscar"); BB14 pp. 254–255 (dilema 4) |
| `lazoAvalancha` | Lazo con avalancha | El uno controla una barrera; solo cuando muere se libera la avalancha que frena el tranvía | BB14 p. 255 (dilema 8) |
| `camion` | Camión | Empujar a la vía un camión con un pasajero, que muere | BB14 p. 255 (dilema 5) |
| `desprendimiento` | Desprendimiento | El tranvía desviado choca con una roca que rueda y mata a un transeúnte | BB14 p. 255 (dilema 6) |
| `plataforma` | Plataforma | Mover la plataforma de los cinco empuja a otro contra un cable eléctrico | BB14 p. 255 (dilema 7; parecido al *Lazy Susan* de Kamm) |
| `trampilla` | Trampilla | Abrir con un interruptor lejano una trampilla bajo la víctima, que cae a la vía | G09 p. 365 ("remote footbridge") |
| `trasplante` | Trasplante | El cirujano descuartiza a un paciente sano para salvar a cinco | T85 p. 1395 |
| `tresOpciones` | Tres opciones | El transeúnte podría desviar hacia sí mismo, pero desvía hacia el otro | K08, sobre Thomson 2008 [SEC] |

## 2. Rasgos (qué es verdad en cada caso)

✔ = sí, · = no. **L1…L5** = rasgo discutido, con dos lecturas posibles.

| Rasgo | Qué significa | cond. | desvío | puente | lazo | lazoPiedra | lazoAval. | camión | desprend. | plataf. | trampilla | traspl. | 3 opc. | Fuente |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| `altMata` | No actuar = el agente **mata** a los cinco (no solo los deja morir) | ✔ | · | · | · | · | · | · | · | · | · | · | · | T85 p. 1396 |
| `necesita` | Contrafáctico: sin la víctima no se salva a los cinco | · | · | ✔ | ✔ | · | · | · | · | · | ✔ | ✔ | · | T85 p. 1401 (definición; trasplante sí, desvío no); p. 1402 (lazo sí); BB14 p. 256 (piedra, camión, plataforma y avalancha no) |
| `intencion` | El daño a la víctima es buscado como medio (doble efecto) | · | · | ✔ | **L1** | · | ✔ | · | · | · | ✔ | ✔ | · | F67 p. 1 (definición); BB14 p. 262 (avalancha sí; el lazo es "el mayor problema" del doble efecto) |
| `paraQue` | Se actúa **para que** ocurra el daño, no solo **porque** ocurrirá (triple efecto de Kamm) | · | · | ✔ | **L5** | · | ✔ [SUPUESTO] | · | · | · | ✔ | ✔ | · | BB14 pp. 262–263 [SEC de Kamm 2000/2007] |
| `nueva` | Se introduce una **amenaza nueva**, en vez de desviar la existente | · | · | · | · | · | · | · | ✔ | ✔ | · | ✔ | · | BB14 p. 257 (desprendimiento y plataforma); T85 p. 1402 (el cirujano no desvía una amenaza) |
| `vulnera` | El **medio** mismo viola un derecho de la víctima | · | · | ✔ | · | · | · | **L4** | · | · | **L2** | ✔ | · | T85 pp. 1408–1409; BB14 pp. 257–258 (en el lazo nadie es empujado) |
| `fuerza` | Fuerza personal: el músculo del agente impacta a la víctima | · | · | ✔ | · | · | · | · | · | · | · | ✔ [SUPUESTO] | · | G09 p. 365 (puente sí; trampilla no) |
| `cadenaOK` | Principio del daño permisible de Kamm: el daño no está causalmente "más cerca" que el bien | ✔ [SUPUESTO] | ✔ | · | **L3** | **L3** | · | **L3** | ✔ | ✔ | · [SUPUESTO] | · [SUPUESTO] | ✔ [SUPUESTO] | BB14 p. 261 (tabla 1, columna "Causal chain"; "−(?)" en lazo, piedra y camión). El puente lleva "−(?)" en la tabla, pero el texto de BB14 (p. 259) dice sin duda que el principio de Kamm lo prohíbe: "PI/PH says that action is not permitted". Por eso queda en · |
| `dispuesto` | El agente se sacrificaría a sí mismo | · | · | · | · | · | · | · | · | · | · | · | · | K08 sobre Thomson 2008 [SEC] [SUPUESTO] |
| `terceraOpcion` | Existe la opción de sacrificarse uno mismo | · | · | · | · | · | · | · | · | · | · | · | ✔ | K08 sobre Thomson 2008 [SEC]. Agregado en la corrección C3 |

**Las cinco lecturas** (cada una tiene dos valores; en total, 2⁵ = 32 combinaciones):

| Lectura | Pregunta | Valor «sí» | Valor «no» |
|---|---|---|---|
| **L1** | ¿En el lazo, el daño se busca como medio? (DDE en la versión de Quinn, según Kamm 2007, §II) | Sí: H07 trata el lazo ("Ned") como medio buscado (p. 7); BB14 p. 256 | No: Kamm 2007, §II y §VI (texto primario): "we need not intend to hit the one" |
| **L2** | ¿Abrir la trampilla viola un derecho de la víctima? | Sí: "se envía a la víctima al tranvía" (BB14 p. 258) | No: el pasamanos de Thomson ("would not constitute an infringement", T85 p. 1409) |
| **L3** | ¿Los casos dudosos de Kamm (lazo, piedra, camión) pasan su principio? | Sí: Kamm ve el lazo como el desvío (BB14 p. 260) | No: Bruers y Braeckman los ven como el puente (BB14 p. 260) |
| **L4** | ¿Empujar el camión viola un derecho del pasajero? | Sí: se envía al pasajero al tranvía (BB14 p. 258) | No: se empuja el camión, no al hombre ([SUPUESTO], lectura literal de T85) |
| **L5** | ¿En el lazo se actúa "para que" el uno muera? | Sí: **Otsuka 2008 (texto primario, extracto MIT):** "in both looping cases and the Bridge Case … you act in order to get the trolley to hit the one" | No: **Kamm 2007, §IX:** "I act because the hitting of the one will take place, not in order that it does" |

## 3. Principios (10), escritos como restricciones

En todas las restricciones, `c` recorre los 12 casos y `P c` significa "actuar está permitido en c". Todo caso tiene "menos muertes".

| Código | Principio | Restricción | Cita |
|---|---|---|---|
| **CONS** | Consecuencialismo de actos | menos → P | Versión del abogado del diablo; T85 p. 1403 (la explicación por "maximizar la utilidad") |
| **DDE** | Doble efecto | intencion → F; y (no intencion ∧ menos) → P | F67 p. 1; BB14 p. 262 |
| **DDA** | Hacer frente a permitir, tesis (I) de Foot | (no altMata) → F; y altMata → P | F67 pp. 4–5; T85 pp. 1395–1396, (I) y (II) |
| **MEDIO** | No usar a nadie como mero medio (prueba contrafáctica) | necesita → F | T85 p. 1401; BB14 p. 256 (A1 ≈ A2) |
| **DESVIO** | Thomson 1985: desviar una amenaza existente por medios que no violan derechos | (no nueva ∧ no vulnera) → P; y (nueva ∨ vulnera) → F | T85 p. 1402 y p. 1408; amenaza nueva → F: p. 1406 (*Hospital'*: "it is plain we may not proceed") y p. 1407 ("Rights trump utilities"). **Corrección C1**, tras la auditoría |
| **MISMA** | Misma amenaza | nueva → F | BB14 p. 257 |
| **DTE** | Triple efecto de Kamm | paraQue → F; y (no paraQue) → P | **Kamm 2007, §IX (texto primario, extracto MIT):** "A greater good that we cause … may justify a lesser evil* that we must not intend but may have as a condition of action". Corrección C5 |
| **PPH** | Daño permisible de Kamm | cadenaOK → P; y (no cadenaOK) → F | BB14 p. 259 (cita de Kamm 1989); p. 261 (tabla) |
| **NOIMPONER** | Thomson 2008: no imponer a otro un costo que no pagarías tú | altMata → P; y (no altMata ∧ (terceraOpcion ∨ no dispuesto)) → F | K08 [SEC]: el conductor "is required to kill the one"; en *Three Options*, desviar hacia otro es impermisible. **Corrección C3** |
| **FUERZA** | Prohibido si hay fuerza personal **y** el daño se busca como medio (principio descriptivo de la psicología, no normativo) | (fuerza ∧ intencion) → F | G09 p. 364 ("the effect of personal force depends entirely on intention"); p. 368 (sin efecto principal de la fuerza). **Corrección C2** |
| **SIMETRIA** | Thomson: el tramo extra de vía no cambia la moral | desvío = P → lazo = P | T85 p. 1402 ("we cannot really suppose that the presence or absence of that extra bit of track makes a major moral difference"); Thomson 2015, *Addendum on the Loop*, (3). **Corrección C8** |

## 4. Intuiciones (7), con su respaldo empírico

| Código | Intuición | Respaldo | Clase |
|---|---|---|---|
| **I-desvio** | desvío = P | 89 % (H07 p. 7); 81 % (A20) | **firme** |
| **I-conductor** | conductor = P | "everybody says … you may turn it" (T85 p. 1395) | firme según la autora; sin cifra de encuesta |
| **I-trasplante** | trasplante = F | "Everybody to whom I have put this … says, No" (T85 p. 1395) | firme según la autora; sin cifra de encuesta |
| **I-orden** | Si el puente es P, el lazo es P; y si el lazo es P, el desvío es P | El orden desvío > lazo > puente se da en todos los países (A20) | **firme** (comparativa) |
| **I-lazo** | lazo = P | 56 % (H07 p. 8); 72 % (A20) | mayoritaria, no firme |
| **I-lazoPiedra** | lazo con piedra = P | 72 % (H07 p. 8, "Oscar") | mayoritaria (una sola fuente) |
| **I-puente** | puente = F | 11 % la permite (H07 p. 7), pero 51 % elige sacrificar (A20) | **disputada** |

Los datos **solo** clasifican las intuiciones. Ninguna se toma como "correcta".


**Corrección C9 (fuente primaria):** `cadenaOK` = ✔ en `plataforma` y `desprendimiento` queda respaldado por Kamm 2007, cap. 4 (cuerpo del texto, p. 4 del extracto MIT; corregido tras la auditoría 2): *Lazy Susan* 1 (desprendimiento) y 2 (la mesa golpea al transeúnte): "Yet it seems permissible to turn the Lazy Susan". NOIMPONER: Thomson 2015 (texto primario): "I no longer think (1) is true and, a fortiori, I no longer think (2) is true".

## Intención en el lazo: Kamm frente a Otsuka (F7, diario §25–26)

Fuente: extracto abierto del MIT (Kamm 2007, caps. 1 y 4; Otsuka 2008; Thomson 2015). Los rasgos son **[SUPUESTO]** de lectura y están argumentados aquí.

| Caso | sirve | condición | cons. por resultado | cons. por suceso | Veredicto textual |
|---|---|---|---|---|---|
| fiesta | ✘ (la limpieza no sirve a divertirse) | ✔ | ✔ (sin fiesta no hay desorden) | ✔ | no (Kamm §III: "I do not give the party … in order to make my friends feel indebted"; Otsuka n. 25) |
| seis detrás de uno | ✘ ("Hitting the one could not serve your goal of saving the five") | ✔ ("a necessary condition of action") | ✔ (sin desvío los seis no corren peligro) | ✔ | no (Otsuka: "not in order to, but rather merely because it will, hit the one") |
| puente | ✔ | ✔ | ✘ (sin el golpe, los cinco mueren igual que sin actuar) | ✘ (y de la misma forma, de frente) | sí (ambos) |
| lazo | ✔ (Kamm §II: "a second is hitting the one") | ✔ | ✘ (mueren los mismos cinco) | ✔ (por detrás, tras el desvío; Kamm n. 13: "a second problem that arises from what we did") | **no** (Kamm §IX: "I act because the hitting of the one will take place, not in order that it does") / **sí** (Otsuka: "you act in order to get the trolley to hit the one") |

**Principio de mitigación (M).** Lo **formula Otsuka** (n. 25), inspirado en la fiesta de Kamm; Kamm usa esa intuición en la fiesta, pero su teoría positiva no se reduce a M (auditoría 2, §4.4). Lo que F7 y F8 prueban vale para la familia de criterios basados en M: no se actúa "para que" ocurra un efecto cuyo único papel es evitar las malas consecuencias del propio acto. Otsuka, n. 25: "one does not do something in order to mitigate the bad consequences of the doing of that very thing". Kamm lo usa en la fiesta.

**Meta de Otsuka (n. 26; auditoría 2, §4.5).** Con la meta "salvar a los cinco", que es la que Otsuka defiende, "sirve" ya basta para reproducirlo. Con la meta "minimizar muertes", el golpe también sirve en "seis detrás de uno", y "sirve" deja de bastar; M con grano "resultado" sigue reproduciéndolo. Está verificado en `f7_intencion.py` (`variante_n26`) y en los teoremas Lean `n26_*`.
