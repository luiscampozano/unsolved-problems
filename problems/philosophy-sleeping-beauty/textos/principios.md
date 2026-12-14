# F1: Principios y posiciones, con su fuente

Cada principio lleva el texto de donde sale, con su página o sección. Las citas son cortas y textuales, entre comillas. El resto es paráfrasis. Este archivo es lo que un filósofo debe revisar para juzgar si la formalización es fiel.

**Notación** (Lewis 2001, p. 171; Ackermans 2026, §2):

| Símbolo | Momento |
|---|---|
| P⁻ | Credibilidad del domingo, antes de dormir |
| P\* | Credibilidad mientras sueña, en sueño lúcido (solo en la variante de Ackermans) |
| P | Credibilidad al despertar |
| P⁺ | Credibilidad después de que le dicen "es lunes" |

**Mundos centrados:**
- H1 = cara y lunes;
- T1 = sello y lunes;
- T2 = sello y martes;
- H2 = cara y martes. H2 solo es posible "mientras duerme"; al despertar queda descartado.
- **H** = cara = H1 ∨ H2; **M** = lunes = H1 ∨ T1.

## Principios

| Código | Principio (paráfrasis) | Forma prevista | Fuente |
|---|---|---|---|
| **AZAR** | La credibilidad del domingo sigue el azar de la moneda justa | P⁻(H) = 1/2 | Lewis 2001, p. 173, premisa (5) |
| **IND** | Indiferencia restringida: lugares del mismo mundo que no se distinguen por dentro reciben igual credibilidad | P(T1) = P(T2) | Elga 2000, p. 144 ("a highly restricted principle of indifference"); Lewis 2001, pp. 172–173, premisa (1), la acepta |
| **COND-L** | Enterarse de que es lunes es condicionar en H1 ∨ T1 | P⁺(X) = P(X \| H1 ∨ T1) | Lewis 2001, p. 173, premisa (2). Halpern 2004/05, §4.1, lo discute: "condicionar en U" no siempre es "aprender U" |
| **E1** | Si sabe que es lunes (y la moneda se lanza después), su credibilidad en cara es 1/2 | P⁺(H) = 1/2 | Elga 2000, p. 145; Lewis 2001, p. 173 la llama E1 y la rechaza en p. 175 |
| **NADA-NUEVO** | Principio de evidencia irrelevante: solo la evidencia nueva y relevante cambia la credibilidad, y al despertar no hay nada relevante | P(H) = P⁻(H) | Lewis 2001, p. 174, (L1); p. 173, (6) |
| **MITAD** | Credibilidad al despertar en cara = 1/2 (conclusión mitadista) | P(H) = 1/2 | Lewis 2001, p. 174, (L2) |
| **T2>0** | El martes con sello tiene credibilidad positiva al despertar | P(T2) > 0 | Halpern 2004, §1, p. 3 (arXiv cs/0410050): darle 0 a e3 "seems quite unreasonable". *Corregido tras la auditoría: antes decía §3.1.* |
| **REFLEXIÓN** | Si sabe que mañana creerá x, sin perder información ni memoria, debe creer x hoy | P⁻(H) = E[P(H)] | Elga 2000, p. 146 (la Bella sería un contraejemplo); Halpern §4.4 |
| **MITAD+** | Doble mitad: 1/2 al despertar y 1/2 al saber que es lunes | P(H) = P⁺(H) = 1/2 | Bostrom 2007, sección "A hybrid model?"; dice que la violación de la condicionalización es "merely apparent" |
| **SUEÑO-MITAD** | Mientras sueña, su credibilidad en cara es 1/2 (por NADA-NUEVO aplicado al sueño) | P\*(H) = 1/2 | Ackermans 2026, §2.1 |
| **SUEÑO-H2>0** | Mientras sueña, considera posible que sea martes con cara | P\*(H2) > 0 | Ackermans 2026, §2.2 |
| **COND-D** | Al despertar condiciona lo que creía soñando en "me despertaron hoy" = H1 ∨ T1 ∨ T2 | P(X) = P\*(X \| H1 ∨ T1 ∨ T2) | Ackermans 2026, §2.3, ecuación (1) |
| **SUEÑO-IND** | Indiferencia restringida mientras sueña | P\*(H1) = P\*(H2), P\*(T1) = P\*(T2) | Ackermans 2026, §3.1, segunda ruta, que invoca la indiferencia restringida de Elga 2004 (*PPR* 69:383–396). La primera ruta (simetría simple, solo P\*(M) = 1/2) no implica esta igualdad |
| **SUEÑO-INDEP** | Mientras sueña, el día y la moneda son independientes | P\*(H1) = P\*(H)·P\*(M) | Ackermans 2026, §3.2 |
| **PE** | Si sabe que p si y solo si q, debe dar igual credibilidad a p y a q | p ↔ q ⇒ Cr(p) = Cr(q) | Luna 2020, §2; según Luna, Elga lo acepta explícitamente |
| **UN-ESPACIO** | Todas las credibilidades de la Bella viven en un solo espacio de probabilidad | Existe una P común | Supuesto implícito que Luna 2020 (§4–5, ecuaciones 1–8) dice que falla |

## Posiciones y principios que aceptan o rechazan

**[NO VERIFICADO: es lo que se espera; F3 y F4 lo comprobarán]**

| Posición | Respuesta | Acepta | Rechaza | Fuente |
|---|---|---|---|---|
| **Tercerista** (Elga) | P(H) = 1/3; P⁺(H) = 1/2 | AZAR, IND, COND-L, E1 | NADA-NUEVO, REFLEXIÓN | Elga 2000, pp. 144–146 |
| **Mitadista lewisiano** (Lewis) | P(H) = 1/2; P⁺(H) = 2/3 | AZAR, IND, COND-L, NADA-NUEVO | E1 | Lewis 2001, pp. 173–175 |
| **Doble mitadista** (Bostrom) | P(H) = 1/2; P⁺(H) = 1/2 | AZAR, E1 en su forma corregida | COND-L en su forma estándar | Bostrom 2007 |
| **Disolución** (Groisman) | 1/2 y 1/3 para dos eventos distintos | Ambos valores | La identidad de las dos proposiciones | Groisman 2008, pp. 4–6 de la versión de arXiv |
| **Objeción a Groisman** (Luna) | 1/3 para el despertar-cara y 1/2 para la cara del domingo | — | PE y UN-ESPACIO | Luna 2020, §2–5 |
| **Protocolo HT** (Halpern) | 1/2 | Su regla de condicionalización asíncrona | COND-L como "aprender" | Halpern 2004/05, §3.2 y §4.1. En §1, p. 3, observa además que, sin indiferencia, 1/2 obliga a dar 0 a e3 (nuestro `choque_A'`) |
| **Argumento del sueño** (Ackermans) | Contra Lewis: P(H) < 1/2; con más supuestos, 1/3 | SUEÑO-MITAD, SUEÑO-H2>0, COND-D (+ SUEÑO-IND, SUEÑO-INDEP) | — | Ackermans 2026, preprint de PhilSci del 13-jun-2026, §2–3 |

## Fuentes leídas en F1 (2026-12-14)

- **Elga, A. (2000).** *Analysis* 60(2):143–147, DOI 10.1093/analys/60.2.143. Páginas cotejadas con la copia escaneada de la revista.
- **Lewis, D. (2001).** *Analysis* 61(3):171–176, DOI 10.1093/analys/61.3.171. Leída copia escaneada con páginas.
- **Bostrom, N. (2007).** *Synthese* 157:59–78, DOI 10.1007/s11229-006-9010-7. Copia del FHI; sin páginas confiables, se citan secciones.
- **Groisman, B. (2008).** *BJPS* 59:409–416, DOI 10.1093/bjps/axn015. Leído el preprint, con páginas 1–6 del preprint.
- **Luna, L. (2020).** *BJPS* 71(3):1069–1092, DOI 10.1093/bjps/axy045. Copia de PhilArchive; se citan secciones.
- **Halpern, J. Y. (2004/05).** "Sleeping Beauty reconsidered", arXiv cs/0410050. Se citan secciones.
- **Ackermans, L. B. (2026).** "A Nightmare for Lewisian Halfers", preprint de PhilSci-Archive, versión del 13-jun-2026 (<https://philsci-archive.pitt.edu/30110/>). **Es un preprint sin revisión por pares.**

**Pendientes para F6 (abogado del diablo):**
- Titelbaum 2008, "Technicolor Beauty" (*Phil. Review* 117(4), DOI 10.1215/00318108-2008-016);
- Dorr 2002;
- Briggs 2010;
- Schwarz 2025;
- Pust;
- Meacham 2008.
