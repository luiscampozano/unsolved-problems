const pptxgen = require("pptxgenjs");
const React = require("react");
const ReactDOMServer = require("react-dom/server");
const sharp = require("sharp");
const fs = require("fs");
const fa = require("react-icons/fa");
const { applyTheme } = require("/root/.claude/skills/synced/a564fa00-cd34-4001-a48b-91776937060b_c8a11e6a-88ae-481a-85bc-cdb9015b6b4f/pptx/scripts/apply_theme.js");

const THEME = {
  name: "Acero",
  headFontFace: "Cambria",
  bodyFontFace: "Calibri",
  colors: {
    dk1: "1B2430", lt1: "FFFFFF", dk2: "3A4756", lt2: "EEF1F4",
    accent1: "D9822B", accent2: "2F6F73", accent3: "8A9BAE", accent4: "B5482F",
    accent5: "5B8C5A", accent6: "C9A227", hlink: "2F6F73", folHlink: "8A9BAE",
  },
};
const HEX = THEME.colors;

async function icon(Comp, color) {
  const svg = ReactDOMServer.renderToStaticMarkup(React.createElement(Comp, { color: "#" + color, size: 256 }));
  const buf = await sharp(Buffer.from(svg)).resize(256, 256).png().toBuffer();
  return "image/png;base64," + buf.toString("base64");
}

(async () => {
  const pres = new pptxgen();
  pres.layout = "LAYOUT_WIDE"; // 13.33 x 7.5
  pres.title = "Pandeo distorsional y tolerancias NTE INEN 1623";
  pres.author = "Ing. Luis Campozano, MBA";
  pres.theme = { headFontFace: THEME.headFontFace, bodyFontFace: THEME.bodyFontFace };
  const C = pres.SchemeColor;

  pres.defineSlideMaster({
    title: "Portada",
    background: { color: C.text1 },
    objects: [],
    slideNumber: undefined,
  });
  pres.defineSlideMaster({
    title: "Contenido",
    background: { color: C.background1 },
    objects: [
      { placeholder: { options: { name: "title", type: "title", x: 0.6, y: 0.35, w: 12.1, h: 0.9, fontSize: 32, bold: true, color: C.text1, valign: "middle", margin: 0 }, text: "" } },
      { text: { text: "Pandeo distorsional · NTE INEN 1623 · doi:10.5281/zenodo.24990340", options: { x: 0.6, y: 7.0, w: 9, h: 0.3, fontSize: 10, color: C.accent3, margin: 0 } } },
    ],
    slideNumber: { x: 12.3, y: 7.0, w: 0.5, h: 0.3, fontSize: 10, color: C.accent3, align: "right" },
  });
  pres.defineSlideMaster({
    title: "Oscura",
    background: { color: C.text1 },
    objects: [
      { placeholder: { options: { name: "title", type: "title", x: 0.6, y: 0.35, w: 12.1, h: 0.9, fontSize: 32, bold: true, color: C.background1, valign: "middle", margin: 0 }, text: "" } },
    ],
    slideNumber: { x: 12.3, y: 7.0, w: 0.5, h: 0.3, fontSize: 10, color: C.accent3, align: "right" },
  });

  const I = {
    user: await icon(fa.FaUserTie, "FFFFFF"), robot: await icon(fa.FaRobot, "FFFFFF"),
    search: await icon(fa.FaSearch, "FFFFFF"), industry: await icon(fa.FaIndustry, "FFFFFF"),
    flask: await icon(fa.FaFlask, "FFFFFF"), check: await icon(fa.FaCheckCircle, "FFFFFF"),
    bug: await icon(fa.FaBug, "FFFFFF"), lock: await icon(fa.FaLock, "FFFFFF"),
    book: await icon(fa.FaBook, "FFFFFF"), cogs: await icon(fa.FaCogs, "FFFFFF"),
    uni: await icon(fa.FaUniversity, "FFFFFF"), ruler: await icon(fa.FaRulerCombined, "FFFFFF"),
  };
  function circleIcon(s, img, x, y, d, fill, name) {
    s.addShape(pres.shapes.OVAL, { x, y, w: d, h: d, fill: { color: fill }, line: { color: fill }, objectName: name + "-circulo" });
    s.addImage({ data: img, x: x + d * 0.25, y: y + d * 0.25, w: d * 0.5, h: d * 0.5, objectName: name + "-icono", altText: name });
  }
  const card = (s, x, y, w, h, name, fill) =>
    s.addShape(pres.shapes.ROUNDED_RECTANGLE, { x, y, w, h, rectRadius: 0.12, fill: { color: fill || C.background2 }, line: { color: fill || C.background2 }, objectName: name });
  const T = (s, text, o) => s.addText(text, Object.assign({ isTextBox: true, margin: 0, fontSize: 15, color: C.text1, valign: "top" }, o));

  // 1 Portada
  pres.addSection({ title: "Inicio" });
  let s = pres.addSlide({ masterName: "Portada", sectionTitle: "Inicio" });
  T(s, "¿Cumplir la norma garantiza que el perfil resiste?", { x: 0.8, y: 1.3, w: 11.5, h: 1.6, fontSize: 40, bold: true, color: C.background1, fontFace: "Cambria", valign: "bottom" });
  T(s, "Tolerancias de la NTE INEN 1623 y pandeo distorsional de perfiles G conformados en frío", { x: 0.8, y: 3.05, w: 11, h: 0.9, fontSize: 20, color: C.accent3 });
  T(s, [{ text: "Ing. Luis Campozano, MBA", options: { bold: true, breakLine: true } }, { text: "Propuesta de colaboración para la ESPOL · 8 de diciembre de 2026", options: { breakLine: true } }, { text: "Paper publicado: doi:10.5281/zenodo.24990340", options: { color: C.accent1 } }],
    { x: 0.8, y: 4.6, w: 11, h: 1.4, fontSize: 16, color: C.background1, paraSpaceAfter: 4 });
  s.addNotes("Presentación del trabajo hecho con dos IAs sobre las tolerancias de la norma INEN de perfiles de acero, y propuesta para que la ESPOL revise, ensaye y publique conmigo.");

  // 2 El problema en simple
  pres.addSection({ title: "El problema" });
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "El problema" });
  s.addText("El problema, en simple", { placeholder: "title" });
  s.addImage({ path: "modos_pandeo.png", x: 0.6, y: 1.45, w: 7.4, h: 7.4 * 426 / 962, altText: "Tres modos de pandeo de un perfil C con labios" });
  T(s, [
    { text: "Una correa es una lámina de acero doblada en forma de C.", options: { bullet: true, breakLine: true } },
    { text: "Con carga, puede «salirse de forma» (pandeo) de tres maneras.", options: { bullet: true, breakLine: true } },
    { text: "En el pandeo distorsional, el ala y su labio giran como una puerta con la bisagra floja.", options: { bullet: true, breakLine: true } },
    { text: "Es muy sensible al tamaño del labio y al espesor de la lámina.", options: { bullet: true } },
  ], { x: 8.4, y: 1.6, w: 4.4, h: 3.6, fontSize: 16, paraSpaceAfter: 10 });
  card(s, 0.6, 5.2, 12.1, 1.4, "pregunta");
  T(s, [{ text: "La pregunta: ", options: { bold: true, color: C.accent1 } }, { text: "la INEN 1623 deja que el labio mida 1,5 mm menos y la lámina sea 5 % más delgada. ¿Cuánta resistencia se pierde sin que nadie lo note?" }],
    { x: 0.9, y: 5.35, w: 11.6, h: 1.1, fontSize: 18, valign: "middle" });
  s.addNotes("Analogía: es como una puerta de bodega. El alma es la bisagra; si el labio es corto o la lámina delgada, la puerta se abre con menos fuerza. La norma controla medidas, no resistencia.");

  // 3 Por qué importa
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "El problema" });
  s.addText("Por qué importa", { placeholder: "title" });
  const pq = [
    [I.industry, "Se usa en todo el país", "Correas de techo, galpones, steel framing y estanterías, fabricados según la NTE INEN 1623."],
    [I.ruler, "La norma controla medidas", "Fija tolerancias de ±1,5 mm, ±5 % y ±2°, pero no dice si se verificaron contra la resistencia."],
    [I.search, "Nadie lo había medido aquí", "No encontramos un estudio que conecte esas tolerancias con la resistencia. Una auditoría independiente lo confirmó."],
  ];
  pq.forEach((r, i) => {
    const x = 0.6 + i * 4.1;
    card(s, x, 1.55, 3.8, 3.9, "porque-" + i);
    circleIcon(s, r[0], x + 0.3, 1.85, 0.9, C.accent2, "porque-" + i);
    T(s, r[1], { x: x + 0.3, y: 2.95, w: 3.2, h: 0.8, fontSize: 20, bold: true, fontFace: "Cambria" });
    T(s, r[2], { x: x + 0.3, y: 3.8, w: 3.2, h: 2.4, fontSize: 15 });
  });
  s.addNotes("Las correas fallan sobre todo cuando el viento succiona el techo y el ala libre queda comprimida.");

  // 4 Resultado principal
  pres.addSection({ title: "Resultados" });
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Resultados" });
  s.addText("Cumplir la norma no garantiza la resistencia", { placeholder: "title" });
  const stats = [["69 de 88", "perfiles G donde manda el pandeo distorsional"], ["8–16 %", "pierde la resistencia en la peor combinación que la norma acepta"], ["67 de 69", "perfiles pierden más del 10 %"]];
  stats.forEach((st, i) => {
    T(s, st[0], { x: 0.6, y: 1.5 + i * 1.75, w: 3.6, h: 0.9, fontSize: 44, bold: true, color: C.accent1, fontFace: "Cambria", valign: "bottom" });
    T(s, st[1], { x: 0.6, y: 2.45 + i * 1.75, w: 3.6, h: 0.7, fontSize: 14, color: C.text2 });
  });
  s.addImage({ path: "fig_esquina_es.png", x: 4.5, y: 1.55, w: 8.2, h: 8.2 * 672 / 1600, altText: "Resistencia en la peor combinación de tolerancias por perfil" });
  T(s, "Cada punto es un perfil del catálogo INEN. La línea en 1,00 sería «sin pérdida». En flexión (correas), 17 perfiles pierden entre 13 y 15 %.",
    { x: 4.5, y: 5.2, w: 8.2, h: 0.8, fontSize: 14, color: C.text2 });
  s.addNotes("Peor combinación: todas las tolerancias en su lado desfavorable a la vez. Es un extremo que la norma permite, no el caso típico.");

  // 5 Qué pesa más (chart)
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Resultados" });
  s.addText("El espesor y el labio son los que mandan", { placeholder: "title" });
  s.addChart(pres.charts.BAR, [{ name: "Pérdida típica (%)", labels: ["Espesor −5 %", "Labio −1,5 mm", "Radio 3e", "Ala −1,5 mm", "Labio abierto 2°", "Ángulo ala-alma 2°"], values: [6.9, 2.9, 1.7, 1.2, 0.5, 0.1] }], {
    x: 0.6, y: 1.45, w: 7.6, h: 5.2, barDir: "bar", catAxisOrientation: "maxMin",
    chartColors: [HEX.accent1], showValue: true, dataLabelPosition: "outEnd", dataLabelFormatCode: "0.0", dataLabelFontSize: 12,
    dataLabelColor: HEX.dk1, catAxisLabelColor: HEX.dk2, valAxisLabelColor: HEX.accent3, catAxisLabelFontSize: 13, valAxisLabelFontSize: 11,
    catAxisLabelFontFace: "+mn-lt", valAxisLabelFontFace: "+mn-lt", dataLabelFontFace: "+mn-lt", titleFontFace: "+mn-lt",
    valGridLine: { color: "E1E5EA", size: 0.75 }, catGridLine: { style: "none" }, showLegend: false,
    showTitle: true, title: "Pérdida mediana de resistencia, una tolerancia a la vez (compresión, %)", titleFontSize: 13, titleColor: HEX.dk2,
  });
  card(s, 8.6, 1.55, 4.1, 5.0, "lecciones");
  T(s, [
    { text: "Lo que aprendimos", options: { bold: true, fontSize: 18, breakLine: true } },
    { text: "El espesor pesa más que todo lo demás junto.", options: { bullet: true, breakLine: true } },
    { text: "La tolerancia del labio es fija (±1,5 mm): castiga más a los labios cortos.", options: { bullet: true, breakLine: true } },
    { text: "Los efectos se suman casi exactos (error < 1,5 %): basta una tabla para auditar un lote.", options: { bullet: true } },
  ], { x: 8.9, y: 1.8, w: 3.5, h: 4.6, fontSize: 15, paraSpaceAfter: 10 });
  s.addNotes("Valores medianos sobre los 69 perfiles donde controla el distorsional. 1,5 mm es el 15 % de un labio de 10 mm, pero solo el 5 % de uno de 30 mm.");

  // 6 Sesgo
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Resultados" });
  s.addText("El riesgo real: una fábrica «corrida» hacia un lado", { placeholder: "title" });
  const cols = [
    ["Producción centrada", "Unas piezas salen gruesas y otras delgadas. La resistencia varía solo 2–4 %, dentro de lo que la norma de diseño ya cubre.", C.accent5],
    ["Producción sesgada", "Todas las piezas salen hacia el mismo lado (por ejemplo, lámina siempre en el mínimo). Ahí la pérdida se acerca al 8–16 %.", C.accent4],
  ];
  cols.forEach((c, i) => {
    const x = 0.6 + i * 6.15;
    card(s, x, 1.55, 5.9, 2.6, "sesgo-" + i);
    T(s, c[0], { x: x + 0.3, y: 1.75, w: 5.3, h: 0.6, fontSize: 22, bold: true, color: c[2], fontFace: "Cambria" });
    T(s, c[1], { x: x + 0.3, y: 2.4, w: 5.3, h: 1.6, fontSize: 16 });
  });
  T(s, [
    { text: "Con datos públicos: ", options: { bold: true } },
    { text: "aplicamos los sesgos medidos con láser en perfiles reales de EE. UU. (radios grandes, labios cerrados). Casi no dañan: el labio cerrado compensa (−2,6 % a +6,1 %).", options: { breakLine: true } },
    { text: "Hipótesis para comprobar en Ecuador: ", options: { bold: true, color: C.accent1 } },
    { text: "el control clave es el espesor real de la lámina de cada lote." },
  ], { x: 0.6, y: 4.5, w: 12.1, h: 2.1, fontSize: 16, paraSpaceAfter: 10 });
  s.addNotes("Analogía de la llenadora de botellas: centrada en 1 litro no hay problema; ajustada siempre en 0,96 L todas cumplen la tolerancia, pero todas salen cortas. El desgaste de rodillos en planta es un mecanismo real de sesgo.");

  // 7 Cómo se verificó
  pres.addSection({ title: "Método" });
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Método" });
  s.addText("Cada número está verificado", { placeholder: "title" });
  const ver = [
    ["21 / 21", "valores de la guía oficial AISI reproducidos"],
    ["23", "ensayos reales de una tesis (UFRJ, Brasil) usados como contraste"],
    ["22", "afirmaciones auditadas por Gemini; el único error encontrado se corrigió"],
    ["4", "errores hallados y corregidos en el software libre pyCUFSM"],
  ];
  ver.forEach((v, i) => {
    const x = 0.6 + (i % 2) * 6.15, y = 1.55 + Math.floor(i / 2) * 2.55;
    card(s, x, y, 5.9, 2.3, "ver-" + i);
    T(s, v[0], { x: x + 0.3, y: y + 0.25, w: 2.3, h: 1.8, fontSize: 44, bold: true, color: C.accent2, fontFace: "Cambria", valign: "middle" });
    T(s, v[1], { x: x + 2.7, y: y + 0.25, w: 2.9, h: 1.8, fontSize: 16, valign: "middle" });
  });
  s.addNotes("La auditoría de Gemini: 14 afirmaciones correctas, 7 dudosas y 1 incorrecta (conté 68 perfiles en vez de 69). Todo se corrigió antes de publicar.");

  // 8 Roles
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Método" });
  s.addText("Quién hizo qué", { placeholder: "title" });
  const roles = [
    [I.user, "Ing. Luis Campozano", "Autor e investigador principal", ["Eligió el problema desde su trabajo de auditoría", "Aportó la norma y el criterio de planta", "Decidió el alcance: sin datos privados, sin inventar límites", "Responsable del contenido"], C.accent1],
    [I.robot, "Claude (Anthropic)", "Analista y programador", ["Revisión de literatura con DOI verificados", "Código, cálculos y validación", "Redacción del paper en español e inglés"], C.accent2],
    [I.search, "Gemini (Google)", "Auditor independiente", ["Revisó 22 afirmaciones sin haber hecho el trabajo", "Reprodujo los cálculos", "Confirmó novedad y privacidad"], C.text2],
  ];
  roles.forEach((r, i) => {
    const x = 0.6 + i * 4.1;
    card(s, x, 1.55, 3.8, 4.3, "rol-" + i);
    circleIcon(s, r[0], x + 0.3, 1.8, 0.85, r[4], "rol-" + i);
    T(s, r[1], { x: x + 1.3, y: 1.8, w: 2.4, h: 0.5, fontSize: 17, bold: true, fontFace: "Cambria" });
    T(s, r[2], { x: x + 1.3, y: 2.3, w: 2.4, h: 0.4, fontSize: 13, color: C.text2, italic: true });
    T(s, r[3].map((t, k) => ({ text: t, options: { bullet: true, breakLine: k < r[3].length - 1 } })), { x: x + 0.3, y: 3.0, w: 3.2, h: 3.4, fontSize: 14, paraSpaceAfter: 8 });
  });
  s.addNotes("El método: un experto humano decide y responde; una IA hace el trabajo técnico; otra IA, que no participó, lo audita. Todo queda público y reproducible en GitHub.");

  // 9 En números
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Método" });
  s.addText("El trabajo en números", { placeholder: "title" });
  const nums = [
    ["≈ 8 h", "de cómputo en la nube (GitHub Actions): 72 trabajos de máquina, 8 en paralelo como máximo"],
    ["≈ 4.700", "casos calculados (88 perfiles × variantes de tolerancia × compresión y flexión)"],
    ["1.785", "líneas de código Python, más 640 de LaTeX para el paper"],
    ["> 93 M", "tokens leídos por Claude y ≈ 252 mil escritos (225 solicitudes; solo la parte medida)"],
    ["5 días", "del planteamiento (3 dic) al paper publicado con DOI (8 dic); unas 6 h de trabajo efectivo"],
    ["32", "referencias verificadas una por una (DOI comprobado)"],
  ];
  nums.forEach((n, i) => {
    const x = 0.6 + (i % 3) * 4.1, y = 1.55 + Math.floor(i / 3) * 2.6;
    card(s, x, y, 3.8, 2.35, "num-" + i);
    T(s, n[0], { x: x + 0.3, y: y + 0.2, w: 3.2, h: 0.85, fontSize: 36, bold: true, color: C.accent1, fontFace: "Cambria", valign: "bottom" });
    T(s, n[1], { x: x + 0.3, y: y + 1.1, w: 3.2, h: 1.1, fontSize: 13, color: C.text2 });
  });
  s.addNotes("Tokens: la app solo midió la parte de la conversación desde el último resumen, así que el total real es mayor. La mayoría de tokens leídos son relecturas del contexto, que son baratas. Casos: 88 perfiles × 15 variantes en compresión, flexión y acero 340, más combinaciones y escenarios.");

  // 10 Comparación en el tiempo
  pres.addSection({ title: "Contexto" });
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Contexto" });
  s.addText("41 años de estudio, y este hueco seguía abierto", { placeholder: "title" });
  const tl = [["1985", "Hancock estudia el pandeo distorsional en estanterías"], ["1999", "Schafer: fórmula de diseño"], ["2015", "INEN 1623, 4.ª revisión: tolerancias vigentes"], ["2016", "Fischer y Schafer: tolerancias de EE. UU., solo 3 perfiles"], ["2017", "Mediciones láser de perfiles reales (Johns Hopkins)"], ["2026", "Este trabajo: 88 perfiles INEN, en 5 días"]];
  s.addShape(pres.shapes.LINE, { x: 0.9, y: 3.0, w: 11.6, h: 0, line: { color: C.accent3, width: 2 }, objectName: "linea-tiempo" });
  tl.forEach((t, i) => {
    const x = 0.6 + i * 2.05, last = i === tl.length - 1;
    s.addShape(pres.shapes.OVAL, { x: x + 0.75, y: 2.82, w: 0.36, h: 0.36, fill: { color: last ? C.accent1 : C.accent2 }, line: { color: C.background1, width: 2 }, objectName: "hito-" + i });
    T(s, t[0], { x, y: 1.8, w: 1.9, h: 0.7, fontSize: 26, bold: true, align: "center", color: last ? C.accent1 : C.text1, fontFace: "Cambria", valign: "bottom" });
    T(s, t[1], { x, y: 3.4, w: 1.9, h: 1.5, fontSize: 13, align: "center", color: C.text2 });
  });
  card(s, 0.6, 5.1, 12.1, 1.55, "comparacion");
  T(s, [{ text: "Para comparar: ", options: { bold: true } }, { text: "una tesis doctoral del área (por ejemplo, la de Santos, con 23 ensayos) toma años. Las tolerancias de la INEN llevan 11 años vigentes sin verificación publicada, y la medición real que pidieron Fischer y Schafer sigue pendiente desde 2016." }],
    { x: 0.9, y: 5.25, w: 11.5, h: 1.25, fontSize: 15, valign: "middle" });
  s.addNotes("Ojo: no es que nuestro trabajo reemplace una tesis doctoral. Es más acotado. Lo que muestra es que con este método un análisis completo y verificado de una norma nacional se hace en días, y deja preguntas precisas para el laboratorio.");

  // 11 Por qué es innovador
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Contexto" });
  s.addText("Por qué es innovador y qué aporta", { placeholder: "title" });
  const inn = [
    [I.book, "Primero para la INEN 1623", "Primer análisis de todas sus tolerancias contra la resistencia, en sus 88 perfiles G."],
    [I.cogs, "Herramienta de auditoría", "Tabla por perfil y un programa que dice cuánta resistencia conserva un lote."],
    [I.flask, "Ingeniería química", "Es control de procesos: deriva por desgaste de rodillos, sesgo contra variabilidad y propagación de tolerancias. Lo mismo que en una planta química."],
    [I.check, "Ciencia en general", "Un modelo de investigación con IA verificable: humano que decide, IA que calcula, IA que audita, y todo público."],
  ];
  inn.forEach((r, i) => {
    const x = 0.6 + (i % 2) * 6.15, y = 1.55 + Math.floor(i / 2) * 2.6;
    card(s, x, y, 5.9, 2.35, "innov-" + i);
    circleIcon(s, r[0], x + 0.3, y + 0.3, 0.8, i < 2 ? C.accent2 : C.accent1, "innov-" + i);
    T(s, r[1], { x: x + 1.35, y: y + 0.3, w: 4.3, h: 0.5, fontSize: 18, bold: true, fontFace: "Cambria" });
    T(s, r[2], { x: x + 1.35, y: y + 0.85, w: 4.3, h: 1.4, fontSize: 14 });
  });
  s.addNotes("Desde la ingeniería química: mismo razonamiento que el control estadístico de procesos. Una tolerancia de producto debe vincularse con la función del producto, y el riesgo está en la deriva del proceso, no solo en la dispersión.");

  // 12 Lo difícil
  s = pres.addSlide({ masterName: "Contenido", sectionTitle: "Contexto" });
  s.addText("Lo que fue difícil", { placeholder: "title" });
  const dif = [
    [I.bug, "Software con errores", "El programa libre de referencia tenía 4 errores. Uno acortaba un labio y alteraba los resultados."],
    [I.search, "Casos sin respuesta clara", "En 23 perfiles el modo distorsional no se distingue. Se resolvió con el método de la guía oficial."],
    [I.lock, "Datos privados", "Las mediciones de auditoría no se usaron. Todo se basa en la norma pública y en datos publicados."],
    [I.book, "Artículos de pago", "Varias fuentes son de pago. Se buscaron versiones abiertas y cada DOI se verificó."],
  ];
  dif.forEach((r, i) => {
    const y = 1.5 + i * 1.3;
    circleIcon(s, r[0], 0.7, y + 0.1, 0.8, C.accent4, "dif-" + i);
    T(s, r[1], { x: 1.75, y, w: 4.2, h: 1.0, fontSize: 18, bold: true, fontFace: "Cambria", valign: "middle" });
    T(s, r[2], { x: 6.0, y, w: 6.7, h: 1.0, fontSize: 15, valign: "middle" });
  });
  s.addNotes("La auditoría cruzada también encontró un error nuestro (68 en vez de 69 perfiles). Que se detecte y se corrija es parte del método.");

  // 13 Propuesta ESPOL
  pres.addSection({ title: "Propuesta" });
  s = pres.addSlide({ masterName: "Oscura", sectionTitle: "Propuesta" });
  s.addText("Lo que propongo a la ESPOL", { placeholder: "title" });
  const prop = [
    ["1", "Revisión técnica", "Docentes de estructuras revisan el trabajo y firman como coautores."],
    ["2", "12 ensayos de laboratorio", "2 perfiles críticos, versión nominal y peor combinación, 3 repeticiones, en columna corta. Confirman o refutan el cálculo."],
    ["3", "Artículo en revista", "Con ensayos, el trabajo pasa de nota técnica a artículo en revista indexada."],
    ["4", "Semillero de tesis", "Otras normas INEN (tuberías, láminas, varillas) con el mismo método."],
  ];
  prop.forEach((p, i) => {
    const x = 0.6 + i * 3.08;
    s.addShape(pres.shapes.ROUNDED_RECTANGLE, { x, y: 1.6, w: 2.85, h: 3.9, rectRadius: 0.12, fill: { color: C.text2 }, line: { color: C.text2 }, objectName: "prop-" + i });
    T(s, p[0], { x: x + 0.3, y: 1.85, w: 1, h: 0.8, fontSize: 40, bold: true, color: C.accent1, fontFace: "Cambria" });
    T(s, p[1], { x: x + 0.3, y: 2.7, w: 2.3, h: 0.8, fontSize: 18, bold: true, color: C.background1, fontFace: "Cambria" });
    T(s, p[2], { x: x + 0.3, y: 3.55, w: 2.3, h: 2.2, fontSize: 14, color: C.background2 });
  });
  T(s, "El trabajo ya está publicado y es reproducible: doi:10.5281/zenodo.24990340 · github.com/luiscampozano/unsolved-problems", { x: 0.6, y: 6.25, w: 12.1, h: 0.5, fontSize: 14, color: C.accent3 });
  s.addNotes("El pedido concreto: revisión por pares internos, acceso al laboratorio para 12 ensayos y coautoría. A cambio, la ESPOL suma un tema aplicado a una norma nacional, ya publicado, con datos y código abiertos.");

  await pres.writeFile({ fileName: "presentacion_pandeo_INEN1623.pptx" });
  await applyTheme("presentacion_pandeo_INEN1623.pptx", THEME);
  console.log("ok");
})();
