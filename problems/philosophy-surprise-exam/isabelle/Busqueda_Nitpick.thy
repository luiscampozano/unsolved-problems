theory Busqueda_Nitpick
  imports Main
begin

text \<open>Réplica F7: BÚSQUEDA de contramodelos con Nitpick. Aquí no hay resultados finales:
  las frases que terminan en "oops" son afirmaciones FALSAS a propósito (falta una premisa)
  y Nitpick exhibe el contramodelo; "expect = genuine" hace fallar la compilación si no lo halla.
  Las versiones están desplegadas a mano para N = 1 y N = 2, sin números naturales, para que
  la búsqueda finita sea exacta. A, B: "hay examen el día 0 / el día 1";
  R, Q: accesibilidad en t = 0 / t = 1.\<close>

abbreviation unico2 :: "('w \<Rightarrow> bool) \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> 'w \<Rightarrow> bool" where
  "unico2 A B w \<equiv> (A w \<or> B w) \<and> \<not> (A w \<and> B w)"

abbreviation sorpresa2 where
  "sorpresa2 A B R Q w \<equiv> (A w \<longrightarrow> (\<exists>v. R w v \<and> \<not> A v)) \<and> (B w \<longrightarrow> (\<exists>v. Q w v \<and> \<not> B v))"

abbreviation anuncio2 where
  "anuncio2 A B R Q w \<equiv> unico2 A B w \<and> sorpresa2 A B R Q w"

abbreviation obs2 where
  "obs2 A Q \<equiv> (\<forall>w v. \<not> A w \<longrightarrow> Q w v \<longrightarrow> \<not> A v)"

abbreviation ret2 where
  "ret2 R Q \<equiv> (\<forall>w v. Q w v \<longrightarrow> R w v)"

abbreviation refl2 where
  "refl2 R \<equiv> (\<forall>w. R w w)"

abbreviation trans2 where
  "trans2 R \<equiv> (\<forall>w u v. R w u \<longrightarrow> R u v \<longrightarrow> R w v)"

subsection \<open>NP1. Pieza 1 tal como suena la frase corta: sin KK\<close>

lemma NP1_sin_KK:
  "\<lbrakk>\<forall>v. R w0 v \<longrightarrow> anuncio2 A B R Q v; refl2 R; refl2 Q; obs2 A Q; ret2 R Q\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP2. Con todas las premisas: no debe haber contramodelo\<close>

lemma NP2_completo:
  "\<lbrakk>\<forall>v. R w0 v \<longrightarrow> anuncio2 A B R Q v; R w0 w0; \<forall>u v. R w0 u \<longrightarrow> R u v \<longrightarrow> R w0 v;
    obs2 A Q; ret2 R Q\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = none]
proof -
  assume h: "\<forall>v. R w0 v \<longrightarrow> anuncio2 A B R Q v" and t0: "R w0 w0"
    and kk: "\<forall>u v. R w0 u \<longrightarrow> R u v \<longrightarrow> R w0 v" and obs: "obs2 A Q" and ret: "ret2 R Q"
  have nB: "\<not> B v" if rv: "R w0 v" for v
  proof
    assume Bv: "B v"
    have a: "anuncio2 A B R Q v" using mp[OF spec[OF h] rv] .
    have nA: "\<not> A v" using a Bv by (elim conjE) simp
    have "\<exists>u. Q v u \<and> \<not> B u" using a Bv by (elim conjE) simp
    then obtain u where u: "Q v u" "\<not> B u" by (elim exE conjE)
    have "R w0 u" using kk rv ret u(1) by metis
    from mp[OF spec[OF h] this] u(2) have "A u" by simp
    moreover have "\<not> A u" using obs nA u(1) by metis
    ultimately show False by simp
  qed
  have a: "anuncio2 A B R Q w0" using mp[OF spec[OF h] t0] .
  then have "A w0" using nB[OF t0] by simp
  then have "\<exists>u. R w0 u \<and> \<not> A u" using a by simp
  then obtain u where u: "R w0 u" "\<not> A u" by (elim exE conjE)
  from mp[OF spec[OF h] u(1)] nB[OF u(1)] u(2) show False by simp
qed

subsection \<open>NP3. Pieza 4: sin Ret (modelo S4 con anuncio sabido)\<close>

lemma NP3_sin_Ret:
  "\<lbrakk>\<forall>v. R w0 v \<longrightarrow> anuncio2 A B R Q v; refl2 R; refl2 Q; trans2 R; trans2 Q; obs2 A Q\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP4. Sin Obs\<close>

lemma NP4_sin_Obs:
  "\<lbrakk>\<forall>v. R w0 v \<longrightarrow> anuncio2 A B R Q v; refl2 R; refl2 Q; trans2 R; trans2 Q; ret2 R Q\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP5. Pieza 2: sin T y sin D\<close>

lemma NP5_sin_T_ni_D:
  "\<lbrakk>\<forall>v. R w0 v \<longrightarrow> anuncio2 A B R Q v; trans2 R; trans2 Q; obs2 A Q; ret2 R Q\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP6. Pieza 5: el anuncio puede ser verdadero en S5 si no se sabe\<close>

lemma NP6_sin_saberlo:
  "\<lbrakk>anuncio2 A B R Q w0; refl2 R; refl2 Q; trans2 R; trans2 Q;
    \<forall>w v. R w v \<longrightarrow> R v w; \<forall>w v. Q w v \<longrightarrow> Q v w; obs2 A Q; ret2 R Q\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP7. Pieza 3 (N = 1): con D pero sin KK\<close>

lemma NP7_n1_D_sin_KK:
  "\<lbrakk>\<forall>v. R w0 v \<longrightarrow> A v \<and> (\<exists>u. R v u \<and> \<not> A u); \<forall>w. \<exists>v. R w v\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP8. Pieza 11 (N = 1): el intercambio sin T\<close>

lemma NP8_intercambio_sin_T:
  "\<forall>v. R w0 v \<longrightarrow> A v \<Longrightarrow> \<not> (A w0 \<longrightarrow> (\<exists>v. R w0 v \<and> \<not> A v))"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP9. Pieza 8 (F6-KR, N = 2): Con(T,S) verdadera y examen el último día\<close>

text \<open>G: accesibilidad transitiva e irreflexiva (marco finito de GL); S: el anuncio;
  prS P: "T + S demuestra P". Se niega el caso m = N y Nitpick lo encuentra.\<close>

abbreviation prS where
  "prS G S P w \<equiv> (\<forall>u. G w u \<longrightarrow> S u \<longrightarrow> P u)"

lemma NP9_F6KR:
  "\<lbrakk>\<forall>w u v. G w u \<longrightarrow> G u v \<longrightarrow> G w v; \<forall>w. \<not> G w w;
    \<forall>w. S w \<longleftrightarrow> unico2 A B w
      \<and> (prS G S A w \<and> \<not> prS G S B w \<longrightarrow> \<not> A w)
      \<and> (prS G S (\<lambda>u. \<not> A u \<longrightarrow> B u) w \<and> \<not> prS G S (\<lambda>u. \<not> A u \<longrightarrow> A u) w \<longrightarrow> \<not> B w);
    S w0; \<not> prS G S (\<lambda>u. False) w0\<rbrakk> \<Longrightarrow> \<not> B w0"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP10. Pieza 9 (F3-MIX, N = 2): B para el anuncio, K para la sorpresa\<close>

text \<open>Dos niveles de plausibilidad: P w = "w es del nivel más plausible".
  Clase observada en t = 0: todos; en t = 1: los que coinciden en A.\<close>

abbreviation mejor0 where
  "mejor0 P v \<equiv> (P v \<or> (\<forall>u. \<not> P u))"

abbreviation mejor1 where
  "mejor1 A P w v \<equiv> (A w \<longleftrightarrow> A v) \<and> (P v \<or> (\<forall>u. (A w \<longleftrightarrow> A u) \<longrightarrow> \<not> P u))"

lemma NP10_F3MIX:
  "\<lbrakk>anuncio2 A B (\<lambda>w v. True) (\<lambda>w v. A w \<longleftrightarrow> A v) w0;
    \<forall>v. mejor0 P v \<longrightarrow> anuncio2 A B (\<lambda>w v. True) (\<lambda>w v. A w \<longleftrightarrow> A v) v\<rbrakk> \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = genuine]
  oops

subsection \<open>NP11. Pieza 10 (F3-BS, N = 2, dos niveles): sin contramodelo\<close>

lemma NP11_F3BS:
  "\<forall>v. mejor0 P v \<longrightarrow> anuncio2 A B (\<lambda>w v. mejor0 P v) (mejor1 A P) v \<Longrightarrow> False"
  nitpick [card = 1-4, timeout = 200, expect = none]
proof -
  assume h: "\<forall>v. mejor0 P v \<longrightarrow> anuncio2 A B (\<lambda>w v. mejor0 P v) (mejor1 A P) v"
  obtain v where v: "mejor0 P v" by blast
  have todoA: "A x" if mx: "mejor0 P x" for x
  proof (rule ccontr)
    assume nA: "\<not> A x"
    have "anuncio2 A B (\<lambda>w v. mejor0 P v) (mejor1 A P) x" using h mx by blast
    then obtain u where u: "A x \<longleftrightarrow> A u" "P u \<or> (\<forall>y. (A x \<longleftrightarrow> A y) \<longrightarrow> \<not> P y)" "\<not> B u"
      using nA by blast
    have "mejor0 P u" using mx u(2) by blast
    then have "A u \<or> B u" using h by blast
    then show False using nA u by blast
  qed
  have "\<exists>w. mejor0 P w \<and> \<not> A w" using h v todoA by blast
  then show False using todoA by blast
qed

subsection \<open>NP12. Pieza 12 (PAL, N = 3): sin contramodelo\<close>

datatype dia = L | M | X

fun desde :: "dia \<Rightarrow> dia \<Rightarrow> bool" where
  "desde L v = True"
| "desde M v = (v \<noteq> L)"
| "desde X v = (v = X)"

lemma NP12_PAL:
  "\<forall>w. F w \<longrightarrow> (\<forall>i. desde i w \<longrightarrow> \<not> (\<forall>v. F v \<and> desde i v \<longrightarrow> v = i)) \<Longrightarrow> \<not> F w"
  nitpick [timeout = 200, expect = none]
proof -
  assume h: "\<forall>w. F w \<longrightarrow> (\<forall>i. desde i w \<longrightarrow> \<not> (\<forall>v. F v \<and> desde i v \<longrightarrow> v = i))"
  have x: "\<not> F X"
  proof
    assume "F X"
    moreover have "desde X X" by simp
    ultimately obtain v where "desde X v" "v \<noteq> X" using h by blast
    then show False by simp
  qed
  have m: "\<not> F M"
  proof
    assume "F M"
    moreover have "desde M M" by simp
    ultimately obtain v where "F v" "desde M v" "v \<noteq> M" using h by blast
    then show False using x by (cases v) auto
  qed
  have "\<not> F L"
  proof
    assume "F L"
    moreover have "desde L L" by simp
    ultimately obtain v where "F v" "v \<noteq> L" using h by blast
    then show False using x m by (cases v) auto
  qed
  with x m show "\<not> F w" by (cases w) auto
qed

end
