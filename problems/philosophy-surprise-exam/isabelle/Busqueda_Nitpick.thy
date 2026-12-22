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
  by blast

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

end
