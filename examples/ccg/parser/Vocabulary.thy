(*<*)
theory Vocabulary
  imports Categories
begin

(*>*)

subsection \<open>Subcategories and finite closure\<close>

text \<open>
Let $\subc(C)$ contain $C$ and all subterms of its two children, recursively.
Put
\begin{align*}
 V_0(\Gamma,S) &= \bigcup_{C\in\{S\}\cup\operatorname{set}(\Gamma)}\subc(C),\\
 V_1(\Gamma,S) &= V_0\cup\{X\slsh dY\mid X,Y\in V_0,\ d\in\{+,-\}\}.
\end{align*}
Both sets are finite. If $X\slsh dY\in V_0$, then $X,Y\in V_0$. We will
use this fact in either direction of application. In particular, bounding
a raised \emph{conclusion} bounds its source. Restricting only $X$ would
still permit unbounded nesting.
\<close>

(*<*)
definition vocabulary where
  "vocabulary \<Gamma> S = (\<Union>X \<in> insert S (set \<Gamma>). subcategories X)"

abbreviation V\<^sub>0 where "V\<^sub>0 \<Gamma> S \<equiv> vocabulary \<Gamma> S"

definition slash_closure where
  "slash_closure V = V \<union> {Slash d X Y |d X Y. X \<in> V \<and> Y \<in> V}"

abbreviation V\<^sub>1 where "V\<^sub>1 \<Gamma> S \<equiv> slash_closure (V\<^sub>0 \<Gamma> S)"

lemma closure_contains: "X \<in> V \<Longrightarrow> X \<in> slash_closure V"
  unfolding slash_closure_def by blast
lemma closure_slash: "X \<in> V \<Longrightarrow> Y \<in> V \<Longrightarrow> Slash d X Y \<in> slash_closure V"
  unfolding slash_closure_def by blast

lemma vocabulary_contains: "X \<in> set (S # \<Gamma>) \<Longrightarrow> subcategories X \<subseteq> vocabulary \<Gamma> S"
  unfolding vocabulary_def by auto

lemma vocabulary_inputs: "set (S # \<Gamma>) \<subseteq> vocabulary \<Gamma> S"
  using vocabulary_contains subcategory_refl by blast

definition subformula_closed where
  "subformula_closed V \<longleftrightarrow> (\<forall>d X Y. Slash d X Y \<in> V \<longrightarrow> X \<in> V \<and> Y \<in> V)"

locale closed_vocabulary =
  fixes V :: "'a category set"
  assumes closed: "subformula_closed V"
begin

lemma components: "Slash d X Y \<in> V \<Longrightarrow> X \<in> V \<and> Y \<in> V"
  using closed unfolding subformula_closed_def by blast
lemma result_closed: "Slash d X Y \<in> V \<Longrightarrow> X \<in> V" by (meson components)
lemma argument_closed: "Slash d X Y \<in> V \<Longrightarrow> Y \<in> V" by (meson components)

end

lemma as_vocabulary: "subformula_closed V \<Longrightarrow> closed_vocabulary V" by unfold_locales
lemmas slash_components = closed_vocabulary.components[OF as_vocabulary]

lemma vocabulary_closed: "subformula_closed (V\<^sub>0 \<Gamma> S)"
  unfolding subformula_closed_def
proof (intro allI impI)
  fix d X Y
  assume "Slash d X Y \<in> V\<^sub>0 \<Gamma> S"
  then obtain A where source: "A \<in> set (S # \<Gamma>)" "Slash d X Y \<in> subcategories A"
    unfolding vocabulary_def by auto
  have "subcategories (Slash d X Y) \<subseteq> V\<^sub>0 \<Gamma> S"
    using subcategories_trans[OF source(2)] vocabulary_contains[OF source(1)] by blast
  then show "X \<in> V\<^sub>0 \<Gamma> S \<and> Y \<in> V\<^sub>0 \<Gamma> S" by auto
qed

fun categories_of_depth :: "'a set \<Rightarrow> nat \<Rightarrow> 'a category set" where
  "categories_of_depth A 0 = Atom ` A"
| "categories_of_depth A (Suc n) = slash_closure (categories_of_depth A n)"

lemma depth_mono: "i \<le> j \<Longrightarrow> X \<in> categories_of_depth A i \<Longrightarrow> X \<in> categories_of_depth A j"
  by (induction rule: inc_induct) (auto intro: closure_contains)
lemma depth_atom: "a \<in> A \<Longrightarrow> Atom a \<in> categories_of_depth A n"
  by (rule depth_mono[of 0]) auto

fun enumerate_subcategories where
  "enumerate_subcategories (Atom a) = [Atom a]"
| "enumerate_subcategories (Slash d X Y) =
     Slash d X Y # (enumerate_subcategories X @ enumerate_subcategories Y)"

definition enumerate_vocabulary where
  "enumerate_vocabulary \<Gamma> S = remdups (concat (map enumerate_subcategories (S # \<Gamma>)))"

context includes category_syntax
begin

definition enumerate_closure where
  "enumerate_closure v =
    v @ concat (map (\<lambda>X. concat (map (\<lambda>Y. [X / Y, X \<setminus> Y]) v)) v)"

lemma enumerate_subcategories_iff [simp]: "set (enumerate_subcategories X) = subcategories X"
  by (induction X) auto
lemma enumerate_vocabulary_iff [simp]: "set (enumerate_vocabulary \<Gamma> S) = V\<^sub>0 \<Gamma> S"
  unfolding enumerate_vocabulary_def vocabulary_def by auto
lemma enumerate_closure_iff [simp]: "set (enumerate_closure v) = slash_closure (set v)"
  unfolding enumerate_closure_def slash_closure_def
  by (auto; metis direction.exhaust)

lemma finite_vocabulary [simp]: "finite (V\<^sub>0 \<Gamma> S)"
  by (metis enumerate_vocabulary_iff finite_set)
lemma finite_closure: "finite V \<Longrightarrow> finite (slash_closure V)"
  by (metis enumerate_closure_iff finite_list finite_set)
lemma finite_depth: "finite A \<Longrightarrow> finite (categories_of_depth A n)"
  by (induction n) (auto intro: finite_closure)

end

end
(*>*)
