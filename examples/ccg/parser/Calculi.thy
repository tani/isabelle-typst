(*<*)
theory Calculi
  imports Categories
begin

context includes category_syntax
begin
(*>*)

text \<open>
\startpage
\<close>

section \<open>Categories and rules\<close>

text \<open>
Let $\mathcal A$ be a set of atoms with decidable equality. A category is
a finite term
\[
     C ::= p\ \mid\ C/C\ \mid\ C\bs C,\qquad p\in\mathcal A .
\]
In both $X/Y$ and $X\bs Y$, the result is $X$ and the argument is $Y$.
Write $X\slsh dY$ for either slash, where $d$ is a direction and $\bar d$
its opposite. A judgement $\Gamma\vdash_m C$ uses each member of $\Gamma$
once, in order. Its only axiom is $[C]\vdash_m C$. There is no empty axiom.

\<close>

subsection \<open>The eight rules\<close>

text \<open>
In the display below, $A\quad B$ denotes adjacent derivations with conclusions
$A$ and $B$. The conclusion of a binary rule covers their concatenated
spans in the displayed order. A unary rule leaves its span unchanged.
\[
\renewcommand{\arraystretch}{2.2}
\begin{array}{lcc}
 & \text{Forward} & \text{Backward}\\[-4pt]
\text{Application}
 & \rulepair{X/Y}{Y}{X} & \rulepair{Y}{X\bs Y}{X}\\
\text{Raising}
 & \dfrac{Y}{X/(X\bs Y)} & \dfrac{Y}{X\bs(X/Y)}\\
\text{Harmonic}
 & \rulepair{X/Y}{Y/Z}{X/Z} & \rulepair{Y\bs Z}{X\bs Y}{X\bs Z}\\
\text{Crossed}
 & \rulepair{X/Y}{Y\bs Z}{X\bs Z} & \rulepair{Y/Z}{X\bs Y}{X/Z}
\end{array}
\]
The first two rows define $\T$. Adding the third gives $\B$, and adding
both composition rows gives $\BX$. The code treats both directions at
once. The primary functor has direction $d$, the secondary functor has
direction $e$, and the result inherits $e$. Harmonic composition requires
$d=e$. Crossing requires $d\ne e$.
\<close>

(*<*)
datatype calculus = T | TB | TBX

definition composition_allowed :: "calculus \<Rightarrow> direction \<Rightarrow> direction \<Rightarrow> bool" where
  "composition_allowed m d e \<longleftrightarrow> (m = TBX \<or> (m = TB \<and> d = e))"

inductive derives :: "calculus \<Rightarrow> 'a category list \<Rightarrow> 'a category \<Rightarrow> bool" for m where
  ax: "derives m [x] x"
| up: "derives m g y \<Longrightarrow> derives m g (raise_to d x y)"
| app: "derives m l (Slash d x y) \<Longrightarrow> derives m r y \<Longrightarrow> derives m (concatenate d l r) x"
| comp: "composition_allowed m d e \<Longrightarrow> derives m l (Slash d x y) \<Longrightarrow> derives m r (Slash e y z) \<Longrightarrow>
    derives m (concatenate d l r) (Slash e x z)"

abbreviation provable ("_ \<turnstile>\<^bsub>_\<^esub> _" [51,0,51] 50)
  where "\<Gamma> \<turnstile>\<^bsub>m\<^esub> X \<equiv> derives m \<Gamma> X"

inductive raises :: "'a category \<Rightarrow> 'a category \<Rightarrow> bool" for a where
  refl: "raises a a"
| more: "raises a y \<Longrightarrow> raises a (raise_to d x y)"

abbreviation raising (infix "\<preceq>\<^bsub>T\<^esub>" 50)
  where "X \<preceq>\<^bsub>T\<^esub> Y \<equiv> raises X Y"

lemma raises_code [code]:
  "raises a (Atom p) = (a = Atom p)"
  "raises a (Slash d x y) = (a = Slash d x y \<or>
    (case y of Atom p \<Rightarrow> False | Slash e u v \<Rightarrow> e = (opposite d) \<and> u = x \<and> raises a v))"
  by (auto elim: raises.cases intro: raises.intros split: category.splits)

lemma lift_raises: "A \<preceq>\<^bsub>T\<^esub> B \<Longrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> A \<Longrightarrow> \<Gamma> \<turnstile>\<^bsub>m\<^esub> B"
  by (induction rule: raises.induct) (auto intro: derives.up)

lemma forward_raising:
  assumes "\<Gamma> \<turnstile>\<^bsub>m\<^esub> Y"
  shows "\<Gamma> \<turnstile>\<^bsub>m\<^esub> X / (X \<setminus> Y)"
  using derives.up[OF assms, where d=Forward and x=X] by simp

lemma forward_application:
  assumes primary: "\<Gamma> \<turnstile>\<^bsub>m\<^esub> X / Y"
      and argument: "\<Delta> \<turnstile>\<^bsub>m\<^esub> Y"
  shows "\<Gamma> @ \<Delta> \<turnstile>\<^bsub>m\<^esub> X"
  using derives.app[OF primary argument] by (simp add: concatenate_def)

lemma forward_harmonic_composition:
  assumes harmonic: "m \<noteq> T"
      and primary: "\<Gamma> \<turnstile>\<^bsub>m\<^esub> X / Y"
      and secondary: "\<Delta> \<turnstile>\<^bsub>m\<^esub> Y / Z"
  shows "\<Gamma> @ \<Delta> \<turnstile>\<^bsub>m\<^esub> X / Z"
proof -
  have "composition_allowed m Forward Forward" using harmonic by (cases m) (simp_all add: composition_allowed_def)
  from derives.comp[OF this primary secondary] show ?thesis
    by (simp add: concatenate_def)
qed

lemma forward_crossed_composition:
  assumes primary: "\<Gamma> \<turnstile>\<^bsub>TBX\<^esub> X / Y"
      and secondary: "\<Delta> \<turnstile>\<^bsub>TBX\<^esub> Y \<setminus> Z"
  shows "\<Gamma> @ \<Delta> \<turnstile>\<^bsub>TBX\<^esub> X \<setminus> Z"
proof -
  have "composition_allowed TBX Forward Backward" by (simp add: composition_allowed_def)
  from derives.comp[OF this primary secondary] show ?thesis
    by (simp add: concatenate_def)
qed

lemma backward_raising:
  assumes "\<Gamma> \<turnstile>\<^bsub>m\<^esub> Y"
  shows "\<Gamma> \<turnstile>\<^bsub>m\<^esub> X \<setminus> (X / Y)"
  using derives.up[OF assms, where d=Backward and x=X] by simp

lemma backward_application:
  assumes argument: "\<Gamma> \<turnstile>\<^bsub>m\<^esub> Y"
      and primary: "\<Delta> \<turnstile>\<^bsub>m\<^esub> X \<setminus> Y"
  shows "\<Gamma> @ \<Delta> \<turnstile>\<^bsub>m\<^esub> X"
  using derives.app[OF primary argument] by (simp add: concatenate_def)

lemma backward_harmonic_composition:
  assumes harmonic: "m \<noteq> T"
      and secondary: "\<Gamma> \<turnstile>\<^bsub>m\<^esub> Y \<setminus> Z"
      and primary: "\<Delta> \<turnstile>\<^bsub>m\<^esub> X \<setminus> Y"
  shows "\<Gamma> @ \<Delta> \<turnstile>\<^bsub>m\<^esub> X \<setminus> Z"
proof -
  have "composition_allowed m Backward Backward" using harmonic by (cases m) (simp_all add: composition_allowed_def)
  from derives.comp[OF this primary secondary] show ?thesis
    by (simp add: concatenate_def)
qed

lemma backward_crossed_composition:
  assumes secondary: "\<Gamma> \<turnstile>\<^bsub>TBX\<^esub> Y / Z"
      and primary: "\<Delta> \<turnstile>\<^bsub>TBX\<^esub> X \<setminus> Y"
  shows "\<Gamma> @ \<Delta> \<turnstile>\<^bsub>TBX\<^esub> X / Z"
proof -
  have "composition_allowed TBX Backward Forward" by (simp add: composition_allowed_def)
  from derives.comp[OF this primary secondary] show ?thesis
    by (simp add: concatenate_def)
qed

end

end
(*>*)
