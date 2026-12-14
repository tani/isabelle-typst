(*<*)
theory Derivations
  imports Calculi Vocabulary
begin
(*>*)

text \<open>
\startpage
\<close>

section \<open>Finite search after erasing unary blocks\<close>

text \<open>
Write $A\reach C$ for zero or more raisings. A nonempty block ends in
a category of the form $X\slsh d(X\slsh{\bar d}Y)$. Its predecessor is
unique. The directions must be opposite and the two copies of $X$ must
agree. Peeling this pair strictly decreases the term size. Hence
$A\reach C$ can be tested by working backwards from $C$, including a
test for equality at each step.

\<close>

subsection \<open>A bounded judgement\<close>

text \<open>
Collapse each maximal block of raisings to an edge. Its lower endpoint
is the output of a lexical or binary rule. Its upper endpoint is the label
offered to the parent. Let $O_m(A,B)$ contain all immediate results of
combining $A,B$ in that order. Define $\Gamma\vdash_{m,V}C$ by
\[
 \frac{A\reach C\quad C\in V}{[A]\vdash_{m,V}C}
 \qquad
 \frac{\Gamma\vdash_{m,V} A\quad \Delta\vdash_{m,V} B
       \quad P\in O_m(A,B)\quad P\reach C\quad C\in V}
      {\Gamma,\Delta\vdash_{m,V} C}.
\]
Only the upper endpoints are explicitly restricted to $V$. Inserting
the witnessing raising chains yields an ordinary derivation. Conversely,
every ordinary derivation gives a bounded one when $V$ is the whole
category universe. Each additional raising extends the final edge.
\<close>

(*<*)
fun directed_results :: "calculus \<Rightarrow> direction \<Rightarrow> 'a category \<Rightarrow> 'a category \<Rightarrow> 'a category list" where
  "directed_results m d (Atom p) b = []"
| "directed_results m d (Slash f x y) b =
    (if f = d then
       (if y = b then [x] else []) @
       (case b of Atom p \<Rightarrow> [] | Slash e u z \<Rightarrow>
          if composition_allowed m d e \<and> y = u then [Slash e x z] else [])
     else [])"

definition binary_results where "binary_results m a b = directed_results m Forward a b @ directed_results m Backward b a"

inductive bounded_derivation :: "calculus \<Rightarrow> 'a category set \<Rightarrow> 'a category list \<Rightarrow> 'a category \<Rightarrow> bool" for m V where
  leaf: "c \<in> V \<Longrightarrow> raises a c \<Longrightarrow> bounded_derivation m V [a] c"
| fork: "bounded_derivation m V l a \<Longrightarrow> bounded_derivation m V r b \<Longrightarrow> p \<in> set (binary_results m a b) \<Longrightarrow>
    raises p c \<Longrightarrow> c \<in> V \<Longrightarrow> bounded_derivation m V (l @ r) c"

abbreviation bounded ("_ \<turnstile>\<^bsub>_,_\<^esub> _" [51,0,0,51] 50)
  where "\<Gamma> \<turnstile>\<^bsub>m,V\<^esub> X \<equiv> bounded_derivation m V \<Gamma> X"

lemma root_in_vocabulary: "g \<turnstile>\<^bsub>m,V\<^esub> c \<Longrightarrow> c \<in> V"
  by (cases rule: bounded_derivation.cases) auto
lemma nonempty_span: "g \<turnstile>\<^bsub>m,V\<^esub> c \<Longrightarrow> g \<noteq> []"
  by (induction rule: bounded_derivation.induct) auto

lemma directed_results_sound:
  "p \<in> set (directed_results m d a b) \<Longrightarrow> l \<turnstile>\<^bsub>m\<^esub> a \<Longrightarrow> r \<turnstile>\<^bsub>m\<^esub> b \<Longrightarrow> (concatenate d l r) \<turnstile>\<^bsub>m\<^esub> p"
  by (cases a; cases b) (auto split: if_splits intro: derives.app derives.comp)

lemma forget_bound: "g \<turnstile>\<^bsub>m,V\<^esub> c \<Longrightarrow> g \<turnstile>\<^bsub>m\<^esub> c"
proof (induction rule: bounded_derivation.induct)
  case leaf
  then show ?case by (meson derives.ax lift_raises)
next
  case (fork l a r b p c)
  have "(l @ r) \<turnstile>\<^bsub>m\<^esub> p"
    using fork unfolding binary_results_def
    by (auto dest: directed_results_sound simp: concatenate_def)
  then show ?case using fork by (meson lift_raises)
qed

lemma bounded_raising: "g \<turnstile>\<^bsub>m,V\<^esub> y \<Longrightarrow> raise_to d x y \<in> V \<Longrightarrow> g \<turnstile>\<^bsub>m,V\<^esub> (raise_to d x y)"
  by (cases rule: bounded_derivation.cases) (auto intro: bounded_derivation.intros raises.more)

lemma bounded_binary: "l \<turnstile>\<^bsub>m,V\<^esub> a \<Longrightarrow> r \<turnstile>\<^bsub>m,V\<^esub> b \<Longrightarrow> p \<in> set (directed_results m d a b) \<Longrightarrow>
    p \<in> V \<Longrightarrow> (concatenate d l r) \<turnstile>\<^bsub>m,V\<^esub> p"
  by (cases d; simp add: concatenate_def; rule bounded_derivation.fork[where p=p])
     (auto simp: binary_results_def intro: raises.refl)

lemma bounded_application: "l \<turnstile>\<^bsub>m,V\<^esub> (Slash d x y) \<Longrightarrow> r \<turnstile>\<^bsub>m,V\<^esub> y \<Longrightarrow> x \<in> V \<Longrightarrow> (concatenate d l r) \<turnstile>\<^bsub>m,V\<^esub> x"
  by (rule bounded_binary[where a="Slash d x y" and b=y]) (cases y; simp_all)+

lemma bounded_composition: "composition_allowed m d e \<Longrightarrow> l \<turnstile>\<^bsub>m,V\<^esub> (Slash d x y) \<Longrightarrow> r \<turnstile>\<^bsub>m,V\<^esub> (Slash e y z) \<Longrightarrow>
    Slash e x z \<in> V \<Longrightarrow> (concatenate d l r) \<turnstile>\<^bsub>m,V\<^esub> (Slash e x z)"
  by (rule bounded_binary[where a="Slash d x y" and b="Slash e y z"]) (simp_all split: if_splits)

lemma erase_raising_blocks: "g \<turnstile>\<^bsub>m\<^esub> c \<Longrightarrow> g \<turnstile>\<^bsub>m,UNIV\<^esub> c"
  by (induction rule: derives.induct)
     (auto intro: bounded_derivation.leaf raises.refl bounded_raising bounded_application bounded_composition)

end
(*>*)
