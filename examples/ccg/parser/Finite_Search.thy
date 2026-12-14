(*<*)
theory Finite_Search
  imports Derivations
begin
(*>*)

subsection \<open>The common decision procedure\<close>

text \<open>
For a finite $V$, let $E(P)$ test whether some $A\in V$ satisfies $P$.
This interface allows a list or an incremental generator. Given $C\in V$,
a span $\Gamma$, and a natural number $k$, compute $D_k(\Gamma,C)$ as follows.
\begin{enumerate}
\setlength{\itemsep}{1pt}
\item Reject if $k=0$ or the span is empty. For $k>0$ and a singleton
      $[A]$, return the test $A\reach C$.
\item Otherwise try every nonempty split $\Gamma=\Delta,\Theta$ and
      every pair $A,B\in V$. Accept if both subcalls at $k-1$ succeed
      for $(\Delta,A)$ and $(\Theta,B)$ and some $P\in O_m(A,B)$ reaches $C$.
\end{enumerate}
\begin{lemma}[Finite search]
For $C\in V$, $D_{|\Gamma|}(\Gamma,C)$ succeeds exactly when
$\Gamma\vdash_{m,V}C$.
\end{lemma}
\begin{proof}
Induction on $k$ reconstructs one of the two displayed rules for each
success. For completeness, induct on a bounded derivation with
$k\ge|\Gamma|$. Both child spans are nonempty and strictly shorter.
Their labels and split occur in the search, and $k-1$ suffices for each
child. A leaf consumes one unit. \end{proof}
\<close>

(*<*)
type_synonym 'a enum_pred = "('a category \<Rightarrow> bool) \<Rightarrow> bool"

definition over :: "'a category list \<Rightarrow> 'a enum_pred" where
  "over v P = (\<exists>x\<in>set v. P x)"

fun enumerate_depth :: "'a list \<Rightarrow> nat \<Rightarrow> 'a enum_pred" where
  "enumerate_depth A 0 P = (\<exists>a\<in>set A. P (Atom a))"
| "enumerate_depth A (Suc n) P = (enumerate_depth A n P \<or>
     enumerate_depth A n (\<lambda>x. enumerate_depth A n (\<lambda>y. P (Slash Forward x y) \<or> P (Slash Backward x y))))"

lemma enumerate_depth_iff: "enumerate_depth A n P = (\<exists>c\<in>categories_of_depth (set A) n. P c)"
  by (induction n arbitrary: P) (auto simp: slash_closure_def Bex_def, case_tac d, auto)

fun search :: "calculus \<Rightarrow> nat \<Rightarrow> 'a enum_pred \<Rightarrow> 'a category list \<Rightarrow> 'a category \<Rightarrow> bool" where
  "search m 0 E \<Gamma> c = False"
| "search m (Suc n) E \<Gamma> c =
   (if length \<Gamma> = 1 then (\<exists>a\<in>set \<Gamma>. a \<preceq>\<^bsub>T\<^esub> c) else
     (\<exists>i\<in>set [1..<length \<Gamma>].
        E (\<lambda>a. search m n E (take i \<Gamma>) a \<and>
          E (\<lambda>b. (\<exists>u\<in>set (binary_results m a b). u \<preceq>\<^bsub>T\<^esub> c) \<and> search m n E (drop i \<Gamma>) b))))"

locale enumeration =
  fixes E :: "'a enum_pred" and V :: "'a category set"
  assumes enumerates: "\<And>P. E P \<longleftrightarrow> (\<exists>x\<in>V. P x)"
begin

lemma sound:
  assumes "search m n E \<Gamma> c" "c \<in> V"
  shows "\<Gamma> \<turnstile>\<^bsub>m,V\<^esub> c"
  using assms
proof (induction n arbitrary: \<Gamma> c)
  case (Suc n)
  show ?case
  proof (cases "length \<Gamma> = 1")
    case True
    then obtain a where "\<Gamma> = [a]" by (cases \<Gamma>) auto
    then show ?thesis using Suc.prems by (auto intro: bounded_derivation.leaf)
  next
    case False
    then obtain i a b u where
      l: "search m n E (take i \<Gamma>) a" "a \<in> V" and
      r: "search m n E (drop i \<Gamma>) b" "b \<in> V" and
      out: "u \<in> set (binary_results m a b)" "u \<preceq>\<^bsub>T\<^esub> c"
      using Suc.prems(1) by (auto simp: enumerates[abs_def])
    show ?thesis using bounded_derivation.fork[OF Suc.IH[OF l] Suc.IH[OF r] out Suc.prems(2)] by simp
  qed
qed simp

lemma branch:
  assumes left: "search m n E l a" and right: "search m n E r b"
      and labels: "a \<in> V" "b \<in> V"
      and step: "u \<in> set (binary_results m a b)" "u \<preceq>\<^bsub>T\<^esub> c"
      and nonempty: "0 < length l" "0 < length r"
  shows "search m (Suc n) E (l @ r) c"
proof -
  have proper: "length l \<in> set [1..<length (l @ r)]"
    using nonempty by (simp add: Suc_le_eq)
  have len: "length (l @ r) \<noteq> 1" using nonempty by (simp only: length_append; arith)
  have combine: "E (\<lambda>y. (\<exists>p\<in>set (binary_results m a y). p \<preceq>\<^bsub>T\<^esub> c) \<and> search m n E r y)"
    by (rule enumerates[THEN iffD2]) (use right step labels in blast)
  have split: "E (\<lambda>x. search m n E l x \<and>
    E (\<lambda>y. (\<exists>p\<in>set (binary_results m x y). p \<preceq>\<^bsub>T\<^esub> c) \<and> search m n E r y))"
    by (rule enumerates[THEN iffD2]) (use left labels combine in blast)
  show ?thesis unfolding search.simps if_not_P[OF len]
    by (rule bexI[OF _ proper]) (simp add: split)
qed

lemma complete:
  assumes "\<Gamma> \<turnstile>\<^bsub>m,V\<^esub> c" "length \<Gamma> \<le> n"
  shows "search m n E \<Gamma> c"
  using assms
proof (induction arbitrary: n rule: bounded_derivation.induct)
  case leaf
  then show ?case by (cases n) auto
next
  case (fork l a r b u c)
  have pos: "0 < length l" "0 < length r"
    using nonempty_span[OF fork.hyps(1)] nonempty_span[OF fork.hyps(2)] by auto
  obtain k where k: "n = Suc k" using fork.prems pos by (cases n) auto
  have left: "search m k E l a" by (rule fork.IH(1)) (use pos fork.prems k in \<open>simp only: length_append; arith\<close>)
  have right: "search m k E r b" by (rule fork.IH(2)) (use pos fork.prems k in \<open>simp only: length_append; arith\<close>)
  show ?case unfolding k
    by (rule branch[OF left right root_in_vocabulary[OF fork.hyps(1)] root_in_vocabulary[OF fork.hyps(2)]
          fork.hyps(3,4) pos])
qed

lemma correct: "c \<in> V \<Longrightarrow> search m (length \<Gamma>) E \<Gamma> c \<longleftrightarrow> \<Gamma> \<turnstile>\<^bsub>m,V\<^esub> c"
  by (meson sound complete order_refl)
end

end
(*>*)
