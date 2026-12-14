(*<*)
theory Compression
  imports Right_Spines
begin
(*>*)

text \<open>
\startpage
\<close>

section \<open>Compressing a marked category\<close>

text \<open>
Fix a finite set of categories $N$ called marks, a finite alphabet $A$,
and a default atom $p_0\in A$. A mark denotes a whole category value.
Equal subterms therefore receive the same treatment regardless of where
they occur. We construct one map $H$ for all raising blocks simultaneously.

\<close>

subsection \<open>Cutting at the next mark\<close>

text \<open>
Set $H(C)=p_0$ for unmarked $C$. Keep a marked atom in $A$ and
replace any other atom by $p_0$. For a marked compound, descend its right
spine to the first proper marked suffix $B$, or to the terminal atom if
there is none. This gives $C=u[B]$ with $u$ nonempty. Map the payloads
of $u$ by $H$, writing $H_*u$ for the result, and define
\[
           H(C)=\co(H_*u)[H(B)] .
\]
Every payload and the boundary are strict subterms. The implementation
uses structural recursion to gather the segment and its transformed
boundary together. If $C=X\slsh dY$ and $C,Y\in N$, then $u$ has a single
frame. Hence
\begin{equation}
 H(X\slsh dY)=H(X)\slsh d H(Y). \label{eq:rigidity}
\end{equation}
In particular $H$ fixes $C$ whenever its subcategories are all marked
and its atoms belong to $A$.

\begin{lemma}[Preservation across marks]
If $C,D\in N$ and $D\reach C$, then $H(D)\reach H(C)$.
\end{lemma}
\begin{proof}
Strengthen the claim to an arbitrary run $\scan(s,w,t)$ with $C=w[D]$.
We seek $v$ with $H(C)=v[H(D)]$ and $\scan(H_*s,v,H_*t)$, mapping
pending payloads and fixing $\emp$. For $w$ empty take $v$ empty.
Otherwise cut $w=uz$ at the next mark. Such a mark exists since $D$
is marked. Split the run there. Mapping payloads preserves the first
run because $H$ preserves equality and commutes with direction reversal
on frames. Compress it by the interval lemma. Apply induction to the
strictly shorter $z$ and concatenate the runs at the mapped intermediate
state. Taking $s=t=\emp$ gives the result.
\end{proof}
\<close>

(*<*)
lemma depth_prepend:
  assumes "b \<in> categories_of_depth A n" "\<forall>f\<in>set w. snd f \<in> categories_of_depth A n"
  shows "prepend w b \<in> categories_of_depth A (length w + n)"
  using assms
proof (induction w)
  case (Cons a w)
  have "snd a \<in> categories_of_depth A (length w + n)"
    by (rule depth_mono[of n]) (use Cons in auto)
  then show ?case using Cons by (simp; intro closure_slash; auto)
qed auto

definition assemble where "assemble q = prepend (compress (fst q)) (snd q)"

locale marking =
  fixes N :: "'a category set" and A :: "'a set" and p :: 'a
  assumes fin: "finite N" and default: "p \<in> A"
begin

primrec segment :: "'a category \<Rightarrow> 'a frame list \<times> 'a category" where
  "segment (Atom a) = ([], Atom (if Atom a \<in> N \<and> a \<in> A then a else p))"
| "segment (Slash d x y) =
    ((d, if x \<in> N then assemble (segment x) else Atom p) #
       (if y \<in> N then [] else fst (segment y)),
     if y \<in> N then assemble (segment y) else snd (segment y))"

definition H where "H x = (if x \<in> N then assemble (segment x) else Atom p)"

lemma atom_H: "H (Atom a) = Atom (if Atom a \<in> N \<and> a \<in> A then a else p)"
  by (simp add: H_def assemble_def)

lemma segment_step:
  "segment (Slash d x y) = (if y \<in> N then ([(d,H x)], H y)
    else ((d,H x)#fst (segment y), snd (segment y)))"
  by (simp add: H_def)

lemma compression_preserves_slash: "Slash d x y \<in> N \<Longrightarrow> y \<in> N \<Longrightarrow> H (Slash d x y) = Slash d (H x) (H y)"
  by (simp add: H_def assemble_def)

lemma compression_fixes_subcategories:
  assumes "subcategories c \<subseteq> N" "\<And>a. Atom a \<in> subcategories c \<Longrightarrow> a \<in> A"
  shows "H c = c"
  using assms
proof (induction c)
  case (Slash d x y)
  have "y \<in> N" using Slash.prems(1) subcategory_refl[of y] by auto
  then have "H (Slash d x y) = Slash d (H x) (H y)" using Slash.prems(1) by (auto intro: compression_preserves_slash)
  then show ?case using Slash by auto
qed (simp add: atom_H)

abbreviation transform where "transform w \<equiv> map (on_frame H) w"

lemma split_at_mark:
  assumes "a \<in> N" "w \<noteq> []"
  shows "\<exists>u v. w = u @ v \<and> u \<noteq> [] \<and> prepend v a \<in> N \<and>
         segment (prepend w a) = (transform u, H (prepend v a))"
  using assms
proof (induction w)
  case (Cons f w)
  show ?case
  proof (cases "prepend w a \<in> N")
    case True
    show ?thesis by (rule exI[of _ "[f]"], rule exI[of _ w]) (simp add: True segment_step on_frame_def del: segment.simps)
  next
    case False
    then have "w \<noteq> []" using Cons.prems by auto
    then obtain u v where uv: "w = u @ v" "prepend v a \<in> N"
      "segment (prepend w a) = (transform u, H (prepend v a))" using Cons.IH[OF Cons.prems(1)] by blast
    show ?thesis
      by (rule exI[of _ "f#u"], rule exI[of _ v])
         (use uv False in \<open>simp add: segment_step on_frame_def del: segment.simps\<close>)
  qed
qed simp

lemma compression_simulates_scan:
  assumes run: "scan s w t" and source: "a \<in> N" and target: "prepend w a \<in> N"
  shows "\<exists>v. H (prepend w a) = prepend v (H a) \<and>
    scan (map_option (on_frame H) s) v (map_option (on_frame H) t)"
  using assms
proof (induction "length w" arbitrary: w s rule: less_induct)
  case less
  show ?case
  proof (cases "w = []")
    case True
    then show ?thesis using less.prems by (intro exI[of _ "[]"]) auto
  next
    case False
    obtain u v where uv: "w = u @ v" "u \<noteq> []" "prepend v a \<in> N"
      "segment (prepend w a) = (transform u, H (prepend v a))"
      using split_at_mark[OF less.prems(2) False] by blast
    obtain r where r: "scan s u r" "scan r v t" using less.prems(1) uv(1) scan_append by metis
    have lt: "length v < length w" using uv(1,2) by auto
    obtain z where z: "H (prepend v a) = prepend z (H a)"
      "scan (map_option (on_frame H) r) z (map_option (on_frame H) t)"
      using less.hyps[OF lt r(2) less.prems(2) uv(3)] by blast
    have eq: "H (prepend w a) = prepend (compress (transform u)) (H (prepend v a))"
      by (subst H_def) (simp add: less.prems(3) uv(4) assemble_def)
    show ?thesis
      by (intro exI[of _ "compress (transform u) @ z"])
         (use compression_preserves_scan[OF scan_map[OF r(1), of H]] z eq in \<open>simp only: prepend_append scan_append; blast\<close>)
  qed
qed

lemma compression_preserves_raising:
  assumes chain: "X \<preceq>\<^bsub>T\<^esub> Y" and source: "X \<in> N" and target: "Y \<in> N"
  shows "H X \<preceq>\<^bsub>T\<^esub> H Y"
  using assms compression_simulates_scan[where s=None and t=None and a=X] unfolding raising_iff_scan by auto
(*>*)

subsection \<open>Depth from rank\<close>

text \<open>
For structural size $|C|$ define $\rho(C)=|\{D\in N:|D|\le |C|\}|$.
If $C$ is marked, every strict subterm has smaller rank because the mark
$C$ itself has been lost. Thus induction on size bounds the slash depth of
$H(C)$ by $2\rho(C)$. Indeed the boundary and all surviving payloads
have depth at most $2(\rho(C)-1)$ and at most two frames are prefixed.
Atoms and unmarked values have depth zero.
\<close>

(*<*)
definition rank :: "'a category \<Rightarrow> nat" where "rank c = card {u\<in>N. size u \<le> size c}"

abbreviation \<rho> where "\<rho> C \<equiv> rank C"

lemma rank_decreases: "c \<in> N \<Longrightarrow> size x < size c \<Longrightarrow> rank x < rank c"
proof -
  assume "c \<in> N" "size x < size c"
  then have "c \<notin> {u\<in>N. size u \<le> size x}" "c \<in> {u\<in>N. size u \<le> size c}" by auto
  then have ne: "{u\<in>N. size u \<le> size x} \<noteq> {u\<in>N. size u \<le> size c}" by metis
  have "{u\<in>N. size u \<le> size x} \<subset> {u\<in>N. size u \<le> size c}"
    by (rule psubsetI[OF _ ne]) (use \<open>size x < size c\<close> in auto)
  then show ?thesis unfolding rank_def by (intro psubset_card_mono) (simp_all add: fin)
qed

lemma segment_range:
  assumes "Atom p \<in> D" "\<And>x. size x < size c \<Longrightarrow> H x \<in> D" "\<And>a. c \<noteq> Atom a"
  shows "snd (segment c) \<in> D \<and> (\<forall>f\<in>set (fst (segment c)). snd f \<in> D)"
  using assms(2,3)
proof (induction c)
  case (Slash d x y)
  have h: "H x \<in> D" "H y \<in> D" by (rule Slash.prems(1), simp)+
  note ih = Slash.IH(2) and smaller = Slash.prems(1)
  have tail: "y \<notin> N \<Longrightarrow> snd (segment y) \<in> D \<and> (\<forall>f\<in>set (fst (segment y)). snd f \<in> D)"
  proof (cases y)
    case Atom
    then show ?thesis using assms(1) h(2) by (auto simp: atom_H)
  next
    case (Slash e u v)
    show ?thesis by (rule ih) (use Slash smaller in auto)
  qed
  show ?case using tail h by (cases "y \<in> N") (simp_all add: segment_step del: segment.simps)
qed blast

lemma compression_depth: "H c \<in> categories_of_depth A (2 * rank c)"
proof (induction c rule: measure_induct_rule[of size])
  case (less c)
  show ?case
  proof (cases "c \<in> N")
    case False
    then show ?thesis using default by (simp add: H_def depth_atom)
  next
    case True
    show ?thesis
    proof (cases c)
      case Atom
      then show ?thesis by (auto simp: atom_H intro: depth_atom default)
    next
      case Slash
      let ?n = "2 * (rank c - 1)"
      let ?D = "categories_of_depth A ?n"
      let ?w = "compress (fst (segment c))"
      have ih: "\<And>x. size x < size c \<Longrightarrow> H x \<in> ?D"
      proof -
        fix x :: "'a category" assume x: "size x < size c"
        have "2 * rank x \<le> ?n" using rank_decreases[OF True x] by arith
        then show "H x \<in> ?D" by (rule depth_mono[OF _ less.IH[OF x]])
      qed
      have nonatom: "\<And>a. c \<noteq> Atom a" using Slash by simp
      have range: "snd (segment c) \<in> ?D \<and> (\<forall>f\<in>set (fst (segment c)). snd f \<in> ?D)"
        by (rule segment_range[OF depth_atom[OF default] ih nonatom])
      have "rank c > 0" unfolding rank_def using fin True by (auto intro: card_gt_0_iff[THEN iffD2])
      then have len: "length ?w + ?n \<le> 2 * rank c"
        using compression_bound[of "fst (segment c)"] by arith
      have eq: "H c = prepend ?w (snd (segment c))" by (simp add: H_def True assemble_def)
      show ?thesis unfolding eq
        by (rule depth_mono[OF len], rule depth_prepend) (use range compression_subset[of "fst (segment c)"] in auto)
    qed
  qed
qed

lemma compression_bound_by_marks: "card N \<le> n \<Longrightarrow> H c \<in> categories_of_depth A (2*n)"
proof -
  assume "card N \<le> n"
  have "rank c \<le> card N" unfolding rank_def by (rule card_mono[OF fin]) auto
  then have "2 * rank c \<le> 2*n" using \<open>card N \<le> n\<close> by arith
  then show ?thesis by (rule depth_mono[OF _ compression_depth])
qed

end

end
(*>*)
