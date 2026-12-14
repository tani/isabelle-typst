(*<*)
theory Right_Spines
  imports Derivations
begin
(*>*)

text \<open>
\startpage
\<close>

section \<open>Crossing and right spines\<close>

text \<open>
The sequence $Y/Z,\ X\bs Y,\ Z$ derives $X$ by backward crossed
composition followed by forward application. The analogous harmonic
contraction would have to apply $Y/Z$ to $Z$. Those two constituents
are separated by $X\bs Y$. The contraction therefore fails to preserve
adjacency. This observation invalidates the proof by contraction. It
does not settle whether a smaller vocabulary could suffice.

\<close>

subsection \<open>A scanner for raising\<close>

text \<open>
A frame $f=(d,U)$ acts on $C$ by $f[C]=U\slsh dC$. Let
$\bar f=(\bar d,U)$ and extend the action to words by
$(uv)[C]=u[v[C]]$. The empty word acts as the identity.
A raising prefixes exactly $f\bar f$ to the right spine.

Use a state $\emp$ for a fresh pair and a state $\langle f\rangle$ when
the next frame must be $f$. The transitions are
\[
 \emp\xrightarrow{f}\langle\bar f\rangle,
 \qquad
 \langle f\rangle\xrightarrow{f}\emp .
\]
All other transitions are undefined. Write $\scan(s,w,t)$ for a successful
run. There are two kinds of state, but the pending frame carries data.
Induction on a word gives the concatenation law
\[
 \scan(s,uv,t)\ \Longleftrightarrow\
 \exists r.\ \scan(s,u,r)\land\scan(r,v,t).
\]
Consequently $A\reach C$ iff $C=w[A]$ for some word $w$ taking $\emp$
to $\emp$. The reverse implication removes the first matched pair and
uses induction on the length of the remaining word.
\<close>

(*<*)
type_synonym 'a frame = "direction \<times> 'a category"
definition flip :: "'a frame \<Rightarrow> 'a frame" where "flip f = (opposite (fst f), snd f)"
abbreviation dual_frame ("_\<^sup>\<star>" [1000] 999) where "f\<^sup>\<star> \<equiv> flip f"

lemma flip_twice [simp]: "flip (flip f) = f" by (simp add: flip_def)

fun prepend :: "'a frame list \<Rightarrow> 'a category \<Rightarrow> 'a category" where
  "prepend [] a = a"
| "prepend (f#fs) a = Slash (fst f) (snd f) (prepend fs a)"
lemma prepend_append [simp]: "prepend (u@v) a = prepend u (prepend v a)"
  by (induction u) auto

fun scan :: "'a frame option \<Rightarrow> 'a frame list \<Rightarrow> 'a frame option \<Rightarrow> bool" where
  "scan s [] t = (s = t)"
| "scan None (f#fs) t = scan (Some (f\<^sup>\<star>)) fs t"
| "scan (Some g) (f#fs) t = (g = f \<and> scan None fs t)"

lemma scan_append: "scan s (u@v) t \<longleftrightarrow> (\<exists>r. scan s u r \<and> scan r v t)"
proof (induction u arbitrary: s)
  case (Cons a u)
  then show ?case by (cases s) auto
qed auto

definition on_frame where "on_frame h f = (fst f, h (snd f))"
lemma scan_map:
  "scan s w t \<Longrightarrow> scan (map_option (on_frame h) s) (map (on_frame h) w) (map_option (on_frame h) t)"
proof (induction w arbitrary: s)
  case (Cons a w)
  show ?case using Cons.prems Cons.IH[of "Some (flip a)"] Cons.IH[of None]
    by (cases s) (auto simp: on_frame_def flip_def)
qed auto

lemma raising_iff_scan: "a \<preceq>\<^bsub>T\<^esub> c \<longleftrightarrow> (\<exists>w. c = prepend w a \<and> scan None w None)"
proof
  assume "a \<preceq>\<^bsub>T\<^esub> c"
  then show "\<exists>w. c = prepend w a \<and> scan None w None"
  proof (induction rule: raises.induct)
    case refl
    show ?case by (rule exI[of _ "[]"]) simp
  next
    case (more y d x)
    then obtain w where "y = prepend w a" "scan None w None" by auto
    then show ?case by (intro exI[of _ "(d,x)#(opposite d,x)#w"]) (simp add: flip_def)
  qed
next
  assume "\<exists>w. c = prepend w a \<and> scan None w None"
  then obtain w where "scan None w None" "c = prepend w a" by blast
  then show "a \<preceq>\<^bsub>T\<^esub> c"
  proof (induction w arbitrary: c rule: length_induct)
    case (1 w)
    then show ?case
    proof (cases w)
      case Nil
      then show ?thesis using 1 by (simp add: raises.refl)
    next
      case (Cons f fs)
      then obtain v where v: "w = f # f\<^sup>\<star> # v" "scan None v None"
        using "1.prems" by (cases fs) auto
      have "a \<preceq>\<^bsub>T\<^esub> (prepend v a)" using "1.IH"[rule_format, of v "prepend v a"] v by simp
      then show ?thesis using "1.prems" v by (simp add: flip_def raises.more)
    qed
  qed
qed
(*>*)

subsection \<open>Two frames suffice\<close>

text \<open>
Leave words of length at most two unchanged. For a longer word set
\[
  \co(abcw)=
  \begin{cases}
     \co(cw)& b=\bar a,\\
     \co(aw)& b\ne\bar a .
  \end{cases}
\]
\begin{lemma}[Interval compression]
The word $\co(w)$ uses only frames of $w$, has length at most two,
and preserves every successful run from $s$ to $t$.
\end{lemma}
\begin{proof}
Each recursive call deletes two frames. When $b=\bar a$, a fresh run
consumes $ab$ as a pair. A pending run must first consume $a$, then
match $b$ with $c$, forcing $c=\bar b=a$. Retaining $c$ thus has the
same effect as reading $abc$. When $b\ne\bar a$, a successful run
must enter pending and then consume $bc$ as a pair. Retain $a$ alone.
Induction finishes the argument.
\end{proof}
\<close>

(*<*)
fun compress :: "'a frame list \<Rightarrow> 'a frame list" where
  "compress (a # b # c # w) =
    (if a\<^sup>\<star> = b then compress (c # w) else compress (a # w))"
| "compress w = w"

lemma compression_bound: "length (compress w) \<le> 2"
  by (induction w rule: compress.induct) auto

lemma compression_subset: "set (compress w) \<subseteq> set w"
  by (induction w rule: compress.induct) auto

lemma compression_preserves_scan:
  assumes "scan s w t"
  shows "scan s (compress w) t"
  using assms
proof (induction w rule: compress.induct)
  case (1 a b c w)
  then show ?case by (cases s) (auto split: if_splits)
qed auto

lemma two_frames_necessary:
  assumes preserve: "\<And>s t. scan s [a,a] t \<Longrightarrow> scan s v t"
  shows "2 \<le> length v"
proof -
  have "scan (Some a) [a,a] (Some (a\<^sup>\<star>))" by simp
  then have trace: "scan (Some a) v (Some (a\<^sup>\<star>))" by (rule preserve)
  show ?thesis
  proof (cases v)
    case Nil
    then show ?thesis using trace by (cases a) (auto simp: flip_def dest: sym)
  next
    case (Cons f w)
    then show ?thesis using trace by (cases w) auto
  qed
qed
(*>*)

text \<open>
\topic{Sharpness}
The word $aa$ takes $\langle a\rangle$ to $\langle\bar a\rangle$.
The empty word cannot change state. One frame would end fresh.
This proves a lower bound of two for this local preservation requirement.
\<close>

(*<*)
end
(*>*)
