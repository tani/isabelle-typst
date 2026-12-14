(*<*)
theory Categories
  imports Main
begin
(*>*)

text \<open>
\thispagestyle{plain}\noindent
{\sffamily\small\color{accent}\bfseries FORMAL LANGUAGES \quad / \quad ISABELLE/HOL}\par
\vspace{7pt}
\noindent{\fontsize{23}{27}\selectfont\bfseries Decidability of categorial grammars\\
with unrestricted type raising\par}
\vspace{6pt}
{\color{accent}\hrule height 1pt}
\vspace{11pt}
\noindent\textbf{Abstract.}
Type raising lets a constituent acquire an arbitrarily large category
without consuming another word. We give effective finite search spaces
for three calculi that admit this operation in both directions. Application
alone needs only the subcategories of the input and goal. Harmonic
composition requires at most one additional layer of slashes. With crossed
composition, we instead compress the right spines between finitely many
marked categories. Two frames suffice on each such interval, and this
constant is sharp for preservation of all scanner endpoints. The resulting
decision procedures handle finite lexical ambiguity and are verified in
Isabelle/HOL.

\<close>

section \<open>The decision problem\<close>

text \<open>
Fix a list $\Gamma=C_1,\ldots,C_n$ of lexical categories and a goal $S$.
Can adjacent constituents combine to yield $S$? A binary step shortens
the list. An unrestricted unary step, such as
\[
  Y\ \longmapsto\ X/(X\bs Y),
\]
can use \emph{any} category $X$ and can be repeated. Thus the length of
the input alone bounds neither the number of unary steps nor the size of
their labels.

For example, put $R=T/(T\bs N)$ and $R'=U/(U\bs R)$, with distinct atoms.
A lexical functor $S/R'$ followed by $N$ accepts its argument after two
successive raisings. Deleting repeated raisings indiscriminately would
lose precisely this use of the lexicon.

\topic{Three bounds}
Write $V_0$ for all input and goal subcategories, $V_1$ for their one-step
slash closure, and $M=9n+|V_0|$. The labels exposed to binary rules can
be restricted as follows.
\begin{center}
\begin{tabular}{lll}
\toprule
Calculus & Rules added to application and raising & Sufficient domain\\
\midrule
$\T$ & None & $V_0$\\
$\B$ & Harmonic composition & $V_1$\\
$\BX$ & Harmonic and crossed composition & Depth at most $2M$\\
\bottomrule
\end{tabular}
\end{center}
The proof separates a common finite search from two completeness arguments.
The final step quantifies over lexical assignments. All three decisions
are executable even if the underlying sets of words and atoms are infinite.
\<close>

(*<*)
datatype direction = Forward | Backward

fun opposite where
  "opposite Forward = Backward"
| "opposite Backward = Forward"

lemma opposite_involution [simp]: "opposite (opposite d) = d"
  by (cases d) simp_all

lemma opposite_distinct [simp]: "opposite d \<noteq> d"
  by (cases d) simp_all

datatype 'a category = Atom 'a | Slash direction "'a category" "'a category"

abbreviation forward where "forward X Y \<equiv> Slash Forward X Y"
abbreviation backward where "backward X Y \<equiv> Slash Backward X Y"

bundle category_syntax
begin
no_notation inverse_divide (infixl "'/" 70)
notation forward (infix "'/" 70)
notation backward (infix "\<setminus>" 70)
end

abbreviation raise_to where "raise_to d x y \<equiv> Slash d x (Slash (opposite d) x y)"
definition concatenate :: "direction \<Rightarrow> 'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "concatenate d l r = (if d = Forward then l @ r else r @ l)"

lemma concatenate_length [simp]: "length (concatenate d l r) = length l + length r"
  by (simp add: concatenate_def add.commute)
lemma concatenate_set [simp]: "set (concatenate d l r) = set l \<union> set r"
  by (simp add: concatenate_def Un_commute)
lemma concatenate_swap: "concatenate (opposite d) r l = concatenate d l r"
  by (cases d) (simp_all add: concatenate_def)
lemma concatenate_assoc: "concatenate d l (concatenate d r s) = concatenate d (concatenate d l r) s"
  by (cases d) (simp_all add: concatenate_def)

fun subcategories :: "'a category \<Rightarrow> 'a category set" where
  "subcategories (Atom a) = {Atom a}"
| "subcategories (Slash d x y) = insert (Slash d x y) (subcategories x \<union> subcategories y)"

lemma subcategory_refl [simp]: "x \<in> subcategories x"
  by (cases x) auto
lemma subcategories_trans: "x \<in> subcategories y \<Longrightarrow> subcategories x \<subseteq> subcategories y"
  by (induction y) auto

end
(*>*)
