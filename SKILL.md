---
name: isabelle-typst
description: Isabelle/HOL の理論と Typst で数学論文を執筆・改稿・検証する。Isabelle/Typst の原稿、定理参照、Isar の表示、PDF と HTML の組版、GitHub Pages の公開例を扱うときに使う。
---

# Isabelle/Typst で論文を書く

## 原稿を選ぶ

- [Paper.thy](examples/paper/Paper.thy) を最小の作例として読む。公開例を直す場合はこの理論を編集する。独立した論文を作る場合は [README の手順](README.md#start-a-paper) で別セッションを作る。
- [ROOT](examples/paper/ROOT) で `document = pdf`、`document_build = typst`、`document_output = "output"` を指定する。HTML も同時に出力される。`document_files` には最低限 `"root.typ"` を登録する。空だと Isabelle は文書生成を省略する。
- 表題、見出しのスタイル、索引、参考文献は [document/root.typ](examples/paper/document/root.typ) に置く。新しい論文では作例用のリンクを外すか、公開先に合わせる。生成先の `build/` や `output/` を原稿として編集しない。

## 形式的な主張と説明を対応させる

節の冒頭に、何を仮定し何を示すかを書く。主張に短い名前を付け、必要な記号を導入してから証明する。証明後に、次の主張でどの向きに使うか説明する。

```isabelle
theory Note imports Typst begin

section \<open>Reversal\<close>

text \<open>Consider @{term rev} on lists of type @{typ "'a list"}.\<close>

typst \<open>We show in @{ref twice} that reversal is an @{idx involution}.\<close>

lemma twice: "rev (rev xs) = xs"
  by (induction xs) simp_all

typst \<open>@{theorem twice}\<close>

end
```

- 本文の主張は実際の `lemma` や `theorem` として宣言し、証明を完結させる。`sorry` や主張そのものを仮定する公理で検査を通さない。
- 通常の説明には `text`、Typst の数式・強調・リストには `typst` を使う。手書きの数式や自然言語が定理と一致するかは自分で確認する。特に量化の範囲、型、局所仮定、含意の向きを照合する。
- 定理の表示は `@{theorem twice}` に任せ、同じラベルを二度定義しない。本文では `@{ref twice}` で番号を参照する。番号への前方参照は可能。文中に定理の内容を書く `@{thm twice}` は、その位置で参照できる単一の事実に限る。
- `@{term "rev xs"}`、`@{typ "'a list"}`、`@{prop "xs = ys"}` で式を現在の文脈から取得する。局所記法や仮定を使う参照は対応する `context` の `end` より前に置く。
- `@{idx involution}` と `@{cite concrete}` は `typst` 内で使う。索引には `#subject-index()` を置く。文献には `#bibliography("references.bib")` を置き、同じファイルを `ROOT` に登録する。

## 証明とコード例を区別する

- 実際の Isar は自動で色分けされる。宣言と証明を紙面から省く場合は `(*<*)` と `(*>*)` で囲み、外側で定理を参照する。非表示でも証明は検査される。非表示区間を秘密情報の保管に使わない。
- 表示専用のコードは `typst` 内のコードフェンスに `isabelle`、`thy`、`isar` のいずれかを付ける。[構文定義](templates/isabelle.sublime-syntax) は同梱されている。フェンス内の Isar は実行されない。ただし `@{…}` は Typst に渡る前に Isabelle が読み取る。参照構文自体を例示するときは外部のローカルファイルを Typst の `raw(read(...))` で読む。
- 信頼できる Typst コードだけを `typst` 内に置く。組版に必要な素材はローカルに置き、`document_files` に列挙する。日本語の本文には生成環境で利用できる日本語フォントを指定し、PDF の字形を確認する。

## 公開前に確認する

1. このリポジトリでは `scripts/test` を実行する。ツールの準備には `nix develop -c scripts/test` を使える。独立した論文では対象のセッションに対して `isabelle build -D <ディレクトリ>` を実行する。
2. `output/document.pdf` と `output/document/index.html` を開く。長い式、添字、改ページ、狭い画面での折り返しを確認し、定理・索引・文献のリンクをたどる。HTML の数式は SVG なので、テキスト抽出だけで判断しない。
3. 組版だけの試行には出力のコピーで `typst compile --features html --input proofs=hide root.typ short.pdf` を使う。再組版では Isabelle の検査は走らない。最終確認は必ず理論からやり直す。
4. 公開例は `main` の検査が通ると GitHub Pages に自動反映される。公開前に原稿とリンク先を確認し、公開後に HTML と PDF が同じ内容か照合する。
