(* Copyright (C) 2026 Masaya Taniguchi *)
(* SPDX-License-Identifier: GPL-3.0-or-later *)

(* One independent pair of Typst source and data fragments per theory. *)
structure Typst_IR =
struct
  (* Resolve Isabelle symbols before quoting data. Keep unknown symbols literal. *)
  local
    val prefix = "\\" ^ "<"
    fun tail i = chr (128 + i mod 64)
    fun utf8 i =
      if i < 128 then chr i
      else if i < 2048 then chr (192 + i div 64) ^ tail i
      else if i < 65536 then chr (224 + i div 4096) ^ tail (i div 64) ^ tail i
      else chr (240 + i div 262144) ^ tail (i div 4096) ^ tail (i div 64) ^ tail i

    fun read_file file =
      let val path = Path.explode (perhaps (try (unsuffix "?")) file)
      in if File.is_file path then split_lines (File.read path) else [] end

    fun declare line =
      let
        fun code ("code:" :: s :: _) =
              (if String.isPrefix "0x" s then StringCvt.scanString (Int.scan StringCvt.HEX) s
               else Int.fromString s)
          | code (_ :: _ :: rest) = code rest
          | code _ = NONE
      in
        (case String.tokens Char.isSpace line of
          sym :: props => if String.isPrefix prefix sym then
            Symtab.update (sym, the_default sym (Option.map utf8 (code props))) else I
        | [] => I)
      end
    val files = space_explode ":" (getenv_strict "ISABELLE_SYMBOLS")
    val symbols = fold declare (maps read_file files) Symtab.empty
  in
    fun decode s = if String.isSubstring prefix s then
      implode (map (fn sym => the_default sym (Symtab.lookup symbols sym)) (Symbol.explode s))
      else s
  end

  (* Only strings, arrays and objects occur in the document schema. *)
  fun escape #"\"" = "\\\""
    | escape #"\\" = "\\\\"
    | escape c =
        if Char.ord c < 32 then
          "\\u00" ^ (if Char.ord c < 16 then "0" else "") ^ Int.fmt StringCvt.HEX (Char.ord c)
        else String.str c
  val string = decode #> String.translate escape #> quote
  val array = space_implode "," #> enclose "[" "]"
  fun object fields =
    fields |> map (fn (k, v) => quote k ^ ":" ^ v) |> space_implode "," |> enclose "{" "}"

  (* Wrapped PIDE annotations contain hidden typing information. *)
  fun tree (XML.Text s) = string s
    | tree (t as XML.Elem ((tag, props), children)) =
        (case XML.unwrap_elem_body t of
          SOME visible => node "group" [] (map tree visible)
        | NONE => node tag props (map tree children))
  and node tag props children =
    let val attrs = props |> map_filter (fn (k, v) =>
      if member (op =) ["name", "kind", "width", "indent"] k then SOME (k, string v) else NONE)
    in object [("tag", string tag), ("attrs", object attrs), ("children", array children)] end

  datatype part = Source of string | Item of string * string * XML.body
  fun nested (Item (kind, _, body)) = XML.Elem ((kind, []), body)
    | nested (Source _) = error "Unexpected Typst source inside heading"

  fun record theory line kind name body =
    object [("kind", string kind), ("ref", string name), ("theory", string theory),
      ("line", string line), ("value", string (XML.content_of body)), ("tree", array (map tree body))]

  fun export thy blocks =
    let
      val theory = Context.theory_long_name thy
      fun block (line, parts) state =
        let
          fun emit (Source s) acc = (decode s, acc)
            | emit (Item (kind, name, body)) (i, records) =
                ("#isa(" ^ string_of_int i ^ ")", (i + 1, record theory line kind name body :: records))
          val (text, state') = fold_map emit parts state
        in ("// " ^ theory ^ ":" ^ line ^ "\n" ^ implode text ^ "\n\n", state') end
      val (source, (_, records)) = fold_map block blocks (0, [])
      fun write file text =
        Export.export thy (Path.explode_binding ("typst/" ^ file, Position.none)) [XML.Text text]
    in
      if null records then write "body.typ" (implode source)
      else
        (write "body.typ" ("#let isa = in-theory(" ^ string theory ^ ")\n" ^ implode source);
         write "records.jsonl" (cat_lines (rev records)))
    end
end
