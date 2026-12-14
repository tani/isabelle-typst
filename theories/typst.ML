(* Isabelle/Typst: retain Pretty markup and the presentation context at each command. *)
structure Typst =
struct
  fun node name props body = XML.Elem ((name, props), body)
  fun literal name s = node name [] [XML.Text s]

  fun reference ctxt raw ({body, range = (pos, _), ...}: Antiquote.antiq) =
    let
      val (kind, arg) = Parse.read_antiq Keyword.empty_keywords
        (Parse.name -- Parse.embedded) (body, pos)
      fun theorem () = Thm.pretty_thm ctxt (Proof_Context.get_thm ctxt arg)
      fun pretty p = YXML.parse_body (Pretty.symbolic_string_of p)
      val value =
        (case kind of
          "thm" => pretty (theorem ())
        | "theorem" => pretty (theorem ())
        | "term" => pretty (Syntax.pretty_term ctxt (Syntax.read_term ctxt arg))
        | "typ" => pretty (Syntax.pretty_typ ctxt (Syntax.read_typ ctxt arg))
        | "prop" => pretty (Syntax.pretty_term ctxt (Syntax.read_prop ctxt arg))
        | _ => if raw andalso member (op =) ["ref", "idx", "cite"] kind then []
               else error ("Unsupported Typst antiquotation " ^ quote kind ^ Position.here pos))
    in node kind [("ref", arg)] value end

  fun parts context raw source =
    let
      val ctxt = context |> Config.put show_question_marks false |> Config.put show_markup true
      fun render (Antiquote.Text syms) =
            (if raw then XML.Text else literal "prose") (Symbol_Pos.content syms)
        | render (Antiquote.Antiq a) = reference ctxt raw a
        | render (Antiquote.Control {range, ...}) =
            error ("Unsupported inline control" ^ Position.here (#1 range))
    in Print_Mode.with_modes ["iff"] (map render) (Antiquote.read_comments source) end

  (* Check even hidden blocks and builds without document output. *)
  val _ = Outer_Syntax.command \<^command_keyword>\<open>typst\<close>
    "Typst markup with Isabelle references"
    (Parse.document_source >> (fn src => Toplevel.keep (fn st =>
      ignore (parts (Toplevel.context_of st) true src))))

  fun visible tok (level, acc) =
    if Token.is_begin_ignore tok then (level + 1, acc)
    else if Token.is_end_ignore tok then (level - 1, acc)
    else if level = 0 then (level, tok :: acc)
    else (level, acc)

  fun token t =
    let val k =
      (case Token.kind_of t of
        Token.Command => "command" | Token.Keyword => "keyword"
      | Token.String => "inner" | Token.Cartouche => "inner"
      | Token.Comment _ => "comment" | Token.Nat => "number" | _ => "source")
    in literal k (Token.unparse t) end

  fun proof_command keywords name =
    Symset.member Keyword.proof_kinds (Keyword.command_kind keywords name)

  fun emit thy ({command, span, state, ...}: Document_Output.segment) depth =
    let
      val name = Toplevel.name_of command
      val (depth', tokens) = fold visible (Command_Span.content span) (depth, [])
      val ts = rev tokens
      fun text raw t = parts (Toplevel.presentation_context state) raw (Token.input_of t)
      fun code k = [node k [("ref", name)] (map token (trim Token.is_space ts))]
      val body =
        if not (exists Token.is_command ts) then []
        else (case (name, filter Token.is_proper ts) of
          ("text", [_, t]) => text false t
        | ("txt", [_, t]) => text false t
        | ("typst", [_, t]) => text true t
        | (_, [_, t]) =>
            if member (op =) ["chapter", "section", "subsection", "subsubsection", "paragraph"] name
            then [node name [] (text false t)]
            else if proof_command (Thy_Header.get_keywords thy) name then code "proof"
            else if member (op =) ["lemma", "theorem", "corollary", "proposition", "definition"] name
            then code "statement" else []
        | _ => if proof_command (Thy_Header.get_keywords thy) name then code "proof"
               else if member (op =) ["lemma", "theorem", "corollary", "proposition", "definition",
                 "fun", "datatype", "inductive", "abbreviation"] name then code "statement" else [])
      val pos = Toplevel.pos_of command
    in
      if null body then ()
      else
        let
          val key = "typst/block/" ^ string_of_int (the (Position.offset_of pos))
          val line = string_of_int (the_default 0 (Position.line_of pos))
        in Export.export thy (Path.explode_binding (key, pos)) [node "span" [("line", line)] body] end;
      depth'
    end

  val _ = Theory.setup (Thy_Presentation.add_hook
    (fn {segments, ...} => fn thy => ignore (fold (emit thy) segments 0)))
end
