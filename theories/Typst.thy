(* Copyright (C) 2026 Masaya Taniguchi *)
(* SPDX-License-Identifier: 0BSD *)

theory Typst
  imports Main
  keywords "typst" :: thy_decl
begin

ML_file "typst_ir.ML"
ML_file "typst.ML"

end
