-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Quote
import Consts.Dress
/- The spec, its constants and its settings as closed terms. -/
open Lean Elab Command KL Consts
def Fastest.widths : List (List ℤ) := [[29, 21, 18],
  [1042545292, 3190553229, 31, 32, 0, 22, 37, 1, 22, 43, 21, 0, 52, 24, 32],
  [39626172, 174892477, 27, 28, 0, 22, 37, 1, 23, 43, 22, 0, 53, 26, 33, 24, 5, 5, 46],
  [41374320, 176640625, 27, 28, 0, 22, 37, 1, 23, 43, 22, 0, 53, 25, 33],
  [93849174, 363333207, 28, 29, 0, 20, 37, 1, 24, 43, 21, 0, 52, 28, 34, 24, 5, 5, 46],
  [86668945, 357201554, 28, 29, 0, 22, 37, 1, 23, 43, 23, 0, 51, 26, 32],
  [81035240, 351567849, 28, 29, 0, 22, 37, 1, 23, 43, 23, 0, 53, 28, 33, 25, 5, 5, 46],
  [84404595, 354937204, 28, 29, 0, 22, 37, 1, 23, 43, 24, 0, 53, 27, 33],
  [151396185, 690364250, 29, 30, 0, 22, 37, 1, 23, 43, 23, 0, 53, 28, 34, 25, 6, 6, 46],
  [117719833, 388252442, 28, 29, 0, 22, 37, 1, 24, 43, 24, 0, 51, 27, 32],
  [124049988, 394582597, 28, 29, 0, 22, 37, 1, 24, 43, 24, 0, 52, 29, 34, 25, 6, 6, 46],
  [87674400, 358207009, 28, 29, 0, 22, 37, 1, 23, 43, 24, 0, 51, 28, 32],
  [182547700, 721515765, 29, 30, 0, 22, 37, 1, 24, 43, 24, 0, 52, 30, 34, 25, 6, 6, 46],
  [96974820, 367507429, 28, 29, 0, 22, 37, 1, 24, 43, 24, 0, 51, 28, 33],
  [116652147, 387184756, 28, 29, 0, 22, 37, 1, 25, 43, 23, 0, 53, 30, 35, 25, 6, 6, 46],
  [108315935, 378848544, 28, 29, 0, 22, 37, 1, 24, 43, 23, 0, 53, 28, 33],
  [233705011, 772673076, 29, 30, 0, 22, 37, 1, 25, 43, 24, 0, 53, 30, 35, 25, 6, 6, 46],
  [118281740, 388814349, 28, 29, 0, 22, 37, 1, 25, 43, 24, 0, 53, 29, 33],
  [165861927, 704829992, 29, 30, 0, 22, 37, 1, 25, 43, 24, 0, 52, 31, 35, 27, 6, 6, 46],
  [127060300, 397592909, 28, 29, 0, 22, 37, 1, 25, 43, 24, 0, 53, 30, 33],
  [205091964, 744060029, 29, 30, 0, 22, 37, 1, 25, 43, 25, 0, 51, 31, 35, 26, 6, 6, 46],
  [84034003, 353518036, 28, 29, 0, 22, 37, 1, 25, 43, 24, 0, 51, 30, 33],
  [145435552, 683355041, 29, 30, 0, 22, 37, 1, 26, 43, 24, 0, 53, 31, 35, 27, 6, 6, 46],
  [97643097, 367127130, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 51, 30, 33],
  [131285121, 400769154, 28, 29, 0, 22, 37, 1, 26, 43, 25, 0, 53, 32, 36, 27, 6, 6, 46],
  [112036800, 381520833, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 53, 29, 33],
  [167902875, 705822364, 29, 30, 0, 22, 37, 1, 26, 43, 24, 0, 53, 32, 35, 26, 7, 7, 46],
  [169503402, 707422891, 29, 30, 0, 22, 37, 1, 25, 43, 24, 0, 53, 30, 33],
  [155632544, 693552033, 29, 30, 0, 22, 37, 1, 26, 43, 24, 0, 52, 33, 36, 26, 7, 7, 46],
  [167315360, 705234849, 29, 30, 0, 22, 37, 1, 26, 43, 24, 0, 51, 31, 34],
  [197347360, 735266849, 29, 30, 0, 22, 37, 1, 26, 43, 24, 0, 52, 33, 36, 26, 7, 7, 46],
  [164297188, 702216677, 29, 30, 0, 22, 37, 1, 26, 43, 24, 0, 53, 30, 33],
  [132897492, 402381525, 28, 29, 0, 22, 37, 1, 26, 43, 25, 0, 53, 32, 36, 26, 7, 7, 46],
  [90407923, 359367668, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 52, 31, 34],
  [117018838, 385978583, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 52, 33, 36, 26, 7, 7, 46],
  [91458882, 360418627, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 51, 31, 34],
  [95589396, 364549141, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 52, 33, 36, 26, 7, 7, 46],
  [81342878, 350302623, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 53, 31, 34],
  [102328700, 371288445, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 53, 33, 36, 27, 7, 7, 46],
  [93826915, 362786660, 28, 29, 0, 22, 37, 1, 26, 43, 24, 0, 53, 31, 33],
  [82212540, 351172285, 28, 29, 0, 22, 37, 1, 26, 43, 25, 0, 53, 33, 36, 27, 7, 7, 46],
  [82758592, 351718337, 28, 29, 0, 22, 37, 1, 26, 43, 25, 0, 53, 32, 34],
  [113992788, 382952533, 28, 29, 0, 22, 37, 1, 26, 43, 25, 0, 53, 34, 36, 27, 7, 7, 46],
  [82719420, 351679165, 28, 29, 0, 22, 37, 1, 26, 43, 25, 0, 51, 32, 33],
  [108267558, 377227303, 28, 29, 0, 22, 37, 1, 26, 43, 26, 0, 53, 34, 34, 27, 7, 7, 46],
  [79162460, 348122205, 28, 29, 0, 22, 37, 1, 26, 43, 26, 0, 51, 32, 33],
  [107504566, 376464311, 28, 29, 0, 22, 37, 1, 26, 43, 26, 0, 52, 35, 35, 27, 8, 8, 45],
  [140225250, 677620451, 29, 30, 0, 22, 37, 1, 27, 43, 26, 0, 53, 32, 34],
  [135249366, 672644567, 29, 30, 0, 20, 37, 1, 27, 42, 25, 0, 53, 34, 36, 27, 7, 7, 45]]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option compiler.extract_closed false in
run_cmd liftCoreM do
  let n (s : String) := Name.str `Fastest s
  let file (x : String) := IO.FS.readFile s!"../examples/fastest.{x}"
  let spec ← IO.ofExcept (Dsl.readWritten [← file "model", ← file "constraints"])
  let p : Dsl.Value := .node "protocol" (← IO.ofExcept (Dsl.readProtocol (← file "par")))
  let text ← IO.ofExcept (Dsl.keyText spec p ((p.field "keys").entry [0]))
  let (_, par, key) ← IO.ofExcept (Dsl.readKey text)
  quoted (n "text") text; quoted (n "spec") spec; quoted (n "parameters") par; quoted (n "key") key
  let contents := Dsl.readFiles [← file "constants"]
  let V := mkConst ``Dsl.Value; let pair (k : String) (v : Expr) := mkApp4 (mkConst ``Prod.mk [0,0]) (mkConst ``String) V (toExpr k) v
  let PT := toTypeExpr (String × Dsl.Value)
  let mut es := []
  for ((k, v), i) in contents.zipIdx do
    quoted (n s!"entry{i}") v; es := es ++ [pair k (mkConst (n s!"entry{i}"))]
  define (n "contents") (toTypeExpr (List (String × Dsl.Value))) (listOf PT es)
  let read := spec.inner.resolved contents
  let [m] := read.families | throwError "m"
  let mut ls := []
  for (l, i) in m.layers.items.zipIdx do
    quoted (n s!"layer{i}") l; ls := ls ++ [mkConst (n s!"layer{i}")]
  define (n "layers") (toTypeExpr (List Dsl.Value)) (listOf V ls)
  quoted (n "bare") { read with families := [{ m with fields := m.fields.filter (·.1 ≠ "layers") }] }
  let S := dress (← IO.ofExcept m.ten) Fastest.widths
  let mut bs := []
  for (b, i) in S.layers.toList.zipIdx do
    quoted (n s!"block{i}") b true; bs := bs ++ [mkConst (n s!"block{i}")]
  define (n "blocks") (toTypeExpr (List Ten.Block)) (listOf (mkConst ``Ten.Block) bs) true
  quoted (n "start") S.start true; quoted (n "longer") S.longer true
namespace Fastest
@[reducible] def settings (cos sin : Array ℤ) : Ten.Settings :=
  ⟨.two, 5150000, 7000000, 13, 23, start, cos, sin, ⟨blocks⟩, ⟨5120, 5, 8, 128, 202048, 202240, 202048, by decide⟩, longer⟩
def cos := (Eval.Int.angles 500000 2048 8192).map (·.1)
def sin := (Eval.Int.angles 500000 2048 8192).map (·.2)
set_option warn.classDefReducibility false in
def Z : Ten.Settings := settings cos sin
def terms (rows : ℕ) (prompted : Option ℕ := none) : Ends.Terms :=
  ⟨{ question := 23, marked := true, strict := true, anchored := true, clamps := true, prompted, start := some 200000 }, 202048, rows, if rows = 8192 then 8191 else 0⟩
end Fastest
