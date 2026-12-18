-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Lineup.lean: the functions that a program may have as its branches, and their debts for soundness. -/
import KL.ModelWorked
import KL.RequestClass
import KL.PicksLaid
import KL.FarNaming
import KL.FarTop
import KL.Bf16Wire
import KL.MenuNarrow
import KL.EveryLimits
import KL.EveryText
import KL.EveryTotal
import KL.MixLine
namespace KL.Ends
open Spec
abbrev _root_.KL.Ten.Chunked := {S : Ten.Settings // S.longer.isSome}
/-- Llama alone under public settings, a frame for exact bf16 with the cut of its vocabulary, or a frame for bf16 on long requests, with the rows in a turn of the head and the program. The menu is one function for a class of models. `every` is `ten` on requests that lie on all cards, with a plan of cuts and the slots in a turn of the head. hybrid is one frame in bf16 with, in each layer, the kinds that the frame names (all, if it names none). -/
inductive Lineup | ten (settings : Ten.Settings) | exact (frame : Bf16.Frame) (blocks entries atOnce : ℕ)
  | far (frame : Bf16.Frame) (blocks entries piece : ℕ) (setting : Far.Setting)
  | menu (depth : Menu.Depth) (dial : Llama.Dial)
  | every (settings : Ten.Chunked) (plan : Every.Plan) (atOnce : ℕ)
  | hybrid (frame : Bf16.Frame) (sizes : Bf16.Mix.Sizes) (blocks entries atOnce : ℕ)
abbrev oneSlot : Batch := ⟨8, 1, 32, false⟩
def tenLimits (S : Ten.Settings) : Limits := let X := Ten.limits S true; if Ten.limited S X.ticks (Ten.wordOf true) ∧ ∀ q ∈ Ten.sites S, Ten.wordOf true q < X.ticks ∧ (Ten.site S q.1 q.2).digits.Nodup then Every.limitsBy S X.ticks (Ten.wordOf true) else {}
theorem ten_marks {S} (h : (tenLimits S).ticks ≠ 0) : ∃ ticks word, tenLimits S = Every.limitsBy S ticks word ∧ ∀ q ∈ Ten.sites S, word q < ticks ∧ (Ten.site S q.1 q.2).digits.Nodup := by
  simp only [tenLimits] at h ⊢; split at h; exacts [⟨_, _, if_pos ‹_›, And.right ‹_›⟩, absurd rfl h]
/-- The marks in the words of the plan, if it names them. -/
def spreadLimits (S : Ten.Settings) (P : Every.Plan) : Limits := if (tenLimits S).ticks ≠ 0 ∧ P.marking S then Every.limitsOn S (Every.byHeads S P) P.marks.1 P.taker else tenLimits S
theorem spread_marks {S P} (w u t) : (spreadLimits S P).Acts w u t ↔ (tenLimits S).Acts w u t := by
  unfold spreadLimits; split; swap; · rfl
  rename_i h; obtain ⟨_, _, e, all⟩ := ten_marks h.1
  exact e ▸ (Every.clamped_on (of_decide_eq_true h.2).2 w u t).trans (Every.clamped_iff all w u t).symm
theorem Model.flag_limits {S : Model} {X : Limits} (h : ∀ w u t, X.Acts w u t ↔ S.limits.Acts w u t) : { S with limits := X }.Flag = S.Flag := by
  have c (w l) : { S with limits := X }.Clamped w l = S.Clamped w l := by
    simp only [Clamped, ticks]; cases S.clamps; · simp
    exact congrArg _ (propext (h ..))
  funext w g r b; unfold Flag; rw [(funext (c w) : Clamped { S with limits := X } w = S.Clamped w)]; rfl
theorem Model.right_limits {S : Model} {X : Limits} (h : ∀ w u t, X.Acts w u t ↔ S.limits.Acts w u t) : { S with limits := X }.IsRight = S.IsRight := by
  funext w g p r v; unfold IsRight; rw [show Flag (hearing { S with limits := X } (request p r)) = (S.hearing (request p r)).Flag from flag_limits (S := S.hearing (request p r)) h]; rfl
/-- The cuts of the vocabulary's lines: by cards, and for a narrow head (functions/ends/rules.py). -/
def _root_.KL.Ten.Dims.entries (D : Ten.Dims) : ℕ := Nat.findGreatest (· ∣ D.lines / 256) 20
def _root_.KL.Ten.Dims.cut (D : Ten.Dims) : Option (ℕ × ℕ × ℕ) := let n := D.lines / 512; let k := Nat.findGreatest (· ∣ n) 256; if D.entries ≠ 16 ∧ D.lines % 512 = 0 then some (n / k, k, 16) else none
theorem _root_.KL.Ten.Dims.lines_eq (D : Ten.Dims) : 8 * (D.lines / 256 / D.entries) * D.entries * 32 = D.lines := by
  have := D.fit; rw [mul_assoc 8, Nat.div_mul_cancel (show D.entries ∣ _ from Nat.findGreatest_spec (P := (· ∣ D.lines / 256)) (m := 1) (by omega) (one_dvd _))]; omega
def Model.ofTen (S : Ten.Settings) (M : Body := Every.flat S) : Model := let D := S.dims
  { Model.ofPair oneSlot M false true D.used (31 + Nat.clog 2 (D.width * M.probes)) 1 (-M.most, M.most - 1) (-128, 127) with
    vocabulary := D.tokens, blocks := D.lines / 256 / D.entries, entries := D.entries
    low := S.unit - 10, width := S.width, atOnce := 23, gauged := true, ownCut := if S.width ≤ 24 then D.cut else none, limits := tenLimits S, closes := S.closes
    real := if S.even then let M := Ten.body S; some ⟨M.out, M.probed, M.capped, (Ten.limits S true).held⟩ else none }
def Model.spreading (S : Ten.Settings) (M : Body) (atOnce : ℕ) (limits : Limits := {}) : Model := { Model.ofTen S M with limits, spread := true, atOnce, real := none }
def Model.ofEvery (S : Ten.Settings) (P : Every.Plan) (atOnce : ℕ) : Model := .spreading S (Every.body S P) atOnce (spreadLimits S P)
/-- What the planner asks of settings, full tables, and room for logits of 32 nats. -/
def _root_.KL.Ten.Settings.sane (S : Ten.Settings) : Bool := (10 ≤ S.unit ∧ 2 ^ (S.unit + 5) ≤ S.logit ∧ 0 < S.sum ∧ 0 < S.start.target ∧ 0 < S.layers.size) ∧
  ((S.cos.size = 64 * S.rows ∧ 1024 ≤ S.rows ∧ S.rows ≤ 8192) ∧ S.sin.size = S.cos.size ∧ (S.cos.zip S.sin).all (· ≠ (0, 0))) ∧ S.layers.all fun L => [L.q.scale.size, L.k.scale.size, L.scale.size] = [64 * (S.dims.queries * S.dims.heads), 64 * S.dims.heads, S.dims.queries * S.dims.heads] ∧
    (#[L.boost, L.weight, L.keep, L.inner.target, L.outer.target] ++ L.scale ++ L.q.reach ++ L.k.reach).all (0 < ·) ∧ (L.q.scale ++ L.k.scale).all (0 ≤ ·) ∧ (L.v.finer ∈ [0, 8] ∧ L.v.finer < L.v.shift) ∧
    L.halves.all fun q => 0 < q.1.weight ∧ 0 < q.1.loud ∧ (q.1.narrow → q.1.bits = 8)
/-- The same but for the angles, which go by chunks. -/
def _root_.KL.Ten.Settings.sane' (S : Ten.Settings) : Bool := Ten.Settings.sane { S with cos := .replicate (2 ^ 16) 1, sin := .replicate (2 ^ 16) 0 }
def _root_.KL.Ten.Settings.warmed (S : Ten.Settings) (spans : ℕ) : Bool := S.longer.any fun G => (S.cos.size = 64 * G.chunk ∧ S.sin.size = 64 * G.chunk ∧ (S.cos.zip S.sin).all (· ≠ (0, 0))) ∧
  (32 * spans - 1 + G.offset) / G.chunk < G.warmth.size ∧ G.warmth.all (0 < ·) ∧ G.joins.size = S.layers.size ∧ S.even
/-- The model at a batch's sizes, in that manner. -/
def Model.at (S : Model) (B : Batch) (question : Manner) : Model :=
  { S with toBatch := B, toManner := question, ownCut := (if question.heats = 0 then S.ownCut else let g := if question.members % 8 = 0 then 8 else 1; some (g, question.members / g, question.heats / 32)), rows := 32 * B.spans, shut := if S.closes = 32 * B.longest then S.closes - 1 else 0, atOnce := if S.spread then (if S.framed then max (4096 / B.spans) 1 else S.atOnce) else if 64 < B.spans ∧ S.framed then (if B.spans ≤ 128 then 4 else 1) else if 32 < B.longest then max (32 * S.atOnce / B.spans) 1 else if question.heats ≠ 0 ∧ B.spans = 32 ∧ S.gauged ∧ ¬S.gained then B.slots else (32 * (if question.heats ≠ 0 ∧ S.atOnce = 16 ∧ ¬S.gauged then 22 else S.atOnce) + B.spans - 1) / B.spans, longest := 32 * B.longest, clear := question.test.clear, differs := question.test.behind, patterns := question.test.patterns, verdictBits := 82 + question.test.wider + Nat.clog 2 (32 * B.spans) }
def Model.player (S : Model) : Player := { ends := S, logits := S.logits, sampler := S.sampler, exact := S.sampler_exact, branch := S.branch }
def _root_.KL.Bf16.Whole.player (X : Bf16.Whole) : Player := { ends := X.ends, logits := X.logits, branch := ⟨X.Format, X.onceData, X.once, X.late.data, X.late.tabs, X.rules ++ X.late.exact.plain, X.claim, X.IsRight⟩ }
def _root_.KL.Bf16.Mix.Whole.player (X : Bf16.Mix.Whole) : Player := { ends := X.ends, logits := X.logits, branch := { X.late.toBranch with rules := X.rules ++ X.exact.plain } }
def _root_.KL.Far.Whole.player (X : Far.Whole) : Player := { ends := X.ends, logits := X.logits, branch := ⟨X.Format, X.near.onceData, X.once, X.late.data, X.late.tabs, X.rules ++ X.late.exact.plain, X.claim, X.IsRight⟩ }
namespace Lineup
variable (U : Lineup) (three : Bool)
def pick (_three : Bool) {α : Type} (menu : Menu.Depth → Llama.Dial → α) (ten : Ten.Settings → α) (every : Ten.Settings → Every.Plan → ℕ → α) :
    List α :=
  match U with | .ten S => [ten S] | exact .. | far .. | hybrid .. => [] | .menu P D => [menu P D] | .every S P n => [every S.1 P n]
/-- The branches in integers. -/
def models : List Model := U.pick three (fun _ D => Menu.lined D oneSlot) .ofTen .ofEvery
def whole (B : Batch) (question : Manner) : Option Bf16.Whole := match U with | exact Z b e n => some ⟨Z, B, b, e, max ((64 * n + B.spans) / (2 * B.spans)) 1, question, false⟩ | _ => none
def blend (B : Batch) (question : Manner) : Option Bf16.Mix.Whole := match U with | hybrid Z S b e n => some ⟨⟨Z, B, b, e, max ((64 * n + B.spans) / (2 * B.spans)) 1, question, true⟩, S.laid Z⟩ | _ => none
/-- The batch counts requests. -/
def distant (B : Batch) (question : Manner) : Option Far.Whole := match U with
  | far Z b e n K => some ⟨Z, K, b, e, n, 8, B.slots, B.spans, question, B.packed⟩ | _ => none
/-- A function with long numbers. -/
def late (B : Batch) (question : Manner) : Option (Player × Late) := (U.whole B question).map (fun W => (W.player, W.late)) <|> (U.distant B question).map (fun X => (X.player, X.late)) <|> (U.blend B question).map fun X => (X.player, X.late)
/-- **The branches.** -/
def members (B : Batch) (question : Manner) : List Player := (U.models three).map (·.at B question |>.player) ++ (U.late B question).toList.map (·.1)
/-- Untrusted. -/
def namings (B : Batch) : List Naming := U.pick three (fun _ D => Menu.linedNaming D B) (fun S => let N := @Ten.naming S B.reach B; { N with axes := N.axes ++ Ten.limitAxes }) (fun S P _ => Every.naming S P B) ++ (U.whole B 0).toList.map (fun W => Bf16.naming W.Z B) ++ (U.distant B 23).toList.map (·.naming) ++ (U.blend B 0).toList.map (·.core.naming B)
/-- Requests are no longer than the tables, and past 1,024 rows of tables a request may fill its slot. -/
def holds (rows : ℕ) (B : Batch) : Bool := 32 * B.longest ≤ max 1024 rows ∧ (1024 < rows → B.longest = B.spans)
def plainly (P : Menu.Depth) : Bool := match P.grade with | .made z _ | .far z _ => (z.picks, z.grain) = (P.picks.1, P.grain) | _ => false
def ok (B : Batch) : Bool := let spans := B.longest; match U with | menu P D => Menu.checked D B && (plainly P ∧ (Menu.narrowing D).isSome) | ten S => S.ok && (S.sane && (S.even ∧ S.early (S.used (32 * B.longest)) ∧ (S.longer.isSome → S.warmed spans))) && holds S.rows B | exact Z .. => 0 < Z.layers && holds Z.turns B | hybrid Z S .. => (0 < Z.layers ∧ ¬Z.bound) && holds Z.turns B && S.ok Z B | far .. | every .. => false
def name : String := match U with | menu P _ => if P.word = "" then "menu" else "menu " ++ P.word | ten _ => "ten" | every .. => "every" | exact Z b e _ => s!"exact{if Z.bound then " bound" else ""} {[Z.layers, Z.width, Z.heads, Z.sources, Z.neurons, Z.experts, Z.turns, 256 * b * e]}{if Z.fixes = [] then "" else s!" turns {Z.fixes}"}{if Z.strict = (false, false, false) then "" else s!" strict {Z.strict}"}" | hybrid Z S b e _ => s!"hybrid {[Z.layers, Z.width, Z.heads, Z.sources, Z.neurons, Z.experts, Z.turns, 256 * b * e]} {S.list}{if Z.mix = [] then "" else s!" kinds {Z.mix}"}{if Z.fixes = [] then "" else s!" turns {Z.fixes}"}{if Z.strict = (false, false, false) then "" else s!" strict {Z.strict}"}" | far Z b e _ K => s!"far {if K.total then "total" else "first"}{if Z.bound then " bound" else ""} {[Z.layers, Z.width, Z.heads, Z.sources, Z.neurons, Z.experts, Z.turns, 256 * b * e]}{if Z.fixes = [] then "" else s!" turns {Z.fixes}"}{if Z.strict = (false, false, false) then "" else s!" strict {Z.strict}"}"
def sizes (Z : Bf16.Frame) (b e : ℕ) : List (List ℕ) := [[Z.layers, Z.width, Z.heads, Z.sources, Z.neurons, Z.experts, Z.turns, b, e, Z.bound.toNat, Z.groups.toNat, Z.routers.toNat, Z.narrow.toNat], Z.fixes, Z.pins, Z.alone, Z.far, Z.warm, Z.mix]
theorem sizes_inj {Z Z' b b' e e'} (h : sizes Z b e = sizes Z' b' e') : Z = Z' ∧ b = b' ∧ e = e' := by
  have i : Function.Injective Bool.toNat := by decide
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := Z; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := Z'
  simp only [sizes, List.cons.injEq, i.eq_iff, Bf16.Frame.groups, Bf16.Frame.routers, Bf16.Frame.narrow] at h; simp only [h, and_self]
def spelt (s : String) : List UInt8 := if s = "" then [] else Bridge.code s
theorem spelt_inj {a b} (h : spelt a = spelt b) : a = b := by
  have n (s : String) : Bridge.code s ≠ [] := fun z => by
    have := (List.append_eq_nil_iff.1 z).1; change Bridge.sevens _ = [] at this; rw [Bridge.sevens] at this; split at this <;> cases this
  unfold spelt at h; split_ifs at h with x y; exacts [x.trans y.symm, absurd h.symm (n _), absurd h (n _), Bridge.code_inj h]
/-- The function's name. -/
def bytes : List UInt8 := match U with
  | menu ⟨.plain⟩ D => 11 :: Bridge.code D.cells | menu ⟨.plus⟩ D => 12 :: Bridge.code D.cells | menu ⟨.made z s⟩ D => 19 :: (Bridge.code (z.numbers, D.cells) ++ spelt s) | menu ⟨.far z s⟩ D => 21 :: (Bridge.code (z.numbers, D.cells) ++ spelt s) | ten S => 2 :: Bridge.code S | every S .. => 2 :: Bridge.code S.1
  | exact Z b e _ => 3 :: Bridge.code (sizes Z b e) | far Z b e .. => 6 :: Bridge.code (sizes Z b e) | hybrid Z S b e _ => 7 :: Bridge.code (sizes Z b e, S.list)
/-- The longest request follows the program. -/
def lengthy : Bool := match U with | far .. | every .. => true | ten S => 1024 < S.rows | exact Z .. | hybrid Z .. => 1024 < Z.turns | menu P _ => P.reach.long
/-- A request lies on all cards, and counts as one slot of one card. -/
def spread : Bool := match U with | far .. | every .. => true | menu P _ => P.far | _ => false
/-- It shares its weights' ID with a line-up that isn't spread. -/
def apart : Bool := U matches every ..
/-- Its large maps are lists also without a layout. -/
def leans : Bool := match U with | exact .. | hybrid .. | ten _ => true | menu P _ => P.reach.long | U => U.spread
def cards : ℕ := if U.spread then 1 else 8
def picks (B : Batch) (l : List Every.Map) : List Maps.Pick :=
  [1, 2].map (fun lag => ⟨⟨.data, lag, "ends/back"⟩, B.spans / 8 * 32 - 1, B.spans / 8 * 32 - 1, (· - lag)⟩) ++ l.map fun q => ⟨q.name, q.rows - 1, q.columns - 1, q.target⟩
def tilePicks (B : Batch) (windows : List ℕ) : List Maps.Pick := let _ := Reach.far; let top := (Nemotron.Axis.tile B).top
  [⟨⟨.data, 0, "triangle"⟩, top, B.spans * B.spans - 1, fun j => B.spans * tileRow j + tileColumn j⟩, ⟨⟨.data, 0, "tile_row"⟩, top, B.spans - 1, tileRow⟩] ++ [1, 2].map (fun lag => ⟨⟨.data, lag, "ends/back"⟩, 32 * B.spans - 1, 32 * B.spans - 1, (· - lag)⟩) ++
  windows.map fun n => ⟨⟨.data, n, "ends/window"⟩, (32 * B.spans - 1 + 1) * n - 1, 32 * B.spans - 1, fun a => a / n - a % n⟩
def tileKeys : List String := ["triangle", "tile_row", "ends/back", "ends/window"]
def foldPicks (B : Batch) (windows : List ℕ) : List Maps.Pick := let _ := Reach.far; let _ := Menu.fold B; let top := (Nemotron.Axis.tile B).top; let n := 32 * B.spans
  [⟨⟨.data, 0, "triangle"⟩, top, B.spans * B.spans - 1, fun j => B.spans * tileRow j + tileColumn j⟩, ⟨⟨.data, 0, "tile_row"⟩, top, B.spans - 1, tileRow⟩, ⟨⟨.data, 0, "wide/distance"⟩, top, 255, fun j => tileRow j - tileColumn j⟩,
    ⟨⟨.data, 0, "mamba/recent"⟩, 4 * n - 1, n - 1, fun a => a % n + a / n - 3⟩, ⟨⟨.data, 0, "mamba/last"⟩, n - 1, n - 1, (· - 1)⟩] ++ [1, 2].map (fun lag => ⟨⟨.data, lag, "ends/back"⟩, n - 1, n - 1, (· - lag)⟩) ++
  windows.map fun k => ⟨⟨.data, k, "ends/window"⟩, (n - 1 + 1) * k - 1, n - 1, fun a => a / k - a % k⟩
def foldKeys : List String := ["triangle", "tile_row", "wide/distance", "mamba/recent", "mamba/last", "ends/back", "ends/window"]
def foldKept (P : Menu.Depth) (k : String) : Bool := (k = "wide/distance" → P.broad) ∧ (k = "mamba/recent" ∨ k = "mamba/last" → P.super)
def windowPicks (B : Batch) (windows : List ℕ) : List Maps.Pick := windows.map fun n => ⟨⟨.data, n, "ends/window"⟩, (32 * B.spans - 1 + 1) * n - 1, 32 * B.spans - 1, fun a => a / n - a % n⟩
def dealPicks (B : Batch) : List Maps.Pick := (foldPicks Reach.room []).take 2 ++ picks B [] ++ ⟨⟨.data, 0, "deal/seat"⟩, 4095, 4095, Reach.seatOf B⟩ :: Reach.MambaRules.picks
def dealKeys : List String := ["triangle", "tile_row", "ends/back", "deal/seat"] ++ Reach.MambaRules.large
def frameMaps (P : Menu.Depth) (D : Llama.Dial) (B : Batch) (question : Manner) : List Maps.Pick := if P.far then dealPicks B else if P.reach.long then (foldPicks B ((Menu.entire D oneSlot).at B question).windows).filter (foldKept P ·.name.key) else windowPicks B ((Menu.entire D oneSlot).at B question).windows
def frameKeys (P : Menu.Depth) : List String := if P.far then dealKeys else if P.reach.long then foldKeys else ["ends/window"]
/-- Untrusted: a kind that reads this map is laid. -/
def isRead (P : Menu.Depth) (k : String) : Bool := let lays kind := ∃ i < Menu.layers, kind ∉ Menu.lacking (i + 1); let own := P.super ∧ lays "super/attention"; let more := P.ints ∨ P.broad
  (k = "triangle" → own ∨ more) ∧ (k = "tile_row" → own ∨ more ∧ ¬P.far) ∧ (k.startsWith "mamba/" → lays "super/state_space")
/-- Large maps, which are checked as lists, and their names. -/
def maps (B : Batch) (question : Manner) : List Maps.Pick := let near (S : Model) := if 32 < B.longest then tilePicks B S.windows else windowPicks B S.windows
  match U with | every S P _ => picks B (Every.maps S.1 P B) | far Z _ _ _ K => Far.Whole.maps K Z.turns | ten S => near ((Model.ofTen S).at B question) | exact Z .. | hybrid Z .. => near (Bf16.Whole.ends ⟨Z, B, 0, 0, 0, question, false⟩) | menu P D => (frameMaps P D B question).filter (isRead P ·.name.key)
def mapKeys : List String := ["ends/back", "near/both", "near/row", "far/row", "far/column"]
def large (B : Batch) : List String := match U with | every .. => mapKeys | far .. => Far.Whole.large | ten _ | exact .. | hybrid .. => if 32 < B.longest then tileKeys else ["ends/window"] | menu P _ => (frameKeys P).filter (isRead P)
/-- Every table has planes enough for any text. -/
def roomy (B : Batch) : Bool := match U with | every S P _ => Every.roomy S.1 P B | _ => true
def spreads (B : Batch) (sane : Bool) (small : Data) : Prop := (sane ∧ U.roomy B ∧ B.spans ≤ 8192) ∧ (B.cards = 1 ∧ B.packed = false ∧ 48 < B.spans) ∧ (∀ q ∈ small, q.1.key ∉ mapKeys) ∧ ∀ q ∈ U.maps B 0, q.name.kind = .data
instance (B S small) : Decidable (U.spreads B S small) := by unfold spreads; infer_instance
/-- The sizes of a batch suit the functions. -/
def suits (B : Batch) : Bool := match U with
  | every S P _ => (Every.ok S.1 P B && S.1.warmed B.spans) && U.spreads B S.1.sane' (Every.small S.1 P B)
  | far Z .. => 0 < Z.layers && B.cards = 1 && !B.packed
  | menu ⟨.far z s⟩ D => @Menu.reached ⟨.far z s⟩ D B && (plainly ⟨.far z s⟩ ∧ (@Menu.narrowing ⟨.far z s⟩ D).isSome)
  | _ => U.ok B
/-- The slots in a turn of the head and the plan are no part of the function. -/
def core : Lineup := match U with | exact Z b e _ => exact Z b e 0 | hybrid Z S b e _ => hybrid Z S b e 0 | every S .. => ten S.1 | far Z b e .. => far Z b e 0 { g := 0 } | U => U
theorem bytes_inj {a b : Lineup} (h : a.bytes = b.bytes) : a.core = b.core := by
  rcases a with _ | _ | _ | ⟨⟨_ | _ | _ | _⟩, ⟨⟩⟩ | _ | _ <;> rcases b with _ | _ | _ | ⟨⟨_ | _ | _ | _⟩, ⟨⟩⟩ | _ | _ <;> simp only [bytes, core, List.cons.injEq, true_and, reduceCtorEq] at h ⊢ <;>
    first | exact absurd h.1 (by decide) | exact congrArg (menu _ ⟨·⟩) (Bridge.code_inj h) | (obtain ⟨x, y⟩ := Bridge.Coded.apart (α := List (List ℕ) × Option _) h; obtain ⟨z, rfl⟩ := Prod.mk.inj x; cases Menu.Host.numbers_inj z; cases spelt_inj y; rfl) | (obtain ⟨rfl, rfl, rfl⟩ := sizes_inj (Bridge.code_inj h); rfl) | (obtain ⟨x, y⟩ := Prod.mk.inj (Bridge.code_inj (α := List (List ℕ) × List ℕ) h); obtain ⟨rfl, rfl, rfl⟩ := sizes_inj x; cases Bf16.Mix.Sizes.list_inj y; rfl) | simpa [and_assoc] using Bridge.code_inj h
/-- The function for long requests in bf16. -/
def afar : Bool := U matches far ..
/-- What names the weights: far reads the frame of exact. -/
def framed : Lineup := match U with | far Z b e .. => exact Z b e 0 | U => U
variable {U three}
theorem length_pick {α m e k} : (U.pick (α := α) three m e k).length = (U.models three).length := by cases U <;> cases three <;> rfl
theorem length_members {B q} : 0 < (U.members three B q).length ∧ (U.members three B q).length ≤ 3 := by cases U <;> cases three <;> simp [pick, models, members, whole, late, distant, blend]
theorem map_members {α} {B B' q q'} (f : Player → α) (h : ∀ S : Model, f (S.at B q).player = f (S.at B' q').player := by exact fun _ => rfl)
    (h' : ∀ Z b e n n', f (Bf16.Whole.player ⟨Z, B, b, e, n, q, false⟩) = f (Bf16.Whole.player ⟨Z, B', b, e, n', q', false⟩) := by exact fun _ _ _ _ _ => rfl)
    (h'' : U.spread = false ∨ ∀ Z b e n K, f (Far.Whole.player ⟨Z, K, b, e, n, 8, B.slots, B.spans, q, B.packed⟩) = f (Far.Whole.player ⟨Z, K, b, e, n, 8, B'.slots, B'.spans, q', B'.packed⟩) := by exact .inr fun _ _ _ _ _ => rfl)
    (k : ∀ Z b e n n' C, f (Bf16.Mix.Whole.player ⟨⟨Z, B, b, e, n, q, true⟩, C⟩) = f (Bf16.Mix.Whole.player ⟨⟨Z, B', b, e, n', q', true⟩, C⟩) := by exact fun _ _ _ _ _ _ => rfl) : (U.members three B q).map f = (U.members three B' q').map f := by
  simp only [members, List.map_append, List.map_map, Function.comp_def, h]; cases U
  case exact => exact congrArg (_ ++ [·]) (h' ..)
  case hybrid => exact congrArg (_ ++ [·]) (k ..)
  case far => exact congrArg (_ ++ [·]) (h''.resolve_left nofun ..)
  all_goals rfl
abbrev said (S : Model) := (S.Format, S.vocabulary, (S.logits, S.sampler), S.claim, S.IsRight)
abbrev meant (M : Body) := (M.channel, M.inputs, M.probes, M.most, M.Format, M.out, M.probed, M.capped)
theorem every_same {S P n c c' s r q} : said ((Model.ofEvery S P n).at ⟨c, s, r, false⟩ q) = said ((Model.ofTen S).at ⟨c', s, r, false⟩ q) ∧ ∀ B, said ((Model.ofEvery S P n).at B q) = said ((Model.ofTen S).at B q) := by
  have : meant (Every.body S P) = meant (Every.flat S) := rfl
  have k (B) : said ((Model.ofEvery S P n).at B q) = said ((Model.spreading S (Every.body S P) n (tenLimits S)).at B q) :=
    congrArg (_, _, _, _, ·) (Model.right_limits (S := (Model.spreading S (Every.body S P) n (tenLimits S)).at B q) spread_marks)
  simp only [k]; generalize Every.body S P = M, Every.flat S = M' at this ⊢
  cases M; cases M'; cases this; exact ⟨rfl, fun _ => rfl⟩
/-- Ends that read no more of a body than its function. -/
theorem alike {α} {f : Body → ℕ → α} {M M' : Body} {n n'} (h : let g (M : Body) := (M.channel, M.inputs, M.probes, M.most, M.Format, M.out, M.probed, M.capped); g M = g M')
    (k : ∀ (M : Body) a b c d e x y z, f M n = f { M with outName := a, probedName := b, cappedEx := c, data := d, tabs := e, rules := x, onceData := y, once := z } n' := by exact fun _ _ _ _ _ _ _ _ _ => rfl) : f M n = f M' n' := by
  cases M; cases M'; cases h; exact k ..
theorem whole_same {Z B b e n n' q} : let f (S : Player) := (S.branch.Format, S.ends.vocabulary, (S.logits, S.sampler), S.branch.claim, S.branch.IsRight); f (Bf16.Whole.player ⟨Z, B, b, e, n, q, false⟩) = f (Bf16.Whole.player ⟨Z, B, b, e, n', q, false⟩) := by
  show (Bf16.Whole.Format _, (Bf16.Whole.ends _).vocabulary, (Bf16.Whole.logits _, _), Bf16.Whole.claim _, Bf16.Whole.IsRight _) = (Bf16.Whole.Format _, (Bf16.Whole.ends _).vocabulary, (Bf16.Whole.logits _, _), Bf16.Whole.claim _, Bf16.Whole.IsRight _); rfl
theorem blend_same {Z B b e n n' q C} : let f (S : Player) := (S.branch.Format, S.ends.vocabulary, (S.logits, S.sampler), S.branch.claim, S.branch.IsRight); f (Bf16.Mix.Whole.player ⟨⟨Z, B, b, e, n, q, true⟩, C⟩) = f (Bf16.Mix.Whole.player ⟨⟨Z, B, b, e, n', q, true⟩, C⟩) := rfl
theorem core_members {α U' B q} (k : U.core = core U') (g : _ → α) : let f (S : Player) := g (S.branch.Format, S.ends.vocabulary, (S.logits, S.sampler), S.branch.claim, S.branch.IsRight); (U.members three B q).map f = (U'.members three B q).map f :=
  List.map_map.symm.trans ((congrArg (List.map g) (by
    rcases U with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases U' with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> cases k; rotate_right; · exact congrArg ([·]) blend_same
    rotate_right 2
    · exact congrArg ([·]) (every_same (c := 0) (c' := 0) (s := 0) (r := 0) |>.2 _)
    · exact congrArg ([·]) ((every_same (c := 0) (c' := 0) (s := 0) (r := 0) |>.2 _).trans (every_same (c := 0) (c' := 0) (s := 0) (r := 0) |>.2 _).symm)
    rotate_left; · exact congrArg ([·]) (every_same (c := 0) (c' := 0) (s := 0) (r := 0) |>.2 _).symm
    rotate_left
    · simp only [members, models, pick, late, whole, distant, blend, Option.orElse_some, Option.map, Far.Whole.player, List.map, List.nil_append, Option.orElse_none, HOrElse.hOrElse, OrElse.orElse, Option.toList]; rfl
    rotate_right; · exact congrArg ([·]) whole_same
    all_goals rfl)).trans List.map_map)
theorem core_spread {U'} (k : U.core = core U') (a : U.apart = U'.apart) : U.spread = U'.spread := by cases U <;> cases U' <;> first | rfl | (cases a; done) | (cases k; done) | (cases k; rfl)
theorem spread_long (h : U.spread) : U.lengthy := by rcases U with _ | _ | _ | ⟨⟨_ | _ | _ | _⟩⟩ | _ | _ <;> first | rfl | cases h
/-- Each on its own cards. -/
theorem core_cards {α U' s r q} (k : U.core = core U') (g : _ → α) : let f (S : Player) := g (S.branch.Format, S.ends.vocabulary, (S.logits, S.sampler), S.branch.claim, S.branch.IsRight)
    (U.members three ⟨U.cards, s, r, false⟩ q).map f = (U'.members three ⟨U'.cards, s, r, false⟩ q).map f := by
  by_cases a : U.apart = U'.apart; · rw [cards, core_spread k a]; exact core_members k g
  refine List.map_map.symm.trans ((congrArg (List.map g) ?_).trans List.map_map)
  rcases U with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases U' with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> cases k <;> first | exact absurd rfl a | skip
  exacts [congrArg ([·]) every_same.1.symm, congrArg ([·]) every_same.1]
theorem core_of {U'} (k : U.framed.core = (framed U').core) (a : U.afar = U'.afar) : U.core = U'.core := by cases U <;> cases U' <;> first | exact k | (cases a; done) | (cases k; rfl)
theorem core_framed {U'} (k : U.core = core U') : U.framed.core = U'.framed.core ∧ U.afar = U'.afar := by cases U <;> cases U' <;> first | exact ⟨k, rfl⟩ | (cases k; done) | (cases k; exact ⟨rfl, rfl⟩)
theorem framed_bytes {U'} (h : U.bytes = bytes U') : U.framed.bytes = U'.framed.bytes := by
  have k := bytes_inj h; cases U <;> cases U' <;> first | exact h | (cases k; done) | (cases k; rfl)
theorem bytes_of {U'} (h : U.framed.bytes = (framed U').bytes) (a : U.afar = U'.afar) : U.bytes = U'.bytes := by
  have k := bytes_inj h; cases U <;> cases U' <;> first | exact h | (cases a; done) | (cases k; rfl)
theorem afar_not {U'} (k : U.framed.core = (framed U').core) (a : U.afar ≠ U'.afar) : ∃ Z b e n m K, U = exact Z b e n ∧ U' = far Z b e m K ∨ U = far Z b e m K ∧ U' = exact Z b e n := by
  cases U <;> cases U' <;> first | exact absurd rfl a | (cases k; done) | (cases k; first | exact ⟨_, _, _, _, _, _, .inl ⟨rfl, rfl⟩⟩ | exact ⟨_, _, _, _, _, _, .inr ⟨rfl, rfl⟩⟩)
theorem paired {Z b e n m K s s' r r' q q'} : let f (S : Player) := (S.branch.Format, S.ends.vocabulary)
    f (Bf16.Whole.player ⟨Z, ⟨8, s, r, false⟩, b, e, n, q, false⟩) = f (Far.Whole.player ⟨Z, K, b, e, m, 8, s', r', q', false⟩) := rfl
/-- One frame, one format and vocabulary, each on its own cards. -/
theorem framed_cards {α U' s r q} (k : U.framed.core = (framed U').core) (g : _ → α) : let f (S : Player) := g (S.branch.Format, S.ends.vocabulary)
    (U.members three ⟨U.cards, s, r, false⟩ q).map f = (U'.members three ⟨U'.cards, s, r, false⟩ q).map f := by
  by_cases a : U.afar = U'.afar; · exact core_cards (core_of k a) fun x => g (x.1, x.2.1)
  obtain ⟨_, _, _, _, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := afar_not k a
  exacts [congrArg ([g ·]) paired, congrArg ([g ·]) paired.symm]
theorem same_weights {α c s s' r r' q q'} (g : _ → α) : let f (S : Player) := g (S.branch.Format, S.ends.vocabulary, S.logits); (U.members three ⟨c, s, r, false⟩ q).map f = (U.members three ⟨c, s', r', false⟩ q').map f :=
  List.map_map.symm.trans ((congrArg (List.map g) (map_members _)).trans List.map_map)
theorem same_samplers {α c s s' r r'} {q q' : Manner} (h : q.heats = q'.heats ∧ q.members = q'.members) (g : _ → α) : let f (S : Player) := g S.sampler; (U.members three ⟨c, s, r, false⟩ q).map f = (U.members three ⟨c, s', r', false⟩ q').map f :=
  have k (S : Model) : (S.at ⟨c, s, r, false⟩ q).sampler = (S.at ⟨c, s', r', false⟩ q').sampler := funext fun w => if_congr (by simp only [Model.at, h]) rfl (congrFun₃ (Sampler.raced_congr h) ..)
  List.map_map.symm.trans ((congrArg (List.map g) (map_members (B := ⟨c, s, r, false⟩) (q := q) (B' := ⟨c, s', r', false⟩) (q' := q') (·.sampler) k)).trans List.map_map)
theorem same_claims {α c s s' r q} (g : _ → α) : let f (S : Player) := g (S.branch.claim, S.branch.IsRight); (U.members three ⟨c, s, r, false⟩ q).map f = (U.members three ⟨c, s', r, false⟩ q).map f :=
  List.map_map.symm.trans ((congrArg (List.map g) (map_members _ (h' := fun _ _ _ _ _ => show (Bf16.Whole.claim _, Bf16.Whole.IsRight _) = (Bf16.Whole.claim _, Bf16.Whole.IsRight _) from rfl))).trans List.map_map)
theorem same_words {s r q} : (U.members three ⟨U.cards, s, r, false⟩ q).map (·.ends.vocabulary) = (U.members three oneSlot q).map (·.ends.vocabulary) := by cases U <;> first | exact map_members _ | rfl
theorem whole_members {B q W} (h : U.whole B q = some W) : U.members three B q = [W.player] := by cases U <;> cases h <;> rfl
theorem late_members {B q W} (h : U.late B q = some W) : U.members three B q = [W.1] ∧ U.models three = [] := by cases U <;> cases h <;> exact ⟨rfl, rfl⟩
theorem late_cases {B q x} (h : U.late B q = some x) : (∃ W ∈ U.whole B q, x = (W.player, W.late)) ∨ (∃ X ∈ U.distant B q, x = (X.player, X.late)) ∨ ∃ X ∈ U.blend B q, x = (X.player, X.late) := by
  cases U <;> cases h <;> first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr (.inl ⟨_, rfl, rfl⟩) | exact .inr (.inr ⟨_, rfl, rfl⟩)
theorem late_near {B q x} (h : U.late B q = some x) (n : U.spread = false) : (∃ W ∈ U.whole B q, x = (W.player, W.late)) ∨ ∃ X ∈ U.blend B q, x = (X.player, X.late) := by
  cases U <;> cases h <;> first | exact .inl ⟨_, rfl, rfl⟩ | exact .inr ⟨_, rfl, rfl⟩ | cases n
theorem blend_is {B q X} (k : X ∈ U.blend B q) : X.B = B ∧ X.manner = q ∧ U.late B q = some (X.player, X.late) ∧ U.members three B q = [X.player] ∧ U.spread = false ∧ U.whole B q = none ∧ U.distant B q = none := by cases U <;> cases k; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem blend_ok {B q X} (k : X ∈ U.blend B q) (h : U.suits B) (f : X.toWhole.ok) : X.ok := by
  cases U <;> cases k; exact ⟨f.1, ⟨f.2.1.1, f.2.1.2.1, Bf16.Mix.Sizes.forced (Bool.and_eq_true_iff.1 h).2 f.2.2.1⟩, f.2.2⟩
theorem plain_members {B q} (h : U.late B q = none) : U.members three B q = (U.models three).map (·.at B q |>.player) := by simp [members, h]
theorem all_pick {α m e k} {P : α → Prop} (_ : ∀ p D, U = menu p D → P (m p D)) (_ : ∀ S, U = ten S → P (e S))
    (_ : ∀ S p n, U = every S p n → P (k S.1 p n)) :
    ∀ x ∈ U.pick three m e k, P x := by cases U <;> cases three <;> simp_all [pick, lengthy]
theorem ok_long {B : Batch} (ok : U.ok B) : if U.lengthy then B.longest = B.spans else B.longest ≤ 32 := by
  cases U
  case menu P D => have k : @Menu.seats B P.reach := (of_decide_eq_true (Bool.and_eq_true_iff.1 ok).1).1; have := B.longest_is; simp only [lengthy, Menu.seats] at k ⊢; split <;> simp_all <;> omega
  all_goals simp_all [Lineup.ok, lengthy, holds] <;> split <;> omega
theorem early {S B} (ok : (ten S).ok B) : S.even ∧ S.early (S.used (32 * B.longest)) := (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).2).2).imp_right And.left
/-- Ahead of a shut row the rules force the function. -/
theorem agrees {B q} : ∀ S ∈ U.models three, (S.at B q).Agrees := all_pick (fun _ _ _ => nofun) (fun S _ X m w u t ht => by
    obtain ⟨even, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (show (if S.even then _ else none) = some X from m)
    have few : S.early (t + 1) := fun G g => by
      replace ht : t < if S.closes = 32 * B.longest then S.closes - 1 else 0 := ht
      simp only [Ten.Settings.closes, Option.mem_def.1 g, Option.elim] at ht; split_ifs at ht <;> omega
    have y := Every.flat_first (T := w) (u := u) even few
    refine ⟨y.1.symm, fun i m => (y.2 i m).imp .symm .symm, fun k m => ?_⟩
    revert m; show k < (tenLimits S).ticks → _ = (tenLimits S).held w u k t; simp only [tenLimits]; split; exacts [fun _ => (Every.held_first even few k).symm, nofun]) fun _ _ _ _ => nofun
theorem ten_worked {S B q} (ok : (ten S).ok B) : let M := (Model.ofTen S).at B q
    M.worked = M ∧ S.early (32 * B.longest) ∨ M.worked.body = Ten.body S ∧ M.worked.limits = { tenLimits S with held := (Ten.limits S true).held } := by
  intro M; by_cases z : M.shut = 0; swap; · rw [Model.worked_of z (if_pos (early ok).1)]; exact .inr ⟨rfl, rfl⟩
  refine .inl ⟨Model.worked_eq (.inl z), (early ok).2.mono ?_⟩
  replace z : (if S.closes = 32 * B.longest then S.closes - 1 else 0) = 0 := z
  unfold Ten.Settings.used; split_ifs at z ⊢ <;> omega
theorem packs {B : Batch} {q} (h : B.broad) (ok : U.ok B) : ∀ S ∈ U.models three, (S.at B q).worked.body.Packs B :=
  all_pick (fun _ _ e => by rw [Model.worked_eq (.inr rfl)]; exact Menu.lined_packs h (by subst e; exact (Bool.and_eq_true_iff.1 ok).1)) (fun _ e => by
    subst e; have k := Ten.packs (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 ok).1).1 h
    obtain ⟨a, b⟩ | ⟨a, -⟩ := ten_worked (q := q) ok <;> rw [a]; exacts [Every.packs (early ok).1 b k, k]) fun _ _ _ e => by subst e; cases ok
theorem ten_held (S ticks ticks' word) : ({ Every.limitsBy S ticks word with held := (Ten.limitsBy S ticks' word).held } : Limits) = Ten.limitsBy S ticks word := rfl
theorem worked_batch (M : Model) (B q) : (M.at B q).worked.toBatch = B := rfl
theorem limited {B : Batch} (q) (ok : U.spread = false ∨ B.packed → B.broad ∧ U.ok B) (far : B.packed = false → U.suits B) : ∀ S ∈ U.models three, (S.at B q).worked.Limited :=
  all_pick (fun _ _ _ z => absurd (Nat.le_zero.1 (Model.ticks_le.trans_eq rfl)) z) (fun S e _ => by
      subst e; obtain ⟨h, c⟩ := ok (.inl rfl); refine ⟨?_, fun p => h.admits p _⟩
      have k := @Ten.told_limits _ _ (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 c).1).1 h
      obtain ⟨a, b⟩ | ⟨a, b⟩ := ten_worked (q := q) c
      · rw [a]; show (tenLimits S).Told (Every.flat S) B; simp only [tenLimits]; split; exacts [Every.told_first (early c).1 b (k (And.left ‹_›)), Limits.told_none ..]
      rw [a, b]; simp only [tenLimits]; split; exacts [(congrArg₂ (Limits.Told · (Ten.body S) ·) (ten_held ..) (worked_batch ..)).mpr (k (And.left ‹_›)), ⟨Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => nomatch h⟩]) fun S P _ e => by
      rw [Model.worked_eq (.inr rfl)]; intro _
      subst e; cases p : B.packed; swap; · exact nomatch (ok (.inr p)).2
      have k := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (far p)).1).1; have l : 48 < B.spans := (of_decide_eq_true k).1.2.2.1.2.2.2.2.2.2.1
      refine ⟨?_, fun _ => show B.admits _ from fun _ _ _ _ k => absurd (((Batch.longest_flat p).trans (if_pos l)).symm.trans_le k) (by omega)⟩
      show (spreadLimits S.1 P).Told (Every.body S.1 P) B; simp only [spreadLimits, tenLimits]; split_ifs with a b
      exacts [Every.told_on k (of_decide_eq_true b.2).1, Every.told_limits k a.1, absurd rfl (And.left ‹_›), Limits.told_none ..]
theorem far_suits {P D} {B : Batch} (h : (menu P D).suits B) (p : P.far) : @Menu.reached P D B := by obtain ⟨_ | _ | _ | _⟩ := P <;> cases p; exact (Bool.and_eq_true_iff.1 h).1
theorem suits_ok {B : Batch} (h : U.suits B) (p : U.spread = false ∨ B.packed) : U.ok B := by
  rcases U with _ | _ | _ | ⟨⟨_ | _ | _ | _⟩⟩ | _ | _ <;> first | exact h | (have := (of_decide_eq_true (far_suits h rfl)).2.1.2.2.1; simp_all [spread, Menu.Depth.far]; done) | simp_all [suits, spread, spreads]
theorem covered {B : Batch} {q small l} (S : Model) (k : S.spread = true ∧ S.owners = 8) (d : S.body.data B = small ++ l.map (·.datum)) (h : ∀ q ∈ small, q.1.key ∉ mapKeys) : Maps.Covers mapKeys (picks B l) (S.at B q).branch.data := by
  refine List.forall_mem_append.2 ⟨(show S.body.data B = _ from d) ▸ List.forall_mem_append.2 ⟨fun q m c => absurd c (h q m), List.forall_mem_map.2 fun x m _ =>
    ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), rfl, rfl, fun _ _ => rfl⟩⟩, ?_⟩
  simp only [Model.data, Model.crossing, Model.held, Model.datum, Model.at, k, if_true, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.flatMap_cons, List.flatMap_nil, mapKeys]
  simp only [List.mem_cons, String.reduceEq, List.not_mem_nil, or_self, false_imp_iff, implies_true, true_and, and_true, true_or, forall_const]
  exact ⟨⟨_, .head _, rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩, _, .tail _ (.head _), rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩
theorem tiles_covered {B : Batch} {l} (long : 32 < B.longest) : Maps.Covers tileKeys (tilePicks B l) (@tileData B.reach _ B) := by
  rw [show B.reach = Reach.far from congrArg Reach.mk (decide_eq_true long)]
  simp only [Maps.Covers, tileData, spares_off, Reach.long, if_true, List.cons_append, List.nil_append, List.forall_mem_cons, tilePicks, tileKeys]
  exact ⟨fun _ => ⟨_, .head _, rfl, rfl, fun _ _ => rfl⟩, fun _ => ⟨_, .tail _ (.head _), rfl, rfl, fun l _ => by cases l <;> rfl⟩, by simp, by simp, by split_ifs <;> simp⟩
theorem ends_covered {B : Batch} (S : Model) (k : S.spread = false) (rows : S.rows = 32 * B.spans) : Maps.Covers tileKeys (tilePicks B S.windows) S.data := by
  simp only [Maps.Covers, Model.data, Model.crossing, Model.held, Model.datum, k, rows, Bool.false_eq_true, if_false, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, tileKeys]
  simp only [List.mem_cons, String.reduceEq, List.not_mem_nil, or_self, false_imp_iff, implies_true, true_and, and_true, true_or, or_true, forall_const]
  exact ⟨⟨⟨_, .tail _ (.tail _ (.head _)), rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩, _, .tail _ (.tail _ (.tail _ (.head _))), rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩,
    fun n m => ⟨_, List.mem_append_right _ (List.mem_map_of_mem m), rfl, rfl, fun _ _ => rfl⟩⟩
theorem windows_ends {B : Batch} (S : Model) (k : S.spread = false) (rows : S.rows = 32 * B.spans) : Maps.Covers ["ends/window"] (windowPicks B S.windows) S.data := by
  simp only [Maps.Covers, Model.data, Model.crossing, Model.held, Model.datum, k, rows, Bool.false_eq_true, if_false, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap]
  simp only [List.mem_cons, String.reduceEq, List.not_mem_nil, or_self, false_imp_iff, implies_true, true_and, and_true, true_or, forall_const]
  exact fun n m => ⟨_, List.mem_map_of_mem m, rfl, rfl, fun _ _ => rfl⟩
theorem tiles_apart {B : Batch} {r f l} : Maps.Covers ["ends/window"] l (@tileData r f B) := by
  simp only [Maps.Covers, tileData, spares]; split_ifs <;> simp
theorem menu_apart {B : Batch} {P : Menu.Depth} {D l} (near : P.far = false) : Maps.Covers ["ends/window"] l ((Menu.body (Menu.families D)).data B) := by
  have all : Maps.Covers ["ends/window"] l (Sized.numbers ++ ((Super.Hybrid.ExpertRules.data ++ Super.Hybrid.MambaRules.data B) ++ (@Broad.data P.reach B ++ []))) := by
    simp [Maps.Covers, Sized.numbers, Super.Hybrid.ExpertRules.data, Super.Hybrid.MambaRules.data, Mamba.data, Broad.data]
  refine List.forall_mem_append.2 ⟨tiles_apart, fun q m => all q ?_⟩
  obtain ⟨F, f, m⟩ := List.mem_flatMap.1 m
  obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, rfl | rfl⟩ := (Menu.mem_near near).1 f
  exacts [List.mem_append_left _ m, List.mem_append_right _ (List.mem_append_left _ m), List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m)), List.mem_append_left _ m, List.mem_append_right _ (List.mem_append_left _ m)]
theorem folds_all {B : Batch} {l} : Maps.Covers foldKeys (foldPicks B l) (@tileData .far (Menu.fold B) B ++ (Sized.numbers ++ ((Super.Hybrid.ExpertRules.data ++ Super.Hybrid.MambaRules.data B) ++ (@Broad.data .far B ++ [])))) := by
  simp only [Maps.Covers, tileData, spares, Reach.long, if_true, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append, foldPicks, Sized.numbers, Super.Hybrid.ExpertRules.data, Super.Hybrid.MambaRules.data, Mamba.data, Broad.data, List.map_cons, List.map_nil, foldKeys]
  simp only [List.mem_cons, String.reduceEq, List.not_mem_nil, or_self, false_imp_iff, implies_true, true_and, and_true, true_or, or_true, forall_const]
  refine ⟨⟨_, .inl rfl, rfl, rfl, fun _ _ => rfl⟩, ⟨_, .inr (.inl rfl), rfl, rfl, fun l _ => by cases l <;> rfl⟩, ⟨by split_ifs <;> simp, by split_ifs <;> simp⟩,
    ⟨_, .inr (.inr (.inr (.inl rfl))), rfl, rfl, ?_⟩, ⟨_, .inr (.inr (.inr (.inr (.inl rfl)))), rfl, rfl, ?_⟩, _, .inr (.inr (.inl rfl)), rfl, rfl, fun l _ => by cases l <;> rfl⟩
  all_goals intro l _; cases l <;> simp [Maps.Pick.datum, Mamba.truth]
theorem folds_covered {B : Batch} {P : Menu.Depth} {D l} (near : ¬P.far) (long : P.reach.long) : Maps.Covers foldKeys ((foldPicks B l).filter (foldKept P ·.name.key)) ((Menu.body (Menu.families D)).data B) := fun q m k => by
  have e : P.reach = .far := congrArg Reach.mk long
  have p : P.parted := by obtain ⟨_ | _ | _ | _⟩ := P <;> first | rfl | cases long
  suffices h : q ∈ _ ∧ foldKept P q.1.key from have ⟨x, a, b, c⟩ := folds_all (l := l) q h.1 k; ⟨x, List.mem_filter.2 ⟨a, b ▸ h.2⟩, b, c⟩
  rcases List.mem_append.1 m with m | m
  · change q ∈ @tileData P.reach (Menu.fold B) B at m; rw [e] at m
    exact ⟨List.mem_append_left _ m, (by simp [tileData, spares, Reach.long, foldKept]; rintro _ _ _ (⟨-, rfl, -⟩ | ⟨-, rfl, -⟩) <;> simp : ∀ q ∈ @tileData .far (Menu.fold B) B, foldKept P q.1.key) q m⟩
  obtain ⟨F, f, m⟩ := List.mem_flatMap.1 m
  obtain ⟨-, ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩⟩ | ⟨n, -⟩ := (Menu.mem_near (Bool.eq_false_iff.2 near)).1 f; rotate_right; · exact absurd p n
  · change q ∈ Sized.numbers at m; exact ⟨by simp [m], (by simp [Sized.numbers, foldKept] : ∀ q ∈ Sized.numbers, foldKept P q.1.key) q m⟩
  · change q ∈ Super.Hybrid.ExpertRules.data ++ Super.Hybrid.MambaRules.data B at m
    exact ⟨List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m)), (by
      simp only [List.forall_mem_append, Super.Hybrid.ExpertRules.data, Super.Hybrid.MambaRules.data, Mamba.data, foldKept, u]; simp : ∀ q ∈ Super.Hybrid.ExpertRules.data ++ Super.Hybrid.MambaRules.data B, foldKept P q.1.key) q m⟩
  · change q ∈ @Broad.data P.reach B at m; rw [e] at m; exact ⟨by simp [m], (by simp [Broad.data, foldKept, u] : ∀ q ∈ @Broad.data .far B, foldKept P q.1.key) q m⟩
theorem deals_covered {B : Batch} {P : Menu.Depth} {D} (h : Menu.reached D B) : Maps.Covers dealKeys (dealPicks B) ((Menu.laced D).data B) := by
  obtain ⟨x, rfl, -, -⟩ := Menu.reached.cells h; have f := (of_decide_eq_true h).1
  rw [Menu.laced_far f]
  obtain ⟨_ | _ | _ | _⟩ := P <;> cases f
  have k (N) : Maps.Covers dealKeys (dealPicks B) (@Reach.Deal.data N) := List.forall_mem_append.2 ⟨by simp [dealKeys, Reach.MambaRules.large], List.forall_mem_flatMap.2 fun _ _ => by simp [dealKeys, Reach.MambaRules.large]⟩
  have r {K : Menu.Parts} (o : K.own = false) (E : Data) : K.renamed E = E := (List.map_congr_left fun q _ => by simp [Menu.Parts.name, Menu.Parts.key, o]).trans (List.map_id _)
  refine fun q m => (?_ : Maps.Covers _ _ _) q (@Menu.dealt_data ⟨.far _ _⟩ _ _ _ m)
  show Maps.Covers _ _ ((@tileData .far (Menu.fold Reach.room) Reach.room ++ (Menu.Parts.renamed _ (Sized.numbers ++ _) ++ (Menu.Parts.renamed _ (Menu.Parts.renamed _ (Super.Hybrid.ExpertRules.data ++ ((_ ++ _) ++ _))) ++ ([] ++ [])))) ++ Reach.seating B)
  rw [r rfl, r rfl, r rfl]
  simp only [Maps.Covers, List.forall_mem_append] at k ⊢
  refine ⟨⟨?_, ⟨by simp [Sized.numbers, dealKeys, Reach.MambaRules.large], k _⟩, ⟨by simp [Super.Hybrid.ExpertRules.data, dealKeys, Reach.MambaRules.large],
    ⟨List.forall_mem_map.2 fun q m _ => ⟨q, List.mem_append_right _ (.tail _ m), rfl, rfl, fun _ _ => rfl⟩, fun q m c => absurd c (@Reach.MambaRules.small_keys (Reach.dealOf B) q m)⟩, k _⟩, nofun, nofun⟩,
    List.forall_mem_singleton.2 fun _ => ⟨_, List.mem_append_right _ (.head _), rfl, rfl, fun l _ => by cases l <;> rfl⟩⟩
  simp only [tileData, spares, Reach.long, if_true, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_append]
  exact ⟨fun _ => ⟨_, .head _, rfl, rfl, fun _ _ => rfl⟩, fun _ => ⟨_, .tail _ (.head _), rfl, rfl, fun l _ => by cases l <;> rfl⟩, by simp [dealKeys, Reach.MambaRules.large], by simp [dealKeys, Reach.MambaRules.large], by split_ifs <;> simp [dealKeys, Reach.MambaRules.large], by split_ifs <;> simp [dealKeys, Reach.MambaRules.large]⟩
theorem menu_covered (P : Menu.Depth) (D B q) (h : P.far → Menu.reached D B) : Maps.Covers (frameKeys P) (frameMaps P D B q) ((Menu.laced D).data B) := by
  simp only [frameKeys, frameMaps]; split; · exact deals_covered (h ‹_›)
  rw [(Menu.laced_near (B := B) (Bool.eq_false_iff.2 ‹_›)).1]; split; exacts [folds_covered ‹_› ‹_›, menu_apart (Bool.eq_false_iff.2 ‹_›)]
theorem deals_ends {B : Batch} {q} (S : Model) (k : S.spread = true ∧ S.owners = 8) : Maps.Covers dealKeys (dealPicks B) (S.at B q).data := by
  simp only [Maps.Covers, Model.data, Model.crossing, Model.held, Model.datum, Model.at, k, if_true, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.flatMap_cons, List.flatMap_nil, dealKeys, Reach.MambaRules.large]
  simp only [List.mem_cons, List.mem_append, String.reduceEq, List.not_mem_nil, or_self, false_imp_iff, implies_true, true_and, and_true, true_or, or_true, or_false, false_or, forall_const]
  have m {x} (h : x ∈ picks B []) : x ∈ dealPicks B := List.mem_append_left _ (List.mem_append_right _ h)
  exact ⟨⟨_, m (.head _), rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩, _, m (.tail _ (.head _)), rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩
theorem folds_ends {B : Batch} {P} (S : Model) (k : S.spread = false) (rows : S.rows = 32 * B.spans) : Maps.Covers foldKeys ((foldPicks B S.windows).filter (foldKept P ·.name.key)) S.data := by
  simp only [Maps.Covers, Model.data, Model.crossing, Model.held, Model.datum, k, rows, Bool.false_eq_true, if_false, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_flatMap, foldKeys]
  simp only [List.mem_cons, String.reduceEq, List.not_mem_nil, or_self, false_imp_iff, implies_true, true_and, and_true, true_or, or_true, forall_const]
  have m {x} (h : x ∈ _) (y : x.name.key = "ends/back") : x ∈ (foldPicks B S.windows).filter (foldKept P ·.name.key) := List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_append_right _ h), by simp [foldKept, y]⟩
  exact ⟨⟨⟨_, m (.head _) rfl, rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩, _, m (.tail _ (.head _)) rfl, rfl, rfl, fun l _ => by cases l <;> simp [Maps.Pick.datum]⟩,
    fun n m => ⟨_, List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map_of_mem m), by simp [foldKept]⟩, rfl, rfl, fun _ _ => rfl⟩⟩
theorem covers {B : Batch} {q} (h : U.suits B) : ∀ S ∈ U.models three, Maps.Covers (U.large B) (U.maps B q) (S.at B q).branch.data := by
  cases U
  case ten S =>
    refine List.forall_mem_singleton.2 ?_; simp only [large, maps]
    split <;> refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨by simp [tileKeys], List.forall_mem_append.2 ⟨by first | exact tiles_covered ‹_› | exact tiles_apart, List.forall_mem_flatMap.2 fun i _ => ?_⟩⟩, by first | exact ends_covered _ rfl rfl | exact windows_ends _ rfl rfl⟩
    all_goals
      simp only [Ten.data]; split; · simp [Ten.listed, tileKeys]
      cases (S.block i).router <;> simp [Ten.listed, Ten.Half.data, tileKeys]
  case menu P D =>
    suffices k : Maps.Covers (frameKeys P) (frameMaps P D B q) _ from List.forall_mem_singleton.2 fun x m c => have c := List.mem_filter.1 c; let ⟨u, a, b, e⟩ := k x m c.1; ⟨u, List.mem_filter.2 ⟨a, b ▸ c.2⟩, b, e⟩
    refine List.forall_mem_append.2 ⟨menu_covered P D B q (far_suits h), ?_⟩; simp only [frameKeys, frameMaps]; split; · exact deals_ends _ ⟨‹_›, rfl⟩
    split; exacts [folds_ends _ (Bool.eq_false_iff.2 ‹_›) rfl, windows_ends _ (Bool.eq_false_iff.2 ‹_›) rfl]
  case exact => simp [models, pick]
  case every => simp only [suits, Bool.and_eq_true, decide_eq_true_eq] at h; exact List.forall_mem_singleton.2 (covered _ ⟨rfl, rfl⟩ rfl h.2.2.2.1)
  all_goals first | (simp [models, pick]; done) | exact fun _ _ _ _ => nofun
theorem forced {B : Batch} {q} (h : U.suits B) (p : U.spread) (n : U.late B q = none) : (B.cards = 1 ∧ B.packed = false ∧ 48 < B.spans) ∧ ∀ S ∈ U.models three, S.spread ∧ (S.at B q).worked.body.ForcedOn B S.Lined := by
  cases U
  case menu P D =>
    have c := far_suits h p; obtain ⟨ok, a, b, -⟩ := (of_decide_eq_true c).2.1
    exact ⟨⟨a, b, by rcases ok with k | k | k | k <;> change B.spans / 256 = _ at k <;> omega⟩, List.forall_mem_singleton.2 ⟨p, by rw [Model.worked_eq (.inr rfl)]; exact (Menu.line_forced c).narrowed.on _⟩⟩
  all_goals cases p <;> cases n <;> simp only [suits, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2.2.1, List.forall_mem_singleton.2 ⟨rfl, by rw [Model.worked_eq (.inr rfl)]; exact (Every.forced h.1.1).on _⟩⟩
/-- A spread class has no more rows than its chunks. -/
theorem spread_bears {B : Batch} {q} (h : U.suits B) (p : U.spread) : ∀ S ∈ U.models three, (S.at B q).framed → 32 * B.spans ≤ 2 ^ 17 := by
  cases U
  case menu P D => obtain ⟨ok, -, -, a, -⟩ := (of_decide_eq_true (far_suits h p)).2.1; exact fun _ _ _ => by rcases ok with k | k | k | k <;> change B.spans / 256 = _ at k <;> omega
  all_goals first | (cases p; done) | exact List.forall_mem_singleton.2 nofun | exact fun _ => nofun
theorem gauged {B : Batch} {q} (h : B.broad) (ok : U.ok B) : ∀ S ∈ U.models three, S.gauged → (S.at B q).bears (32 * B.longest) := fun S m _ => by
  have l := ok_long ok; split at l; swap; · exact .inl (by omega)
  have f : S.framed = false ∨ S.lasts := by rename_i y; revert S; cases U <;> first | (cases y; done) | (cases ok; done) | exact List.forall_mem_singleton.2 fun _ => .inl rfl | exact List.forall_mem_singleton.2 fun _ => .inr y | exact fun _ => nofun
  have := h.2.2.2.2; have c := Nat.le_pow_clog one_lt_two (32 * B.spans)
  refine .inr (.inr ⟨f, by omega, ?_⟩); show _ ≤ 2 ^ (82 + _ + _); rw [l, pow_add, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)) c
theorem maps_data {B z} (h : U.suits B) : ∀ q ∈ U.maps B z, q.name.kind = .data := by
  have t {l} : ∀ q ∈ (if 32 < B.longest then tilePicks B l else windowPicks B l), q.name.kind = .data := by split <;> simp [tilePicks, windowPicks, or_imp, forall_and]
  cases U; exact t; exact t
  case hybrid => exact t
  case menu => refine fun q m => (?_ : ∀ q ∈ frameMaps .., q.name.kind = .data) q (List.mem_of_mem_filter m); simp only [frameMaps]; split_ifs <;> simp [foldPicks, windowPicks, dealPicks, picks, Reach.MambaRules.picks, or_imp, forall_and]
  all_goals first | (simp only [suits, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2.2.2.2) | exact Far.Whole.maps_data _ _ | nofun
theorem whole_covers {B q W} (h : U.whole B q = some W) : U.leans ∧ Maps.Covers (U.large B) (U.maps B q) W.late.data := by
  cases U <;> cases h; refine ⟨rfl, ?_⟩; simp only [large, maps]; split; swap
  · exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨tiles_apart, by simp [Bf16.rotation]⟩, windows_ends _ rfl rfl⟩
  exact List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨tiles_covered ‹_›, by simp [Bf16.rotation, tileKeys]⟩, ends_covered _ rfl rfl⟩
theorem blend_covers {B q X} (h : U.blend B q = some X) : U.leans ∧ Maps.Covers (U.large B) (U.maps B q) X.late.data := by
  cases U <;> cases h; refine ⟨rfl, ?_⟩; simp only [large, maps]; rename_i Z S _ _ _
  have k {l} : Maps.Covers ("ends/window" :: tileKeys) l (Bf16.rotation ++ (S.plan Z).parts.flatMap (·.data B)) := by
    simp [Maps.Covers, Bf16.rotation, tileKeys, Bf16.Mix.Sizes.plan, Bf16.Mix.Scan.part, Bf16.Mix.Experts.part, Bf16.Mix.Scan.data, Bf16.Mix.Experts.data, or_imp, forall_and, -Prod.forall]
  replace k {l} := List.forall_mem_append.1 (@k l)
  split; swap
  · exact List.forall_mem_append.2 ⟨fun x m => List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨tiles_apart, fun x a b => k.1 x a (by simp_all)⟩, fun x a b => k.2 x a (by simp_all)⟩ x (Bf16.Mix.Sizes.laid_data m), windows_ends _ rfl rfl⟩
  exact List.forall_mem_append.2 ⟨fun x m => List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨tiles_covered ‹_›, fun x a b => k.1 x a (.tail _ b)⟩, fun x a b => k.2 x a (.tail _ b)⟩ x (Bf16.Mix.Sizes.laid_data m), ends_covered _ rfl rfl⟩
theorem leans_of {B q} : (U.spread → U.leans) ∧ ((U.late B q).isSome → U.leans) := by cases U <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | exact ⟨spread_long, by simp [late, whole, distant, blend]⟩ | exact ⟨id, nofun⟩
end Lineup
instance (S : Model) : Decidable S.shares := by unfold Model.shares Batch.broad; infer_instance
end KL.Ends
