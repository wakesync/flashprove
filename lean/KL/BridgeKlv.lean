-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeKlv.lean: the debts of the system that the texts name, for each line-up. -/
import KL.ActOk
import KL.Klv
import KL.TenWhy
import KL.BridgeLateOk
import KL.BridgeLateFind
import KL.ModelGuard
import KL.BridgeGuard
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv

def own : Klv.Datum → Datum | .dense l => .dense l | .pick l => .pick l | .digit a low width => .digit a low width
def listed (D : Klv.Data) : List (ℕ × Datum) := D.map fun q => (q.1, own q.2)
theorem pub_leaves (D : Klv.Data) (part : KL.Part) : Even.Pub (D.leaves part) (publicOf part (listed D)) := forall_foldl _ (by simp [Even.Pub]) fun P q _ c i f h => by
  rw [Std.HashMap.getElem?_insert] at h
  split_ifs at h with k
  swap; · exact c i f h
  cases h; rw [eq_of_beq k]; funext l
  have : (listed D).lookup i = (D.lookup i).map own := by
    clear * -; unfold listed; induction D with
    | nil => rfl
    | cons x D ih => rw [List.map_cons, List.lookup_cons, List.lookup_cons]; split <;> simp_all
  simp only [this, Data.leaves, Data.rep, Act.seen]
  rcases D.lookup i with _ | a | a | _ <;> (try simp only [Word.digits_val]) <;> simp only [Run.Rep.val, Run.inB_iff, Datum.shown, Datum.val, own, Option.map, Option.getD] <;> split_ifs <;> simp [Act.toZ0, Act.toZ1]
  cases a[flat _ l]? <;> simp [Act.toZ0, Word.toZ_int]
/-- The layout, and the functions that read it. -/
structure Setup extends Layout where
  lineup : Lineup
def Setup.models (L : Setup) : List Model := L.lineup.models (L.laid.length == 3)
def Setup.members (L : Setup) := L.lineup.members (L.laid.length == 3)
variable (T : Papers) (L : Setup)
def files : Files := ⟨T.pair, publicOf T.model.part (listed T.model.data), publicOf T.part (listed T.data), publicOf T.guard.part (listed T.guard.data), L.toLayout, T.describe, T.model.frame, T.guard.frame, []⟩
def meaning (L : Layout) (bs : List Branch) (Shaped : (List ℕ → ZMod HashCore.F128.p128) → Prop) : Meaning := ⟨Whole L bs, Shaped, claim L bs, IsRight L bs⟩
def pairAt (B : Batch) : List Player := L.members B T.terms.toManner
/-- The spans of the longest request. -/
def reach : ℕ := if L.lineup.spread ∨ L.lineup.lengthy ∧ T.spans ≤ 1 then T.terms.rows / 32 else if 64 < T.spans ∧ L.lineup.lengthy then T.spans else 32
theorem reach_short (h : ¬L.lineup.lengthy) : reach T L = 32 := by rw [reach, if_neg fun k => h (k.elim Lineup.spread_long And.left), if_neg (h ·.2)]
abbrev unshared : Batch := ⟨L.lineup.cards, T.slots / L.lineup.cards, reach T L, false⟩
/-- **The branches**, on eight cards and the rows of the longest request, or on all rows of a spread request. -/
def pair : List Player := pairAt T L (unshared T L)
/-- The safeguard's rows have small entries and a question in the vocabulary, and so has each branch's reading of them. -/
def guardingAt (all : List Model) (length : ℕ × ℕ) : Guarding := let raw := all.head?.elim {} (·.rawRules length.1 (all.foldl (max · ·.channels) 0) length.2)
  ⟨[], raw, (all[·]?.elim {} (·.shapeRules)), raw.Passes [], fun d w => ∀ S ∈ all[d]?, S.Shaped w⟩
/-- The length of a card's raw rows, by the layout. -/
def rawLength (laid : List (List Entry)) : ℕ := ((laid.headD []).find? (·.n.key = "safeguard/word_rows")).elim 1 fun x => volume (tops (x.groups.getD 1 []))
/-- And of its rows of steps together. -/
def rawSizes (laid : List (List Entry)) : ℕ × ℕ := (rawLength laid, ((laid.headD []).find? (·.n.key = "safeguard/step_rows")).elim (rawLength laid) fun x => volume (tops (x.groups.getD 1 [])))
def guarding : Guarding := guardingAt ((pairAt T L oneSlot).map (·.ends)) (rawSizes (L.only .guard))
def guards : (List ℕ → ZMod HashCore.F128.p128) → Prop := Guards L.toLayout (guarding T L) 3
def pairMeaning : Meaning := meaning L.toLayout ((pair T L).map (·.branch)) (guards T L)
def namings (B : Batch) : List Naming := (pairAt T L B).zipWith (·.ends.naming ·) (L.lineup.namings (L.laid.length == 3) B)
/-- A batch with a layout or with spread requests goes without the large maps, which are bound like the layout's. -/
def kept (B : Batch) (b : Branch) : Branch := if B.packed ∨ L.lineup.leans then Maps.lean (L.lineup.large B) b else b
def keptLate (B : Batch) (b : Late) : Late := { b with data := (kept L B b.toBranch).data }
theorem kept_late {B B' q W} (k : L.lineup.late B q = some W) : kept L B' W.1.branch = plainly (keptLate L B' W.2) := by
  rw [show W.1.branch = plainly W.2 by rcases Lineup.late_cases k with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl]; unfold kept keptLate kept; split <;> rfl
/-- Untrusted: hints from the files of names. -/
def hintsAt (B : Batch) (once batch : List Named) : (Given × Hints) × Given × Hints := let bs := (namings T L B).zip ((pairAt T L B).map (kept L B ·.branch))
  let a : Given := ⟨T.model.part, listed T.model.data, once⟩; let b : Given := ⟨T.part, listed T.data, batch⟩
  ((a, (hints a [] (bs.map fun (N, b) => (N, b.onceData, [], b.once, b.rules))).1.shared a [] (bs.map fun b => ([], b.2.once))), b, let h := (hints b T.terms.keys (bs.map fun (N, b) => (N, b.data, b.tabs, b.rules, b.once))).1
    if 64 < B.spans ∧ B.packed then h else h.shared b T.terms.keys (bs.map fun b => (b.2.tabs, b.2.rules)))
def rawNaming (N : Naming) (length : ℕ × ℕ) (question : ℕ) : Naming := { N with axes := [(⟨length.1 - 1, 66⟩, "guard_place guard_word"), (⟨length.2 - 1, 66⟩, "step_row guard_place guard_word"), (⟨question - 1, 65⟩, "token"), (Model.limb 3, "limb*")] ++ N.axes }
/-- Untrusted: the safeguard's names stand among those of the one-time program, from branch 100 on. -/
def guardGiven (once : List Named) : Given := ⟨T.guard.part, listed T.guard.data, once.filterMap fun x => if 100 ≤ x.branch then some { x with branch := 0 } else none⟩
def pairGuard (once : List Named) (d : ℕ) : Hints := let g := guarding T L
  rawHints (guardGiven T once) T.pair.modulus ((L.safeguard d).laid.headD []) (rawNaming ((namings T L oneSlot).getD d {}) (rawSizes (L.only .guard)) T.terms.question) [] (g.raw ++ g.each d) {}
def lengthsIn (l : List Laid) : ℕ × ℕ := let size (key : String) := (l.find? (·.name = key)).map fun x => volume (tops (x.axes.map (·.2))) / 8
  let length := (size "safeguard/word_rows").getD 1; (length, (size "safeguard/step_rows").getD length)
/-- Untrusted: the layout from the planner's texts. -/
def laidAt (U : Lineup) (l : List Laid) : Setup := let length := lengthsIn l
  let size (name axis : String) := (l.find? (·.name = name)).bind (·.axes.lookup axis) |>.map (·.top)
  let q : Manner := { question := 23, test := { patterns := (size "safeguard/steps" "pattern").elim 2 (· + 1), more := .replicate ((size "safeguard/words" "probe").getD 0) ⟨0, 1, 0, false⟩ } }
  let three := l.any (·.branch = 2); let V := if U.spread then U.framed.core else U; let all := V.members three oneSlot q; let raw : Rules := { within := (guardingAt (all.map (·.ends)) length).raw.within.map fun q => ({ q.1 with kind := .guard }, q.2) }
  let L := named l (all.zipWith (fun S N => let N := rawNaming (S.ends.naming { N with axes := N.axes ++ if U.apart then [(Llama.hA, "home own*")] else [] }) length 23; match V.late oneSlot q with
    | none => (N, [S.branch.once, S.branch.rules, raw]) | some (_, b) => (lateNaming N b, [(mentions b).1, if U.spread then b.rules else (mentions b).2.1, raw])) (V.namings three oneSlot))
  ⟨{ L with laid := L.laid.modifyHead (· ++ (l.filter (·.kind = "sample")).map fun x => ⟨⟨.data, 0, x.name⟩, [], []⟩) }, U⟩
open Parse in
instance : Text Llama.Dial := ⟨fun s => match Parse.word s with | .ok k s' => if k = Parse.keyOf "cells" then (do pure ⟨some (← Text.get)⟩ : P Llama.Dial) s' else .ok .plain s | .error .. => .ok .plain s, (·.cells.elim "" ("cells " ++ put ·))⟩
/-- What stands behind this word, if it comes. -/
def behind {α : Type} [Parse.Text α] (key : String) (x : α) : Parse.P α := fun s => match Parse.word s with | .ok k s' => if k = Parse.keyOf key then Parse.Text.get s' else .ok x s | .error .. => .ok x s
open Parse in
instance : Text Menu.Depth := ⟨fun s => match Parse.word s with
  | .ok k s' => if k = Parse.keyOf "made" ∨ k = Parse.keyOf "far" then (do
      let n : P ℕ := Text.get; let z : Menu.Host := ⟨← n, (← n) = 1, (← n) = 1, (← n) = 1, ← n, ← n, ← n, ← n, ← behind "kinds" [], ← behind "budgets" []⟩; let lines ← behind "lines" ""
      pure ⟨if k = Parse.keyOf "far" then .far z lines else .made z lines⟩ : P Menu.Depth) s' else .ok ⟨.plain⟩ s
  | .error .. => .ok ⟨.plain⟩ s, (·.word)⟩
open Parse in
instance : Text Ten.Chunked := ⟨do let S : Ten.Settings ← Text.get; if h : S.longer.isSome then pure ⟨S, h⟩ else fault "settings for chunks" 0, (put ·.1)⟩
open Parse in
instance : Text Bf16.Frame := ⟨do pure ⟨← Text.get, ← Text.get, ← Text.get, ← Text.get, ← Text.get, ← Text.get, ← Text.get, false, [], [], [], [], [], [], (false, false, false)⟩,
  fun Z => " ".intercalate ([Z.layers, Z.width, Z.heads, Z.sources, Z.neurons, Z.experts, Z.turns].map put)⟩
open Parse in
text_of Far.Setting Bf16.Mix.Sizes Lineup
def _root_.KL.Ends.Lineup.reframed (f : Bf16.Frame → Bf16.Frame) : Lineup → Lineup | .exact Z b e n => .exact (f Z) b e n | .far Z b e n K => .far (f Z) b e n K | .hybrid Z S b e n => .hybrid (f Z) S b e n | U => U
open Parse in
/-- The words on a frame stand behind its line-up. -/
instance : Text Lineup := let after (key : String) (p : Lineup → P Lineup) (U : Lineup) : P Lineup := fun s => match Parse.word s with | .ok k s' => if k = Parse.keyOf key then p U s' else .ok U s | .error .. => .ok U s
  ⟨Lineup.getText >>= after "bound" (fun U => pure (U.reframed ({ · with bound := true }))) >>= after "turns" (fun U => do let l ← Text.get; pure (U.reframed ({ · with fixes := l }))) >>=
      after "strict" (fun U => do let a : ℕ ← Text.get; let b : ℕ ← Text.get; let c : ℕ ← Text.get; pure (U.reframed ({ · with strict := (a = 1, b = 1, c = 1) }))) >>=
      after "pins" (fun U => do let l ← Text.get; pure (U.reframed ({ · with pins := l }))) >>= after "alone" (fun U => do let l ← Text.get; pure (U.reframed ({ · with alone := l }))) >>= after "sees" (fun U => do let l ← Text.get; pure (U.reframed ({ · with far := l }))) >>=
      after "warm" (fun U => do let l ← Text.get; pure (U.reframed ({ · with warm := l }))) >>= after "kinds" fun U => do let l ← Text.get; pure (U.reframed ({ · with mix := l })),
    fun U => U.putText ++ match U with | .exact Z .. | .far Z .. | .hybrid Z .. => (if Z.bound then " bound" else "") ++ (if Z.fixes = [] then "" else " turns " ++ put Z.fixes) ++ (if Z.strict = (false, false, false) then "" else s!" strict {Z.groups.toNat} {Z.routers.toNat} {Z.narrow.toNat}") ++ String.join ([("pins", Z.pins), ("alone", Z.alone), ("sees", Z.far), ("warm", Z.warm), ("kinds", Z.mix)].map fun q : String × List ℕ => if q.2 = [] then "" else s!" {q.1} " ++ Parse.put q.2) | _ => ""⟩
/-- Untrusted: a layout's text begins with the line-up; a text without one reads as menu, and digest and rules must still fit. -/
def readSetup (a : ByteArray) : Lineup × List Laid := match (do pure (← Parse.Text.get, ← untilEnd []) : Parse.P _) { a } with | .ok x _ => x | .error .. => (.menu ⟨.plain⟩ .plain, readLaid a)
/-- The letter of four bits, in lower case. -/
def nibble (n : UInt8) : UInt8 := n + if 9 < n then 87 else 48
def hex (b : List UInt8) : List UInt8 := b.flatMap fun x : UInt8 => [nibble (x >>> 4), nibble (x &&& 15)]
def hexDigest (x : List UInt8) : List UInt8 := hex (Quick.Run.L (Hash.blake false x.toByteArray))
/-- The line-up's name, and the digest of its settings. -/
def Setup.title : String := L.lineup.name ++ " " ++ String.fromUTF8! (hexDigest L.lineup.bytes).toByteArray
instance : Coded Probe := .via (fun x => [x.pool, x.window, x.compared, x.biased.toNat]) fun ⟨_, _, _, a⟩ ⟨_, _, _, b⟩ => by cases a <;> cases b <;> simp
instance : Coded Probing := .via (fun x => ((⟨x.wider, x.window, x.compared, x.biased⟩ :: x.more : List Probe), x.clear, x.patterns, Nat.pair x.told (Nat.bit x.bare x.behind), x.bounds)) fun a b => by
  have k {a b c d} : Nat.bit a b = Nat.bit c d ↔ a = c ∧ b = d := by cases a <;> cases c <;> simp [Nat.bit] <;> omega
  cases a; cases b; simp +contextual [k]
def further (M : Manner) (spare : ℕ) : List ℕ := [M.question, spare, M.marked.toNat + 2 * M.pool, M.heats, M.members, M.start.elim 0 (· + 1)] ++ if M.strict ∨ M.anchored ∨ M.clamps ∨ M.prompted.isSome ∨ M.test ≠ {} then [M.strict.toNat, M.anchored.toNat + 2 * M.clamps.toNat] ++ (if M.test = {} then M.prompted.toList else M.prompted.elim 0 (· + 1) :: 0 :: (code M.test).map (·.toNat)) else []
theorem further_inj {a b c d} (h : further a b = further c d) : a = c ∧ b = d := by
  obtain ⟨x, y⟩ := List.append_inj h rfl; obtain ⟨_, m, _, _, _, s, t, u, v, w, o⟩ := a; obtain ⟨_, m', _, _, _, s', t', u', v', w', o'⟩ := c
  obtain rfl : w = w' := by
    have z := congrArg List.length y; replace y := congrArg (·.drop 4) y; clear x h
    by_cases a : w = {} <;> by_cases b : w' = {} <;> cases v <;> cases v' <;> simp [a, b] at y z ⊢ <;> first | (split at z <;> simp at z) | exact code_inj (List.map_injective_iff.2 (fun _ _ => UInt8.toNat_inj.1) y)
  obtain ⟨rfl, rfl, rfl, rfl⟩ : s = s' ∧ t = t' ∧ u = u' ∧ v = v' := by
    have z := congrArg List.length y; clear x h; by_cases a : w = {} <;> cases v <;> cases v' <;> cases s <;> cases t <;> cases u <;> cases s' <;> cases t' <;> cases u' <;> simp [a] at y z ⊢ <;> exact y
  cases m <;> cases m' <;> cases o <;> cases o' <;> simp at x ⊢ <;> omega
def asked (M : Manner) (spare : ℕ) : List UInt8 := if M ≠ { question := M.question } then 2 :: code (further M spare)
  else if spare ≠ 0 then 1 :: code (M.question, spare) else if M.question = 23 then [] else 0 :: code M.question
theorem asked_inj {a b c d} (h : asked a b = asked c d) : a = c ∧ b = d := by
  unfold asked at h; by_cases x : a = { question := a.question } <;> by_cases y : c = { question := c.question }
  · rw [if_neg (not_not.2 x), if_neg (not_not.2 y)] at h; rw [x, y]; generalize a.question = u, c.question = v at h ⊢; clear x y; split_ifs at h <;> simp_all <;> have := code_inj h <;> simp_all
  · rw [if_neg (not_not.2 x), if_pos y] at h; clear x y; split_ifs at h <;> simp at h
  · rw [if_pos x, if_neg (not_not.2 y)] at h; clear x y; split_ifs at h <;> simp at h
  rw [if_pos x, if_pos y] at h; exact further_inj (code_inj (List.cons.inj h).2)
/-- The sampler is part of the function. The two functions in bf16 read one frame. -/
def drawing (M : Manner) (U : Lineup) : List UInt8 := if M.heats = 0 ∧ M.members = 0 then U.framed.bytes else (if U matches .ten _ | .every .. then 99 else 98) :: (code (M.heats, M.members) ++ U.framed.bytes)
theorem drawing_inj {a b U V} (h : drawing a U = drawing b V) : U.framed.bytes = V.framed.bytes ∧ a.heats = b.heats ∧ a.members = b.members := by
  have no (U : Lineup) (l) (c : Bool) : U.bytes ≠ (if c then 99 else 98) :: l := by unfold Lineup.bytes; cases c <;> split <;> simp
  unfold drawing at h; by_cases x : a.heats = 0 ∧ a.members = 0 <;> by_cases y : b.heats = 0 ∧ b.members = 0 <;> [rw [if_pos x, if_pos y] at h; rw [if_pos x, if_neg y] at h; rw [if_neg x, if_pos y] at h; rw [if_neg x, if_neg y] at h]
  exacts [⟨h, by omega⟩, absurd h (no _ _ _), absurd h.symm (no _ _ _), (Coded.apart (List.cons.inj h).2).symm.imp_right Prod.mk.inj]
theorem drawing_framed {a b U V} (h : drawing a U = drawing b V) : U.framed.core = V.framed.core := Lineup.bytes_inj (drawing_inj h).1
theorem drawing_core {a b U V} (h : drawing a U = drawing b V) (far : U.afar = V.afar) : U.core = V.core := Lineup.core_of (drawing_framed h) far
def Setup.reading (guard : Bool) (C : Code) (rows tail branches : ℕ) (question : Manner) (spare : ℕ) : List UInt8 := L.bytes (if guard then .guard else .weight) C rows tail branches ++ if guard then asked question spare else drawing question L.lineup
/-- All that the reading of a commitment rests on. -/
def reading (guard : Bool) : List UInt8 := let h := if guard then T.guard else T.model; L.reading guard h.code h.rows h.tail T.model.part.rules.length T.terms.toManner T.index.spare
/-- Each frame ends in its digest, and only the menu's layout narrows the format. -/
def tied : Bool := (L.tidy.isEmpty ∨ L.lineup matches .menu ..) ∧ ∀ guard : Bool, let frame := (if guard then T.guard else T.model).frame; frame.drop (frame.length - 64) = hexDigest (reading T L guard)
theorem tied_eq {T T' L L'} (a : tied T L) (b : tied T' L') (guard : Bool) (h : (if guard then T.guard else T.model).frame = (if guard then T'.guard else T'.model).frame) :
    hexDigest (reading T L guard) = hexDigest (reading T' L' guard) := by
  simp only [tied, decide_eq_true_eq] at a b; rw [← a.2, ← b.2, h]
/-- Untrusted: the layout from two texts. -/
def laidBy (laid : ByteArray × ByteArray) : Setup := let a := readSetup laid.1; laidAt a.1 (a.2.filter (·.kind ∈ ["weight", "sample"]) ++ (readSetup laid.2).2.filter (·.kind = "guard"))
deriving instance DecidableEq for Terms
theorem _root_.KL.Door.spares_shut {d : Door} (h : ¬d.lets True) (P l) : d.spares P l = l := if_neg h
theorem _root_.KL.Door.spares_open {d : Door} (h : d.lets True) {P l} : d.spares P l = [] ↔ P := by simp [Door.spares_nil, h]
/-- **What a text owes in the stead of the bridge**: the laws hold, and the rules force the meaning. -/
def Debts (S : Guarded HashCore.F128.p128) : Prop := S.Settled ∧ S.Forces
def FlatDebts : Prop := Debts (T.guarded (pairMeaning T L))
theorem flatDebts_thin : FlatDebts T.thin L ↔ FlatDebts T L := Iff.rfl
def sideFaults (once : List Named) : List String := need (∀ S ∈ (pairAt T L oneSlot).map (·.ends), S.ok ∧ S.question ≠ 0) (fun _ => "the ends' sizes") ++ T.part.door.spares (T.guard.part.rules.length ≤ 1) (wholeFaults L.toLayout T.model.part.rules ++ guardFaults guide (files T L) (guarding T L) 3 (pairGuard T L once))
def Files.bare (X : Files) : Files := let P := { X.toPrograms with offline := fun _ => ⟨[], 0, 0, 0⟩, link := fun _ => ⟨[], 0, 0, 0⟩, online := fun _ => [] }; { X with toPrograms := P, guard := P }
theorem late_bare {G Z bs a b c} (X : Files) : lateFaults G X.bare Z bs a b c = lateFaults G X Z bs a b c := rfl
/-- The files' rules against the branches'. -/
def lineFaults (B : Batch) (X : Files) (once batch : List Named) : List String := match L.lineup.late B T.terms.toManner with
  | none => let h := hintsAt T L B once batch; faults guide X T.terms ((pairAt T L B).map (kept L B ·.branch)) h.1.2 h.2.2 {}
  | some W => let b := keptLate L B W.2; let h := lateHints X.modulus ⟨T.model.part, listed T.model.data, once⟩ ⟨T.part, listed T.data, batch⟩ T.terms.keys ((namings T L B).map (·, b))
    faults guide (X.lawful ordinary) T.terms [plainly b] h.1 h.2.1 {} ++ lateFaults guide X.bare T.terms [b] h.1 h.2.1 h.2.2.1
/-- A classifier goes by its spec (card 14). -/
def ruleFaults (B : Batch) (X : Files) (once batch : List Named) (Q : Prop) : List String := need (T.terms.prompted = none ∧ T.terms.test.told = 0) (fun _ => "further settings go by their spec") ++ T.part.door.spares (Q ∧ X.once.rules.length ≤ 1) (lineFaults T L B X once batch)
def sized (B : Batch) : Prop := L.lineup.suits B ∧ (∀ S ∈ pairAt T L B, S.ends.toTerms = T.terms ∧ 2 ^ S.ends.flags = T.verdicts ∧ if B.packed then S.ends.shares else S.ends.ok) ∧ ((∀ X ∈ L.lineup.whole B T.terms.toManner, X.ok) ∧ ∀ X ∈ L.lineup.blend B T.terms.toManner, X.toWhole.ok) ∧ (∀ X ∈ L.lineup.distant B T.terms.toManner, X.ok) ∧
  ∀ S ∈ pairAt T L B, ((S.ends.clamps → S.ends.ticks ≠ 0) ∧ S.ends.start.getD 0 < S.ends.vocabulary) ∧ (S.ends.strict → S.ends.heats = 0)
instance (B) : Decidable (sized T L B) := by unfold sized; infer_instance
def flatMaps : List Maps.Pick := if L.lineup.leans then L.lineup.maps (unshared T L) T.terms.toManner else []
def flatFiles : Files := { files T L with free := Maps.found T.part (listed T.data) (flatMaps T L) }
def flatSizes : List String := let X := flatFiles T L
  need (T.classes = 42 ∧ 0 < T.slots ∧ T.slots % L.lineup.cards = 0 ∧ (L.lineup.spread ∨ reach T L = 32 ∨ 64 ≤ reach T L ∧ reach T L ≤ 256) ∧ sized T L (unshared T L)) (fun _ => "sizes" ++ L.lineup.why (unshared T L) false) ++
    T.part.door.spares True (parAll (fun q => need ((X.free.lookup q.1.name).any (·.1 = q.2.2.1) ∧ q.1.lies T.part (listed T.data) q.2.2.1) fun _ => s!"no map {q.1.name.key} {q.1.name.layer}") ((flatMaps T L).zip X.free)).flatten
def pairFaults (once batch : List Named) : List String := flatSizes T L ++ ruleFaults T L (unshared T L) (flatFiles T L) once batch (FlatDebts T.thin L) ++ sideFaults T L once
theorem guarding_owes {all n} (ok : ∀ S ∈ all, S.ok ∧ S.question ≠ 0) : (guardingAt all n).Owes 3 :=
  ⟨fun W a b => ⟨W, a, rfl, b⟩, fun d _ W _ h S m => Model.shaped S (ok S (List.mem_of_getElem? m)).1 (by simpa only [guardingAt, Option.mem_def.1 m, Option.elim] using h),
    fun _ h => by cases all; exacts [.none fun _ _ _ _ _ => ⟨nofun, nofun, nofun⟩, Model.raw_fills _ h]⟩
/-- What the safeguard's rules read of a model. -/
def bare (S : Model) : Model := { S with atOnce := 0, spread := false, limits := {}, real := none, body := ⟨S.body.channel, S.body.inputs, S.body.probes, S.body.most, fun _ => True, 0, 0, 0, embedded, fun _ => embedded, fun _ _ => 0, fun _ => [], fun _ => [], fun _ => {}, [], {}⟩ }
theorem guarding_bare (l : List Model) (n) : guardingAt (l.map bare) n = guardingAt l n := by
  simp only [guardingAt, List.foldl_map, List.head?_map, List.getElem?_map]
  congr 1
  · cases l <;> rfl
  · funext d; cases l[d]? <;> rfl
  · cases l <;> rfl
  · funext d w; cases l[d]? <;> simp; rfl
theorem bare_every {S P n B q} : bare ((Model.ofEvery S P n).at B q) = bare ((Model.ofTen S).at B q) :=
  (show bare ((Model.ofEvery S P n).at B q) = bare ((Model.ofTen S (Every.body S P)).at B q) from rfl).trans (Lineup.alike (f := fun M _ => bare (Model.ofTen S M |>.at B q)) (n := 0) (n' := 0) rfl)
theorem bare_core {U U' : Lineup} (k : U.core = U'.core) {t B q} : (U.members t B q).map (bare ·.ends) = (U'.members t B q).map (bare ·.ends) := by
  rcases U with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> rcases U' with _ | _ | ⟨_, _, _, _, ⟨⟩⟩ | _ | ⟨⟨_, _⟩⟩ | _ <;> cases k; rotate_right; · rfl
  rotate_right 2
  · exact congrArg ([·]) bare_every
  · exact congrArg ([·]) (bare_every.trans bare_every.symm)
  rotate_left; · exact congrArg ([·]) bare_every.symm
  all_goals rfl
theorem guarding_core {U U' : Lineup} (k : U.core = U'.core) {t B q n} : guardingAt ((U.members t B q).map (·.ends)) n = guardingAt ((U'.members t B q).map (·.ends)) n := by
  rw [← guarding_bare, ← guarding_bare (List.map _ (U'.members ..)), List.map_map, List.map_map]; exact congrArg (guardingAt · n) (bare_core k)
theorem guarding_one {S S' : Model} {n} (h : (S.rawRules, S.shapeRules, S.channels, S.Shaped) = (S'.rawRules, S'.shapeRules, S'.channels, S'.Shaped)) : guardingAt [S] n = guardingAt [S'] n := by
  simp only [Prod.mk.injEq] at h; simp only [guardingAt, List.head?, List.foldl, Option.elim, h]; congr 1 <;> funext d <;> cases d <;> simp [h]
theorem guarding_framed {U U' : Lineup} (k : U.framed.core = U'.framed.core) {t n} {q : Manner} :
    guardingAt ((U.members t oneSlot q).map (·.ends)) n = guardingAt ((U'.members t oneSlot q).map (·.ends)) n := by
  by_cases a : U.afar = U'.afar; · exact guarding_core (Lineup.core_of k a)
  obtain ⟨_, _, _, _, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := Lineup.afar_not k a <;> exact guarding_one rfl
theorem prime_eq : ((HashCore.F128.p128 : ℕ) : ℤ) = prime := by decide +kernel
theorem model_mem {B S} (m : S ∈ L.models) : (S.at B T.terms.toManner).player ∈ pairAt T L B := List.mem_append_left _ (List.mem_map_of_mem m)
theorem rules_ok {B free once batch h Gr} {M : Modes HashCore.F128.p128} {E Q} (shut : ¬T.part.door.lets True) (c : ruleFaults T L B { files T L with free } once batch Q = []) (side : sideFaults T L once = [])
    (hb : ∀ m, Even.Pub (M.data m) (files T L).batchData ∧ Gives (M.data m) free (E m)) (plain : ∀ S ∈ L.models, Owes (kept L B (S.at B T.terms.toManner).branch) M E T.terms T.slots T.verdicts)
    (late : ∀ W ∈ L.lineup.late B T.terms.toManner, let b := keptLate L B W.2; OwesIf (fun V => ∀ q ∈ b.sets, q.Holds V.weights) (b.exact.Met b.longData) b.toBranch M E T.terms T.slots T.verdicts ∧ ∀ m, b.Lawful (E m)) :
    let bs := (pairAt T L B).map (kept L B ·.branch); let S : Guarded _ := { systemAt { files T L with free } h Gr (T.model.data.leaves T.model.part) (T.guard.data.leaves T.guard.part) M T.terms bs with Format := Whole L.toLayout bs, Shaped := guards T L }
    S.Settled ∧ S.Forces := by
  simp only [sideFaults, Door.spares_shut shut, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at side
  have g := guards_forced (Gr := { Gr with Format := guards T L }) (X := files T L) rfl prime_eq (pub_leaves _ _) (guarding_owes side.1) side.2.2
  replace c := (List.append_eq_nil_iff.1 c).2; rw [Door.spares_shut shut] at c; unfold lineFaults at c; split at c <;> rename_i k
  · exact soundWith c (pub_leaves _ _) hb (pub_leaves _ _) (by rw [pairAt, Setup.members, Lineup.plain_members k, List.map_map]; exact List.forall_mem_map.2 plain) (fun _ => And.left) (whole_forced side.2.1) g
  · rw [pairAt, Setup.members, (Lineup.late_members k).1, List.map_singleton, kept_late L k]; obtain ⟨c, c'⟩ := List.append_eq_nil_iff.1 c
    exact soundLate (bs := [_]) c (late_bare _ ▸ c') (pub_leaves _ _) hb (pub_leaves _ _) (List.forall_mem_singleton.2 (late _ k)) (fun _ => And.left) (whole_forced side.2.1) g
theorem whole_sized {B W} (z : sized T L B) (k : W ∈ L.lineup.whole B T.terms.toManner) : W.B = B ∧ W.ok ∧ W.ends.toTerms = T.terms ∧ 2 ^ W.ends.flags = T.verdicts :=
  have := z.2.1 W.player (by rw [pairAt, Setup.members, Lineup.whole_members k]; exact .head _)
  ⟨by unfold Lineup.whole at k; split at k <;> cases k <;> rfl, z.2.2.1.1 W k, this.1, this.2.1⟩
theorem blend_sized {B X} (z : sized T L B) (k : X ∈ L.lineup.blend B T.terms.toManner) : (X.B = B ∧ X.ok ∧ X.ends.toTerms = T.terms ∧ 2 ^ X.ends.flags = T.verdicts) ∧ X.toWhole.ok :=
  have := z.2.1 X.player (by rw [pairAt, Setup.members, (Lineup.blend_is k).2.2.2.1]; exact .head _)
  ⟨⟨(Lineup.blend_is (three := false) k).1, Lineup.blend_ok k z.1 (z.2.2.1.2 X k), this.1, this.2.1⟩, z.2.2.1.2 X k⟩
theorem distant_sized {B X} (z : sized T L B) (k : X ∈ L.lineup.distant B T.terms.toManner) : (X.requests = B.slots ∧ X.packed = B.packed ∧ L.lineup.spread ∧ B.cards = 1) ∧ X.ok ∧ X.ends.toTerms = T.terms ∧ 2 ^ X.ends.flags = T.verdicts ∧
    Maps.Covers (L.lineup.large B) (L.lineup.maps B T.terms.toManner) X.late.data := by
  have o := z.2.2.2.1 X k; have s := z.1
  have := z.2.1 X.player (by revert k; unfold pairAt Setup.members; cases L.lineup <;> rintro ⟨⟩ <;> exact .head _)
  revert k s; cases L.lineup <;> rintro ⟨⟩ s <;>
  exact ⟨⟨rfl, rfl, rfl, by simp [Lineup.suits] at s; exact s.1.2⟩, o, this.1, this.2.1, Far.Whole.covers o⟩
theorem kept_meaning (B l Sh) : meaning L.toLayout (List.map (kept L B <| Player.branch ·) l) Sh = meaning L.toLayout (l.map (·.branch)) Sh := by
  have k {α} (f : Branch → α) (h : ∀ b, f (kept L B b) = f b) (i : ℕ) (P : α → Prop) : (∃ b ∈ (l.map (kept L B ·.branch))[i]?, P (f b)) = ∃ b ∈ (l.map (·.branch))[i]?, P (f b) := by cases e : l[i]? <;> simp [e, h]
  have h {α} (f : Branch → α) (b) (h : ∀ D, f { b with data := D } = f b) : f (kept L B b) = f b := by unfold kept; split; exacts [h _, rfl]
  unfold meaning; congr 1
  exacts [funext fun w => congrArg (fun x => (x ∧ _) ∧ _) (k (·.Format) (h _ · fun _ => rfl) _ (· (L.at .weight w w))), funext₃ fun w p r => k (·.claim) (h _ · fun _ => rfl) _ (· (L.at .weight w w) p r),
    funext₂ fun w s => funext₃ fun p r v => k (·.IsRight) (h _ · fun _ => rfl) _ (· (L.at .weight w w) (L.at .guard w s) p r v)]
theorem flat_limited (z : L.lineup.suits (unshared T L)) (ok : L.lineup.spread = false → (unshared T L).broad) : ∀ S ∈ L.models, (S.at (unshared T L) T.terms.toManner).worked.Limited :=
  Lineup.limited _ (fun p => have p := p.resolve_right nofun; ⟨ok p, Lineup.suits_ok z (.inl p)⟩) fun _ => z
theorem flat_facts (c : flatSizes T L = []) : let B := unshared T L; let E := (flatMaps T L).map (·.datum)
    (B.cards * B.slots = T.slots ∧ sized T L B ∧ (L.lineup.spread = false → B.broad)) ∧ (¬T.part.door.lets True → Gives (T.data.leaves T.part) (flatFiles T L).free E) ∧
    ∀ S ∈ L.models, let S := S.at B T.terms.toManner; S.worked.body.ForcedOn B S.Lined ∧ S.branch.Forced T.terms T.slots T.verdicts ∧ ∀ W, Spec.Based ((kept L B S.branch).data ++ E) W → Spec.Based S.branch.data W := by
  simp only [flatSizes, List.append_eq_nil_iff, Door.spares_nil, need_nil, decide_eq_true_eq, parAll_eq, List.flatten_eq_nil_iff, List.forall_mem_map, Option.any_eq_true] at c
  obtain ⟨⟨-, a, b, r, z⟩, maps⟩ := c
  have n : L.lineup.cards * (T.slots / L.lineup.cards) = T.slots := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero b)
  have ok (s : L.lineup.spread = false) : (unshared T L).broad := by have := r.resolve_left (by simp [s]); simp [Batch.broad, Lineup.cards, s] at b ⊢; omega
  replace maps (shut : ¬T.part.door.lets True) q (m : q ∈ flatMaps T L) := (maps.resolve_left (shut ·.1)).2 (q, _) (by rw [flatFiles, Maps.found, ← List.map_id (flatMaps T L), List.map_map, List.zip_map']; exact List.mem_map_of_mem m)
  refine ⟨⟨n, z, ok⟩, fun shut => ⟨List.forall_mem_map.2 fun q m => let ⟨⟨x, u, w⟩, k⟩ := maps shut q m; ⟨Lineup.maps_data z.1 q (List.mem_ite_nil_right.1 m).2, x, u, Maps.Pick.gives (by decide) (pub_leaves _ _) (w ▸ k)⟩,
    List.forall_mem_map.2 fun q m => ⟨Maps.Pick.hot (pub_leaves _ _) (maps shut q m).2, nofun⟩⟩, fun S m => ?_⟩
  obtain ⟨x, y, o⟩ := z.2.1 _ (model_mem T L m)
  have all {f : (S.at (unshared T L) T.terms.toManner).worked.body.ForcedOn (unshared T L) S.Lined} (k) := (congr (congr (congrArg _ x) n) y).mp ((Lineup.agrees S m).forced o f k (flat_limited T L z.1 ok S m))
  cases s : L.lineup.spread
  · have f := ((Lineup.packs (q := T.terms.toManner) (ok s) (Lineup.suits_ok z.1 (.inl s)) S m).flat ((ok s).admits rfl) rfl).on S.Lined
    exact ⟨f, all (f := f) (show reach T L ≤ 32 ∨ 48 < reach T L by have := r.resolve_left (by simp [s]); omega), fun W D => by
      cases l : L.lineup.leans; · simpa [kept, flatMaps, l] using D
      exact List.append_nil (Branch.data _) ▸ (Lineup.covers z.1 S m).based (E := []) (by simp only [kept, flatMaps, l, or_true, if_true] at D; exact D)⟩
  have f := Lineup.forced (three := L.laid.length == 3) (q := T.terms.toManner) z.1 s (by by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n; simp [Setup.models, (Lineup.late_members n).2] at m)
  exact ⟨(f.2 S m).2, all (f := (f.2 S m).2) (.inr f.1.2.2), fun W D => List.append_nil (Branch.data _) ▸ (Lineup.covers z.1 S m).based (E := []) (by simp only [kept, flatMaps, (Lineup.leans_of (B := oneSlot) (q := 0)).1 s, or_true, if_true] at D; exact D)⟩
theorem flat_last (c : flatSizes T L = []) {S} (m : S ∈ L.models) : let S := S.at (unshared T L) T.terms.toManner; S.shut ≠ 0 → S.rows ≤ S.shut + 1 := fun z => by
  obtain ⟨⟨-, y, ok⟩, -⟩ := flat_facts T L c
  have e : (unshared T L).longest = reach T L := by
    cases s : L.lineup.spread; · exact (ok s).whole rfl
    exact (Batch.longest_flat rfl).trans (if_pos (Lineup.forced (three := L.laid.length == 3) (q := T.terms.toManner) y.1 s (by by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n; simp [Setup.models, (Lineup.late_members n).2] at m)).1.2.2)
  simp only [Model.at, e] at z ⊢; split_ifs at z ⊢ <;> omega
theorem pair_parts {once batch} (c : pairFaults T L once batch = []) : flatSizes T L = [] ∧ ruleFaults T L (unshared T L) (flatFiles T L) once batch (FlatDebts T.thin L) = [] ∧ sideFaults T L once = [] := by
  simpa only [pairFaults, List.append_eq_nil_iff, and_assoc] using c
theorem pair_owes (c : flatSizes T L = []) {x y} : ∀ S ∈ L.models, Owes (p := HashCore.F128.p128) (kept L (unshared T L) (S.at (unshared T L) T.terms.toManner).branch) ⟨Unit, x, y, fun _ => (·.own T.terms)⟩
    (fun _ => (flatMaps T L).map (·.datum)) T.terms T.slots T.verdicts := fun S m => by
  obtain ⟨-, h, all⟩ := (flat_facts T L c).2.2 S m
  revert all; unfold kept; split <;> exact fun all => ⟨h.format, fun _ t k W W' e o D D' => h.one t k W W' e o (all _ D) (all _ D'), fun _ W i p r k u w D => h.claim W i p r k u w (all _ D),
    fun _ W W' i p r x k y u w w' s D D' => h.right W W' i p r x k y u w w' s (all _ D) (all _ D')⟩
theorem whole_flat {W} (k : W ∈ L.lineup.whole (unshared T L) T.terms.toManner) (V) (D : Spec.Based ((keptLate L (unshared T L) W.late).data ++ (flatMaps T L).map (·.datum)) V) : Spec.Based W.late.data V :=
  List.append_nil W.late.data ▸ (Lineup.whole_covers k).2.based (b := W.late.toBranch) (E := []) (by simpa [keptLate, kept, flatMaps, (Lineup.whole_covers k).1] using D)
theorem blend_flat {X} (k : X ∈ L.lineup.blend (unshared T L) T.terms.toManner) (V) (D : Spec.Based ((keptLate L (unshared T L) X.late).data ++ (flatMaps T L).map (·.datum)) V) : Spec.Based X.late.data V :=
  List.append_nil X.late.data ▸ (Lineup.blend_covers k).2.based (b := X.late.toBranch) (E := []) (by simpa [keptLate, kept, flatMaps, (Lineup.blend_covers k).1] using D)
theorem late_owes (c : flatSizes T L = []) {x y} : ∀ W ∈ L.lineup.late (unshared T L) T.terms.toManner, let b := keptLate L (unshared T L) W.2; let E := (flatMaps T L).map (·.datum)
    OwesIf (p := HashCore.F128.p128) (fun V => ∀ q ∈ b.sets, q.Holds V.weights) (b.exact.Met b.longData) b.toBranch ⟨Unit, x, y, fun _ => (·.own T.terms)⟩ (fun _ => E) T.terms T.slots T.verdicts ∧ ∀ _ : Unit, b.Lawful E := fun W k => by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts T L c
  rcases Lineup.late_cases k with ⟨W, j, rfl⟩ | ⟨X, j, rfl⟩ | ⟨X, j, rfl⟩ <;> replace k := j
  rotate_right
  · obtain ⟨⟨e, o, x, y⟩, -⟩ := blend_sized T L z k
    have h := Bf16.Mix.Whole.forced o (e ▸ rfl); rw [x, y, show X.B.cards * X.B.slots = T.slots by rw [e]; exact n] at h
    have all := blend_flat T L k
    exact ⟨⟨h.format, fun _ t k => Bf16.Mix.Whole.tabs_one o t k, fun _ W i p r k u w D => h.claim W i p r k u w (all _ D),
      fun _ W W' i p r x k y u w w' s D D' => h.right W W' i p r x k y u w w' s (all _ D) (all _ D')⟩, fun _ => ⟨h.sets, fun t m => (h.single t m).on, nofun⟩⟩
  · obtain ⟨e, o, x, y⟩ := whole_sized T L z k
    have h := Bf16.Whole.late_forced o (e ▸ rfl); rw [x, y, show W.B.cards * W.B.slots = T.slots by rw [e]; exact n] at h
    have all := whole_flat T L k
    exact ⟨⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t k => Bf16.Whole.late_tabs t k _, fun _ W i p r k u w D => h.1.1 W i p r k u w (all _ D),
      fun _ W W' i p r x k y u w w' s D D' => h.1.2 W W' i p r x k y u w w' s (all _ D) (all _ D')⟩, fun _ => ⟨fun _ => And.left, h.2.1 _ all, nofun⟩⟩
  obtain ⟨⟨r, p, s, c⟩, o, x, y, all⟩ := distant_sized T L z k
  have h := And.intro (And.intro (Far.Whole.forced o p).claim (Far.Whole.forced o p).right) (Far.Whole.lawful o p); rw [x, y, show X.requests = T.slots by rw [r, ← n, c, one_mul]] at h
  have all W (D : Spec.Based ((keptLate L (unshared T L) X.late).data ++ (flatMaps T L).map (·.datum)) W) : Spec.Based X.late.data W :=
    List.append_nil X.late.data ▸ all.based (b := X.late.toBranch) (E := []) (by simpa [keptLate, kept, flatMaps, (Lineup.leans_of (B := oneSlot) (q := 0)).1 s] using D)
  exact ⟨⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t k => Far.Whole.tabs_one t k, fun _ W i p r k u w D => h.1.1 W i p r k u w (all _ D),
    fun _ W W' i p r x k y u w w' s D D' => h.1.2 W W' i p r x k y u w w' s (all _ D) (all _ D')⟩, fun _ => ⟨fun _ => And.left, h.2 _ all⟩⟩
theorem pair_debts {once batch} (c : pairFaults T L once batch = []) : (T.guarded (pairMeaning T L)).Settled ∧ (T.guarded (pairMeaning T L)).Forces := by
  obtain ⟨c, a, b⟩ := pair_parts T L c
  by_cases shut : T.part.door.lets True; · exact (flatDebts_thin T L).1 ((Door.spares_open shut).1 (List.append_eq_nil_iff.1 a).2).1
  rw [pairMeaning, ← kept_meaning L (unshared T L)]
  exact rules_ok T L (h := (T.guarded (pairMeaning T L)).prime) (Gr := (T.guarded (pairMeaning T L)).toGround) (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩)
    shut a b (fun _ => ⟨pub_leaves _ _, (flat_facts T L c).2.1 shut⟩) (pair_owes T L c) (late_owes T L c)
end KL.Bridge
