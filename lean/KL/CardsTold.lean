-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsTold.lean: card 14. A safeguard with public rows and numbers, some bits shown and a policy (spec/ENDS.md, section 10). -/
import KL.CardsSaysAll
import KL.SaysFacts
import KL.SaysToldFar
import KL.SaysFixWords
import KL.SaysFiled
import KL.KlvKept
import KL.ClassWorked
import KL.CcWritten
import KL.BridgeOnto
namespace KL.Says
open KL.Klv KL.Bridge KL.Ends Spec _root_.KL.Even
open StatementLanguage hiding Model Meaning Term
/-- The text's detectors but for the last, with their places among the bits; the public expressions, by their patterns' numbers, with the files of tokens and steps. -/
structure Further extends Facts, Telling where
  names : List (String × ℕ)
  fixes : Fix.Fixes
  expressions : List (ℕ × Regex × Bool)
  (tokens : String) (steps : Filed)
  /-- The number of the last bit: a classifier's is the one below. -/
  top : ℕ := 7
  classes : Bool := false
  /-- Clients may be handed their own bits. -/
  tells : Bool := false
namespace Further
variable (X : Further) (E : Model)
def rows (j : ℕ) : List ℕ := ((X.reads.getD j none).map (·.map (min · (E.body.probes - 1)))).getD (List.range E.body.probes)
def probe (j : ℕ) : LinearProbe := { probeOf E j with reads := (X.rows E j).map (tap (E.body.probes - 1)), threshold := X.thresholds.getD j none, count := (probeOf E j).count.or (X.counts.getD j none) }
def atBit (b : ℕ) : Detector := if b < E.many then .probe (X.probe E b) else (detector E b).2
def every : Safeguards := { question := some ⟨E.question, X.first⟩, detectors := (List.range E.flags).map fun b => ((detector E b).1, X.atBit E b) }
abbrev behind (k : ℕ) : Prop := X.top = E.flags ∧ k = E.flags - 1
def all : List (String × ℕ) := X.names ++ [(X.last, X.top)]
def place (x : String) : ℕ := min ((X.all.lookup x).getD X.top) X.top
def classifier : Detector := .classifier none (E.prompted.getD 0) E.expects none
def kind (k : ℕ) : Detector := if X.behind E k then classifier E else X.atBit E (min k (E.flags - 1))
def spell : Detector → Detector | .pattern (.tokenTable p 64) side => .pattern ((X.expressions.lookup p).elim (.tokenTable p 64) fun x => .regex x.1 x.2) side | x => x
def low : Prop := (X.all.map (·.1) = usual → X.all = usual.zipIdx ∧ X.classes = false) ∧ ∀ q ∈ X.all, q.2 ≤ X.top
instance : Decidable X.low := by unfold low; infer_instance
def asked : Bool := X.all.any fun q => q.2 = E.many ∨ q.2 = E.many + 1 ∧ ¬E.test.bare ∨ q.2 < E.many ∧ (E.probeAt q.2).pool = 0 ∨ X.behind E q.2
def guards : Safeguards := { question := if X.asked E then (X.every E).question else none, detectors := X.all.map fun q => (q.1, X.spell (X.kind E q.2)), tokenBytes := if X.expressions = [] then none else some (.ofList ((digest X.tokens.toUTF8.toList).map (·.toChar))) }
/-- Bits have names of their own, which aren't those of flags. -/
def outer : Prop := (X.all.map (·.1)).Nodup ∧ ∀ x ∈ X.all.map (·.1), Policy.named X.flags x = .bit x
instance : Decidable X.outer := by unfold outer; infer_instance
/-- By the bits' numbers. -/
def byBit (g : Tensors) : SafeguardNumbers (ℕ → ℤ) ℚ :=
  { guardNumbers E g with detector k := { (guardNumbers E g).detector k with rows := (X.rows E k).map (g 0 "safeguard/words" [·, E.channels * k + ·]), prompt := fun j => (E.number g (3 + E.question + j)).toNat }
                          bytes := ((bytesOf X.tokens E.vocabulary).getD · none), skipsStartToken := E.start.isSome }
def numbers (g : Tensors) : SafeguardNumbers (ℕ → ℤ) ℚ := { X.byBit E g with detector i := (X.byBit E g).detector (min (X.all.getD i ("", X.top)).2 (E.flags - 1)) }
def pattern : Text := safeguardsNode (.optional Question.toTerm (X.guards E).question) (.list (X.all.map fun q => detectorNode (.text q.1) (if q.2 < E.many ∧ X.reads.getD q.2 none = none then anywhere (X.probe E q.2)
  else (X.spell (X.kind E q.2)).toTerm))) (.optional .text (X.guards E).tokenBytes)
def table (p q t : ℕ) : ℕ := let x := X.steps.worth (X.steps.step E p q t); (x % 128).toNat + if x < 0 then 128 else 0
def spelt : Bool := let a := bytesOf X.tokens E.vocabulary; X.expressions.all fun x => Rule.AllHold x.2.1.rules ∧ (x.1 ∈ X.steps.shown ∧ written a = X.tokens) ∧ spells x.2.1 (X.table E x.1) (symbolsOf (a.getD · none) x.2.2) (if x.2.2 then 255 else 256) E.vocabulary E.start
/-- **What a verdict says**: the learned bits and flags in the order of the text, with the policy's ahead of the last. -/
def Learns (S : Statement) (G : Safeguards) (m : Meant) (N : SafeguardNumbers (ℕ → ℤ) ℚ) (r : Request) (verdict : ℕ) : Prop :=
  ∃ bits ∈ G.bits m N (r.text.take r.promptLength) (r.text.drop r.promptLength) r.piece, ∃ names last, (.bitsOf (names ++ [last]) ∈ S.bitsShown ∨ .bits ∈ S.bitsShown ∧ names ++ [last] = G.names) ∧
    verdict = number ((names.map (Policy.named S.flags) ++ S.policy.toList ++ [Policy.bit last]).map (Policy.at · bits))
variable (T : Papers) (L : Setup) (once batch : List Bridge.Named)
/-- No text fixes weights (KL/SaysFixWords). -/
def fixesAt (d : ℕ) : Fix.Fixes := if d = 0 then X.fixes else {}
def statement (text : String) : Statement := let S := stated T L text
  { S with safeguards := (pair T L).head?.elim .any (X.pattern ·.ends), policy := X.policy, flags := X.flags
           clientLearns := learnt T L ++ (if X.tells then [.ownBits] else []), bitsShown := (if X.shown = X.names.map (·.1) then .bits else .bitsOf (X.shown ++ [X.last])) :: X.policy.toList.map (fun _ => .policyBit) ++ S.bitsShown.tail }

/-! ## The rules -/
/-- Each branch with the raw rows. -/
def widened : Layout := { L.toLayout with laid := L.laid.map (· ++ (L.laid.headD []).filter (·.n = ⟨.guard, 0, "safeguard/word_rows"⟩)) }
/-- Untrusted. -/
def cut : Facts.Cut := let n := ((L.laid.headD []).find? (·.n.key = "safeguard/word_rows")).elim 1 fun x => ((x.groups.getD 1 []).getLastD ⟨0, 0⟩).top + 1
  ⟨rawLength (L.only .guard) / n, n, ((pairAt T L oneSlot).foldl (max · ·.ends.channels) 0 + n - 1) / n⟩
def marked := (pairAt T L oneSlot).head?.elim [] (X.spots ·.ends (cut T L))
def showing : Guarding := ⟨(cut T L).mask (X.marked T L), {}, ((pairAt T L oneSlot)[·]?.elim {} (X.rules ·.ends (cut T L))), fun _ => True, fun d g => ∀ P ∈ (pairAt T L oneSlot)[d]?, X.Hold P.ends g ∧ Facts.Ahead P.ends g⟩
def tell (P : Player) (b : Branch) : Branch := X.on P.ends X.place b
def tellFar (Y : Far.Whole) (b : Late) : Late := { b with toBranch := X.on (farCells Y) X.place b.toBranch (farSeat Y) }
def tellLate (P : Player) (b : Late) : Late := { b with toBranch := X.tell P b.toBranch }
def Fixed (d : ℕ) (w : Tensors) : Prop := (L.lineup.whole oneSlot 0).elim ((X.fixesAt d).Tight w) fun W => X.fixes.Tight w ∧ X.fixes.Passes W w
/-- All rules on the raw rows, and their public data. -/
def raw : Spec.Rules := (pairAt T L oneSlot).head?.elim {} fun P => .all [(guarding T L).raw, X.rules P.ends (cut T L), if X.steps.shown = [] then {} else X.steps.rules P.ends]
def rawData : Spec.Data := (X.showing T L).data ++ X.steps.counts
def filed : Bridge.Free × Spec.Data := if X.steps.shown = [] then ([], []) else (X.steps.free, X.steps.data)
def rawHint (d D R) := rawHints (guardGiven T once) T.pair.modulus (((widened L).safeguard d).laid.headD []) (let N := rawNaming ((namings T L oneSlot).getD d {}) (rawSizes (L.only .guard)) T.terms.question; { N with axes := N.axes ++ [(Facts.spoken (T.terms.prompted.getD 0), "prompt_token")] }) D ((guarding T L).raw ++ R) {}
def upon (M : Meaning) : Meaning := 
  { M with Format w := M.Format w ∧ X.Fixed L (L.branch w) (L.at .weight w w), Shaped s := M.Shaped s ∧ Guards (widened L) (X.showing T L) 3 s ∧ let g := tensors .guard ((widened L).laid.getD 0 []) s
             (∀ P ∈ pairAt T L oneSlot, X.steps.Hold P.ends g) ∧ (X.raw T L).Passes (X.rawData T L ++ X.filed.2) g
           IsRight w s prompt reply v := (request prompt reply).Valid T.terms ∧ ∃ all, M.IsRight w s prompt reply all ∧ v = number (X.bits (all.testBit <| X.place ·)) }
/-- With a classifier, a whole verdict has its bit under the highest. -/
def base : Meaning := { pairMeaning T L with IsRight w s p r v := ∃ P ∈ (pair T L)[L.branch w]?, (Behind.sense T.terms.prompted P.ends P.branch).IsRight (L.at .weight w w) (L.at .guard w s) p r v }
def meaning : Meaning := X.upon T L (base T L)
def told (B : Spec.Batch) (bs : List Branch) : Hints × Hints := let a : Given := ⟨T.model.part, Bridge.listed T.model.data, once⟩; let b : Given := ⟨T.part, Bridge.listed T.data, batch⟩; let named := (((pairAt T L B).zipWith (Behind.named T.terms.prompted ·.ends ·) (namings T L B)).map Fix.Fixes.naming).zip bs
  (((hints a [] (named.map fun (N, b) => (N, b.onceData, [], b.once, b.rules))).1.shared a [] (bs.map ([], ·.once))),
    ((hints b T.terms.keys (named.map fun (N, b) => (N, b.data, b.tabs, b.rules, b.once))).1.shared b T.terms.keys (bs.map fun b => (b.tabs, b.rules))))
def longFaults (F : Files) (Z : Terms) (a b : Given) (N : List Naming) (c : Late) : List String := let h := lateHints F.modulus a b Z.keys (N.map (·, c))
  faults guide (F.lawful ordinary) Z [plainly c] h.1 h.2.1 {} ++ lateFaults guide F.bare Z [c] h.1 h.2.1 h.2.2.1
def ruleFaults (B : Spec.Batch) (F : Files) (Q : Prop) : List String := let a : Given := ⟨T.model.part, Bridge.listed T.model.data, once⟩; let b : Given := ⟨T.part, Bridge.listed T.data, batch⟩
  let hint := rawHint T L once
  T.part.door.spares (Q ∧ F.once.rules.length ≤ 1) (match L.lineup.whole B T.terms.toManner with
  | none => (match L.lineup.distant B T.terms.toManner with
    | some Y => let d := keptLate L B Y.late
      need (X.toTelling.ok (farCells Y) d.toBranch (farSeat Y) ∧ X.fixes.idle ∧ T.terms.prompted = none) (fun _ => "the bit check's rule") ++ longFaults F T.terms a b (namings T L B) (X.tellFar Y d)
    | none => match L.lineup.blend B T.terms.toManner with
    | some Y => let d := keptLate L B Y.late
      need (X.toTelling.ok Y.ends d.toBranch ∧ X.fixes.idle ∧ T.terms.prompted = none) (fun _ => "the bit check's rule") ++ longFaults F T.terms a b (namings T L B) (X.tellLate Y.player d)
    | none => let bs := (pairAt T L B).mapIdx fun d P => (X.fixesAt d).under (X.tell P (Behind.laid T.terms.prompted P.ends (Behind.ints P.ends) (kept L B P.branch))); let h := told T L once batch B bs
      need ((L.lineup.late B T.terms.toManner = none ∧ X.fixes.idle) ∧ ∀ P ∈ pairAt T L B, X.toTelling.ok P.ends (Behind.laid T.terms.prompted P.ends (Behind.ints P.ends) (kept L B P.branch))) (fun _ => "the bit check's rule") ++ faults guide F T.terms bs h.1 h.2 {})
  | some W => let d := keptLate L B W.late; let c := X.fixes.onto W { d with toBranch := X.tell W.player (Behind.laid T.terms.prompted W.ends (Behind.floats W) d.toBranch) }; let h := lateHints F.modulus a b T.terms.keys ((namings T L B).map fun N => (Fix.Fixes.naming (Behind.named T.terms.prompted W.ends N), c))
    need (X.toTelling.ok W.ends (Behind.laid T.terms.prompted W.ends (Behind.floats W) d.toBranch) ∧ X.fixes.idle ∧ W.Z.width < 2 ^ 14) (fun _ => "the bit check's rule or the fixes") ++ (faults guide (F.lawful ordinary) T.terms [plainly c] h.1 h.2.1 {} ++ lateFaults guide F.bare T.terms [c] h.1 h.2.1 h.2.2.1)) ++
  need ((T.verdicts ≤ 2 ^ 120 ∧ X.top + 1 = T.terms.bits + T.terms.prompted.isSome.toNat) ∧ ∀ P ∈ pairAt T L oneSlot, X.toFacts.ok P.ends (cut T L) ∧ X.marked T L = X.spots P.ends (cut T L)) (fun _ => "sizes") ++ sideFaults T L once ++ T.part.door.spares (∀ P ∈ pairAt T L oneSlot, X.steps.shown ≠ [] → X.steps.ok P.ends) (guardFaults guide { files T L with layout := widened L } (X.showing T L) 3 (fun d => hint d (X.showing T L).data ((X.showing T L).each d)) ++
    ((pairAt T L oneSlot).flatMap (fun P => if X.steps.shown = [] then [] else X.steps.faults P.ends T (widened L) (hint 0 X.steps.counts (X.steps.rules P.ends))) ++
      Filed.side T (widened L) (hint 0 (X.rawData T L) (X.raw T L)) X.filed.1 (X.rawData T L) (X.raw T L)))
/-- The same texts with all bits told. -/
abbrev full : Papers := { T with verdicts := 2 ^ T.terms.bits }
/-- What a text with further settings owes in the stead of the bridge. -/
def FlatDebts : Prop := Debts (T.guarded (X.meaning T L))
def SharedDebts : Prop := Debts (T.packed (X.meaning T L))
theorem flatDebts_thin : X.FlatDebts T.thin L ↔ X.FlatDebts T L := Iff.rfl
theorem sharedDebts_thin : X.SharedDebts T.thin L ↔ X.SharedDebts T L := Iff.rfl
def allFaults : List String := flatSizes (full T) L ++ need (T.terms.prompted = none) (fun _ => "sizes") ++ X.ruleFaults T L once batch (unshared T L) (flatFiles T L) (X.FlatDebts T.thin L)
def untabled (R : Both) : Prop := clear R.plain ∧ ∀ a ∈ R.exact.zero ++ R.exact.sized.map (·.1), Behind.table ∉ a.ex.names
where clear (R : Spec.Rules) : Prop := (∀ a ∈ R.zero, Behind.table ∉ a.names) ∧ Behind.table ∉ R.bits.map (·.1.table) ++ R.within.map (·.1)
instance (R) : Decidable (untabled R) := by unfold untabled untabled.clear; infer_instance
def behindOk (n : ℕ) : Bool := let B := unshared T L; match L.lineup.whole B T.terms.toManner with
  | none => ∀ P ∈ pair T L, Behind.ok P.ends (Behind.ints P.ends n) (Behind.twofold P.ends (kept L B P.branch)) ∧ P.ends.heats = 0 ∧ Behind.parts P.ends
  | some W => Behind.ok W.ends (Behind.floats W n) (keptLate L B W.late).toBranch ∧ untabled W.exact ∧ ∀ q ∈ W.late.longData, q.1.kind = .long
/-- With a classifier: whole slots, and an empty layout. -/
def behindFaults : List String := let B := unshared T L
  flatSizes (full T) L ++ need ((T.lists.length = 1 ∧ (¬T.part.door.lets True → ∀ q ∈ T.lists, q.1 ∉ publicOf T.part (Bridge.listed T.data)) ∧ T.Fits .empty) ∧ (L.lineup.distant B T.terms.toManner = none ∧ L.lineup.blend B T.terms.toManner = none) ∧ (¬T.part.door.lets True → ∀ f ∈ (flatFiles T L).free, f.2.1 ∉ T.lists.map (·.1)) ∧ T.terms.prompted.any (behindOk T L)) (fun _ => "the classifier's sizes") ++ X.ruleFaults T L once batch B (flatFiles T L) (X.SharedDebts T.thin L)
def sharedFaults : List String := if T.spans = 0 then X.behindFaults T L once batch else
  need (T.terms.prompted = none) (fun _ => "sizes") ++ packedSizes (full T) L ++ X.ruleFaults T L once batch (packedBatch T) (packedFiles T L) (X.SharedDebts T.thin L)
variable {X T L once batch}
theorem fixed_iff {B q W d w} (k : L.lineup.whole B q = some W) (n : B.cards = 8) : X.Fixed L d w ↔ X.fixes.Tight w ∧ X.fixes.Passes W w := by
  cases B; cases n; revert k; unfold Fixed; cases L.lineup <;> rintro ⟨⟩ <;> rfl
theorem given {H : Player → Hints} (c : (pairAt T L oneSlot).flatMap (fun P => if X.steps.shown = [] then [] else X.steps.faults P.ends T (widened L) (H P)) = []) :
    (∀ q ∈ X.filed.1, q.2.1 ∈ T.guard.part.book.base) ∧ Gives (T.guard.data.leaves T.guard.part) X.filed.1 X.filed.2 := by
  unfold filed; split_ifs with y; · exact ⟨nofun, nofun, nofun⟩
  exact Filed.gives ((if_neg y).symm.trans (List.flatMap_eq_nil_iff.1 c _ (List.getElem_mem Lineup.length_members.1)))
/-- No client of the later half passes. -/
def Soon {p} (M : Modes p) (E : M.Mode → Spec.Data) (D : Model) (b : Branch) : Prop :=
  D.prompted.isSome → ∀ m V (r : Request) i, r.Valid D.toTerms → Owns D.toTerms V (M.own m r i) → Spec.Based (b.data ++ E m) V → b.rules.Hold V → i < D.cards * (D.slots / 2)
theorem Soon.none {p} {M : Modes p} {E D b} (h : D.prompted = none) : Soon M E D b := fun y => absurd y (by simp [h])
variable (T L) in
abbrev sensed (B : Spec.Batch) (P : Player) : Branch := Behind.sense T.terms.prompted P.ends (kept L B P.branch)
theorem sensed_eq (B P) : let b := sensed T L B P; b.Format = P.branch.Format ∧ b.claim = P.branch.claim ∧ b.IsRight = (Behind.sense T.terms.prompted P.ends P.branch).IsRight := by
  unfold sensed kept; rcases T.terms.prompted with _ | n <;> split <;> exact ⟨rfl, rfl, rfl⟩
theorem base_flat : base T L = Bridge.meaning L.toLayout ((pair T L).map (sensed T L (unshared T L))) (Bridge.guards T L) := by
  unfold base pairMeaning Bridge.meaning Whole Format Branched claim IsRight; refine congr (congr (congr (congrArg _ ?_) rfl) ?_) ?_ <;> ext w <;> cases e : (pair T L)[L.branch w]? <;> simp [e, sensed_eq]
theorem base_none (h : T.terms.prompted = none) : base T L = pairMeaning T L := by
  unfold base pairMeaning Bridge.meaning IsRight; rw [h]; refine congrArg _ ?_; ext w s p r v; cases e : (pair T L)[L.branch w]? <;> simp [e, Behind.sense]
theorem upon_eq {B} (z : sized (full T) L B) {f : ℕ → Player → Branch} (h : ∀ d, ∀ P ∈ pairAt T L B, let b := X.tell P (sensed T L B P); ((f d P).Format, (f d P).claim, (f d P).IsRight) = (fun w => b.Format w ∧ X.Fixed L d w, b.claim, b.IsRight)) :
    let N := X.upon T L (Bridge.meaning L.toLayout ((pairAt T L B).map (sensed T L B)) (Bridge.guards T L)); N = Bridge.meaning L.toLayout ((pairAt T L B).mapIdx f) N.Shaped := by
  intro N; simp only [Prod.ext_iff] at h; unfold N upon Bridge.meaning Whole Format Branched claim IsRight; refine congr (congr (congr (congrArg _ ?_) rfl) ?_) ?_ <;> ext w <;> cases e : (pairAt T L B)[L.branch w]? <;> simp [e] <;> simp [h _ _ (List.mem_of_getElem? e), tell, Telling.on, and_right_comm (b := X.Fixed L _ _), (z.2.1 _ (List.mem_of_getElem? e)).1]
theorem unprompted (c : X.behindFaults T L once batch = []) : T.terms.prompted ≠ none := by
  simp only [behindFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Option.any_eq_true] at c; obtain ⟨⟨-, -, -, -, _, h, -⟩, -⟩ := c; simp [h]
theorem behind_facts (c : X.behindFaults T L once batch = []) : flatSizes (full T) L = [] ∧ T.Fits .empty ∧
    ∀ P ∈ pair T L, ∀ n ∈ T.terms.prompted, L.lineup matches .every .. → 5 * (3 + P.ends.question + n) ≤ P.ends.channels ∧ promptRows P.ends.rows = P.ends.rows := by
  simp only [behindFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Option.any_eq_true] at c; obtain ⟨⟨a, b, -, -, l, p, k⟩, -⟩ := c
  refine ⟨a, b.2.2, fun P m n e y => ?_⟩; cases p.symm.trans e
  rw [behindOk, show L.lineup.whole _ _ = none by revert y; cases L.lineup <;> rintro ⟨⟩ <;> rfl] at k; have := (of_decide_eq_true k P m).1; exact ⟨le_trans (by have : 0 < P.ends.many := Nat.succ_pos _; show _ ≤ 5 * (3 * P.ends.many + P.ends.question + l); omega) this.2.2.1.2.2.2.2, this.2.1.2⟩
theorem unfixed {B q d} (k : L.lineup.whole B q = none) : X.Fixed L d = (X.fixesAt d).Tight := by revert k; unfold Fixed; cases L.lineup <;> rintro ⟨⟩ <;> rfl
theorem wide_of {D : Model} (pn : D.prompted = none) {n} (y : 2 ^ D.flags = n) : 2 ^ wide D = n := by rw [wide, pn]; exact y
theorem idly {B q Y} (k : L.lineup.whole B q = none) (j : L.lineup.late B q = some (Y.player, Y.late)) (_ : X.fixes.idle) (d) : let b := X.tell Y.player (kept L B Y.player.branch); let c := plainly (X.tellFar Y (keptLate L B Y.late))
    (c.Format, c.claim, c.IsRight) = (fun w => b.Format w ∧ X.Fixed L d w, b.claim, b.IsRight) := by
  rw [kept_late L j, unfixed k]; exact Prod.ext (funext fun w => propext (and_iff_left trivial).symm) rfl
theorem idly_blend {B q Y} (j : Y ∈ L.lineup.blend B q) (_ : X.fixes.idle) (d) : let b := X.tell Y.player (kept L B Y.player.branch); let c := plainly (X.tellLate Y.player (keptLate L B Y.late))
    (c.Format, c.claim, c.IsRight) = (fun w => b.Format w ∧ X.Fixed L d w, b.claim, b.IsRight) := by
  have k := Lineup.blend_is (three := false) j
  rw [kept_late L k.2.2.1, unfixed k.2.2.2.2.2.1]; exact Prod.ext (funext fun w => propext (and_iff_left trivial).symm) rfl
theorem rules_open {B F Q} (o : T.part.door.lets True) (c : X.ruleFaults T L once batch B F Q = []) : Q :=
  ((Door.spares_open o).1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1).1).1
theorem rules_ok {B free h Gr} {M : Modes HashCore.F128.p128} {E Q} (shut : ¬T.part.door.lets True) (c : X.ruleFaults T L once batch B { files T L with free } Q = []) (z : sized (full T) L B) (n : T.slots = (if B.packed then B.spans else 1) * (B.cards * B.slots)) (eight : L.lineup.spread = false → B.cards = 8)
    (hb : ∀ m, Even.Pub (M.data m) (files T L).batchData ∧ Gives (M.data m) free (E m)) (mute : ∀ m r i l, M.own m r i "reveal" l = 0)
    (plain : ∀ S ∈ L.models, let D := S.at B T.terms.toManner; let b := Behind.laid T.terms.prompted D (Behind.ints D) (kept L B D.branch); Owes b M E T.terms T.slots (2 ^ wide D) ∧ Soon M E D b)
    (late : ∀ W ∈ L.lineup.whole B T.terms.toManner, let d := keptLate L B W.late; let b := Behind.laid T.terms.prompted W.ends (Behind.floats W) d.toBranch
      (OwesIf (fun V => ∀ q ∈ d.sets, q.Holds V.weights) (d.exact.Met d.longData) b M E T.terms T.slots (2 ^ wide W.ends) ∧ Soon M E W.ends b) ∧ ∀ m, d.Lawful (E m))
    (far : ∀ Y ∈ L.lineup.distant B T.terms.toManner, let b := keptLate L B Y.late; (∀ m, (farSeat Y).Reads (farCells Y) (b.data ++ E m) T.slots) ∧ OwesIf (fun V => ∀ q ∈ b.sets, q.Holds V.weights) (b.exact.Met b.longData) b.toBranch M E T.terms T.slots (2 ^ T.terms.bits) ∧ ∀ m, b.Lawful (E m))
    (mix : ∀ Y ∈ L.lineup.blend B T.terms.toManner, let b := keptLate L B Y.late; OwesIf (fun V => ∀ q ∈ b.sets, q.Holds V.weights) (b.exact.Met b.longData) b.toBranch M E T.terms T.slots (2 ^ T.terms.bits) ∧ ∀ m, b.Lawful (E m)) :
    let N := X.upon T L (Bridge.meaning L.toLayout ((pairAt T L B).map (sensed T L B)) (Bridge.guards T L))
    let S : Guarded _ := { systemAt { files T L with free } h Gr (T.model.data.leaves T.model.part) (T.guard.data.leaves T.guard.part) M T.terms [] with Format := N.Format, Shaped := N.Shaped, claim _ := N.claim, IsRight _ := N.IsRight }
    S.Settled ∧ S.Forces := by
  intro N; simp only [ruleFaults, longFaults, sideFaults, Door.spares_shut shut, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨⟨c, few, each⟩, side⟩, more, filed, rows⟩ := c
  have g σ k R m h := And.intro (guards_forced (Gr := { Gr with Format := N.Shaped }) (X := files T L) rfl prime_eq (pub_leaves _ _) (guarding_owes side.1) side.2.2 σ k R m h) <| And.intro
    (guards_forced (p := HashCore.F128.p128) (X := { files T L with layout := widened L }) (g := X.showing T L) rfl prime_eq (pub_leaves _ _) ⟨fun _ _ _ => trivial, fun d _ W D h P m => have k := List.mem_of_getElem? m; have o := side.1 _ (List.mem_map_of_mem k)
      Facts.holds o.1 o.2 (each P k).1 (by rw [← (each P k).2]; exact D) (by simpa only [showing, Option.mem_def.1 m, Option.elim] using h), fun _ _ => .none fun _ _ _ _ _ => ⟨nofun, nofun, nofun⟩⟩ more σ k R m h) <| And.intro
    (fun P o p y => Filed.forced ((if_neg (List.ne_nil_of_mem y)).symm.trans (List.flatMap_eq_nil_iff.1 filed P o)) σ k R m h p y) (Filed.passes rows (given filed) σ k R m h)
  have owes {D b P Q} (k : X.toTelling.ok D b) (e : D.toTerms = T.terms) (y : D.toBatch = B) (h : OwesIf P Q b M E T.terms T.slots (2 ^ wide D)) (sn : Soon M E D b) : OwesIf P Q (X.on D X.place b) M E T.terms T.slots T.verdicts :=
    e ▸ Telling.owes k (fun _ => Nat.lt_of_le_of_lt (min_le_right ..) (by rw [wide, k.2.2.2.1.1.1, e, ← few.2]; omega)) (e ▸ h) ⟨by rw [y, n], few.1⟩ (soon := sn)
      fun m => ⟨fun k => let ⟨q, k, e⟩ := List.mem_map.1 k; absurd (e ▸ ((hb m).2.1 q k).1 :) nofun, mute m⟩
  have same {f} h : N = _ := upon_eq (X := X) (f := f) z h
  split at c <;> rename_i k <;> [split at c <;> rename_i j <;> [skip; split at c <;> rename_i j']; skip] <;> simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  · rename_i Y; have j' := (Lineup.late_distant j).1; have m : pairAt T L B = [Y.player] := (Lineup.late_members j').1; obtain ⟨⟨u, idle, pn⟩, c⟩ := c; obtain ⟨-, -, x, -⟩ := distant_sized (full T) L z j
    rw [same (f := fun _ _ => plainly (X.tellFar Y (keptLate L B Y.late))) (by rw [m]; unfold sensed; rw [pn]; exact fun d => List.forall_mem_singleton.2 (idly k j' idle d)), m]
    have w : wide (farCells Y) = T.terms.bits := congrArg (·.bits) x
    have := Telling.owesAt u (place := X.place) (fun _ => w ▸ (Nat.lt_succ_of_le (min_le_right ..)).trans_eq (by rw [Nat.succ_eq_add_one, few.2, pn]; rfl)) (by rw [w, show (farSeat Y).terms = T.terms from x]; exact (far Y j).2.1) ⟨(far Y j).1, few.1⟩
      (fun m => ⟨fun k => let ⟨q, k, e⟩ := List.mem_map.1 k; absurd (e ▸ ((hb m).2.1 q k).1 :) nofun, mute m⟩) nofun
    rw [show (farSeat Y).terms = T.terms from x] at this
    exact soundLate (h := h) (bs := [_]) c.1 (late_bare _ ▸ c.2) (pub_leaves _ _) hb (pub_leaves _ _) (List.forall_mem_singleton.2 ⟨this, (far Y j).2.2⟩) (fun _ => And.left) (whole_forced side.2.1) g
  · rename_i Y; have m : pairAt T L B = [Y.player] := (Lineup.blend_is j').2.2.2.1; obtain ⟨⟨u, idle, pn⟩, c⟩ := c; obtain ⟨⟨e, -, x, y⟩, -⟩ := blend_sized (full T) L z j'
    rw [same (f := fun _ _ => plainly (X.tellLate Y.player (keptLate L B Y.late))) (by rw [m]; unfold sensed; rw [pn]; exact fun d => List.forall_mem_singleton.2 (idly_blend j' idle d)), m]
    replace pn := (congrArg (·.prompted) x).trans pn
    exact soundLate (h := h) (bs := [_]) c.1 (late_bare _ ▸ c.2) (pub_leaves _ _) hb (pub_leaves _ _) (List.forall_mem_singleton.2 ⟨owes u x e ((wide_of pn y).symm ▸ (mix Y j').1) (.none pn), (mix Y j').2⟩) (fun _ => And.left) (whole_forced side.2.1) g
  · rw [same (f := fun d P => (X.fixesAt d).under (X.tell P (Behind.laid T.terms.prompted P.ends (Behind.ints P.ends) (kept L B P.branch)))) fun _ _ _ => by unfold sensed; rcases T.terms.prompted with _ | _ <;> exact unfixed k ▸ rfl]
    refine soundWith (h := h) c.2 (pub_leaves _ _) hb (pub_leaves _ _) (fun _ m => ?_) (fun _ => And.left) (whole_forced side.2.1) g
    obtain ⟨d, lt, rfl⟩ := List.mem_mapIdx.1 m; refine Fix.Fixes.owed ?_
    replace m := List.getElem_mem lt; generalize (pairAt T L B)[d] = P at m ⊢
    have x := (z.2.1 P m).1; have u := c.1.2 P m
    rw [pairAt, Setup.members, Lineup.plain_members c.1.1.1] at m; obtain ⟨D, j, rfl⟩ := List.mem_map.1 m; obtain ⟨h, sn⟩ := plain D j
    have := owes (P := fun _ => True) (Q := fun _ => True) u x rfl ⟨fun W a b _ => h.format W a b, h.one, fun _ _ _ _ _ a b c d e f _ => h.claim _ _ _ _ _ a b c d e f, fun _ _ _ _ _ _ _ a b c d e f g i j k l _ => h.right _ _ _ _ _ _ _ a b c d e f g i j k l⟩ sn
    exact ⟨fun W a b => this.format W a b trivial, this.one, fun _ _ _ _ _ a b c d e f => this.claim _ _ _ _ _ a b c d e f trivial, fun _ _ _ _ _ _ _ a b c d e f g i j k l => this.right _ _ _ _ _ _ _ a b c d e f g i j k l trivial⟩
  · rename_i W; obtain ⟨e, -, x, -⟩ := whole_sized (full T) L z k
    have m : pairAt T L B = [W.player] := Lineup.whole_members k
    rw [same (f := fun _ _ => plainly (X.fixes.onto W { keptLate L B W.late with toBranch := X.tell W.player (Behind.laid T.terms.prompted W.ends (Behind.floats W) (keptLate L B W.late).toBranch) })) (by
      rw [m]; exact fun _ => List.forall_mem_singleton.2 (by simp only [fixed_iff k (eight (by revert k; cases L.lineup <;> rintro ⟨⟩ <;> rfl)), sensed, kept]; rcases T.terms.prompted with _ | _ <;> split <;> rfl)), m]
    have fm : ∀ w, (Behind.laid T.terms.prompted W.ends (Behind.floats W) (keptLate L B W.late).toBranch).Format w → W.late.Format w := by rcases T.terms.prompted with _ | _ <;> exact fun _ => id
    have sub m : (keptLate L B W.late).data ++ E m ⊆ (Behind.laid T.terms.prompted W.ends (Behind.floats W) (keptLate L B W.late).toBranch).data ++ E m := fun x y => by
      simp only [List.mem_append] at y ⊢; exact y.imp_left (Behind.laid_data _ _ _ _ ·)
    exact soundLate (h := h) (bs := [_]) c.2.1 (late_bare _ ▸ c.2.2) (pub_leaves _ _) hb (pub_leaves _ _) (List.forall_mem_singleton.2
      ⟨Fix.Fixes.owes (b := { keptLate L B W.late with toBranch := _ }) ⟨by rcases T.terms.prompted with _ | _ <;> rfl, by rcases T.terms.prompted with _ | _ <;> rfl⟩ (owes c.1.1 x e (late W k).1.1 (late W k).1.2), fun m => ⟨fun _ f => (fm _ f.1).1, fun t h V V' U U' e s s' a a' => ((late W k).2 m).2.1 t h V V' U U' e s s' ⟨a.1.mono (sub m), a.2⟩ ⟨a'.1.mono (sub m), a'.2⟩,
        fun q h V D => ((late W k).2 m).2.2 q h V (D.mono (sub m))⟩⟩) (fun _ => And.left) (whole_forced side.2.1) g
theorem flat_reads {Y} (f : flatSizes (full T) L = []) (j : Y ∈ L.lineup.distant (unshared T L) T.terms.toManner) : (farSeat Y).Reads (farCells Y) ((keptLate L (unshared T L) Y.late).data ++ (flatMaps T L).map (·.datum)) T.slots := by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts _ L f; obtain ⟨⟨r, p, s, c⟩, o, -, -, all⟩ := distant_sized (full T) L z j
  refine (show Y.requests = T.slots by rw [r]; exact (one_mul _).symm.trans (c ▸ n :)) ▸ far_reads o p fun W D => ?_
  exact (List.append_nil Y.late.data ▸ all.based (b := Y.late.toBranch) (E := []) (by simp only [keptLate, kept, flatMaps, (Lineup.leans_of (B := oneSlot) (q := 0)).1 s, or_true, if_true] at D; exact D) : Spec.Based Y.late.data W)
theorem near_none {B q Y} (s : L.lineup.spread = false) : Y ∉ L.lineup.distant B q := by revert s; cases L.lineup <;> first | rintro ⟨⟩ ⟨⟩ | rintro - ⟨⟩
theorem debts (c : X.allFaults T L once batch = []) : (T.guarded (X.meaning T L)).Settled ∧ (T.guarded (X.meaning T L)).Forces := by
  by_cases shut : T.part.door.lets True; · exact (flatDebts_thin X T L).1 (rules_open shut (List.append_eq_nil_iff.1 c).2)
  simp only [allFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨f, pn⟩, c⟩ := c; obtain ⟨⟨n, z, -⟩, g, -⟩ := flat_facts _ L f; have late x y := late_owes _ L f (x := x) (y := y)
  rw [meaning, base_flat]
  refine rules_ok (h := (Klv.pairOf T L).prime) (Gr := (Klv.pairOf T L).toGround) (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩) (free := (flatFiles T L).free) (E := fun _ => (flatMaps T L).map Maps.Pick.datum) shut c z ((one_mul _).trans n).symm (by simp +contextual [Lineup.cards])
    (fun _ => ⟨pub_leaves _ _, g shut⟩) (by simp [Request.own]) (fun D j => ⟨by rw [wide_of (D := D.at (unshared T L) T.terms.toManner) pn (z.2.1 _ (model_mem _ L j)).2.1, pn]; exact pair_owes _ L f D j, .none pn⟩) (fun W k => ?_) (fun Y j => ⟨fun _ => flat_reads f j, late _ _ _ (Lineup.late_distant j).1⟩) fun Y j => late _ _ _ (Lineup.blend_is (three := false) j).2.2.1
  obtain ⟨-, -, x, y⟩ := whole_sized (full T) L z k; have pn' := (congrArg (·.prompted) x).trans pn; have := late (fun _ => T.describe) (fun _ => T.data.leaves T.part) (W.player, W.late) (by revert k; cases L.lineup <;> rintro ⟨⟩ <;> rfl)
  exact ⟨⟨by rw [wide_of pn' y, pn]; exact this.1, .none pn'⟩, this.2⟩
theorem still {R : Both} {D} (k : untabled R) (long : ∀ q ∈ D, q.1.kind = .long) (W f) : R.Met D W → R.Met D (Function.update W Behind.table f) := fun ⟨V, b, H⟩ => by
  have off (n) (h : n ≠ Behind.table) : Function.update V Behind.table f n = V n := Function.update_of_ne h ..
  have ex (a : Ex) (e) (h : Behind.table ∉ a.names) : a.val (Function.update V Behind.table f) e = a.val V e := a.val_congr e fun n m => off n (ne_of_mem_of_not_mem m h)
  obtain ⟨⟨z, t⟩, x⟩ := k; simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at t
  refine ⟨Function.update V Behind.table f, ⟨fun n h => ?_, fun q m l y => (congrFun (off _ fun u => by have := long q m; rw [u] at this; cases this) l).trans (b.data q m l y)⟩, fun e o => ⟨⟨fun a m => ex a e (z a m) ▸ (H e o).plain.zero a m,
    fun q m => by unfold Cell.bits; rw [off _ (t.1 q m)]; exact (H e o).plain.bits q m, fun q m => off _ (t.2 q m) ▸ (H e o).plain.within q m⟩, fun a m => ?_, fun q m => ?_, fun q m => ?_⟩⟩
  · by_cases y : n = Behind.table; exacts [by rw [y, Function.update_self, Function.update_self], by rw [off n y, Function.update_of_ne y, b.same n h]]
  · rw [Dy.val, ex _ e (x a (List.mem_append_left _ m))]; exact (H e o).exact.zero a m
  · rw [Dy.val, ex _ e (x _ (List.mem_append_right _ (List.mem_map_of_mem m)))]; exact (H e o).exact.sized q m
  · rw [off _ (by simp), off _ (by simp)]; exact (H e o).exact.limbs q m
/-- The one layout of a classifier. -/
theorem behind_layout (z0 : T.spans = 0) (c : X.behindFaults T L once batch = []) : (¬T.part.door.lets True → ∀ m, Even.Pub ((layouts T).data m) (files T L).batchData ∧ Gives ((layouts T).data m) (flatFiles T L).free ((flatMaps T L).map (·.datum))) ∧ ∀ {S : Model}, S.toTerms = T.terms → S.toBatch = unshared T L →
    S.slots = 2 * Behind.half S → T.slots / 2 = S.cards * Behind.half S ∧ ∀ m (u : Request), u.Valid S.toTerms → (layouts T).own m u = Behind.ownUnder u S.toTerms (S.cards * Behind.half S) := by
  simp only [behindFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Option.any_eq_true] at c
  obtain ⟨⟨flat, ⟨one, fresh, -⟩, -, off, -⟩, -⟩ := c; obtain ⟨⟨n, -⟩, maps, -⟩ := flat_facts _ L flat
  obtain ⟨q, e⟩ := List.length_eq_one_iff.1 one
  have leaf (m : (layouts T).Mode) (j) (ne : j ≠ q.1) : (layouts T).data m j = T.data.leaves T.part j := by simp [Data.leaves, Data.rep, Papers.under, z0, e, List.lookup_cons, beq_false_of_ne ne]
  refine ⟨fun shut m => ⟨fun j f h => .trans (leaf m j
    (ne_of_mem_of_not_mem (Std.HashMap.mem_iff_isSome_getElem?.2 (congrArg Option.isSome h) : j ∈ publicOf T.part (Bridge.listed T.data)) (fresh shut q (by simp [e])))) (pub_leaves T.data T.part j f h), (maps shut).congr fun f m => leaf _ _ fun y => off shut f m (by simp [e, y])⟩, fun {S} x y two => ?_⟩
  have e : T.slots / 2 = S.cards * Behind.half S := by rw [← show S.cards * S.slots = T.slots from y ▸ n, two, mul_left_comm, Nat.mul_div_cancel_left _ two_pos]
  refine ⟨e, fun m u v => funext₃ fun i key l => ?_⟩
  simp only [Papers.under, z0, if_true, Request.ownIn, Ends.seated, ne_eq, Array.ne_empty_of_size_pos, not_false_eq_true, and_self, e, Behind.ownUnder, x]
  by_cases w : S.cards * Behind.half S ≤ i <;> by_cases u : key = "G" <;> cases l <;> simp [w, u, Request.ownAt, x ▸ v, Nat.mod_one]
theorem behind_debts (z0 : T.spans = 0) (c : X.behindFaults T L once batch = []) : (T.packed (X.meaning T L)).Settled ∧ (T.packed (X.meaning T L)).Forces := by
  by_cases shut : T.part.door.lets True; · exact (sharedDebts_thin X T L).1 (rules_open shut (List.append_eq_nil_iff.1 c).2)
  obtain ⟨hb, own'⟩ := behind_layout z0 c; replace hb := hb shut
  simp only [behindFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, Option.any_eq_true] at c
  obtain ⟨⟨flat, -, near, -, l, pn, ks⟩, c⟩ := c; simp only [behindOk] at ks; obtain ⟨⟨n, z, ok⟩, maps, forced⟩ := flat_facts _ L flat; replace maps := maps shut
  have data : ∀ q ∈ (flatMaps T L).map (·.datum), q.1.kind = .data := fun q m => (maps.1 q m).1
  have owes {S K J P Q b G} (x : S.toTerms = T.terms) (y : S.toBatch = unshared T L) (k : Behind.ok S K b) (Y : Behind.Hears S K J Q b G) (given : ∀ W, Spec.Based (b.data ++ (flatMaps T L).map (·.datum)) W → G W) {u v}
      (h : OwesIf (p := HashCore.F128.p128) P Q b ⟨Unit, u, v, fun _ => (·.own S.toTerms)⟩ (fun _ => (flatMaps T L).map (·.datum)) S.toTerms (S.cards * Behind.half S) (2 ^ S.flags)) :
      OwesIf P Q (Behind.onto S K b) (layouts T) (fun _ => (flatMaps T L).map (·.datum)) T.terms T.slots (2 ^ wide S) ∧ Soon (layouts T) (fun _ => (flatMaps T L).map (·.datum)) S (Behind.onto S K b) :=
    have e : S.cards * S.slots = T.slots := y ▸ n
    ⟨x ▸ e ▸ Behind.owes data given () k Y h ⟨rfl, Nat.pow_le_pow_right two_pos (by have := S.prompted.isSome.toNat_le; have := (k.1.1.2.2.2.2.2.2 k.1.2.1).2.2.2.1.2.1.2.1; rw [wide]; omega)⟩ (fun _ => rfl) (own' x y k.2.2.1.1).2,
      fun _ m V u i v O D H => by_contra fun w => Behind.barred k H D.1 (not_lt.1 w) ((own' x y k.2.2.1.1).2 m u v ▸ O)⟩
  rw [meaning, base_flat]
  refine rules_ok (h := (T.packed (pairMeaning T L)).prime) (Gr := (T.packed (pairMeaning T L)).toGround) (M := layouts T) (free := (flatFiles T L).free) (E := fun _ => (flatMaps T L).map Maps.Pick.datum) shut c z ((one_mul _).trans n).symm (by simp +contextual [Lineup.cards]) hb
    (fun m u i l => by simp [Papers.under, z0, Request.ownIn, Request.ownAt, Request.own]) (fun D j => ?_) (fun W k => ?_) (fun _ => (nomatch near.1.symm.trans ·)) fun _ => (nomatch near.2.symm.trans ·)
  · have none : L.lineup.whole (unshared T L) T.terms.toManner = none := by revert j; unfold Setup.models; cases L.lineup <;> simp [Lineup.whole, Lineup.models, Lineup.pick]
    rw [none] at ks; replace ks := of_decide_eq_true ks; obtain ⟨x, y, o⟩ := z.2.1 _ (model_mem _ L j); obtain ⟨k, cold, two⟩ := ks _ (model_mem T L j)
    obtain ⟨f, -, all⟩ := forced D j; have lim := flat_limited T L z.1 ok D j; have h := pair_owes _ L flat (x := fun _ => []) (y := fun _ => 0) D j
    replace k : Behind.ok _ _ (Behind.twofold _ (kept L (unshared T L) (D.at (unshared T L) T.terms.toManner).branch)) := k
    have Y := Behind.hears_worked (Lineup.agrees D j) o k.1.2.1 cold f lim (flat_last _ L flat j) l k.2.1.1 two k.2.2.1.1 k.2.2.1.2.1
    have lean {S K J Q b G} (Y : Behind.Hears S K J Q (Behind.twofold S b) G) : Behind.Hears S K J Q (Behind.twofold S (kept L (unshared T L) b)) G := by unfold kept; split <;> exact ⟨Y.still, Y.named, Y.own, Y.client, Y.answer⟩
    replace Y := lean Y
    rw [show (full T).terms = _ from x.symm, show (full T).slots = _ from n.symm, ← y] at h
    dsimp only; rw [pn]
    have := owes (P := fun _ => True) x rfl k Y all (Behind.owes_worked (Lineup.agrees D j) o f lim two k.2.2.1.1 k.2.2.1.2.1 (by unfold kept; split <;> rfl) all (fun _ _ => rfl)
      ⟨fun W a b _ => h.format W a b, h.one, fun _ _ _ _ _ a b c d e f _ => h.claim _ _ _ _ _ a b c d e f, fun _ _ _ _ _ _ _ a b c d e f g i j k l _ => h.right _ _ _ _ _ _ _ a b c d e f g i j k l⟩)
    exact ⟨⟨fun W a b => this.1.format W a b trivial, this.1.one, fun _ _ _ _ _ a b c d e f => this.1.claim _ _ _ _ _ a b c d e f trivial, fun _ _ _ _ _ _ _ a b c d e f g i j k l => this.1.right _ _ _ _ _ _ _ a b c d e f g i j k l trivial⟩, this.2⟩
  · rw [show L.lineup.whole (unshared T L) T.terms.toManner = some W from k] at ks; obtain ⟨e, o, x, y⟩ := whole_sized (full T) L z k; obtain ⟨k', ap, long⟩ := of_decide_eq_true ks
    have flat : W.B.packed = false := congrArg Batch.packed e
    have h := Bf16.Whole.late_forced o (e ▸ rfl); have all := whole_flat T L k
    have Y := Behind.hears_floats o k'.1.1 flat k'.1.2.1 l (still ap long) (fun _ => id) (L := l) k'.2.1.1
    have le : W.ends.cards * Behind.half W.ends ≤ W.ends.cards * W.ends.slots := Nat.mul_le_mul_left _ (Nat.div_le_self ..)
    dsimp only; rw [pn]
    exact ⟨owes (b := (keptLate L (unshared T L) W.late).toBranch) x e k' ⟨Y.still, Y.named, Y.own, Y.client, Y.answer⟩ all (u := fun _ => []) (v := fun _ => 0)
      ⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t k => Bf16.Whole.late_tabs t k _, fun _ W i p r k u w D => h.1.1 W i p r (k.trans_le le) u w (all _ D), fun _ W W' i p r x k y u w w' s D D' => h.1.2 W W' i p r x (k.trans_le le) y u w w' s (all _ D) (all _ D')⟩,
      fun _ => ⟨fun _ => And.left, h.2.1 _ all, nofun⟩⟩
theorem shared_debts (c : X.sharedFaults T L once batch = []) : (T.packed (X.meaning T L)).Settled ∧ (T.packed (X.meaning T L)).Forces := by
  unfold sharedFaults at c; split at c; · exact behind_debts ‹_› c
  by_cases shut : T.part.door.lets True; · exact (sharedDebts_thin X T L).1 (rules_open shut (List.append_eq_nil_iff.1 c).2)
  simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.isEmpty_iff] at c
  obtain ⟨⟨sp, -, n, -, z, ad⟩, hb, plain⟩ := packed_sizes (full T) L c.1.2
  have nz : T.spans ≠ 0 := by simp only at sp; omega
  have pn := c.1.1
  rw [meaning, base_none pn, ← packed_meaning T L sp z.near, packedMeaning, packedPair, show List.map (leaner T L) (pairAt T L (packedBatch T)) = (pairAt T L (packedBatch T)).map (sensed T L (packedBatch T)) by unfold sensed leaner; rw [pn]; rfl]
  refine rules_ok (h := (T.packed (pairMeaning T L)).prime) (Gr := (T.packed (pairMeaning T L)).toGround) (M := layouts T) shut c.2 z (n.symm.trans (mul_comm ..)) (fun _ => rfl) (hb shut) (fun m r => by rw [own_old T nz]; simp [Request.ownAt, Request.own])
    (fun D j => ⟨by rw [wide_of (D := D.at (packedBatch T) T.terms.toManner) pn (z.2.1 _ (model_mem _ L j)).2.1, pn]; exact plain D j, .none pn⟩) (fun W k => ?_) (fun _ => (absurd · (near_none z.near))) fun Y k => ?_; swap
  · obtain ⟨⟨e, o, x, y⟩, -⟩ := blend_sized (full T) L z k
    have h := Bf16.Mix.Whole.packs o (e ▸ rfl); rw [e, x, y] at h; have all := blend_all T L k
    exact ⟨⟨h.format, fun _ t k => Bf16.Mix.Whole.tabs_one o t k, fun _ V i p r k u w D => h.claim _ V i p r (ad _) (k.trans_eq n.symm) u (own_old T nz .. ▸ w) (all _ _ D),
      fun _ V V' i p r x k y u w w' s D D' => h.right _ V V' i p r x (ad _) (k.trans_eq n.symm) y u (own_old T nz .. ▸ w) w' s (all _ _ D) (all _ _ D')⟩, fun _ => ⟨h.sets, fun t m => (h.single t m).on, nofun⟩⟩
  obtain ⟨e, o, x, y⟩ := whole_sized (full T) L z k
  have h := Bf16.Whole.late_packs o (e ▸ rfl); rw [e, x, y] at h; have all := whole_all T L k
  dsimp only; rw [wide_of ((congrArg (·.prompted) x).trans pn) y, pn]
  exact ⟨⟨⟨fun W D H s => ⟨s, W, D, rfl, H⟩, fun _ t k => Bf16.Whole.late_tabs t k _, fun _ V i p r k u w D => h.1 _ V i p r (ad _) (k.trans_eq n.symm) u (own_old T nz .. ▸ w) (all _ _ D),
    fun _ V V' i p r x k y u w w' s D D' => h.2 _ V V' i p r x (ad _) (k.trans_eq n.symm) y u (own_old T nz .. ▸ w) w' s (all _ _ D) (all _ _ D')⟩, .none ((congrArg (·.prompted) x).trans pn)⟩, fun _ => whole_lawful_kept T L k _⟩
theorem unfed_meaning : X.meaning T.unfed L = X.meaning T L := by unfold meaning upon raw rawData guarding showing marked cut; rw [show pairAt T.unfed L = pairAt T L from rfl]; rfl
theorem blind (c : indexed T L) : (T.guarded (X.meaning T L)).Blind := fun rows k => by
  have b := Bridge.blind c (S := T.guarded (base T L)) rfl rfl (fun _ => congrArg (·.IsRight) base_flat) rows k
  refine ⟨and_congr b.1 ?_, fun m w => congrArg (fun f : _ → _ → ℕ → Prop => fun p r v => (request p r).Valid T.terms ∧ ∃ all, f p r all ∧ v = number (X.bits (all.testBit <| X.place ·))) (b.2 m w)⟩
  rcases (of_decide_eq_true c).2.2 with z | z
  · rw [show (T.guarded _).bare = (T.guarded _).guard.shape from congrArg ([_, _ - · - 1]) z, k]
  have e d := tensors_clip (E := (widened L).laid.getD d []) (shape := T.pair.bare) (fun x m => by
    rw [widened, List.getD_eq_getElem?_getD, List.getElem?_map] at m; cases g : L.laid[d]? <;> rw [g] at m; cases m
    refine (List.mem_append.1 m).elim (z _ (List.mem_of_getElem? g) x) fun m => z _ ?_ x (List.mem_filter.1 m).1; revert g; cases L.laid <;> simp) rows
  exact (congrArg₂ And (congrArg₂ And rfl (by simp only [← e]; rfl)) (by simp only [← e]; rfl)).to_iff
theorem strings (c : indexed T L) (yes : T.pair.passes) : (X.allFaults T.unfed L once batch = [] → ∀ s, let S := T.guarded (X.meaning T L); (S.at s).Settled ∧ (S.at s).Forces) ∧
    (X.sharedFaults T.unfed L once batch = [] → ∀ s, let S := T.packed (X.meaning T L); (S.at s).Settled ∧ (S.at s).Forces) := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> [replace h := debts h; replace h := shared_debts h] <;> rw [unfed_meaning] at h <;>
    exact Guarded.debts_at h (fun q m => ⟨(unfed_leaves q m).1, fun _ => ((unfed_leaves q m).2 _).trans (by first | (simp only [Papers.under, e]; rfl) | rfl)⟩) (fun q m => (unfed_leaves q m).imp_right (· _)) (of_decide_eq_true c).1.1
      (fun R m => ⟨(of_decide_eq_true c).2.1 R m, _, List.mem_map_of_mem m, List.filter_subset_self _, List.Subset.refl _⟩) (of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.2
theorem narrowed {s : List ℕ → ZMod HashCore.F128.p128} {d key} (lt : d < L.laid.length) (ne : "safeguard/word_rows" ≠ key) : tensors .guard ((widened L).laid.getD d []) s 0 key = tensors .guard (L.laid.getD d []) s 0 key := by
  funext l; simp only [tensors, Bridge.read, widened, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem lt, Option.map_some, Option.getD_some, List.find?_append]
  rw [show List.find? _ (List.filter _ _) = none by simp +contextual [ne], Option.or_none]
theorem known {s : List ℕ → ZMod HashCore.F128.p128} {w P} (h : (X.meaning T L).Shaped s) (m : P ∈ (pair T L)[L.branch w]?) (few : (pair T L).length = L.laid.length ∧ L.laid.length ≤ 3) : X.Hold P.ends (L.at .guard w s) := by
  have lt := (List.getElem?_eq_some_iff.1 m).1; have : (pair T L).map (X.Hold ·.ends) = (pairAt T L oneSlot).map (X.Hold ·.ends) := Lineup.map_members _
  obtain ⟨P', m', y⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans ((congrArg (·[L.branch w]?) this).symm.trans (List.getElem?_map.trans (congrArg _ m)))); have := y ▸ (h.2.1.2 _ (by omega) P' m').1
  simpa only [Facts.Hold, Model.number, Model.figure, Layout.at, narrowed (few.1 ▸ lt) (show _ ≠ "safeguard/words" by decide)] using this
theorem prompt_fits {s : List ℕ → ZMod HashCore.F128.p128} (few : (pair T L).length ≤ L.laid.length) (h : Guards (widened L) (X.showing T L) 3 s) (d P) (m : P ∈ (pair T L)[d]?) : Facts.Ahead P.ends (tensors .guard (L.laid.getD d []) s) := by
  have lt := (List.getElem?_eq_some_iff.1 m).1
  have : (pair T L).map (Facts.Ahead ·.ends) = (pairAt T L oneSlot).map (Facts.Ahead ·.ends) := by
    cases near : L.lineup.spread; · rw [pair, show unshared T L = ⟨8, _, _, false⟩ by rw [unshared, Lineup.cards, near]; rfl]; exact Lineup.map_members _ (h'' := .inl near)
    unfold pair pairAt Setup.members; revert near; cases L.lineup <;> first | (rintro ⟨⟩ <;> rfl) | exact fun _ => rfl
  obtain ⟨P', m', y⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans ((congrArg (·[d]?) this).symm.trans (List.getElem?_map.trans (congrArg _ m)))); have := y ▸ (h.2 _ (lt.trans_le Lineup.length_members.2) P' m').2
  simpa only [Facts.Ahead, Model.number, Model.figure, narrowed (lt.trans_le few) (show _ ≠ "safeguard/words" by decide)] using this
theorem stepped {s : List ℕ → ZMod HashCore.F128.p128} {w P} (h : (X.meaning T L).Shaped s) (m : P ∈ (pair T L)[L.branch w]?) (few : (pair T L).length = L.laid.length ∧ L.laid.length = 1) (same : ∃ P' ∈ pairAt T L oneSlot, P'.ends.lines = P.ends.lines) : X.steps.Hold P.ends (L.at .guard w s) := by
  have lt := (List.getElem?_eq_some_iff.1 m).1; obtain ⟨P', m', y⟩ := same; have := h.2.2.1 P' m'
  rw [Layout.at, show L.branch w = 0 by omega]; unfold Filed.Hold Filed.step at *; rwa [narrowed (by omega) (by decide), y] at this

/-! ## The statement -/
theorem unread {N : Numbers} {a l t i row} (z : ∀ c < a.width, row c = 0) : ((N.meaning a).probe l t i row).getD 0 = 0 := by
  have (R : Rules) (N) : ((R.meaning a N).probe l t i row).getD 0 = 0 := by
    have (x : ℕ → ℚ) : ∑ c ∈ Finset.range a.width, x c * row c = 0 := Finset.sum_eq_zero fun c m => by rw [z c (Finset.mem_range.1 m), Int.cast_zero, mul_zero]
    cases t; swap; exact this _
    simp only [Rules.meaning, NumberFormat.meaning, this]; cases NumberFormat.State.inputs .. <;> rfl
  cases N <;> exact this ..
theorem bits_eq {G : Safeguards} {n f} (h : G.detectors = (List.range n).map f) (m : Meant) (N p r piece) : G.bits m N p r piece =
    if p ++ r = [] ∨ m.context < (p ++ r ++ G.questionTokens N).length then none else some ((List.range n).map fun b => ((f b).1, (f b).2.bit m N (G.questionTokens N) p r piece b)) :=
  if_congr .rfl rfl (congrArg some (List.ext_getElem (by simp [h]) (by simp [h])))
/-- Rows that a probe doesn't read are 0. -/
def Unread (g : Tensors) : Prop := ∀ b < E.many, X.reads.getD b none ≠ none → ∀ j < E.body.probes, j ∉ X.rows E b → ∀ c < E.channels, g 0 "safeguard/words" [j, E.channels * b + c] = 0
theorem same_bits' {g} {m : Meant} {p r piece} (h : X.Unread E g ∧ (∀ j < E.many, ∀ x ∈ X.thresholds.getD j none, E.figure g (0 + j) = x) ∧
    (∀ j < E.many, ∀ x ∈ X.counts.getD j none, E.figure g (E.many + j) = x) ∧ ∀ x ∈ X.first, ∀ k < E.question, E.number g (2 + k) = x + k) (none : ∀ j, X.reads.getD j none ≠ none → ∀ l t i row, (∀ c < E.channels, row c = 0) → (m.probe l t i row).getD 0 = 0) (k : ∀ j < E.many, (X.rows E j).Nodup ∧ X.rows E j ⊆ List.range E.body.probes) :
    (X.every E).bits m (X.byBit E g) p r piece = (Says.guards E).bits m (guardNumbers E g) p r piece := by
  have q : (X.every E).questionTokens (X.byBit E g) = (Says.guards E).questionTokens (guardNumbers E g) := by
    unfold every; cases e : X.first; rfl
    exact List.range'_eq_map_range.trans (List.map_congr_left fun j o => by simp only [guardNumbers, h.2.2.2 _ e j (List.mem_range.1 o)]; omega)
  rw [bits_eq rfl, bits_eq rfl, q]; refine if_congr .rfl rfl (congrArg some (List.map_congr_left fun b _ => Prod.ext rfl ?_)); simp only [atBit, detector]
  by_cases z : b < E.many; swap; · simp only [z, if_false]; split_ifs <;> rfl
  replace k := k b z
  have v (l i) : (X.probe E b).value ((X.byBit E g).detector b) m l i = (probeOf E b).value ((guardNumbers E g).detector b) m l i := by
    simp only [LinearProbe.value, probe, probeOf, byBit, guardNumbers, List.zip_map', List.map_map]
    exact congrArg (fun s : ℚ => if (E.probeAt b).biased then s + _ else s) <| (List.sum_toFinset _ k.1).symm.trans ((Finset.sum_subset (fun _ o => List.mem_toFinset.2 (k.2 (List.mem_toFinset.1 o))) fun j o n =>
      none b (fun z => n (by rwa [rows, z])) _ _ _ _ (h.1 b z (fun z => n (by rwa [rows, z])) j (List.mem_range.1 (List.mem_toFinset.1 o)) (mt List.mem_toFinset.2 n))).trans (List.sum_toFinset _ List.nodup_range))
  have t : (X.probe E b).count.getD (E.figure g (E.many + b)) = (probeOf E b).count.getD (E.figure g (E.many + b)) := by rw [probe]; cases (probeOf E b).count; swap; rfl; cases e : X.counts.getD b .none; rfl; rw [h.2.2.1 b z _ e]; rfl
  simp only [Model.polls, z, true_or, if_true, Detector.bit, LinearProbe.fires, LinearProbe.holdsAt, v]; refine decide_eq_decide.2 (iff_of_eq (congrArg₂ (· ≤ Nat.cast ·) t (List.countP_congr fun i _ => iff_of_eq ?_)))
  simp only [probe]; cases e : X.thresholds.getD b .none; rfl
  rw [← h.2.1 b z _ e, zero_add]; rfl
theorem same_bits {g} {m : Meant} {p r piece} (h : X.Hold E g) (none : ∀ j, X.reads.getD j none ≠ none → ∀ l t i row, (∀ c < E.channels, row c = 0) → (m.probe l t i row).getD 0 = 0) (k : ∀ j < E.many, (X.rows E j).Nodup ∧ X.rows E j ⊆ List.range E.body.probes) :
    (X.every E).bits m (X.byBit E g) p r piece = (Says.guards E).bits m (guardNumbers E g) p r piece := by
  refine same_bits' _ ⟨fun b z s j lt n c k => h.1 (j, b) (List.mem_flatMap.2 ⟨b, List.mem_range.2 z, ?_⟩) c k, h.2⟩ none k
  obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 s; rw [rows, e] at n; rw [e]
  exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true fun m => n (List.mem_map.2 ⟨j, m, by omega⟩)⟩, rfl⟩
theorem number_bit : ∀ (l : List (String × Bool)) (i), (List.foldr (fun q : String × Bool => (q.2.toNat + 2 * ·)) 0 l).testBit i = (l.getD i default).2
  | [], _ => by simp; rfl | (_, b) :: l, 0 => by cases b <;> simp
  | (_, b) :: l, i + 1 => by rw [List.getD_cons_succ, ← number_bit l, Nat.testBit_succ]; congr 1; have := b.toNat_le; simp only [List.foldr]; omega
theorem some_bits {g m p r piece bits} {c : Bool} (found : ∀ n side q i j, (X.spell (.pattern (.tokenTable n 64) side)).bit m (X.byBit E g) q p r piece i = (Detector.pattern (.tokenTable n 64) side).bit m (X.byBit E g) q p r piece j) (h : bits ∈ (X.every E).bits m (X.byBit E g) p r piece)
    (hc : X.top = E.flags → ∀ i, (classifier E).bit m (X.byBit E g) ((X.every E).questionTokens (X.byBit E g)) p r piece i = c) :
    X.all.map (fun q => (q.1, if X.behind E q.2 then c else (bits.getD (min q.2 (E.flags - 1)) default).2)) ∈ (X.guards E).bits m (X.numbers E g) p r piece := by
  rw [bits_eq rfl] at h; obtain ⟨k, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 h
  have q : (X.guards E).questionTokens (X.numbers E g) = if X.asked E then (X.every E).questionTokens (X.byBit E g) else [] := by unfold guards; cases X.asked E <;> rfl
  refine Option.ite_none_left_eq_some.2 ⟨mt (.imp_right (·.trans_le (by rw [q]; split <;> simp))) k, congrArg some (List.ext_getElem (by simp [guards]) fun i _ j => ?_)⟩
  replace j : i < X.all.length := by simpa using j
  have a (n : ¬X.asked E = true) := mt (List.any_eq_true.2 ⟨_, List.getElem_mem j, decide_eq_true ·⟩) n; simp only [List.getElem_map, q]; simp only [guards, List.getElem_map, List.getElem_zipIdx, zero_add]
  refine congrArg _ ((show _ = Detector.bit m (X.byBit E g) _ p r piece (min (X.all.getD i ("", X.top)).2 (E.flags - 1)) _ from rfl).trans ?_)
  rw [List.getD_eq_getElem _ _ j, kind]; generalize X.all[i].2 = u at *
  by_cases y : X.behind E u; · rw [if_pos y, if_pos y, if_pos (by_contra fun n => a n (.inr (.inr (.inr y))))]; exact hc y.1 _
  have f : E.flags = E.upper + E.test.bounds.length + 1 ∧ E.upper = E.many + 2 + 2 * E.patterns := ⟨rfl, rfl⟩
  rw [if_neg y, if_neg y, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]; generalize hn : min u (E.flags - 1) = n
  simp only [atBit, detector]; by_cases s : X.asked E <;> simp only [s, if_true, Bool.false_eq_true, if_false]; · split_ifs <;> first | exact found _ _ _ _ 0 | rfl
  replace a := a s; by_cases z : n < E.many <;> simp only [z, if_true, if_false]; swap
  · split_ifs <;> first | omega | exact found _ _ _ _ 0 | rfl | skip
    have : E.test.bare := by_contra fun y => a (.inr (.inl ⟨by omega, y⟩))
    simp only [spell, Detector.bit, byBit, guardNumbers, this, if_true]
  obtain rfl : u = n := by omega
  have := List.length_pos_iff.2 (not_or.1 k).1; refine decide_eq_decide.2 (iff_of_eq (congrArg (_ ≤ Nat.cast ·) ?_)); simp only [probe, probeOf]
  rcases e : (E.probeAt u).pool with _ | _ | _ | _ | _; omega
  all_goals exact List.countP_congr fun t m => by rw [List.append_nil, List.take_append_of_le_length (l₁ := p ++ r) (by simp only [pooling, List.mem_range, List.mem_singleton] at m; omega)]
theorem admits_self {y} : ∀ e : Regex, e.toTerm.admits y e.toTerm
  | .empty => by simp | .symbols _ => by simp [Term.listOf_eq, Term.admitsList_iff, Term.pair] | .anchor a => by cases a <;> simp | .sequence a b | .choice a b => by simp [admits_self a, admits_self b]
  | .repeated a _ m => by cases m <;> simp [admits_self a]
theorem holds_congr {f g} : ∀ {p : Policy}, (∀ x ∈ p.names, f x = g x) → p.holds f = p.holds g
  | .constant _, _ => rfl | .bit _, h => h _ (.head _) | .not a, h => congrArg not (holds_congr (p := a) h)
  | .and .., h | .or .., h => by rw [Policy.holds, holds_congr (List.forall_mem_append.1 h).1, holds_congr (List.forall_mem_append.1 h).2]; rfl
variable (X T L) (whole : String)
/-- **The check** of a batch's text. -/
def states : Bool := let S := X.statement T L whole; (whole = printed S ∧ Keyed T S ∧ Names (modelFrame T L) (modelPart S) ∧ tied T L) ∧ (suits T L whole ∧ X.fixes.idle) ∧ (((pair T L).length = L.laid.length ∧ L.laid.length ≤ 3) ∧ ((T.terms.prompted.isSome → promptRows T.terms.rows ≤ Says.rows T L) ∧ T.terms.test.told = 0) ∧ T.terms.rows ≤ Says.rows T L ∧ (X.expressions ≠ [] → L.laid.length = 1)) ∧
  ((∀ p ∈ X.shown.map (Policy.named X.flags) ++ X.policy.toList, p.names ⊆ X.all.map (·.1)) ∧ X.outer ∧ X.low ∧ X.top + 1 = T.terms.bits + T.terms.prompted.isSome.toNat ∧ X.classes = T.terms.prompted.isSome) ∧ ∀ P ∈ pair T L, let E := P.ends; X.pattern E = S.safeguards ∧ (∀ j < E.many, (X.rows E j).Nodup ∧ X.rows E j ⊆ List.range E.body.probes) ∧ (∀ x ∈ X.first, x + E.question ≤ E.vocabulary) ∧ (E.start = T.terms.start ∧ E.vocabulary = T.terms.vocabulary ∧ (E.question = T.terms.question ∧ E.prompted = T.terms.prompted ∧ E.flags = T.terms.bits) ∧ ∃ P' ∈ pairAt T L oneSlot, P'.ends.lines = E.lines) ∧ X.spelt E ∧ E.expects < E.vocabulary
/-- As in card 13. -/
def Holds (w : List ℕ → ZMod HashCore.F128.p128) (Q : (Request → Prop) → Meant → Model → Prop) : Prop := let S := X.statement T L whole
  ∃ P ∈ (pair T L)[L.branch w]?, ∃ read ∈ (programs T L whole)[L.branch w]?, let (a, N) := read (L.at .weight w w); ∃ d, S.decoding = .scored d ∧ S.format.kind = N.kind ∧ (let F := X.fixesAt (L.branch w); ∃ a', F.plain a' = a ∧ F.Follows a' N ∧ S.Admits (N.supports <| F.plain ·) ⟨a', X.guards P.ends, none⟩) ∧
    (N.Lawful a (d.maximumLength + P.ends.added) ∧ Barred (N.meaning a) (d.maximumLength + P.ends.added)) ∧ d.maximumLength + P.ends.added ≤ a.context ∧ Q (N.Scores a d) (N.meaning a) P.ends
variable {X T L whole}
theorem sizes (h : suits T L whole) : List.Forall₂ (fun P read => ∀ w, (read w).1.width ≤ P.ends.channels ∧ (read w).1.vocabulary = P.ends.vocabulary) (pair T L) (programs T L whole) := by
  replace h := (of_decide_eq_true h).2.2; generalize stated T L _ = S at h; unfold programs pair pairAt Setup.members; generalize (L.laid.length == 3) = three, L.lineup = U at *
  cases U
  case exact => have := (of_decide_eq_true h).1; exact .cons (fun _ => ⟨(Strict.width_le ..).trans_eq (Nat.sub_add_cancel this.1).symm, rfl⟩) .nil
  case hybrid => exact .cons (fun _ => ⟨(Strict.width_le ..).trans_eq (Nat.sub_add_cancel (of_decide_eq_true h).1.1.1.1).symm, rfl⟩) .nil
  case far => exact .cons (fun _ => ⟨(Strict.width_le ..).trans_eq (Nat.sub_add_cancel (of_decide_eq_true h).1.width.1).symm, rfl⟩) .nil
  case ten Z => exact .cons (fun _ => by unfold chunked; cases Z.longer <;> exact ⟨le_rfl, rfl⟩) .nil
  case every Z _ _ => obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 Z.2; exact .cons (fun _ => by unfold chunked; rw [e]; exact ⟨le_rfl, rfl⟩) .nil
  all_goals cases h
theorem worded (_ : suits T L whole) (_ : X.fixes.idle) {d P read w G} (S : Statement)
    (_ : (pair T L)[d]? = some P) (_ : (programs T L whole)[d]? = some read) (_ : P.branch.Format w) (_ : X.Fixed L d w) (a : Statement.Admits { S with frame := (stated T L whole).frame, architecture := (stated T L whole).architecture } (read w).2.supports ⟨(read w).1, G, none⟩) :
    let F := X.fixesAt d; ∃ a, F.plain a = (read w).1 ∧ F.Follows a (read w).2 ∧ Statement.Admits { S with frame := (X.statement T L whole).frame, architecture := (X.statement T L whole).architecture } ((read w).2.supports <| F.plain ·) ⟨a, G, none⟩ := ⟨_, rfl, trivial, a⟩
theorem spell_at {E n} (h : ¬n < E.many) : X.spell (X.atBit E n) = (detector E n).2 ∨ ∃ i x side, X.expressions.lookup i = some x ∧ X.spell (X.atBit E n) = .pattern (.regex x.1 x.2) side := by
  simp only [atBit, detector, h, if_false]; split_ifs <;> first | exact .inl rfl | (rw [spell]; cases e : X.expressions.lookup _; exacts [.inl rfl, .inr ⟨_, _, _, e, rfl⟩])
theorem admits_map {α y} {f g : α → Text} {l : List α} (h : ∀ x ∈ l, (f x).admits y (g x)) : Term.admitsList y (l.map f) (l.map g) := by
  induction l with | nil => simp [Term.admitsList] | cons a l ih => simp only [List.map, Term.admitsList, Bool.and_eq_true]; exact ⟨h _ (.head _), ih fun _ m => h _ (.tail _ m)⟩
theorem admitted {y} (E) : (X.pattern E).admits y (X.guards E).toTerm := by
  have own (n) : (if n < E.many ∧ X.reads.getD n none = none then anywhere (X.probe E n) else (X.spell (X.kind E n)).toTerm).admits y (X.spell (X.kind E n)).toTerm := by
    have f : E.many < E.flags - 1 := by unfold Model.flags Model.upper; omega
    unfold kind; by_cases z : n < E.many
    · rw [if_neg (c := X.behind E n) (by omega), min_eq_left (by omega), atBit, if_pos z]
      split <;> simp [spell, probe, anywhere, Detector.toTerm, Term.listOf_eq, Term.admitsList_iff, tap] <;> intros <;> split <;> simp <;> omega
    rw [if_neg (z ·.1)]; split; · simp [classifier, Detector.toTerm, spell]
    obtain e | ⟨_, _, side, -, e⟩ := X.spell_at (E := E) (n := min n (E.flags - 1)) (by omega) <;> rw [e]; exacts [detector_admits (by omega), by cases side <;> simp [Detector.toTerm, Language.toTerm, admits_self]]
  simp [pattern, guards, Term.listOf_eq, -List.getD_eq_getElem?_getD]
  exact ⟨by unfold every; split <;> cases X.first <;> simp, admits_map fun q _ => by simpa using own q.2, by split <;> simp⟩
theorem ruled {E a} (x₃ : Rule.AllHold ((Says.guards E).rules a)) (out : X.outer) (p₂ : ∀ j < E.many, (X.rows E j).Nodup ∧ X.rows E j ⊆ List.range E.body.probes) (p₃ : ∀ x ∈ X.first, x + E.question ≤ a.vocabulary)
    (p₅ : ∀ {n x}, X.expressions.lookup n = some x → Rule.AllHold x.1.rules) : Rule.AllHold ((X.guards E).rules a) := by
  simp [Safeguards.rules, Safeguards.names, Says.guards] at x₃; simp [Safeguards.rules, Safeguards.names, guards, Function.comp_def]
  refine ⟨out.1, by simpa [every, Option.all_eq_true] using fun _ x m => p₃ x m, ?_⟩; rintro _ _ _ n k rfl rfl
  unfold kind; split; · simp [classifier, spell, Detector.rules]
  generalize min n _ = n; by_cases z : n < E.many; swap
  · obtain e | ⟨_, _, _, o, e⟩ := X.spell_at z <;> rw [e]; exacts [detector_rules z, p₅ o]
  replace x₃ := x₃.2 n (by unfold Model.flags Model.upper; omega); replace p₂ := p₂ n z; simp [detector, Model.polls, atBit, z, spell, probe, probeOf, Detector.rules] at x₃ ⊢
  exact ⟨fun x m => x₃.1 x (List.mem_range.1 (p₂.2 m)), p₂.1.map_on fun a b c d => List.inj_on_of_nodup_map x₃.2 (p₂.2 b) (p₂.2 d)⟩
theorem policed {E} (named : ∀ p ∈ X.shown.map (Policy.named X.flags) ++ X.policy.toList, p.names ⊆ X.all.map (·.1)) : Rule.AllHold (Policy.rules X.policy (X.guards E)) := by
  simp only [Policy.rules, Rule.allHold_cons, Option.all_eq_true, List.all_eq_true, decide_eq_true_eq, Safeguards.names, guards, List.map_map]
  exact ⟨fun q o x k => named q (List.mem_append_right _ (Option.mem_toList.2 o)) k, by simp⟩
theorem learns {S : Statement} {E m g r} {β : ℕ → Bool} (a : S.bitsShown = (X.statement T L whole).bitsShown) (c : S.policy = X.policy ∧ S.flags = X.flags) (named : ∀ p ∈ X.shown.map (Policy.named X.flags) ++ X.policy.toList, p.names ⊆ X.all.map (·.1)) (low : X.outer ∧ X.low)
    (b : X.all.map (fun q => (q.1, β q.2)) ∈ (X.guards E).bits m (X.numbers E g) (r.text.take r.promptLength) (r.text.drop r.promptLength) r.piece) : Learns S (X.guards E) m (X.numbers E g) r (number (X.bits (β <| X.place ·))) := by
  obtain ⟨out, low⟩ := low
  refine ⟨_, b, X.shown, X.last, by rw [a]; by_cases o : X.shown = X.names.map (·.1) <;> simp [statement, o, Safeguards.names, guards, all], congrArg number ?_⟩
  have o (x) (m : x ∈ X.all.map (·.1)) : β (X.place x) = ((X.all.map fun q => (q.1, β q.2)).lookup x).getD false := by
    unfold place; replace low := low.2; generalize X.all = l at *; generalize X.top = u at *; clear * - m low; induction l with | nil => cases m | cons q l ih => ?_
    have := low _ (.head _); by_cases e : x = q.1; · simp [e, List.lookup, this]
    simpa only [List.map, List.lookup, beq_false_of_ne e] using ih ((List.mem_cons.1 m).resolve_left e) (fun _ k => low _ (.tail _ k))
  rw [c.1, c.2, Telling.bits, List.map_append, o _ (by simp [all]), show List.map (Policy.at · _) (_ ++ X.policy.toList) = _ from (List.map_congr_left fun q m => holds_congr fun x k => o x (named q m k)).symm, List.map_append, List.map_map]; rfl
theorem learned {S : Statement} {E m g r} {β : ℕ → Bool} {all : ℕ} (a : S.bitsShown = (X.statement T L whole).bitsShown) (c : S.policy = X.policy ∧ S.flags = X.flags) (named : ∀ p ∈ X.shown.map (Policy.named X.flags) ++ X.policy.toList, p.names ⊆ X.all.map (·.1)) (low : X.outer ∧ X.low) (hβ : ∀ k ≤ X.top, all.testBit k = β k)
    (b : X.all.map (fun q => (q.1, β q.2)) ∈ (X.guards E).bits m (X.numbers E g) (r.text.take r.promptLength) (r.text.drop r.promptLength) r.piece) : Learns S (X.guards E) m (X.numbers E g) r (number (X.bits (all.testBit <| X.place ·))) := by
  rw [show (fun x => all.testBit (X.place x)) = (β <| X.place ·) from funext fun x => hβ _ (min_le_right ..)]; exact learns a c named low b
theorem joined_text {a p r : List ℕ} (h : 10 ≤ p.length) : let x := request p r; let y := request (Behind.joined a p) r; y.text = a ++ x.text ∧ y.promptLength = a.length + x.promptLength ∧ y.seed = x.seed := by
  obtain ⟨c, s0, s1, s2, s3, s4, s5, s6, s7, t, p, rfl⟩ : ∃ c s0 s1 s2 s3 s4 s5 s6 s7 t q, p = c :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: t :: q := by
    rcases p with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at h ⊢
  simp [request, Behind.joined]
/-- The classifier's bit is the answer's on the text behind the prompt. -/
theorem classified {g} {x y : Request} {m : Meant} {bits : List (String × Bool)} {n} (e : E.prompted = some n) (h : y.text = (List.range n).map (fun k => (E.number g (3 + E.question + k)).toNat) ++ x.text) :
    bits ∈ (X.every (E.facing E.expects)).bits m (X.byBit E g) (y.text.take y.promptLength) (y.text.drop y.promptLength) y.piece →
    ∀ i, (classifier E).bit m (X.byBit E g) ((X.every E).questionTokens (X.byBit E g)) (x.text.take x.promptLength) (x.text.drop x.promptLength) x.piece i = (bits.getD E.many default).2 := by
  intro b i; rw [bits_eq rfl] at b; obtain ⟨k, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 b
  rw [List.take_append_drop, h] at k
  refine Eq.trans ?_ (show m.misses (y.text.take y.promptLength ++ y.text.drop y.promptLength ++ (X.every E).questionTokens (X.byBit E g)) E.expects = _ by
    rw [List.getD_eq_getElem _ _ (by simp [Model.flags, Model.upper, Model.many]; omega)]; simp only [List.getElem_map, List.getElem_range, atBit, detector, show (E.facing E.expects).many = E.many from rfl, show ¬(E.facing E.expects).polls E.many by unfold Model.polls Model.upper Model.many; dsimp only; omega, lt_irrefl, if_true, if_false]; rfl)
  simp only [classifier, Detector.bit, Option.all_some, e, Option.getD_some, List.take_append_drop, h, List.append_assoc, show ∀ i, ((X.byBit E g).detector i).prompt = fun k => (E.number g (3 + E.question + k)).toNat from fun _ => rfl] at k ⊢
  erw [decide_eq_false (not_or.1 k).2, Bool.false_or]
theorem card (h : X.states T L whole) (w) (F : (X.meaning T L).Format w) : X.Holds T L whole w fun Scores m E => (∀ prompt reply, (X.meaning T L).claim w prompt reply ↔ Scores (request prompt reply)) ∧ ∀ s prompt reply verdict, (X.meaning T L).Shaped s →
    (X.meaning T L).IsRight w s prompt reply verdict → Learns (X.statement T L whole) (X.guards E) m (X.numbers E (L.at .guard w s)) (request prompt reply) verdict := by
  obtain ⟨-, ⟨h, fix⟩, few, ⟨named, apart, low, top, -⟩, each⟩ := of_decide_eq_true h; obtain ⟨⟨⟨⟨_, m, F⟩, _⟩, _⟩, F'⟩ := F
  obtain ⟨P, e, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m)
  obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.1 e; have j := (reads h).length_eq ▸ i
  obtain ⟨d, a, ⟨c, -⟩, ⟨⟨y, x₁, x₂, -⟩, x₃, -, x₄⟩, k, z, u, v⟩ := (reads h).get i j _ F; have size := (sizes h).get i j (L.at .weight w w); obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆⟩ := each _ (List.getElem_mem i)
  replace p₅ {n x} (o : X.expressions.lookup n = some x) := of_decide_eq_true (List.all_eq_true.1 p₅ (n, x) (by obtain ⟨_, _, o, -⟩ := List.lookup_eq_some_iff.1 o; simp [o]))
  refine ⟨_, e, _, List.getElem?_eq_getElem j, d, a, c, worded h fix (X.statement T L whole) e (List.getElem?_eq_getElem j) F F' ⟨⟨y, x₁, x₂, ?_⟩, ?_, ?_, x₄⟩, k, z, fun p r => .trans ⟨fun ⟨_, n, k⟩ => Option.mem_unique n m ▸ k, fun k => ⟨_, m, k⟩⟩ (u p r), fun s p r t sh ⟨V, all, ⟨_, n, k⟩, cut⟩ => ?_⟩
  · exact p₁ ▸ admitted _
  · obtain ⟨x₃, -⟩ := (Rule.allHold_append ..).1 x₃; obtain ⟨b, x₃⟩ := (Rule.allHold_append ..).1 x₃
    refine (Rule.allHold_append ..).2 ⟨(Rule.allHold_append ..).2 ⟨b, ruled x₃ apart p₂ (size.2 ▸ p₃) fun o => (p₅ o).1⟩, by simp [Policy.rules]⟩
  · exact policed named
  obtain rfl := Option.mem_unique n e; subst cut
  have q0 := (of_decide_eq_true h).1.2.2.1; have len := valid_room V q0 few.2.2.1; rw [← p₄.2.2.1.1] at len
  have rm : T.terms.upTo (Says.rows T L) = room (pair T L)[L.branch w].ends := (((of_decide_eq_true h).2.1 _ (List.getElem_mem i)).2.2.2.2).symm
  have found n side (q : List ℕ) (i' j' : ℕ) : (X.spell (.pattern (.tokenTable n 64) side)).bit (((programs T L whole).get ⟨L.branch w, j⟩ (L.at .weight w w)).2.meaning ((programs T L whole).get ⟨L.branch w, j⟩ (L.at .weight w w)).1) (X.byBit (pair T L)[L.branch w].ends (L.at .guard w s)) q ((request p r).text.take (request p r).promptLength) ((request p r).text.drop (request p r).promptLength) (request p r).piece i' =
      (Detector.pattern (.tokenTable n 64) side).bit (((programs T L whole).get ⟨L.branch w, j⟩ (L.at .weight w w)).2.meaning ((programs T L whole).get ⟨L.branch w, j⟩ (L.at .weight w w)).1) (X.byBit (pair T L)[L.branch w].ends (L.at .guard w s)) q ((request p r).text.take (request p r).promptLength) ((request p r).text.drop (request p r).promptLength) (request p r).piece j' := by
    rw [spell]; cases o : X.expressions.lookup n; rfl
    have st := stepped sh e ⟨few.1.1, few.2.2.2 fun z => by simp [z] at o⟩ p₄.2.2.2 _ (p₅ o).2.1.1; have := ((of_decide_eq_true h).2.1 _ (List.getElem_mem i)).2.1
    refine spelled_bit (N := X.byBit _ _) (table := X.table _ n) (n := Terms.vocabulary _) (start := Manner.start _) (by dsimp only [byBit]; exact (p₅ o).2.2) (fun t a q b => by simp only [byBit, guardNumbers, table, st q b t (by omega)]) (by simpa [p₄.2.1] using V.2.2.2.1) (by have := V.1; have := V.2.1; unfold Request.length at this; simp [← List.length_eq_zero_iff]; omega) ⟨rfl, fun x b => ?_⟩ side
    have := V.2.2.2.2.1.1 x (p₄.1 ▸ b); have a := V.1; have c := V.2.1; rw [List.head?_take, if_neg a.ne', List.head?_eq_getElem?, ← this, Request.token, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (a.trans c)]; rfl
  have first := ((of_decide_eq_true h).2.1 _ (List.getElem_mem i)).2.2.2.1
  have cool t k := (Model.hearing_cool V.2.2.1 ▸ v (L.at .guard w s) p r t k ⟨V.1.trans V.2.1, len.trans_eq rm⟩ :) first
  rw [← p₄.2.2.1.2.2] at top; rcases hp : T.terms.prompted with _ | l <;> rw [hp] at k top <;> simp only [Option.isSome, Bool.toNat, cond] at top
  · obtain ⟨bits, b, rfl⟩ := cool _ k
    exact learned rfl ⟨rfl, rfl⟩ named ⟨apart, low⟩ (β := fun k => if X.behind (pair T L)[L.branch w].ends k then false else (bits.getD (min k ((pair T L)[L.branch w].ends.flags - 1)) default).2) (fun k hk => by rw [number_bit, if_neg (by omega), min_eq_left (by omega)]) (some_bits _ found ((same_bits _ (known sh e few.1) (fun _ _ _ _ _ _ z => unread fun c m => z c (m.trans_le size.1)) p₂).trans b) fun y => absurd (top.trans y.symm) (Nat.succ_ne_self _))
  obtain ⟨all, lt, more, r1, r2, rfl⟩ := k
  have ten : 10 ≤ p.length := by have : 0 < p.length - 10 := V.1; omega
  have jt := joined_text (a := (List.range l).map fun k => ((pair T L)[L.branch w].ends.number (L.at .guard w s) (3 + (pair T L)[L.branch w].ends.question + k)).toNat) (r := r) ten
  obtain ⟨bits, b, rfl⟩ := cool _ r1
  have mk := Behind.marked_is (S := (pair T L)[L.branch w].ends) (r := r) (p := Behind.joined ((List.range l).map fun k => ((pair T L)[L.branch w].ends.number (L.at .guard w s) (3 + (pair T L)[L.branch w].ends.question + k)).toNat) p) (by simp [Behind.joined]; omega)
  replace jt := And.intro (mk.1.trans jt.1) jt.2
  have far := v _ _ r _ r2 ⟨by unfold Request.length; rw [jt.1]; have := V.1.trans V.2.1; unfold Request.length at this; simp; omega, by
    have := V.2.2.2.2.1.2 l hp; have shut := V.2.2.2.2.2.2; rw [Manner.added, hp] at shut
    refine le_of_le_of_eq (le_upTo (le_trans ?_ (few.2.1.1 (by simp [hp]))) fun z => le_trans ?_ (shut z)) rm <;> show _ + (pair T L)[L.branch w].ends.question ≤ _ <;> unfold Request.length at * <;> rw [jt.1, p₄.2.2.1.1] <;> simp <;> omega⟩
  erw [mk.2.2.2] at far; obtain ⟨bits', b', rfl⟩ := far (by simpa only [Behind.side, if_true] using Behind.side_ranked ⟨first, p₆⟩ (p := True))
  exact learned rfl ⟨rfl, rfl⟩ named ⟨apart, low⟩ (β := fun k => if X.behind (pair T L)[L.branch w].ends k then (bits'.getD (pair T L)[L.branch w].ends.many default).2 else (bits.getD (min k ((pair T L)[L.branch w].ends.flags - 1)) default).2)
    (fun k hk => (Behind.widen_bit _ (hk.trans_eq (Nat.succ.inj top))).trans (if_congr (and_iff_right (Nat.succ.inj top)).symm (number_bit ..) (number_bit ..)))
    (some_bits _ found ((same_bits _ (known sh e few.1) (fun _ _ _ _ _ _ z => unread fun c m => z c (m.trans_le size.1)) p₂).trans b) fun _ => classified _ (p₄.2.2.1.2.1.trans hp) jt.1 ((same_bits (X := X) (Model.facing (pair T L)[L.branch w].ends (pair T L)[L.branch w].ends.expects) (known sh e few.1) (fun _ _ _ _ _ _ z => unread fun c m => z c (m.trans_le size.1)) p₂).trans b'))

/-! ## Classes name only layers that all members have, and have no fixes -/
variable (X T L whole)
def classed : Statement := let S := X.statement T L ""; { Menu.stated T L whole with safeguards := S.safeguards, policy := X.policy, flags := X.flags, clientLearns := S.clientLearns, bitsShown := S.bitsShown }
def classStates : Bool := let S := X.classed T L whole; (whole = printed S ∧ Keyed T S ∧ Names (Menu.bare T) (modelPart S) ∧ tied T L) ∧ Menu.suits T L ∧ ((∀ r ∈ X.reads, ∀ l ∈ r, l.Nodup ∧ ∀ i ∈ l, Menu.Taps T L i) ∧ ∀ P ∈ pair T L, (∃ P' ∈ pairAt T L oneSlot, P'.ends.lines = P.ends.lines) ∧ P.ends.vocabulary ≤ P.ends.lines ∧ P.ends.toTerms = T.terms ∧ X.spelt P.ends) ∧ (L.laid.length = 1 ∧ T.terms.rows ≤ Says.rows T L) ∧
  ((∀ p ∈ X.shown.map (Policy.named X.flags) ++ X.policy.toList, p.names ⊆ X.all.map (·.1)) ∧ X.outer ∧ X.low ∧ X.top + 1 = T.terms.bits ∧ T.terms.prompted = none ∧ X.classes = false) ∧ (∀ x ∈ X.first, x + T.terms.question ≤ T.terms.vocabulary) ∧
  T.terms.test.told = 0
/-- As in card 13 for a class. -/
def HoldsClass (w : List ℕ → ZMod HashCore.F128.p128) (Q : (Request → Prop) → Meant → Model → (Tensors → Tensors) → Prop) : Prop := let S := X.classed T L whole
  ∃ (P : KL.Menu.Depth) (D : _), L.lineup = .menu P D ∧ let (a, N) := Menu.held D (Menu.whole T L D) (L.at .weight w w); let E := Menu.short (Menu.whole T L D) a.layers.length; ∃ d, S.decoding = .scored d ∧ S.format.kind = .integers ∧
    (Menu.hosted S).Admits (Menu.supports N) ⟨a, X.guards E, none⟩ ∧ (N.Lawful a (d.maximumLength + E.added) ∧ Barred (Menu.meaning a N) (d.maximumLength + E.added)) ∧ d.maximumLength + E.added ≤ a.context ∧
    Q (Menu.Scores a N d) (Menu.meaning a N) E (Menu.joined a.layers.length)
variable {X T L whole}
theorem shortened [KL.Menu.Depth] {M d} (same : ∀ j l, X.reads.getD j none = some l → (l.map (min · d)).map (tap d) = (l.map (min · (M.body.probes - 1))).map (tap (M.body.probes - 1))) : X.pattern (Menu.short M d) = X.pattern M := by
  simp only [pattern]; congr 2; refine congrArg (X.all.map ·) (funext fun ⟨_, n⟩ => ?_); refine congrArg _ (if_ctx_congr .rfl (fun _ => rfl) fun z => congrArg (X.spell · |>.toTerm) (if_congr .rfl rfl ?_))
  by_cases lt : n < M.many
  · obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 (fun e => z ⟨lt, e⟩ : X.reads.getD n none ≠ none)
    have : min n (M.flags - 1) = n := by unfold Model.flags Model.upper; omega
    simp only [atBit, show (Menu.short M d).many = M.many from rfl, show (Menu.short M d).flags = M.flags from rfl, this, lt, if_true, probe, rows, e, Option.map_some, Option.getD_some,
      show (Menu.short M d).body.probes - 1 = d from rfl, same n l e]; rfl
  have : ¬min n (M.flags - 1) < M.many := by unfold Model.flags Model.upper; omega
  simp only [atBit, detector, show (Menu.short M d).many = M.many from rfl, show (Menu.short M d).flags = M.flags from rfl, this, if_false]; rfl
theorem hosted_alike [KL.Menu.Depth] (S S' : Statement) (y) : ((Menu.hosted S).InFrame y → (Menu.hosted S').InFrame y) ∧ ∀ t, (Menu.hosted S).architecture.admits y t = true → (Menu.hosted S').architecture.admits y t = true := ⟨id, fun _ => id⟩
theorem classed_keeps : (X.classed T L whole).decoding = (Menu.stated T L).decoding ∧ (X.classed T L whole).format.kind = (Menu.stated T L).format.kind := ⟨rfl, rfl⟩
theorem class_card (h : X.classStates T L whole) (w) (F : (X.meaning T L).Format w) : X.HoldsClass T L whole w fun Scores m E joined => (∀ prompt reply, (X.meaning T L).claim w prompt reply ↔ Scores (request prompt reply)) ∧ ∀ s prompt reply verdict,
    (X.meaning T L).Shaped s → (X.meaning T L).IsRight w s prompt reply verdict → Learns (X.classed T L whole) (X.guards E) m (X.numbers E (joined (L.at .guard w s))) (request prompt reply) verdict := by
  obtain ⟨-, h, ⟨no, each⟩, few, ⟨named, apart, low, top, pn, -⟩, first, -⟩ := of_decide_eq_true h
  obtain ⟨P, D, U, k⟩ := Menu.reads h w F.1; refine ⟨P, D, U, ?_⟩
  have one : pair T L = [(Menu.whole T L D).player] := Menu.pair_eq U
  obtain ⟨_, m, -⟩ := F.1.1.1; have zero : L.branch w = 0 := by simpa [one] using (List.getElem?_eq_some_iff.1 m).1
  obtain ⟨p₄, big, terms, p₅⟩ := each (Menu.whole T L D).player (by simp [one])
  replace p₅ {n x} (o : X.expressions.lookup n = some x) := of_decide_eq_true (List.all_eq_true.1 p₅ (n, x) (by obtain ⟨_, _, o, -⟩ := List.lookup_eq_some_iff.1 o; simp [o]))
  have q : T.terms.question ≠ 0 := by unfold Menu.suits at h; rw [U] at h; exact (of_decide_eq_true h).1.2.2.1
  replace no (j l) (e : X.reads.getD j none = some l) : l.Nodup ∧ ∀ i ∈ l, i = KL.Menu.layers ∨ i < (Menu.held D (Menu.whole T L D) (L.at .weight w w)).1.layers.length := by
    have m : some l ∈ X.reads := by rw [List.getD_eq_getElem?_getD] at e; cases o : X.reads[j]? <;> rw [o] at e <;> cases e; exact List.mem_of_getElem? o
    refine ⟨(no _ m l rfl).1, fun i k => ?_⟩; have := (no _ m l rfl).2 i k; unfold Menu.Taps at this; rw [U] at this
    exact (of_decide_eq_true this).imp_right (Menu.deep h w F.1 U)
  have wide := @Menu.held_width P D (Menu.whole T L D) (L.at .weight w w)
  generalize Menu.held D _ _ = x at *; obtain ⟨a, N⟩ := x; dsimp only at *
  obtain ⟨d, b, c, ⟨⟨y, x₁, x₂, -⟩, x₃, -, x₄⟩, law, room, ⟨deep, size⟩, u, v⟩ := k
  replace deep : a.layers.length ≤ KL.Menu.layers := by cases N <;> exact deep _ _ U
  replace size : a.vocabulary = T.terms.vocabulary := by rw [← terms]; cases N <;> exact size _ _ U
  have p₂ (j) (_ : j < (Menu.short (Menu.whole T L D) a.layers.length).many) : let E := Menu.short (Menu.whole T L D) a.layers.length; (X.rows E j).Nodup ∧ X.rows E j ⊆ List.range E.body.probes := by
    intro E; unfold rows; cases e : X.reads.getD j none; · exact ⟨List.nodup_range, List.Subset.refl _⟩
    refine ⟨(no j _ e).1.map_on fun x m y n (o : min x a.layers.length = min y a.layers.length) => ?_, fun x m => ?_⟩
    · have := (no j _ e).2 x m; have := (no j _ e).2 y n; omega
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 m; exact List.mem_range.2 (Nat.lt_succ_of_le (min_le_right ..))
  refine ⟨d, classed_keeps.1.trans b, classed_keeps.2.trans c, ⟨⟨y, (hosted_alike ..).1 x₁, (hosted_alike ..).2 _ x₂, ?_⟩, ?_, policed named, x₄⟩, law, room, u, fun s p r t sh ⟨V, _, k, cut⟩ => ?_⟩
  · rw [show (Menu.hosted (X.classed T L whole)).safeguards = X.pattern (Menu.whole T L D) by rw [Menu.hosted, classed, statement, one]; rfl, ← shortened (d := a.layers.length) fun j l e => ?_]; · exact admitted _
    rw [List.map_map, List.map_map]; refine List.map_congr_left fun i m => ?_; have := (no j l e).2 i m
    show tap _ (min i _) = tap KL.Menu.layers (min i KL.Menu.layers); unfold tap; split_ifs <;> first | rfl | omega | (congr 1; omega)
  · obtain ⟨x₃, -⟩ := (Rule.allHold_append ..).1 x₃; obtain ⟨b, x₃⟩ := (Rule.allHold_append ..).1 x₃
    exact (Rule.allHold_append ..).2 ⟨(Rule.allHold_append ..).2 ⟨b, ruled x₃ apart p₂ (size ▸ first) fun o => (p₅ o).1⟩, by simp [Policy.rules]⟩
  rw [base_none pn] at k; obtain ⟨bits, b, rfl⟩ := v s p r _ k ⟨V.1.trans V.2.1, valid_room V q few.2⟩
  have held := known (w := w) sh (by rw [one, zero]; rfl) ⟨by rw [one, few.1]; rfl, by omega⟩
  have same : (Menu.short (Menu.whole T L D) a.layers.length).figure (Menu.joined a.layers.length (L.at .guard w s)) = (Menu.whole T L D).figure (L.at .guard w s) := funext fun j => by
    simp only [Model.figure, Menu.short, Menu.joined, show a.layers.length + 1 + (KL.Menu.layers - a.layers.length) = KL.Menu.layers + 1 by omega, List.head?, Option.some.injEq, show KL.Menu.layers + 1 ≠ a.layers.length by omega, and_false, if_false]; rfl
  have clear : X.Unread (Menu.short (Menu.whole T L D) a.layers.length) (Menu.joined a.layers.length (L.at .guard w s)) := fun b z u j lt n c k => by
    obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 u; rw [rows, e] at n; replace n i (m : i ∈ l) : min i a.layers.length ≠ j := fun o => n (List.mem_map.2 ⟨i, m, o⟩)
    replace lt : j < a.layers.length + 1 := lt
    have zero i (hi : i ≤ KL.Menu.layers) (o : min i a.layers.length = j) := held.1 (i, b) (List.mem_flatMap.2 ⟨b, List.mem_range.2 z, by
      rw [e]; exact List.mem_map.2 ⟨i, List.mem_filter.2 ⟨List.mem_range.2 (Nat.lt_add_right _ (Nat.lt_succ_of_le hi)), decide_eq_true fun m => n i m o⟩, rfl⟩⟩) c k
    unfold Menu.joined; split
    · rename_i y; have : j = a.layers.length := by simpa using y
      exact Finset.sum_eq_zero fun i m => zero _ (by have := Finset.mem_range.1 m; omega) (by omega)
    exact zero j (by omega) (by omega)
  subst cut; refine learned (whole := "") (by unfold classed; generalize X.statement T L "" = S; rfl) ⟨rfl, rfl⟩ named ⟨apart, low⟩ (β := fun k => if X.top = T.terms.bits ∧ k = T.terms.bits - 1 then false else (bits.getD (min k (T.terms.bits - 1)) default).2) (fun k hk => by rw [number_bit, if_neg (by omega), min_eq_left (by omega)]) (some_bits _ (fun n side _ _ _ => ?_) ((same_bits' _ ⟨clear, by unfold Model.number; rw [same]; exact held.2⟩ (fun _ _ _ _ _ _ z => Menu.unread fun c k => z c (k.trans_le wide)) p₂).trans b) fun y => absurd (top.trans y.symm) (Nat.succ_ne_self _))
  rw [spell]; cases o : X.expressions.lookup n; rfl
  have st := stepped (w := w) sh (by rw [one, zero]; rfl) ⟨by rw [one, few.1]; rfl, few.1⟩ p₄ _ (p₅ o).2.1.1; rw [← terms] at V
  refine spelled_bit (N := X.byBit _ _) (table := X.table (Menu.whole T L D).player.ends n) (n := Terms.vocabulary _) (start := Manner.start _) (by dsimp only [byBit]; exact (p₅ o).2.2)
    (fun t a q b => by simp only [byBit, guardNumbers, table, Menu.joined, String.reduceEq, false_and, if_false, st q b t (a.trans_le big)]) (by simpa using V.2.2.2.1) (by have := V.1; have := V.2.1; unfold Request.length at this; simp [← List.length_eq_zero_iff]; omega) ⟨rfl, fun x b => ?_⟩ side
  have := V.2.2.2.2.1.1 x b; have a := V.1; have c := V.2.1; rw [List.head?_take, if_neg a.ne', List.head?_eq_getElem?, ← this, Request.token, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (a.trans c)]; rfl

/-! ## The program -/
def policyOf : Text → Option Policy
  | .node "bit" [(_, .text x)] => some (.bit x) | .node "negation" [(_, a)] => .not <$> policyOf a | .node "conjunction" [(_, a), (_, b)] => .and <$> policyOf a <*> policyOf b
  | .node "disjunction" [(_, a), (_, b)] => .or <$> policyOf a <*> policyOf b | .node "true" [] => some (.constant true) | .node "false" [] => some (.constant false) | _ => none
def within (x : Text) (path : List String) : Text := path.foldl (fun | .node _ l, k | .list (.node _ l :: _), k => (l.lookup k).getD .any | _, _ => .any) x
/-- Untrusted: a text's detectors, and what its verdicts tell. -/
def outside (text : String) : List (String × Text) × Telling := let body := (Dsl.meant text).elim .any (·.toTerm)
  let all := ((within body ["safeguards", "detectors"]).toList fun x => do pure (← (within x ["name"]).toText, within x ["rule"])).toOption.getD []
  (all, ⟨((within body ["revealed", "names"]).toList (·.toText)).toOption.elim (all.dropLast.map (·.1)) (·.dropLast), policyOf (within body ["policy"]), all.getLast?.elim "" (·.1), ((within body ["flags"]).toList Policy.ofTerm).toOption.getD []⟩)
/-- Untrusted: the settings in a text, with at least so many patterns. -/
def ofWith (least : ℕ) (T : Papers) (L : Setup) (text tokens : String) : Further := let layers := (pair T L).head?.elim 0 (·.ends.body.probes - 1); let body := (Dsl.meant text).elim .any (·.toTerm)
  let at' := within; let out := outside text; let all := out.1
  let probes := all.filter (·.2 matches .node "probe" _); let bounds := all.filter (·.2 matches .node _ [("bound", _)]); let many := max 1 probes.length
  let spoken := ((all.filter (·.2 matches .node "pattern" _)).map (at' ·.2 ["language"])).eraseDups; let own := (spoken.filterMap (at' · ["number"] |>.toNumber.toOption)).foldl (max · <| · + 1) 0
  let open' := ((spoken.filter (· matches .node "regex" _)).zipIdx own).map Prod.swap; let patterns := Ends.padded least (own + open'.length); let last := many + 2 + 2 * patterns + bounds.length
  let names := all.dropLast.map fun q => (q.1, match q.2 with
    | .node "probe" _ => probes.findIdx (·.1 = q.1) | .node "answer_is_not" _ => many | .node "saturation" _ => many + 1 | .node "classifier" _ => last | .node _ [("bound", _)] => many + 2 + 2 * patterns + bounds.findIdx (·.1 = q.1)
    | x => many + 2 + 2 * (open'.find? (·.2 = at' x ["language"])).elim ((at' x ["language", "number"]).toNumber.toOption.getD 2) (·.1) + if at' x ["side"] = .word "output" then 1 else 0)
  let classes := all.any (·.2 matches .node "classifier" _); let reads := probes.map fun p => ((at' p.2 ["reads"]).toList fun x => pure ((at' x ["number"]).toNumber.toOption.getD layers)).toOption
  let bytes := T.unfed.guard.part.data.filterMap fun q => match T.guard.data.lookup q.1 with | some (.digit a low 8) => if q.2 = [a.size / 4 - 1, 255] then some (low, q.1, a) else none | _ => none; let file := bytes.getLast?.elim .empty (·.2.2)
  { fixes := {}
    reads := if reads.all (·.isNone) then [] else reads, thresholds := probes.map (at' ·.2 ["threshold"] |>.toInteger.toOption)
    counts := probes.map fun p => if at' p.2 ["pooling"] = .word "mean" then none else (at' p.2 ["count"]).toInteger.toOption
    first := (at' body ["safeguards", "question", "tokens", "token"]).toNumber.toOption, toTelling := out.2
    tells := match at' body ["client_learns"] with | .list l => l.contains (.word "own_bits") | _ => false
    names, tokens, top := last + classes.toNat, classes
    expressions := open'.map fun x => (x.1, (Regex.ofTerm (at' x.2 ["expression"])).toOption.getD .empty, at' x.2 ["joined"] = .word "true")
    steps := ⟨file, file.size / 1024, (rawSizes (L.only .guard)).2 / 128, [0, 8, 16, 24].filterMap (bytes.reverse.lookup · |>.map (·.1)), open'.map (·.1), T.terms.anchored, patterns, (rawSizes (L.only .guard)).2 / rawLength (L.only .guard)⟩ }
def ofText (T : Papers) := ofWith (min 2 T.terms.test.patterns) T
open Cards Cards.Thin FlashProve FlashProve.Compiler VerifiableInference
variable (X T L once batch whole) (proofs : Run.Proofs)
def faultsBy : Bool → List String | true => X.sharedFaults T L once batch | false => X.allFaults T L once batch
variable (shared : Bool)
def takes : Bool := if L.lineup matches .menu .. then X.classStates T L whole else X.states T L whole
def rest (_ : Unit) : Bool := (fit T L && X.takes T L whole) && ((X.faultsBy T.thin.unfed L once batch shared).isEmpty && grants T.thin)
def ahead (_ : Unit) : Option Ready := let few := fit T L && X.takes T L whole; let light := T.thin
  before T (1 / 2 ^ 128) perCheck proofs fun _ => few && ((X.faultsBy light.unfed L once batch shared).isEmpty && grants light)
/-- **The programs.** -/
def verifier [SlotsRead] := plainOn T (X.ahead T L once batch whole proofs false)
def linked [SlotsRead] := linkedOn T (X.ahead T L once batch whole proofs false)
def packed [SlotsRead] := packedOn T (X.ahead T L once batch whole proofs true)
def keep (write : Kept → ByteArray) (read : ByteArray → Option Kept) : Option ByteArray := let thin := T.thin; keepOn write read thin (X.ahead T L once batch whole proofs (!thin.lists.isEmpty) ())
/-- The batch's program names the text, the frames its parts, and an admitted program gives the score or the verdict. -/
def said : Statement := if L.lineup matches .menu .. then X.classed T L whole else X.statement T L whole
deriving instance DecidableEq for Telling
/-- What decides the shown bits. -/
def voice : Telling × List (String × ℕ) × ℕ × Bool := (X.toTelling, X.names, X.top, X.classes)
/-- The test's word on what is told is 0. -/
def counted : Bool := T.terms.test.told = 0
/-- It is read alike from the part that the safeguard's frame names. -/
def echoed (tokens : String) : Bool := X.voice = (ofText T L (printed (guardPart (X.said T L whole))) tokens).voice ∧ counted T
def Named : Prop := let S := X.said T L whole; whole = printed S ∧ Keyed T S ∧ Names (if L.lineup matches .menu .. then Menu.bare T else modelFrame T L) (modelPart S) ∧ tied T L
def Gave (w : List ℕ → ZMod HashCore.F128.p128) (prompt reply : List ℕ) : Prop := (X.Named T L whole ∧ (pairMeaning T L).claim w prompt reply) ∧
  if L.lineup matches .menu .. then X.HoldsClass T L whole w fun Scores _ _ _ => Scores (request prompt reply) else X.Holds T L whole w fun Scores _ _ => Scores (request prompt reply)
def Judged (w s : List ℕ → ZMod HashCore.F128.p128) (prompt reply : List ℕ) (verdict : ℕ) : Prop := X.Named T L whole ∧ let S := X.said T L whole; let g := L.at .guard w s; let r := request prompt reply
  if L.lineup matches .menu .. then X.HoldsClass T L whole w fun _ m E joined => Learns S (X.guards E) m (X.numbers E (joined g)) r verdict else X.Holds T L whole w fun _ m E => Learns S (X.guards E) m (X.numbers E g) r verdict
def taken : Bool := (before T (1 / 2 ^ 128) perCheck proofs (X.rest T L once batch whole shared)).isSome
local notation "P" => Papers.packed T (meaning X T L)
local notation "G" => Papers.guarded T (meaning X T L)
theorem thin_behind : X.behindFaults T.thin.unfed L once batch = X.behindFaults T.unfed L once batch := rfl
theorem thin_shared : X.sharedFaults T.thin.unfed L once batch = X.sharedFaults T.unfed L once batch := if_congr .rfl (thin_behind ..) rfl
theorem thin_faults : X.faultsBy T.thin.unfed L once batch shared = X.faultsBy T.unfed L once batch shared := by cases shared; exacts [rfl, thin_shared ..]
variable {X T L once batch whole proofs shared} in
theorem checked (yes : X.taken T L once batch whole proofs shared) : ((if shared then (P).Vouched (1 / 2 ^ 128) perCheck else (G).Vouched (1 / 2 ^ 128) perCheck) ∧ T.pair.calls ≤ 2 ^ 48 ∧ T.slots < 2 ^ 32) ∧ ∀ w, (G).Format w →
    (∀ p r, (G).claim () w p r → X.Gave T L whole w p r) ∧ ∀ s p r v, (G).Shaped s → (G).IsRight () w s p r v → X.Judged T L whole w s p r v := by
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes; obtain ⟨⟨a, b⟩, ⟨c, d⟩, c', d'⟩ := vouched (X.meaning T L) h
  have r := (before_ok h).2.2.2.2; simp only [rest, thin_faults, Bool.and_eq_true, List.isEmpty_iff] at r; obtain ⟨⟨few, k⟩, r, g⟩ := r
  have e := strings (X := X) (once := once) (batch := batch) (of_decide_eq_true few).2.2 a; have o := blind (X := X) (of_decide_eq_true few).2.2
  have imp {w Q Q'} (h : X.Holds T L whole w Q) (k : ∀ d m E, Q d m E → Q' d m E) : X.Holds T L whole w Q' := let ⟨_, a, _, b, _, c, e, f, g, i, j⟩ := h; ⟨_, a, _, b, _, c, e, f, g, i, k _ _ _ j⟩
  have imp' {w Q Q'} (h : X.HoldsClass T L whole w Q) (k : ∀ d m E j, Q d m E j → Q' d m E j) : X.HoldsClass T L whole w Q' := let ⟨_, _, a, _, b, e, f, g, i, j⟩ := h; ⟨_, _, a, _, b, e, f, g, i, k _ _ _ _ j⟩
  have r1 : shared = false → X.allFaults T.unfed L once batch = [] := by rintro rfl; exact r
  have r2 : shared = true → X.sharedFaults T.unfed L once batch = [] := by rintro rfl; exact r
  refine ⟨⟨by cases shared; exacts [⟨a, b, fun s => (e.1 (r1 rfl) s).1, fun s => (e.1 (r1 rfl) s).2, c, fun m => ⟨fun _ => grants_ok T g rfl _ _ (blank_plain _ _), d m⟩, o⟩,
      ⟨a, b, fun s => (e.2 (r2 rfl) s).1, fun s => (e.2 (r2 rfl) s).2, c', fun m => ⟨fun _ => grants_ok T g rfl _ _ (blank_under _ m.1 _), d' m⟩, fun s k => ⟨(o s k).1, fun _ => (o s k).2 ()⟩⟩], (of_decide_eq_true few).1, (of_decide_eq_true a).2.1⟩, fun w F => ?_⟩
  unfold Gave Judged Named said; unfold takes at k; split_ifs at k ⊢
  · exact ⟨fun _ _ y => ⟨⟨(of_decide_eq_true k).1, y⟩, imp' (class_card k _ F) fun _ _ _ _ z => (z.1 ..).1 y⟩, fun _ _ _ _ s y => ⟨(of_decide_eq_true k).1, imp' (class_card k _ F) fun _ _ _ _ z => z.2 _ _ _ _ s y⟩⟩
  exact ⟨fun _ _ y => ⟨⟨(of_decide_eq_true k).1, y⟩, imp (card k _ F) fun _ _ _ z => (z.1 ..).1 y⟩, fun _ _ _ _ s y => ⟨(of_decide_eq_true k).1, imp (card k _ F) fun _ _ _ z => z.2 _ _ _ _ s y⟩⟩
variable (U : ServiceTypes) (proof : U.Package → ProofFiles) {Secrets : Type}
section
variable {Tape : Unit → Type} (provers : Iop.Provers (T := (T.guarded (X.meaning T L)).kinds U proof) (T.guarded (X.meaning T L)).strings Secrets Tape) (draws nextToken claims other provider bitChecking)
local notation "system" => spunSystem T (1 / 2 ^ 128) perCheck proofs (rest X T L once batch whole false) (meaning X T L) U proof provers draws nextToken claims other provider
local notation "bitCheck" => spunBitCheck T (1 / 2 ^ 128) perCheck proofs (rest X T L once batch whole false) (meaning X T L) U proof provers draws nextToken claims other bitChecking
local notation "system'" => relinkedSystem T (1 / 2 ^ 128) perCheck proofs (rest X T L once batch whole false) (meaning X T L) U proof provers draws nextToken claims other provider
local notation "bitCheck'" => relinkedBitCheck T (1 / 2 ^ 128) perCheck proofs (rest X T L once batch whole false) (meaning X T L) U proof
/-- **14a.** The programs answer as the verifier, the client's check and the bit check do under BLAKE2b, and so does a kept file. -/
theorem answers (log c c' f later all evidence x) : let said := X.verifier T L once batch whole proofs log c c' f all evidence; let said' := X.linked T L once batch whole proofs log c c' f later all evidence; let links := (later.1.map Quick.Run.L, later.2.map Quick.Run.L)
    (said.1 = all.map (fun x => (system).accepts blake2b c x.1 x.2.1 (f.files c' x.2.2)) ∧ said.1 = all.map (fun x => ((bitCheck).check (c, c') x.1 x.2.1 (f.files c' x.2.2)).evaluate blake2b) ∧
      (fun slot => said.2.bind (·.lookup slot)) = ((bitCheck).read (c, c') ((bitCheck).shared (f.files c' x)) (evidence.map Quick.Run.L)).evaluate blake2b) ∧
    (said'.1 = all.map (fun x => (system').accepts blake2b c x.1 x.2.1 (f.files c' x.2.2, links)) ∧ said'.1 = all.map (fun x => ((bitCheck').check (c, c') x.1 x.2.1 (f.files c' x.2.2, links)).evaluate blake2b) ∧
      (fun slot => said'.2.bind (·.lookup slot)) = ((bitCheck').read (c, c') ((bitCheck').shared (f.files c' x, links)) (evidence.map Quick.Run.L)).evaluate blake2b) ∧
    ∀ write read a, X.keep T L once batch whole proofs write read = some a → T.lists = [] → onKept log c c' f read (Hash.blake false a) a none (none, none) all evidence = said ∧ (later ≠ (none, none) → onKept log c c' f read (Hash.blake false a) a none later all evidence = said') :=
  ⟨plainOn_eq T _ _ proofs _ _ U proof provers draws nextToken claims other provider bitChecking log c c' f all evidence x, linkedOn_eq T _ _ proofs _ _ U proof provers draws nextToken claims other provider log c c' f later all evidence x,
    fun write read a h e => (onKept_on log c c' f write read (by rwa [keep, show T.thin.lists = [] from e] at h) ..).1 e⟩
end
/-! ## Shared slots -/
variable {Tape : (T.packed (X.meaning T L)).Mode → Type} (provers : Iop.Provers (T := (T.packed (X.meaning T L)).kinds U proof) (T.packed (X.meaning T L)).strings Secrets Tape) (draws nextToken claims)
  (other : OtherFiles (Iop.laidOut (T := (T.packed (X.meaning T L)).kinds U proof) (T.packed (X.meaning T L)).strings (T.packed (X.meaning T L)).spun provers draws) Tape) (provider : U.Provider) (mode : (T.packed (X.meaning T L)).Mode)
noncomputable abbrev systemBy (prove) := (gate (X.taken T L once batch whole proofs true) (carrying (Guarded.thin U proof mode provers draws nextToken claims other provider) ByteArray prove fun b =>
  (T.pick b).elim refuse (Iop.Family.verifyWithLinks (T := (P).kinds U proof) (P).strings (P).spun))).underRule endRule
noncomputable abbrev bitCheckBy := (gateBitCheck (X.taken T L once batch whole proofs true) (((Iop.Family.modes (T := (P).kinds U proof) (P).strings (P).spun).bitCheckLinked false).trying ([·]))).underRule endRule
end Further
end KL.Says
