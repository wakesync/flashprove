-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of the head of long requests declare the rules of the ends. -/
import Chain.Paired
import Chain.Turns
import Chain.Marks
import Dyadic.Scheduled
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec List Bfloat Readable.Bfloat Readable.Chain Chain
open Readable.Model (layers)
open Turns hiding Judged Stated slotDict turnNames turnCore
open Ends.Model (cell)
open Bf16 (normRules streamEx Frame)
@[denD] theorem den_arrayCount [Setting] {ω α β} [Sem α β] {x : Array α} {y : Array β} {p q} :
    den ω p q → den ω x y → den ω (x.countP p) (y.countP q) := fun f h => by simpa using den_countP f h
twinD Readable.Chain.step Readable.Chain.head
attribute [local instance] books
variable [M : Readable.Far]
local notation "Z" => Bfloat.frame
def when (n : Nm) : ℕ := if n.key = "pads" then 3 * layers + 4 + Readable.Chain.turns else rank layers n
theorem timed_far {i} (k c) (h : k.Nodup ∧ ∀ q ∈ k, (Free ⟨q.1, 0, q.2⟩ ∧ group q.2 = c) ∧ q.2 ∉ "pads" :: sumKeys ++
    ["pairs/hi", "pairs/more", "turn_q/short", "heat/short", "sources/bit"] := by decide +kernel) :
        Timed Vacant when (named i k) (place layers i c) :=
  ⟨(ranked (n := 0) k c ⟨h.1, (h.2 · · |>.1)⟩).1, forall_mem_map.2 fun q m => have ⟨a, b⟩ := h.2 q m
    ⟨⟨a.1, fun u => b (.tail _ u)⟩, (if_neg fun u : q.2 = _ => b (u ▸ .head _)).trans (congrArg _ a.2)⟩⟩
variable [Setting] [S : Lengthy] (x : Both)
def OpenedFar : Prop := MarkedFar x ∧
  x.Nil ⟨ends.stored ⟨.long, 0, "embedded"⟩ [.on [Frame.d Z]] - ends.atToken (whole.lineOf "embedding/lines"), 133⟩
def HeadedFar : Prop := ((normRules Z batch 0 "last/norm" "last/numbers" (streamEx Z batch layers)).Hold x.W ∧
  AnsweredBy (far.verdictRule.Hold ·.W) x) ∧ (∀ j < Readable.Chain.turns, Turns.Judged j x) ∧ x.Bits (far.pads, 13)
abbrev Speak (os : List Model.Output.V) (zs : List Spec.Ex) : Prop := (∀ o ∈ os, SayableBy o) ∧ ((∀ o ∈ os, SaidBy o x) ↔ ∀ z ∈
    zs, x.Zero z)
def Spoken (os : List Model.Output.V) : Prop :=
  Speak x os (far.unveilRule.zero ++ (range Readable.Chain.turns).flatMap Turns.telling ++ far.totalRules.zero)
variable {x} {β : Type} {H R K : Known} {l : Log} {ps : List Plan.V} {T : β → Log → Sites.V → Relation.V → Prop} {ρ : ℕ}
theorem After.look {k : _ → XV β} (go : ∀ s, After l (k s) T) : After l (StateT.get >>= k) T := fun s => go s s
theorem Sofar.step {N time older more behind os held last} {k : _ → XV β} (h : Sofar N time H l ρ R K ps) (go : ∀ p l,
    p.toPlan.outputs = os →
    p.pairs = none → Sofar N time H l ρ R K (ps ++ [p.toPlan]) → After l (k p) T) : After l (step.V older more behind os held
        last >>= k) T :=
  .assoc (h.plan fun _ l e h => go _ l e rfl h)
theorem Speak.append {a b y z} (h : Speak x a y) (g : Speak x b z) : Speak x (a ++ b) (y ++ z) :=
  ⟨forall_mem_append.2 ⟨h.1, g.1⟩, by rw [forall_mem_append, forall_mem_append, h.2, g.2]⟩
theorem Speak.one {o z} (h : Speaks x o z) : Speak x [o] z := ⟨forall_mem_singleton.2 h.1, forall_mem_singleton.trans h.2⟩
theorem Ahead.chunks {W} (h : Ahead W) : Chunks W := by have := h.dated; rwa [Far.Whole.late, show far.packed = false from
    S.flat] at this
instance : Guarded := guarded_books
instance : Ended := ⟨float_end (.tail _ (.head _)), float_end (.tail _ (.tail _ (.head _)))⟩
variable [Mannered]
theorem near_more : (seatRows = rowDict ends ∧ Turns.slotDict = slotDict ∧ chosenWords = whole.logitWords "ends/chosen") ∧
    far.atRow = whole.atRow ∧ (far.S.closing = ends.closing ∧ far.S.judged = ends.judged ∧ far.S.branded = ends.branded ∧
        far.S.asked = ends.asked ∧
    far.S.token = ends.token ∧ far.S.next = ends.next ∧ far.cleared = ends.closing * (1 - ends.beaten 40 100) ∧
        far.S.word = ends.word ∧ far.S.flags = ends.flags) ∧
    far.near.ownLine = whole.ownLine ∧ far.S.atNext = ends.atNext ∧ far.near.lookups = whole.lookups ∧
        far.near.lineOf = whole.lineOf ∧
    far.S.clear = ends.clear ∧ far.S.hotRules far.S.byCard = ends.hotRules ends.byCard ∧ far.S.steps = ends.steps ∧
    far.S.atToken = ends.atToken ∧ far.S.pattern = ends.pattern ∧ far.S.patterns = ends.patterns := by
  unfold Far.Whole.atRow Far.Whole.probedEx seatRows Turns.slotDict chosenWords Far.Whole.cleared Far.Whole.S; rw [near_eq,
      S.seats]
  refine ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl
theorem unveiled_is [Pieced] (all : M.unshown = []) (C : Chunks x.W) {a}
    (h : Is x slotDict a fun e => (if chunkAt 0 e % Readable.Chain.parts = 0 then 1 else 0) * shownFar x.W (Function.update e
        ends.row 0)) :
    Is x Turns.slotDict a (unveiled.val x.W) := by
  have f : Readable.Model.bit.size = ends.flags := bit_size unprompted.1
  have s : Readable.Model.shown = range ends.flags := by
    rw [Readable.Model.shown, show Outline.unshown = [] from all, f]; exact range_succ.symm
  refine near_more.1.2.1 ▸ h.congr fun _ e m => ?_
  simp only [unveiled, Ex.val_mul, C.starts m.ok, shownFar, s, f, near_more.2.2.1, Ex.val_total, map_map, sum_map_range]
  refine congrArg _ (Finset.sum_congr rfl fun b u => ?_)
  have := nodup_range.idxOf_getElem b (by simpa using u)
  simp [Finset.mem_range.1 u, getElem_range .. ▸ this, Cell.bits]
theorem turning [Pieced] {Y n chosen next clear} (C : Chunks x.W) (p : Probes default Y n layers x) (h :
    Heads chosen next clear x) :
    Turning x Y n chosen next clear := by
  have y := p.marked
  refine ⟨C, p.long.mono (by simp [Bf16.Whole.late, Bf16.Whole.bodyLong, Bf16.longData]), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;>
    simp only [near_more]
  exacts [p.atRow, y.closing, y.judged, y.piece, y.asked, y.token, h.next, h.chosen, h.clear, h.lacking]
theorem After.fail {α} {k : α → XV β} : After l (StateT.lift (StateT.lift V.fail) >>= k) T := fun _ _ _ _ _ => .fail
theorem timed_answers : Timed Vacant when answerNames (3 * layers + 3) :=
  have r : Ranked layers answerNames _ := ranked_answers (n := layers) (keysOf answerNames.tail)
    (by simp only [answerNames, cons_append, tail_cons]; decide +kernel)
  ⟨r.1, fun n m => have : n.key ∉ "pads" :: sumKeys ++ ["pairs/hi", "pairs/more", "turn_q/short", "heat/short", "sources/bit"] :=
      (show ∀ k ∈ answerNames.map (·.key), k ∉ _ from of_decide_eq_true rfl) _ (mem_map_of_mem m)
    ⟨⟨(r.2 n m).1, fun u => this (.tail _ u)⟩, (if_neg fun u : n.key = _ => this (u ▸ .head _)).trans (r.2 n m).2⟩⟩
theorem Sofar.head {Q Y a sums} {k : _ → XV β} (h : Sofar Vacant when H l (3 * layers + 2) R K ps) (all : M.unshown = []) (P :
    Chunked Q)
    (F : Found Y) (b : Summing layers sums) (known : ∀ x, H x → K x → Ahead x.W ∧ (Y.Is ends x ∧ Finds Y x) ∧
      Equals x streamDict a ((streamEx Z batch layers).val x.W) ∧ ∀ t ∈ sums, x.RowWords (whole.sums (layers - 1)) t)
    (go : ∀ steps l ρ, Pieced → pairing steps = [] → Sofar Vacant when H l ρ (fun x => R x ∧ HeadedFar x)
      (fun x => K x ∧ Spoken x (outputs (plansOf steps))) (ps ++ plansOf steps) → After l (k steps) T) :
          After l (Chain.head.V Q Y a sums >>= k) T := by
  unfold Chain.head.V
  refine .assoc (.quiet (.lift ((Does.lift .require).mono fun _ _ q => ⟨q, by simp [q.1]⟩)) fun _ fit => .assoc (.look fun s =>
      .assoc ?_))
  replace fit := of_decide_eq_true fit; have L : Pieced := ⟨fit.2.1⟩
  have long {x : Both} (a : Ahead x.W) : Based whole.late.longData x.W := ⟨fun q m => a.long q (near_rules.2.2.2 m)⟩
  refine h.tell (.norm 0 "last/norm" "last/numbers" "last/gain" _ trunk_books.2.1 trunk_books.2.2.1)
    (fun x a k => ⟨(long (known x a k).1).mono (subset_append_left ..), (known x a k).2.2.1⟩)
    (timed_far (i := 0) (keysOf (wordNames (Bf16.normWords ⟨0, 0, 0, false⟩ 0 "last/norm"))) 5 :) le_rfl fun n l _ h => .assoc <|
    (h.congr le_rfl (fun _ _ => .rfl) (K' := fun x => K x ∧ Probes default Y n layers x) fun x a k => have u := known x a k.1
      ⟨k.1, long u.1, u.1.chunks.rowed, u.2.1.1, (show whole.probedEx layers = _ from if_neg (lt_irrefl _)) ▸ k.2.tensor⟩).tell
          (yields_answers P F b)
    (fun x a k => have u := known x a k.1; ⟨⟨k.2, u.2.2.2⟩, u.1.lacks, u.1.chunks, u.2.1.2⟩) timed_answers le_rfl
    fun (next, chosen, clear, bits) l ⟨_, c⟩ h => .assoc ?_
  rw [← near_more.1.1, ← near_more.1.2.2] at c
  replace h := h.congr le_rfl (fun _ _ => .rfl) fun x a k => have u := (known x a k.1.1).1.chunks
    And.intro k.1.1 (And.intro (turning u k.1.2 k.2.1) (Speak.one (speaks_bits u (unveiled_is all u k.2.2))))
  obtain ⟨R₁, eR, K₁, eK, h⟩ : ∃ R₁, R₁ = _ ∧ ∃ K₁, K₁ = _ ∧ Sofar Vacant when H l _ R₁ K₁ ps := ⟨_, rfl, _, rfl, h⟩
  have some : 0 < turns := Nat.div_pos ((Nat.le_of_dvd (seats_are.2.1 ▸ S.ok.2.2.1.rows_pos) fit.1).trans
      (Nat.le_mul_of_pos_left _ S.slots)) fit.2.2.1
  let I j (y : List Grid.V × List Grid.V × List Step.V) l := (y.2.1.length = j ∧ (∀ s ∈ y.2.1, Fields s scoreFields true) ∧
    pairing y.2.2 = []) ∧ ∃ ρ, (j < turns → ρ ≤ 3 * layers + 4 + j) ∧ Sofar Vacant when H l ρ
      (fun x => R₁ x ∧ (∀ i < j, Turns.Judged i x) ∧ (j = turns → x.Bits (far.pads, 13)))
      (fun x => K₁ x ∧ (∀ q ∈ y.2.1.zipIdx, Sits x lineRows q.1 (far.score q.2)) ∧ Speak x (outputs (plansOf y.2.2))
        ((if j = 0 then [] else far.unveilRule.zero) ++ (range j).flatMap Turns.telling ++ if j = turns then far.totalRules.zero
            else []))
      (ps ++ plansOf y.2.2)
  refine .bind (.forIn I ?_ ?_) ?_
  · exact ⟨⟨rfl, nofun, rfl⟩, _, fun _ => le_rfl, (append_nil ps).symm ▸ h.congr le_rfl (by simp [some.ne]) fun _ _ k =>
      ⟨k, nofun, nofun, by simp [some.ne]⟩⟩
  swap
  · rintro ⟨_, _, steps⟩ l ⟨⟨-, -, o⟩, ρ, -, h⟩; simp only [length_range, if_true, if_neg some.ne'] at h
    exact go steps l ρ L o (h.congr le_rfl (fun _ _ => by simp only [eR, HeadedFar, and_assoc, forall_const]) fun x _ k =>
        ⟨(eK ▸ k.1).1, k.2.2⟩)
  rintro j _ hj ⟨earlier, scores, steps⟩ l ⟨⟨len, fields, o⟩, ρ, le, h⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hj; rw [length_range] at lt; simp only [if_neg lt.ne, append_nil] at h; rw
      [getElem_range]
  refine h.tell (yields_judge lt c) (fun x _ k => (eK ▸ k.1).2.1) (timed_far (i := j) (keysOf (["score", "noise",
      "noise#stored", "ceiling", "margins"].map
    (cell ·) ++ let s := Bf16.site 0 Bf16.marginEntry "margins" "margin" []; s.roles.map s.name)) 7 :) (le lt) ?_
  rintro ⟨_ | ⟨m, _ | ⟨u, _ | ⟨v, _ | ⟨t, _ | _⟩⟩⟩⟩, rows⟩ l ⟨-, f⟩ h <;> try exact .fail
  dsimp -zeta only; extract_lets left all' _ jp
  replace h := h.congr le_rfl (fun _ _ => .rfl) fun x _ k => And.intro k (show ∀ q ∈ all'.zipIdx, Sits x lineRows q.1 (far.score
      q.2) by
    rw [zipIdx_append]; exact forall_mem_append.2 ⟨k.1.2.1, by simpa [len] using k.2.1⟩)
  obtain ⟨R₂, eR₂, K₂, eK₂, h⟩ : ∃ R₂, R₂ = _ ∧ ∃ K₂, K₂ = _ ∧ Sofar Vacant when H l _ R₂ K₂ _ := ⟨_, rfl, _, rfl, h⟩
  have more : all'.length = j + 1 ∧ ∀ s ∈ all', Fields s scoreFields true :=
    ⟨by simpa [all'] using len, forall_mem_append.2 ⟨fields, forall_mem_singleton.2 f⟩⟩
  have J both l ρ (le : j + 1 < turns → ρ ≤ 3 * layers + 4 + (j + 1)) (g : Sofar Vacant when H l ρ
      (fun x => R₂ x ∧ (j + 1 = turns → x.Bits (far.pads, 13))) (fun x => K₂ x ∧ Speak x both (if j + 1 = turns then
          far.totalRules.zero else []))
      (ps ++ plansOf steps)) : After l (jp both) fun o l _ _ => ∃ y, o = .yield y ∧ I (j + 1) y l := by
    refine g.step fun p l e none g => .pure fun _ _ => ⟨_, rfl, ⟨more.1, more.2, by simpa [none] using o⟩, ρ, le, ?_⟩
    simp only [plansOf, map_append, ← append_assoc]
    refine g.congr le_rfl (fun _ _ => by rw [Nat.forall_lt_succ_right]; simp [eR₂, lt.ne, and_assoc]) fun x _ ⟨k, w⟩ => ?_
    obtain ⟨⟨⟨a, -, b⟩, -, d⟩, g⟩ := eK₂ ▸ k; have := (Speak.one d).append w
    refine ⟨a, g, ?_⟩; simp only [outputs, flatMap_append, map_singleton, flatMap_singleton, e, range_succ, j.succ_ne_zero,
        if_false]
    subst eK; rw [← append_assoc far.unveilRule.zero, append_assoc _ (Turns.telling j)]; cases j; exacts [b.append (a.2.2.append
        this), b.append this]
  split
  · have last : j + 1 = turns := by omega
    exact h.tell (k := (jp [·])) (yields_totals (more.1.trans last) more.2) (fun x _ k =>
        have k := eK₂ ▸ k; ⟨(eK ▸ k.1.1.1).2.1.placed, k.2⟩)
      ⟨by simp, forall_mem_singleton.2 ⟨⟨.inl rfl, by decide⟩, if_pos rfl⟩⟩ (by rw [← last]; rfl) fun y l _ h =>
          J [y] l _ (by omega)
      (h.congr le_rfl (by simp [last]) fun x _ k => ⟨k.1, if_pos last ▸ .one k.2⟩)
  · have last : j + 1 ≠ turns := by omega
    exact J [] l _ (fun _ => le_rfl) (h.congr le_rfl (by simp [last]) fun x _ k => ⟨k, nofun, by simp [last]⟩)
variable [Pieced]
/-- The ends' part of what is committed, and the rules over the prime. -/
theorem ends_far (o : OpenedFar x) (h : HeadedFar x) (p : ∀ i < layers, (whole.probeExact i).Hold x.W) : Turns.Stated x ∧
    ((∀ i < layers, Bodied i x.W) → Committed x.W) := by
  obtain ⟨⟨⟨a, b, c⟩, -⟩, d⟩ := o; obtain ⟨⟨n, ⟨e, f, g, i, j⟩, k, r, v⟩, t, u⟩ := h; rw [report_iff, hold_all] at r
  refine ⟨⟨forall_mem_append.2 ⟨by simp only [forall_mem_cons, hot_eq]; exact ⟨c, k, a, b, v, r.1, nofun⟩, r.2⟩, u, (t · · |>.2)⟩,
    fun y => ⟨y, n, ?_, ?_, fun j lt => (t j (seats_are.2.2.2.2 ▸ lt)).1.1.1, ?_⟩⟩ <;> simp only [near_rules, near_more]
  exacts [⟨i, exactly_iff.2 (by simp only [Bf16.Whole.lookups, forall_mem_cons]; exact ⟨f, d, g, nofun⟩)⟩, j,
    fun i le => le.lt_or_eq.elim (p i) (· ▸ e)]
theorem ends_of (d : Ahead x.W) (small : ∀ n l, n.kind ≠ .long → 2 * |x.W n l| < Spec.prime) (some : 0 < ends.patterns) (r :
    far.rules.Hold x.W)
    (e : far.exact.Hold x.W) (m : far.more.Hold x.W) : OpenedFar x ∧ HeadedFar x ∧ ∀ i < layers, (whole.probeExact i).Hold x.W
        := by
  have s := (far_rules.1 r).1; have t j := judged_of (j := j) small s e m; obtain ⟨a, pads, -⟩ := s
  simp only [forall_mem_append, forall_mem_cons, hot_eq] at a; obtain ⟨⟨hot, next, marks, found, verdict, named, -⟩, signs⟩ := a
  simp only [Far.Whole.exact, if_neg far_facts.1, holds_all, cons_append, forall_mem_cons, forall_mem_append, forall_mem_map,
      mem_range, near_rules,
    near_more, Bf16.Whole.tokenExact, Bf16.Whole.lookups, exactly_iff, Far.Whole.body, Far.bodyRules, S.seats] at e
  obtain ⟨⟨-, n, -⟩, ⟨-, i, ⟨f, g, o, -⟩, -⟩, -, j, p⟩ := e
  refine ⟨⟨⟨⟨marks, found, hot⟩, fun ε ok => ?_⟩, g⟩, ⟨⟨n, ⟨p _ (Nat.lt_succ_self _), f, o, i, j⟩, next, report_iff.2 ⟨named,
      hold_all.2 signs⟩, verdict⟩,
    t, pads⟩, fun i lt => p i (Nat.lt_succ_of_lt lt)⟩
  have sub : far.S.data ⊆ far.late.data := fun _ u => mem_append_left _ (mem_append_right _ (mem_append_left _ u))
  rw [Far.Whole.patternRules, if_neg (near_more.2.2.2.2.2.2.2.2.2.2.2.2 ▸ some.ne')] at found
  simpa only [near_more, Dy.val_whole, Int.cast_eq_zero] using steps_exact (E := far.S) small ok S.ok.1.cuts.1 (d.dated.imp
      fun _ => .imp_left (·.mono sub))
    (fun q u => (Roll.coherent_far S.ok).1 q (sub u)) hot ((found.of_all (.tail _ (.tail _ (.head _))) ε ok).zero _ (.head _))
end Readable.Direct.Dy
