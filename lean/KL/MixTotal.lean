-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MixTotal.lean: the function is total, under any layout. After Bf16TotalTop and Bf16PackedTotal. -/
import KL.MixFill
import KL.StrictBlank
namespace KL.Bf16.Mix.Whole
open Finset Function Spec Ends
open _root_.KL.Bf16.Whole (tableKeys storeKeys keptKeys ordered tight)
section
open Model hiding early table tableKeys storeKeys honest Laid Format ok early_bits table_bits fills_laid verdict_lt total rules
section
variable (X : Whole) (S : Model) (w g : Tensors) (R : ℕ → ℕ → Request)
/-- The ordinary tables, for the ends S of a batch or of one run. -/
def early (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ := let r := R (l.getD 0 0) (l.getD 1 0); let t := l.getD 2 0
  if key = "safeguard/hits" then bit (carried (X.window w g (S.upTo g r t)) 19 + 2 ^ 100) else if key = "safeguard/answer" then bit (carried (X.lead w (S.upTo g r t) (S.nextAt (X.logits w) g r t)) 27 + 2 ^ 100)
  else S.common (X.logits w) g R 0 key i l
def table (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ :=
  if key = "safeguard/verdict" then bit (S.excessOf g (X.early S w g R) (l.getD 0 0) (l.getD 1 0) (l.getD 3 0) 100 100 0 + 2 ^ S.verdictBits) else X.early S w g R key i l
def Laid (W : World) : Prop := (∀ key ∈ tableKeys, ∀ i l, Model.planes W (cell key i) l = X.table S w g R key i l) ∧ ∀ key ∈ storeKeys, ∀ i l, |S.store w (X.logits w) g R key i l| ≤ 2 ^ 126 → W (cell key i) l = S.store w (X.logits w) g R key i l
open Classical in
noncomputable def honest (S : Model := X.ends) : Branch.Honest := ⟨X.Format, S.Shaped, {}, fun w g text => let r := request text.1 text.2; ∑ b ∈ range S.flags,
  if (if r.Valid S.toTerms then X.Flag w g r b else 0 ≤ S.excessOf g (X.early S w g fun _ _ => S.blank) 0 0 b 100 100 0) then 2 ^ b else 0⟩
theorem early_bits (key i l n) : Bits (X.early S w g R key i l) n := by unfold early; dsimp only; split_ifs; exacts [bit_bits _ _, bit_bits _ _, common_bits _ _ _ _ _ _ _ _ _]
theorem table_bits (key i l n) : Bits (X.table S w g R key i l) n := by unfold table; split_ifs; exacts [bit_bits _ _, early_bits _ _ _ _ _ _ _ _ _]
theorem verdict_lt (text) : (X.honest S).verdict w g text < 2 ^ S.flags := by
  classical
  refine (sum_le_sum (s := range S.flags) (g := (2 ^ ·)) fun b _ => ite_le_sup .. |>.trans (by simp)).trans_lt ?_
  rw [Nat.geomSum_eq le_rfl]; have := Nat.two_pow_pos S.flags; omega
end
variable {X : Whole} {S : Model} {W : World} {R : ℕ → ℕ → Request} {Q Q' : World → Prop}
theorem tags_apart (few : X.Total) : ∀ q ∈ X.core.tags ++ endTags, q.1 = .cell ∧ q.2 ∉ tableKeys ++ storeKeys ∨ q.1 = .long ∧ q.2 ∉ "words" :: X.core.longKeys := (of_decide_eq_true few.apart).2
theorem long_keys (few : X.Total) : ∀ n ∈ X.late.longData.map (·.1), n.key ∈ "words" :: X.core.longKeys :=
  List.forall_mem_map.2 (List.forall_mem_append.2 ⟨fun q m => .tail _ (few.keys q m), by simp [wordData]⟩)
theorem reads_more {keys keys' D D'} {R : Rules} (h : R.reads keys D) (k : keys ⊆ keys') (d : D ⊆ D') : R.reads keys' D' := by
  have s {n ixs} (h : Spec.seen keys D n ixs) : Spec.seen keys' D' n ixs := decide_eq_true ((of_decide_eq_true h).imp_right (.imp (.imp_right (k ·)) (.imp fun _ => .imp_left (d ·))))
  have x (a : Ex) : a.reads keys D → a.reads keys' D' := by induction a <;> simp_all [Ex.reads]
  simp only [Rules.reads, decide_eq_true_eq, List.all_eq_true] at h ⊢
  exact ⟨fun a m => x a (h.1 a m), h.2.1, fun q m => s (h.2.2 q m)⟩
theorem frame_reads (X : Bf16.Whole) : X.once.reads frameKeys X.onceData := by
  refine Bf16.Whole.Format.once_reads (more := ["group/hot", "group/heard", "width/live"]) ?_
  generalize e : _ ++ "turn/hot" :: _ = keys
  have a := Frame.strict_reads (Z := X.Z) (keys := keys) (D := X.onceData) (by simp [← e]) fun _ m => .tail _ (List.mem_append_right _ (List.mem_append_left _ m))
  have b := Frame.width_reads (Z := X.Z) (keys := keys) (D := X.onceData) X.ends.word (by simp [← e]) fun _ m => .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ m)))
  have c := Frame.pin_reads (Z := X.Z) (keys := keys) (D := X.onceData) (word := X.ends.word) (lines := X.ends.lines) rfl (by simp [← e]) fun _ m => .tail _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ m)))
  simp only [Rules.reads, Bf16.Whole.strictOnce, Rules.all, decide_eq_true_eq, List.all_eq_true, List.forall_mem_flatMap, List.flatMap_eq_nil_iff, List.forall_mem_cons] at a b c ⊢
  exact ⟨⟨a.1.1, a.2.1, b.1, c.1, nofun⟩, ⟨a.1.2.1, a.2.2.1, b.2.1, c.2.1, nofun⟩, a.1.2.2, a.2.2.2, b.2.2, c.2.2, nofun⟩
theorem kept_reads (C : Core) (X : Bf16.Whole) : (C.kept X).reads frameKeys X.onceData := by
  have := frame_reads X; unfold Core.kept; split; · exact this
  simp only [Rules.reads, Rules.without, decide_eq_true_eq, List.all_eq_true, List.mem_filter] at this ⊢
  exact ⟨fun a m => this.1 a m.1, by simp [this.2.1], fun a m => this.2.2 a m.1⟩
theorem once_fills (few : X.Total) {w} (F : X.Format w) : Fills (·.kind = .cell) fun W => Based X.late.onceData W → W.weights = w → X.late.once.Hold W := by
  refine (F.2.fills (keys := frameKeys ++ X.core.onceKeys) ?_).mono (fun _ m => m.1) fun _ => id
  have a := reads_more (kept_reads X.core X.toWhole) (List.subset_append_left _ X.core.onceKeys) (List.Subset.refl _)
  have b := reads_more few.reads.1 (List.Subset.refl _) (List.nil_subset X.onceData)
  simp only [Rules.reads, Rules.all, decide_eq_true_eq, List.all_eq_true, List.forall_mem_flatMap, List.flatMap_eq_nil_iff, List.forall_mem_cons] at a b ⊢
  exact ⟨⟨a.1, b.1, nofun⟩, ⟨a.2.1, b.2.1, nofun⟩, a.2.2, b.2.2, nofun⟩
namespace Laid
variable (l : X.Laid S W.weights W.guard R W)
include l
theorem common (ok : S.ok) (v : 0 < S.vocabulary) (sh : S.Shaped W.guard) (D : Based S.data W) (served : ∀ c s, (R c s).Valid S.toTerms ∨ R c s = S.blank) : Common S W R (X.logits W.weights) 0 :=
  ⟨ok, v, sh, D, ⟨fun key m i x => by
    have := (show ∀ k ∈ commonKeys, k ≠ "safeguard/verdict" ∧ k ≠ "safeguard/hits" ∧ k ≠ "safeguard/answer" by decide) key m; simp only [l.1 key (List.mem_append_left _ m), table, early, this, if_false], l.2⟩, served⟩
variable (A : Common S W R (X.logits W.weights) 0) (q : S.question ≠ 0)
include A q
theorem verdict : (lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits)).Hold W := fun e he => by
  have := abs_lt.1 (excess_le (c := e S.card) (s := e S.slot) (b := e S.flag) A.ok q A.shaped (X.early_bits S W.weights W.guard R) 100 100 0); have := two_pow_le A.ok.2.2.2.2.2.1.2.2.2.1
  exact lay_fit (by simp [l.1, tableKeys, table]; rfl) (by simp [A.excess_val q he fun _ _ _ _ => rfl, excessOf, watchedAt, Model.endedOf, l.1, tableKeys, commonKeys, table]) (by rw [pow_succ _ S.verdictBits]; omega)
/-- An empty slot's verdict. -/
theorem blank {c s} (r : R c s = S.blank) (b) : Model.planes W (cell "safeguard/verdict") [c, s, 0, b] S.verdictBits = if 0 ≤ S.excessOf W.guard (X.early S W.weights W.guard fun _ _ => S.blank) 0 0 b 100 100 0 then 1 else 0 := by
  have x := excess_le (c := 0) (s := 0) (b := b) A.ok q A.shaped (X.early_bits S W.weights W.guard fun _ _ => S.blank) 100 100 0
  have := abs_lt.1 x; have := two_pow_le A.ok.2.2.2.2.2.1.2.2.2.1
  rw [l.1 _ (by simp [tableKeys]), table, if_pos rfl, show S.excessOf W.guard (X.early S W.weights W.guard R) _ _ _ _ _ _ = S.excessOf W.guard (X.early S W.weights W.guard fun _ _ => S.blank) 0 0 b 100 100 0 by simp [excessOf, watchedAt, Model.endedOf, early, Model.common, r],
    top_bit ⟨zero_dvd (sub_eq_zero.2 (spell_fit (by rw [pow_succ _ S.verdictBits]; omega))), bit_bits _ _⟩ A.ok.2.2.2.2.2.1.2.2.2.2 (x.le.trans (by norm_num))]
end Laid
theorem Laid.turns (l : X.Laid S W.weights W.guard R W) (A : Common S W R (X.logits W.weights) 0) (ok : X.ok ∧ X.Total) (F : X.Format W.weights) (k : S.rank = X.ends.rank ∧ S.clear = X.ends.clear ∧ S.vocabulary = X.ends.lines ∧ S.vocabulary = S.lines ∧ S.heats = 0) :
    S.forcing.Hold W ∧ ∀ j < S.turns, Mine S W R (X.logits W.weights) → (∀ e, Ok e → ∀ a ∈ S.scoring j (S.noiseValue j - S.freed j), prime ∣ a.val W e) ∧ ∀ n, S.question ≠ 0 → (S.turnGuard j n).Hold W := by
  have all (z : S.ranked) {c s t e} (h : Here S c s t e) : (S.closing * (1 - S.beaten 40 100)).val W e = Model.when (t = (R c s).length + S.question - 1 ∧ S.nextAt (X.logits W.weights) W.guard (R c s) t = S.clear) := by
    obtain ⟨-, q, c0⟩ := ranked_is z
    rw [Ex.val_mul, A.closes h]; by_cases p : t = (R c s).length + S.question - 1; swap; simp [p]
    have y := (S.answer_rank c0 (X.logits W.weights (S.upTo W.guard (R c s) t))).1; rw [← show S.nextAt _ _ _ t = _ from if_pos ⟨q, p⟩] at y
    have b : (S.beaten 40 100).val W e = _ := .trans (by simp [h.card, h.slot, h.row, l.1, tableKeys, table, early]) (F.lead_sign ok (S.upTo W.guard (R c s) t) ⟨k.2.2.1 ▸ (A.lt c s t).2, k.2.1 ▸ k.2.2.1 ▸ c0⟩)
    rw [Ex.val_sub, b, ← k.1, ← k.2.1]; simp only [← y, Model.when, ← p, ← not_le, ite_not]; rw [if_pos ⟨q, trivial⟩]; simp only [true_and]; split_ifs <;> rfl
  refine ⟨fun e he => ?_, fun j hj M => A.ranking M hj (cold := k.2.2.2.2) fun e he => ?_⟩
  · unfold forcing; split_ifs with z; swap; exact ⟨nofun, nofun, nofun⟩
    refine ⟨List.forall_mem_singleton.2 (zero_dvd ?_), nofun, nofun⟩
    rw [Ex.val_mul, all z (self_here he)]; simp +contextual [(A.tokens (self_here he)).2.2.1]
  have v := (A.sizes he).2.2.2.1; have t : (S.there * S.ownNoise j).val W e = (S.ownNoise j).val W e := by simp [exists_at A.data v, k.2.2.2.1, v]
  unfold Model.freed; by_cases z : S.ranked; swap; simp only [Ex.val_sub, t, if_neg z]; simp [z]
  rw [if_pos z, Ex.val_sub, Ex.val_sub, Ex.val_add, Ex.val_mul _ S.under, picked_any (A.turn hj he).1, all z (A.turn hj he).2, Model.under_val A.ok v, t]; simp only [z, Model.when, true_and, ite_zero_mul_ite_zero, mul_one, sub_sub, and_comm]
/-- The ordinary tables, beside any that give what the exact rules say. -/
theorem total_by (ok : X.ok) (few : X.Total) (flat : X.B.packed = false) {names : Nm → Prop} {In Out : World → World → Prop} {w g texts} (sh : X.ends.Shaped g) (apart : ∀ n, names n → ¬ Keyed (tableKeys ++ storeKeys) n)
    (fill : ∀ x y ν C, Fill names fun L => ∀ W, In W L → Based (X.late.data ++ X.B.layout fun _ _ _ => false) W → W.weights = w → W.guard = g → Rowed X (fun _ _ _ => false) W x y ν C →
      (∀ {c s t e}, Here X.ends c s t e → Fed X (fun _ _ _ => false) W L c s ∧ Read X W L c s (x c s) (y c s) (X.textAt (fun _ _ _ => false) x c s)) ∧ X.Says W L ∧ Out W L ∧ (X.question ≠ 0 → let S := X.ends
      (Model.lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)).Hold W →
      (Model.lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits)).Hold W → X.verdictRules.Hold W)) :
    Fill (fun n => names n ∨ Keyed (tableKeys ++ storeKeys) n) fun L => ∀ W, In W L → Beside X.late.longData W L → Based X.late.data W → W.weights = w → W.guard = g →
      ∀ own, X.late.Asks X.honest X.ends.toTerms (X.B.cards * X.B.slots) w g texts own → Spec.Owns X.ends.toTerms W own → X.late.rules.Hold W ∧ Out W L := by
  have hB := ok.2.2.1
  have fine : X.ends.ok := let ⟨_, _, a, b, c, ⟨d, _, e⟩, f⟩ := ok.1; ⟨⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, show X.B.spans ≤ _ by have := hB.2.2.2.2; omega, hB.1, nofun⟩, rfl, a, b, c, ⟨d, flat, e⟩, f⟩
  have v0 : 0 < X.ends.vocabulary := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hB.1 fine.2.2.1.1) fine.2.2.1.2.1) (by omega)
  let R c s := X.ends.served (texts.getD (X.ends.cards * s + c) ([], []))
  refine ((fill (X.ends.tokenAt g <| R · ·) (X.ends.nextAt (X.logits w) g <| R · ·) (X.ends.noised (X.logits w) g <| R · ·) (X.ends.best (X.logits w) g <| R · ·)).and
    ((fills_keys tableKeys fun key i l => X.table X.ends w g R key i l.tail (l.headD 0)).append (fills_keys storeKeys (X.ends.store w (X.logits w) g R))).fill apart).mono (fun _ => id) ?_
  rintro L ⟨E, l⟩ W b' b D rfl rfl own ask O
  simp only [fun key i => b.same (cell key i) (by simp)] at l
  replace l : X.Laid X.ends W.weights W.guard R W := ⟨fun key m i x => funext fun k => l.1 key m i (k :: x) (AllBits.small (X.table_bits _ _ _ R key i) ..), l.2⟩
  have A := l.common fine v0 sh (based_append D).2 fun c s => by simp only [R, served]; split_ifs with k; exacts [.inl k, .inr rfl]
  have tx (c s) : X.textAt (fun _ _ _ => false) (X.ends.tokenAt W.guard <| R · ·) c s = X.ends.upTo W.guard (R c s) := funext fun t => by simp [textAt, Batch.start, Batch.first, flat]
  have hot := And.intro (fun e he => (A.tokens (self_here (e := e) he)).1.1) fun e he => (A.tokens (self_here (e := e) he)).2.1
  obtain ⟨rd, ex, mo, vr⟩ := E W b' (by simpa [Batch.layout, flat]) rfl rfl ⟨hot, fun h => ⟨(A.tokens h).1.2.1, (A.tokens h).2.2.1⟩, fun j _ _ _ _ _ h g => tx .. ▸ tight A h g,
    fun _ => tx .. ▸ ⟨A.noised _ _ _, fun _ => le_largest _, _, (first_spec ..).1 v0, rfl⟩, fun q => ⟨A.markRules q, fun _ => by rw [tx]; simp [l.1, tableKeys, table, early]⟩, ordered A⟩
  replace vr (q) := vr q A.named (l.verdict A q)
  obtain ⟨M, reader⟩ := A.asked (D := .plain _ _) ask O (fun _ _ => id) fun q c hc s hs => by
    obtain ⟨e, h⟩ := Model.here hc hs (Nat.mul_pos (by omega) hB.2.2.2.1)
    obtain ⟨U, V⟩ := rd h; rw [tx] at V
    simp only [honest, Nat.cast_sum]
    refine sum_congr rfl fun i m => ?_
    by_cases k : (request (texts.getD (X.ends.cards * s + c) ([], [])).1 (texts.getD (X.ends.cards * s + c) ([], [])).2).Valid X.ends.toTerms
    · have r : R c s = _ := if_pos k
      rw [(Marked.verdict ⟨⟨fine, A.data, hc, hs⟩, fun q => ⟨A.markRules q, A.patternRules q⟩⟩ V.toSpelt q (r ▸ k) (A.seen q c s 100) (l.verdict A q) (fun h => ⟨U.hit ex (vr q) V q h (A.markRules q), by simp [alarmAt]⟩)
        (U.answer ex (vr q) V q) (mem_range.1 m)).trans (X.flag_eq ..), r]; simp [-List.getD_eq_getElem?_getD]; exact @if_congr _ _ _ (_) (_) _ _ _ _ (if_pos k).to_iff.symm rfl rfl
    · rw [l.blank A q (if_neg k)]; simp only [k, if_false]; split <;> simp
  have K := l.turns A ⟨ok, few⟩ (rd (self_here ok_zero)).1.format ⟨rfl, rfl, rfl, rfl, rfl⟩
  have T (j) (m : j ∈ List.range X.ends.turns) := K.2 j (List.mem_range.1 m) M
  refine ⟨.all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨hot.1, List.forall_mem_cons.2 ⟨hot.2, List.forall_mem_map.2 fun j m e he =>
    at_iff.2 ⟨(T j m).1 e he, List.forall_mem_cons.2 ⟨A.bits _ _ _, List.forall_mem_singleton.2 (A.bits _ _ _)⟩⟩⟩⟩, ?_⟩), mo⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map]
  exact ⟨A.markRules q, A.patternRules q, vr q, reader q, K.1, fun j m => (T j m).2 _ q⟩
/-- **The exact function is total.** -/
theorem total (ok : X.ok) (few : X.Total) (flat : X.B.packed = false) : X.late.Total X.honest X.more X.ends.toTerms (X.B.cards * X.B.slots) (2 ^ X.ends.flags) := by
  refine ⟨fun _ => id, fun w h => once_fills few h, fun w g texts F sh _ _ => ?_, X.verdict_lt _⟩
  have hB := ok.2.2.1
  refine (total_by ok few flat (w := w) (In := Beside X.late.longData) (Out := fun _ L => X.exact.Hold L ∧ X.more.Hold L) sh (fun n a b => (tags_apart few _ a).elim (·.2 b.2) fun c => by simp [b.1] at c) fun x y ν C =>
    (exact_fill ok few (hB.admits flat fun _ _ _ => false) F g x y ν C).mono (fun _ => id) fun L h W b D p q H => have z := h W b D p q H; ⟨z.1, says_of ok b z.2.1, ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩).mono ?_ fun L h W b D p q own a o =>
      have z := h W b b D p q own a o; ⟨z.1, fun _ _ => ⟨nofun, nofun, nofun⟩, z.2.1, z.2.2⟩
  rintro n (a | a); swap; · exact .inl a.1
  exact (tags_apart few _ a).imp (·.1) (And.imp_right (mt (long_keys few n)))
end
open Model hiding planes Fed textAt ideal strewn view said early table Spread ideal_le ideal_at tableKeys storeKeys Laid honest table_bits verdict_lt packsTotal
section
variable (X : Whole) (S : Model) (P : Starts) (w g : Tensors) (r : Request) (texts : List (List ℕ × List ℕ))
def ideal (key : String) (i : ℕ) (l : List ℕ) : ℤ := let x := if key ∈ tableKeys then X.table S w g (fun _ _ => r) key i l.tail (l.headD 0) else S.store w (X.logits w) g (fun _ _ => r) key i l; if |x| ≤ 2 ^ 126 then x else 0
abbrev runs (c s f : ℕ) : Request := (X.ends.lone P c s f).served (X.ends.textAt texts c s f)
/-- The verdict at a number is that of the run in which it lies. -/
noncomputable def said (i : ℕ) : ℕ := let S := X.ends; let c := i / S.spans % S.cards; let s := i / S.spans / S.cards; let f := S.toBatch.first P c s (i % S.spans)
  (X.honest (S.lone P c s f)).verdict w g (S.textAt texts c s f)
def strewn (key : String) (i : ℕ) (l : List ℕ) : ℤ := let d := if key ∈ tableKeys then 1 else 0; let c := l.getD d 0; let t := l.getD (d + 2) 0
  let s := (if key ∈ ["score", "noise", "noise#stored"] then X.ends.first i else 0) + l.getD (d + 1) 0; let f := X.ends.toBatch.first P c s (t / 32)
  X.ideal (X.ends.lone P c s f) w g (X.runs P texts c s f) key i (if key = "safeguard/words" then l else l.set (d + 2) (t - 32 * f))
def view (W : World) (c s f j : ℕ) (mine : Bool) : World := fun n l => if n.kind = .cell ∧ n.key ∈ keptKeys then
  X.ideal (X.ends.lone P c s f) W.weights W.guard (X.runs P texts c s f) n.key n.layer l else if n.kind = .own ∧ !mine then 0 else X.ends.moved W c s f j n l
theorem ideal_le (key i l) : |X.ideal S w g r key i l| ≤ 2 ^ 126 := by unfold ideal; dsimp only; split_ifs <;> first | assumption | simp
end
variable {X : Whole} {S : Model} {P : Starts} {W V : World} {texts : List (List ℕ × List ℕ)} {c s f j u t : ℕ} {e : Env} {r : Request}
theorem ideal_at {w g key i i' p x y x' y' l} (h : key ≠ "safeguard/words") : (key ∈ tableKeys → X.ideal S w g r key i (p :: x :: y :: t :: l) = X.ideal S w g r key i' (p :: x' :: y' :: t :: l)) ∧
    (key ∉ tableKeys → X.ideal S w g r key i (x :: y :: t :: l) = X.ideal S w g r key i' (x' :: y' :: t :: l)) := ⟨fun m => by simp [ideal, m, table, early, excessOf, watchedAt, Model.endedOf, common, h], fun m => by simp [ideal, m, store, bentAt]⟩
/-- A lone slot with its tables. -/
structure Lone (X : Whole) (S : Model) (V : World) (r : Request) : Prop extends Common S V (fun _ _ => r) (X.logits V.weights) 0 where
  laidOut : X.Laid S V.weights V.guard (fun _ _ => r) V
theorem Lone.turn {i k} (F : Lone X (X.ends.alone k) V r) (ok : (X.ok ∧ X.Total) ∧ X.Format V.weights) (M : Mine (X.ends.alone k) V (fun _ _ => r) (X.logits V.weights)) (hi : i < (X.ends.alone k).turns) : let S := X.ends.alone k
    Rules.Hold ⟨S.scoring i (S.noiseValue i - S.freed i), [(S.score i, 55), (S.noise i, 15)], []⟩ V ∧ (S.question ≠ 0 → (S.turnGuard i 100).Hold V) :=
  have p := (F.laidOut.turns F.toCommon ok.1 ok.2 ⟨rfl, rfl, rfl, rfl, rfl⟩).2 i hi M
  ⟨fun e he => ⟨p.1 e he, List.forall_mem_cons.2 ⟨F.bits _ _ _, List.forall_mem_singleton.2 (F.bits _ _ _)⟩, nofun⟩, p.2 _⟩
structure Spread (X : Whole) (P : Starts) (W : World) (texts : List (List ℕ × List ℕ)) : Prop extends Shared X.ends P W where
  shaped : X.ends.Shaped W.guard
  cells : ∀ key ∈ keptKeys, ∀ i l, W (cell key i) l = X.strewn P W.weights W.guard texts key i l
namespace Spread
variable (A : Spread X P W texts)
include A
theorem some : 0 < X.ends.lines := let ⟨_, a, b, c, d, _⟩ := A.ok.cuts.1; lt_of_lt_of_eq (by positivity) d
theorem seen (hc : c < X.ends.cards) (hj : j < X.ends.turns ∧ X.ends.first j ≤ s ∧ s < X.ends.first (j + 1) ∧ X.ends.first (j + 1) ≤ X.ends.slots) (hu : u < X.ends.spans) (h : X.ends.toBatch.first P c s u = f) (mine) :
    let V := X.view P texts W c s f j mine; Run X.ends P W V c s f (extent X.ends.toBatch P c s f) j ∧ Lone X (X.ends.lone P c s f) V (X.runs P texts c s f) := by
  intro V
  obtain ⟨-, room, run⟩ := A.run hu h
  have M : Sees X.ends W _ c s f (extent X.ends.toBatch P c s f) j := sees (by simp [apart, Bf16.Whole.ends, rowTables]) A.data.1
  have at' {t} (ht : t < 32 * extent X.ends.toBatch P c s f) := (run ((32 * f + t) / 32) (by omega)).2 (by omega)
  have own (key) (m : key ∈ keptKeys) (i l) : V (cell key i) l = _ := if_pos ⟨rfl, m⟩
  have other (key) (m : key ∉ keptKeys) (i l) : V (cell key i) l = X.ends.moved W c s f j (cell key i) l := by simp [V, view, m]
  have B : Run X.ends P W V c s f (extent X.ends.toBatch P c s f) j := by
    refine ⟨A.toShared, ⟨fun n l => ?_, M.fixed, fun key m i x y t l ht => funext fun p => ?_, fun key m i x y t l ht => funext fun p => ?_, fun l => funext fun p => ?_, fun i x y t l ht => ?_, fun key m x y t l ht => ?_,
      fun n m x y t d => .trans ?_ (M.handed n m x y t d), fun i x y t => (other _ (by decide) ..).trans (M.capped i x y t), fun i x y t l ht => (other _ (by decide) ..).trans (M.counts i x y t l ht)⟩, hc, hj, room, run⟩
    · simp only [V, view]; split_ifs; exacts [(mul_le_mul_of_nonneg_left (ideal_le ..) two_pos.le).trans_lt (by decide), by decide, M.small ..]
    · by_cases n : key ∈ keptKeys; swap; · exact (other _ n ..).trans (congrFun (M.tables key m i x y t l ht) p)
      have k : key ∈ tableKeys ∧ key ∉ ["score", "noise", "noise#stored"] ∧ key ≠ "safeguard/words" := by clear * - m n; revert key; decide
      simp only [Model.planes, own _ n, A.cells _ n, strewn, k]; simp [at' ht]; exact (ideal_at k.2.2).1 k.1
    · by_cases n : key ∈ keptKeys; swap; · exact (other _ n ..).trans (congrFun (M.scores key m i x y t l ht) p)
      have k : key ∈ tableKeys ∧ key ∈ ["score", "noise", "noise#stored"] ∧ key ≠ "safeguard/words" := by clear * - m n; revert key; decide
      simp only [Model.planes, own _ n, A.cells _ n, strewn, k]; simp [at' ht, hj.2.1]; exact (ideal_at k.2.2).1 k.1
    · simp [Model.planes, own, A.cells, strewn, ideal, tableKeys, commonKeys, table, early, common]
    · rw [own _ (by decide), A.cells _ (by decide)]; simp [strewn, tableKeys, commonKeys, at' ht, hj.2.1]; exact (ideal_at (p := 0) (by simp)).2 (by decide)
    · by_cases n : key ∈ keptKeys; swap; · exact (other _ n ..).trans (M.stores key m x y t l ht)
      have k : key ∉ tableKeys ∧ key ∉ ["score", "noise", "noise#stored"] ∧ key ≠ "safeguard/words" := by clear * - m n; revert key; decide
      simp only [own _ n, A.cells _ n, strewn, k]; simp [at' ht]; exact (ideal_at (p := 0) k.2.2).2 k.1
    · obtain rfl : n = cell "" := by simpa [Bf16.Whole.ends] using m
      exact other _ (by decide) ..
  have T : X.Laid _ V.weights V.guard (fun _ _ => X.runs P texts c s f) V := ⟨fun key m i l => funext fun p => (own _ (List.mem_append_left _ m) ..).trans (by simp only [ideal, m, if_true]; exact if_pos (AllBits.small (X.table_bits _ _ _ _ key i) ..)),
    fun key m i l k => (own _ (List.mem_append_right _ m) ..).trans (by simp only [ideal, show key ∉ tableKeys by clear * - m; revert key; decide, if_false]; exact if_pos k)⟩
  exact ⟨B, T.common B.fine A.some A.shaped B.based fun _ _ => by unfold runs served; split; exacts [.inl ‹_›, .inr rfl], T⟩
/-- A rule holds if it comes back from every run. -/
theorem back {R : Rules} {z : ℕ → Var} (he : Ok e) (hj : j < X.ends.turns ∧ X.ends.first j ≤ s ∧ s < X.ends.first (j + 1) ∧ X.ends.first (j + 1) ≤ X.ends.slots) (hz : z j = X.ends.slot ∧ e X.ends.slot = s ∨ z j = X.ends.its j ∧ X.ends.first j + e (X.ends.its j) = s)
    (h : ∀ {V f k r}, Run X.ends P W V (e X.ends.card) s f k j → Lone X (X.ends.alone k) V r → Mine (X.ends.alone k) V (fun _ _ => r) (X.logits V.weights) →
      ∀ e' x, Ok e' → Ok x → (∀ v, X.ends.Live (z j) v → X.ends.lift (e X.ends.card) s f k j x v = e' v) → R.At W e') : R.At W e := by
  have := A.sizes; have := he X.ends.card; have := he X.ends.row
  obtain ⟨B, F⟩ := A.seen (c := e X.ends.card) (u := e X.ends.row / 32) (by simp only at *; omega) hj (by simp only at *; omega) rfl false
  obtain ⟨x, p, -, q⟩ := B.lies (z := z j) he ⟨rfl, by rcases hz with z | z <;> simp [z.1, lift] <;> omega, rfl⟩ (by rcases hz with z | z <;> simp [z.1])
  exact h B F (fun _ _ _ => .inl (by simp [view])) e x he p q
theorem onSlots {R : Model → Rules} (h : ∀ {V c s f k j r}, Run X.ends P W V c s f k j → Lone X (X.ends.alone k) V r → Twins X.ends W V c s f k j True True X.ends.slot (R (X.ends.alone k)) (R X.ends) ∧ (R (X.ends.alone k)).Hold V) :
    (R X.ends).Hold W := fun e he => let ⟨_, k⟩ := turn_of A.ok.2.2.2.1.2.2 (S := X.ends) (s := e X.ends.slot) (Nat.lt_of_le_sub_one A.sizes.2.1 (he _))
  A.back (z := fun _ => X.ends.slot) he k (.inl ⟨rfl, rfl⟩) fun B F _ => (h B F).1.2 trivial (h B F).2
theorem hots : (X.ends.hotRules X.ends.byCard "token0" "token1" "token2" "token3").Hold W ∧ (X.ends.hotRules X.ends.cut "next0" "next1" "next2" "next3").Hold W :=
  ⟨A.onSlots (R := fun S => S.hotRules S.byCard _ _ _ _) fun B F => ⟨B.hots.1, fun _ o => (F.tokens (self_here o)).1.1⟩, A.onSlots (R := fun S => S.hotRules S.cut _ _ _ _) fun B F => ⟨B.hots.2, fun _ o => (F.tokens (self_here o)).2.1⟩⟩
omit A in
theorem text_eq (g c s t) : let R c s t := X.runs P texts c s (X.ends.toBatch.first P c s (t / 32))
    X.textAt P (fun c s t => X.ends.tokenAt g (R c s t) (t - X.B.start P c s t)) c s t = X.ends.upTo g (R c s t) (t - X.B.start P c s t) := List.map_congr_left fun k m => by
  have := List.mem_range.1 m; have : X.B.start P c s t ≤ t := start_le; have p : X.B.start P c s (X.B.start P c s t + k) = X.B.start P c s t := start_between (by omega) (by omega)
  simp only [p, Nat.add_sub_cancel_left, show X.ends.toBatch.first P c s ((X.B.start P c s t + k) / 32) = X.ends.toBatch.first P c s (t / 32) from Nat.eq_of_mul_eq_mul_left (by omega) p]
theorem rowed : let S := X.ends; let Λ := X.logits W.weights; let R c s t := X.runs P texts c s (S.toBatch.first P c s (t / 32)); let o := X.B.start P
    Rowed X P W (fun c s t => S.tokenAt W.guard (R c s t) (t - o c s t)) (fun c s t => S.nextAt Λ W.guard (R c s t) (t - o c s t)) (fun c s t => S.noised Λ W.guard (R c s t) (t - o c s t)) fun c s t => S.best Λ W.guard (R c s t) (t - o c s t) := by
  intro S Λ R o
  have z := A.sizes; have r0 : 0 < X.ends.rows := by omega
  have run {c s t e j} (h : Here S c s t e) (hj : j < S.turns ∧ S.first j ≤ s ∧ s < S.first (j + 1) ∧ S.first (j + 1) ≤ S.slots) : ∃ V f k, Run S P W V c s f k j ∧ Lone X (S.alone k) V (R c s t) ∧ t - o c s t < 32 * k ∧ 32 * f + (t - o c s t) = t := by
    have l : t / 32 < X.ends.spans := by have : t < X.ends.rows := row_lt h r0; omega
    obtain ⟨B, F⟩ := A.seen (h.card ▸ Nat.lt_of_le_sub_one z.1 (h.ok S.card) : c < _) hj l rfl false
    have := (B.run _ l).1 rfl
    exact ⟨_, _, _, B, F, by change t - 32 * X.ends.toBatch.first P c s (t / 32) < _; omega, by change _ + (t - 32 * X.ends.toBatch.first P c s (t / 32)) = _; omega⟩
  have any {c s t e} (h : Here S c s t e) := (turn_of A.ok.2.2.2.1.2.2 (S := S) (h.slot ▸ Nat.lt_of_le_sub_one z.2.1 (h.ok _) : s < _)).imp fun _ => run h
  refine ⟨A.hots, fun {c s t e} h => ?_, fun j hj c s t e h g => ?_, fun {c s t e} h => ?_, fun q => ⟨A.onSlots (R := markRules) fun B F => ⟨B.markRules, F.markRules q⟩, fun {c s t e} h => ?_⟩, A.onSlots (R := ordering) fun B F => ⟨B.ranks.1, ordered F.toCommon⟩⟩
  · obtain ⟨j, V, f, k, B, F, l, p⟩ := any h
    obtain ⟨x, y, K, -⟩ := spelt (S := S) A.ok.cuts A.data A.hots.1 A.hots.2 B.card (B.turn.2.2.1.trans_le B.turn.2.2.2) r0
    obtain ⟨e', h'⟩ := Model.here (S := S.alone k) B.card one_pos l
    have u := K.token (p ▸ B.here h'); have v := F.tokens h'
    rw [(K.token h).1, (K.token h).2.1, ← u.1, ← u.2.1, ← B.spelt.1 _ h'.ok, ← B.spelt.2 _ h'.ok, v.1.2.1, v.2.2.1, B.secrets.1, B.secrets.2]; exact ⟨rfl, rfl⟩
  · obtain ⟨V, f, k, B, F, l, p⟩ := run h ⟨hj, g ▸ Nat.le_add_right .., g ▸ (turn_lt z.2.1 A.ok.2.2.2.1.2.2 hj h.ok).1, first_le hj⟩
    obtain ⟨e', h'⟩ := Model.here (S := S.alone k) B.card one_pos l
    replace h' := (h'.set (v := (S.alone k).its 0) (Nat.zero_le _)).set (v := S.word) (h.ok _)
    have := B.tight (tight F.toCommon h' (j := 0) (by simp [Model.first_zero])) h' (p.symm ▸ h) g (by simp)
    rw [B.secrets.1, B.secrets.2, show update _ S.word _ (S.alone k).word = _ from update_self ..] at this; rw [text_eq]; exact this
  · obtain ⟨j, V, f, k, B, F, -⟩ := any h
    have n := F.noised c s (t - o c s t); rw [B.secrets.1, B.secrets.2] at n
    rw [text_eq]; exact ⟨n, fun v => le_largest _, _, (first_spec ..).1 A.some, rfl⟩
  · obtain ⟨j, V, f, k, B, F, l, p⟩ := any h
    have u (key) (m : key ∈ rowTables) (n : key ∈ tableKeys) := (B.tables key m 0 0 0 _ [] l).symm.trans (F.laidOut.1 key n ..)
    rw [p, B.secrets.1, B.secrets.2] at u
    rw [text_eq, u _ (by decide) (by decide), u _ (by decide) (by decide)]; exact ⟨rfl, rfl⟩
theorem untold (h : ∀ e, Ok e → (X.ends.mine j).val W e = 0 ∧ (X.ends.picked j (.sum (X.ends.spanAt 64) X.ends.numbered)).val W e = 0) : ∀ a ∈ X.ends.tells j, ∀ e, Ok e → prime ∣ a.val W e :=
  List.forall_mem_append.2 ⟨fun a m => A.toShared.untold h a (List.mem_of_mem_take m), List.forall_mem_cons.2 ⟨A.silent h (.inl rfl), fun a m => A.toShared.untold h a (List.mem_of_mem_drop m)⟩⟩
theorem client (ok : (X.ok ∧ X.Total) ∧ X.Format W.weights) (hc : c < X.ends.cards) (hf : f < X.ends.spans) (e : r = request (X.ends.textAt texts c s f).1 (X.ends.textAt texts c s f).2) (v : r.Valid X.ends.toTerms ∧ r.Scored X.ends.vocabulary (X.logits W.weights))
    (h : let u := f + (r.length + X.ends.question - 1) / 32; u < X.ends.spans ∧ X.ends.toBatch.first P c s u = f) (O : Owns X.ends.toTerms W (r.ownAt X.ends.toTerms X.ends.spans (X.ends.spans * (X.ends.cards * s + c) + f))) (j) (hj : j < X.ends.turns) :
    ∀ a ∈ X.ends.tells j, ∀ e, Ok e → prime ∣ a.val W e := by
  have N (i) : W ⟨.own, 0, "number"⟩ [i] = if i = X.ends.spans * (X.ends.cards * s + c) + f then 1 else 0 :=
    eq_of_small (by simpa [Request.own, Request.ownAt] using O "number" (by unfold Terms.keys; split <;> simp) [i]) (A.data.1 ..) (by split_ifs <;> simp)
  have a0 : 0 < X.ends.atOnce := A.ok.2.2.2.1.2.2
  by_cases g : X.ends.first j ≤ s ∧ s < X.ends.first (j + 1)
  swap; · exact A.untold fun e o => by have := turn_lt A.sizes.2.1 a0 hj o; simp only [A.mine o hc hf hj N]; split_ifs <;> omega
  obtain ⟨B, F⟩ := A.seen hc ⟨hj, g.1, g.2, first_le hj⟩ h.1 h.2 true
  have := (B.run _ h.1).1 h.2; have := B.room; have := A.sizes
  obtain ⟨⟨p0, p1, p2, p3, p4, -, p5⟩, sc⟩ := v
  have fit (n) (h : r.length + X.ends.question ≤ n) : r.Valid { X.ends.toTerms with rows := n } := ⟨p0, p1, p2, p3, ⟨p4.1, fun n m => (p4.2 n m).trans (A.toShared.prompt m le_rfl)⟩, h.trans (Nat.le_add_right ..), p5⟩
  rw [runs, served, ← e, if_pos (fit _ (by omega))] at F
  have z : 0 < (X.ends.lone P c s f).turns := Nat.div_pos (by simp only; omega) a0
  have T := F.turn (B.secrets.1 ▸ ok) (fun x hx y => by
    by_cases k : X.ends.cards * y + x = X.ends.cards * 0 + c
    exacts [.inr ⟨⟨fit _ (by omega), sc⟩, k ▸ owns_moved (j := j) (fit _ (by omega)) ⟨hf, O⟩⟩, .inl (by simp [view, Model.moved, if_neg (show _ ≠ c by simpa using k)])]) z
  intro a m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  have t := B.tells ⟨N, fun _ => rfl⟩ z
  refine (t.get (t.length_eq ▸ hi) hi).2 (fun key m n t l out => ?_) fun x o => ?_
  · have := O key m (t :: l); have z (t) (k : r.length ≤ t) : r.token t = 0 := List.getD_eq_default _ _ k
    have := z (t - 32 * f); have := z (t - 32 * f + 1)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at n
    rwa [show Request.ownAt .. = 0 by simp [Request.ownAt, Request.own, n, Nat.mod_eq_of_lt hf]; intro; split_ifs <;> omega, sub_zero] at *
  · refine (List.mem_append.1 ((congrArg (_ ∈ ·) (tells_eq _ _ 100)).mp (List.get_mem ((X.ends.lone P c s f).tells 0) _))).elim (fun m => (T.1 x o).zero _ (List.mem_of_mem_drop m)) fun m => ?_
    split_ifs at m with q; exacts [(nomatch m), (T.2 q x o).zero _ (List.mem_of_mem_drop m)]
theorem rules (ok : (X.ok ∧ X.Total) ∧ X.Format W.weights) (told : ∀ j < X.ends.turns, ∀ a ∈ X.ends.tells j, ∀ e, Ok e → prime ∣ a.val W e) (G : X.question ≠ 0 → X.ends.unveilRule.Hold W) (K : X.question ≠ 0 → X.verdictRules.Hold W) : X.rules.Hold W := by
  have a0 : 0 < X.ends.atOnce := A.ok.2.2.2.1.2.2
  have turn {e j} (hj : j < X.ends.turns) (he : Ok e) : j < X.ends.turns ∧ X.ends.first j ≤ X.ends.first j + e (X.ends.its j) ∧ _ ∧ X.ends.first (j + 1) ≤ X.ends.slots := ⟨hj, Nat.le_add_right .., (turn_lt A.sizes.2.1 a0 hj he).1, first_le hj⟩
  have z (k) : 0 < (X.ends.alone k).turns := Nat.div_pos (by simp only; omega) a0
  refine .all ?_
  simp only [List.forall_mem_cons, List.cons_append, List.forall_mem_append, List.forall_mem_map, List.mem_range]
  refine ⟨A.hots.1, A.hots.2, fun j hj e he => A.back (z := X.ends.its) he (turn hj he) (.inr ⟨rfl, rfl⟩) fun B F M => (B.scoring (n := 0) (z _)).1.2 (told j hj) (F.turn (B.secrets.1 ▸ ok) M (z _)).1, ?_⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range]
  exact ⟨(A.rowed.guard q).1, A.onSlots (R := patternRules) fun B F => ⟨B.patternRules, F.patternRules q⟩, K q, G q, A.onSlots (R := forcing) fun B F => ⟨B.ranks.2, (F.laidOut.turns F.toCommon ok.1 (B.secrets.1 ▸ ok.2) ⟨rfl, rfl, rfl, rfl, rfl⟩).1⟩,
    fun j hj e he => A.back (z := X.ends.its) he (turn hj he) (.inr ⟨rfl, rfl⟩) fun B F M => ((B.scoring (z _)).2 q).2 (told j hj) ((F.turn (B.secrets.1 ▸ ok) M (z _)).2 q)⟩
theorem verdict {L} (rd : let R c s t := X.runs P texts c s (X.ends.toBatch.first P c s (t / 32)); let x c s t := X.ends.tokenAt W.guard (R c s t) (t - X.B.start P c s t)
      ∀ {c s t e}, Here X.ends c s t e → Fed X P W L c s ∧ Read X W L c s (x c s) (fun t => X.ends.nextAt (X.logits W.weights) W.guard (R c s t) (t - X.B.start P c s t)) (X.textAt P x c s))
    (E : X.Says W L) (G : X.verdictRules.Hold W) (q : X.question ≠ 0) (hc : c < X.ends.cards) (hs : s < X.ends.slots) (hu : u < X.ends.spans) :
    ∑ b ∈ range X.ends.flags, 2 ^ b * Model.planes W (cell "safeguard/verdict") [c, s, 32 * u, b] X.ends.verdictBits = X.said P W.weights W.guard texts (X.ends.spans * (X.ends.cards * s + c) + u) := by
  obtain ⟨j, hj⟩ := turn_of A.ok.2.2.2.1.2.2 (S := X.ends) hs
  obtain ⟨B, F⟩ := A.seen hc hj hu rfl false
  have r := (B.run u hu).1 rfl
  simp only [said, Nat.mul_add_div (Nat.zero_lt_of_lt hu), Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hc, add_zero]
  generalize X.ends.toBatch.first P c s u = f at *
  simp only [honest, Nat.cast_sum]
  refine sum_congr rfl fun b m => ?_
  generalize X.view P texts W c s f j false = V at *
  rw [show 32 * u = 32 * f + 32 * (u - f) by omega, ← B.tables _ (by decide) _ c 0 _ _ (by omega), show Model.planes V _ _ = Model.planes V (cell "safeguard/verdict") [c, 0, 0, b] by simp [F.laidOut.1, tableKeys, table]]
  by_cases k : (request (X.ends.textAt texts c s f).1 (X.ends.textAt texts c s f).2).Valid (X.ends.lone P c s f).toTerms
  swap; · rw [show Model.planes V _ _ X.ends.verdictBits = _ from F.laidOut.blank F.toCommon q (if_neg k) b, B.secrets.1, B.secrets.2]; simp only [k, if_false]; split <;> simp
  have n : X.runs P texts c s f = _ := if_pos k
  have w {t} (l : t < 32 * extent X.ends.toBatch P c s f) := by
    have := B.room.2; have := A.rows; have p := (B.run ((32 * f + t) / 32) (by omega)).2 (by omega)
    have h := (Model.here hc hs (show 32 * f + t < _ by omega)).choose_spec
    have a := And.intro ((rd h).1.hit E G (rd h).2 q (t := 32 * f + t) (by omega) (A.rowed.guard q).1) ((rd h).1.answer E G (rd h).2 q (t := 32 * f + t) (by omega))
    rw [text_eq, ← B.tables _ (by decide) _ c 0 _ _ l, ← B.tables _ (by decide) _ c 0 _ _ l, show X.B.start P c s _ = 32 * f from congrArg _ p, Nat.add_sub_cancel_left, ← B.secrets.1, ← B.secrets.2] at a
    beta_reduce at a; rw [p] at a
    exact a
  rw [show Model.planes V _ _ X.ends.verdictBits = _ from (Marked.verdict ⟨⟨F.ok, F.data, hc, one_pos⟩, fun q => ⟨F.markRules q, F.patternRules q⟩⟩ ⟨fun t _ => F.lt c 0 t, fun h => ⟨(F.tokens h).1.2.1, (F.tokens h).2.2.1, (F.tokens h).1.2.2⟩⟩
    q (n ▸ k) (F.seen q c 0 100) (Hit := X.ends.Passes V.guard 0 (X.ends.hitting 0).2 (X.ends.hitting 0).1 (2 ^ 32 * X.level V.weights V.guard ·)) (Cap := fun _ => False) (F.laidOut.verdict F.toCommon q) (fun l => ⟨(w l).1, by simp [alarmAt]⟩) (fun l => (w l).2) (mem_range.1 m)).trans (X.flag_eq V.weights V.guard _ b), n, B.secrets.1, B.secrets.2]
  by_cases y : X.Flag W.weights W.guard (request (X.ends.textAt texts c s f).1 (X.ends.textAt texts c s f).2) b
  exacts [by rw [if_pos y, if_pos ((if_pos k).mpr y)]; simp, by rw [if_neg y, if_neg (mt (if_pos k).mp y)]; simp]
end Spread
/-- The ordinary tables under a layout, beside any that give what the exact rules say. -/
theorem packs_by (ok : X.ok) (few : X.Total) (p : X.B.packed) {names : Nm → Prop} {In Out : World → World → Prop} {P w g texts} (ad : X.B.admits P) (sh : X.ends.Shaped g) (pl : X.B.places P X.ends.toTerms texts) (apart : ∀ n, names n → ¬ Keyed (tableKeys ++ storeKeys) n)
    (fill : ∀ x y ν C, Fill names fun L => ∀ W, In W L → Based (X.late.data ++ X.B.layout P) W → W.weights = w → W.guard = g → Rowed X P W x y ν C →
      (∀ {c s t e}, Here X.ends c s t e → Fed X P W L c s ∧ Read X W L c s (x c s) (y c s) (X.textAt P x c s)) ∧ X.Says W L ∧ Out W L ∧ (X.question ≠ 0 → let S := X.ends
      (Model.lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)).Hold W →
      (Model.lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits)).Hold W → X.verdictRules.Hold W)) :
    Fill (fun n => names n ∨ Keyed (tableKeys ++ storeKeys) n) fun L => ∀ W, In W L → Beside X.late.longData W L → Based (X.late.data ++ X.B.layout P) W → W.weights = w → W.guard = g → ∀ own,
      (own = 0 ∨ (∃ i, ∃ text ∈ texts[i]?, X.claim w text.1 text.2 ∧ own = (request text.1 text.2).ownAt X.ends.toTerms X.B.spans i) ∨ ∃ i < X.B.cards * X.B.slots * X.B.spans, own = unveilOwn i (X.said P w g texts i)) →
      Spec.Owns X.ends.toTerms W own → X.late.rules.Hold W ∧ Out W L := by
  let R c s t := X.runs P texts c s (X.ends.toBatch.first P c s (t / 32)); let o := X.B.start P
  refine ((fill (fun c s t => X.ends.tokenAt g (R c s t) (t - o c s t)) (fun c s t => X.ends.nextAt (X.logits w) g (R c s t) (t - o c s t)) (fun c s t => X.ends.noised (X.logits w) g (R c s t) (t - o c s t))
    fun c s t => X.ends.best (X.logits w) g (R c s t) (t - o c s t)).and (fills_keys keptKeys (X.strewn P w g texts)).fill apart).mono (fun _ => id) fun L ⟨E, l⟩ W b' b D hw hg own ask O => ?_
  subst hw hg
  have A : Spread X P W texts := ⟨⟨ok.1, ok.2.2.1, ad, rfl, p, (based_append (based_append D).1).2, (based_append D).2, rfl, ok.2.2.2 p⟩, sh, fun key m i x => (congrFun (b.same _ (by simp)) _).symm.trans (l key m i x (ideal_le ..))⟩
  obtain ⟨U, E, M, K⟩ := E W b' D rfl rfl A.rowed
  replace K := fun q => K q (A.onSlots (R := fun S => lay (S.rowCell "safeguard/named" 40) (Nat.clog 2 S.vocabulary) (.num (S.vocabulary - 1) - S.next)) fun B F => ⟨B.named, F.named⟩)
    (A.onSlots (R := fun S => lay (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]) (S.verdictBits + 1) (S.excess 100 100 0 + Model.power S.verdictBits)) fun B F => ⟨B.verdict, F.laidOut.verdict F.toCommon q⟩)
  have no {key} (m : key ∈ X.ends.keys) (k : ∀ l, own key l = 0) (l) : W ⟨.own, 0, key⟩ l = 0 := eq_of_small (k l ▸ O key m l) (D.1 ..) (by simp)
  have num (k : ∀ l, own "number" l = 0) (j) (_ : j < X.ends.turns) := A.untold (j := j) fun e _ => by simp [mine, Model.picked, Model.atRow, Ex.sums, no (show "number" ∈ X.ends.keys by unfold Terms.keys; split <;> simp) k]
  have rd (k : ∀ l, own "reveal" l = 0) (q : X.ends.question ≠ 0) : X.ends.unveilRule.Hold W := fun e _ => at_iff.2 ⟨by simp [A.packed, Model.atRow, Ex.sums, no (show "reveal" ∈ X.ends.keys by simp [Terms.keys, q]) k], nofun⟩
  refine ⟨?_, M⟩; have fo := And.intro (And.intro ok few) (U (self_here ok_zero)).1.format
  rcases ask with rfl | ⟨n, text, m, cl, rfl⟩ | ⟨n, hn, rfl⟩
  · exact A.rules fo (num fun _ => rfl) (rd fun _ => rfl) K
  · replace cl := cl.imp_left (·.more (n := X.ends.rows) (min_le_left ..))
    obtain ⟨hn, k⟩ := pl n text m cl.1
    obtain ⟨c, hc, s, -, f, hf, rfl⟩ := placed (S := X.ends) A.batch hn
    change X.ends.toBatch.holds .. at k
    simp only [Batch.holds, Nat.mul_add_div (Nat.zero_lt_of_lt hf), Nat.mul_add_div (Nat.zero_lt_of_lt hc), Nat.div_eq_of_lt hf, Nat.div_eq_of_lt hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hf, Nat.mod_eq_of_lt hc, add_zero] at k
    exact A.rules fo (A.client fo hc hf (by simp only [Model.textAt, List.getD_eq_getElem?_getD, Option.mem_def.1 m, Option.getD_some]) cl k O) (rd (by simp [Request.ownAt, Request.own])) K
  obtain ⟨c, hc, s, hs, u, hu, rfl⟩ := placed (S := X.ends) A.batch hn
  refine A.rules fo (num (by simp [unveilOwn])) (fun (q : X.ends.question ≠ 0) e he => at_iff.2 ⟨fun a m => ?_, nofun⟩) K
  rw [A.unveil he hc hu hs (fun i => eq_of_small (by simpa [unveilOwn] using O "reveal" (by simp [Terms.keys, q]) [i]) (D.1 ..) (by split_ifs <;> simp)) a m, A.verdict U E (K q) q hc hs hu]
  exact dvd_sub_comm.1 (O "verdict" (by simp [Terms.keys, q]) [])
/-- **The frame around any body is total under any layout.** -/
theorem packsTotal (ok : X.ok) (few : X.Total) (p : X.B.packed) : X.late.PacksTotal X.honest X.more X.said X.B X.ends.toTerms (2 ^ X.ends.flags) := by
  refine ⟨fun _ h => h, fun _ h => once_fills few h, fun P w g texts ad F sh pl => ?_, fun _ _ _ _ _ => X.verdict_lt ..⟩
  refine (packs_by ok few p (w := w) (In := Beside X.late.longData) (Out := fun _ L => X.exact.Hold L ∧ X.more.Hold L) ad sh pl (fun n a b => (tags_apart few _ a).elim (·.2 b.2) fun c => by simp [b.1] at c) fun x y ν C =>
    (exact_fill ok few ad F g x y ν C).mono (fun _ => id) fun L h W b D p q H => have z := h W b D p q H; ⟨z.1, says_of ok b z.2.1, ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩).mono ?_ fun L h W b D p q own a o =>
      have z := h W b b D p q own a o; ⟨z.1, fun _ _ => ⟨nofun, nofun, nofun⟩, z.2.1, z.2.2⟩
  rintro n (a | a); swap; · exact .inl a.1
  exact (tags_apart few _ a).imp (·.1) (And.imp_right (mt (long_keys few n)))
/-- The plainest weights. -/
def blank (X : Whole) : Blank := (match X.core.lacking with | none => X.toWhole.blank | some _ => X.toWhole.blank.filter (!X.core.lacks ·.1)) ++ X.core.blank
/-- Also where the layers lack them. -/
theorem blank_whole (few : X.Total) (h : Lies X.blank W) : ∃ V, Lies (X.toWhole.blank ++ X.core.blank) V := by
  unfold blank at h; split at h; · exact ⟨W, h⟩
  rename_i some; have near := few.spare.1 (by rw [some]; rfl)
  let V : World := fun n l => if X.core.lacks n then if n.key = "numbers2" then W ⟨n.kind, n.layer, "numbers1"⟩ l else if n.key = "sources" ∧ l.headD 0 ≤ X.Z.heads - 1 ∧ l.tail = [0, 1] then 2 ^ 69 else 0 else W n l
  have val (a : Ex) (k : a.names = []) (e) : a.val V e = a.val W e := a.val_congr e (k ▸ nofun)
  have plain : ∀ q ∈ X.toWhole.blank, q.2.2.names = [] := List.forall_mem_map.2 fun q _ => by
    simp only [Bf16.Whole.plainest, near, Bool.false_eq_true, not_false_eq_true, if_true]; unfold Bf16.Whole.plain; split <;> (try split_ifs) <;> rfl
  have old (q) (m : q ∈ X.toWhole.blank.filter (!X.core.lacks ·.1) ++ X.core.blank) (c : X.core.lacks q.1 = false) (k : q.2.2.names = []) : (∀ e, Ok e → prime ∣ V q.1 (q.2.1.map e) - q.2.2.val V e) ∧ ∀ l, ¬ List.Forall₂ (· ≤ ·) l (tops q.2.1) → V q.1 l = 0 := by
    simp only [V, c, Bool.false_eq_true, if_false]; exact ⟨fun e o => val _ k e ▸ (h.2 q m).1 e o, (h.2 q m).2⟩
  refine ⟨V, fun n l => by simp only [V]; split_ifs; exacts [h.1 .., by simp [prime_val], by simp [prime_val], h.1 ..], List.forall_mem_append.2 ⟨fun q m => ?_, fun q m => old q (List.mem_append_right _ m) (few.spare.2 q m) (few.plain q m).2⟩⟩
  cases c : X.core.lacks q.1; · exact old q (List.mem_append_left _ (List.mem_filter.2 ⟨m, by simp [c]⟩)) c (plain q m)
  obtain ⟨a, y, rfl⟩ := List.mem_map.1 m
  obtain ⟨i, s, u, rfl⟩ : ∃ i s, (i < X.Z.layers ∧ s ∈ shapes X.Z i) ∧ X.among i s = a := by
    rcases List.mem_append.1 y with y | y
    · obtain ⟨i, a, y⟩ := List.mem_flatMap.1 y; obtain ⟨s, b, rfl⟩ := List.mem_map.1 y; exact ⟨i, s, ⟨List.mem_range.1 a, by simpa [words, near] using b⟩, rfl⟩
    obtain ⟨s, b, rfl⟩ := List.mem_map.1 y; rw [(Bf16.Whole.among_is ..).2.1, Core.keeps (by revert s; simp [lastShapes, Bf16.Whole.endShapes, lastingKeys])] at c; cases c
  simp only [Bf16.Whole.among_is] at c ⊢
  simp only [V, c, if_true, Bf16.Whole.plainest, near, Bool.false_eq_true, not_false_eq_true]
  by_cases two : s.1 = "numbers2"
  · have := h.2 _ (List.mem_append_left _ (List.mem_filter.2 ⟨List.mem_map_of_mem (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 u.1, List.mem_map_of_mem (f := X.among i) (a := ("numbers1", Nemotron.each [number, piece])) (by simp [words, shapes])⟩)),
      by simp [Bf16.Whole.among_is, Core.keeps, lastingKeys]⟩))
    obtain rfl : s = ("numbers2", Nemotron.each [number, piece]) := by replace u := u.2; clear * - u two few; revert s; simp +contextual [shapes, few.whole i]
    simpa [Bf16.Whole.among_is, Bf16.Whole.plainest, near, Bf16.Whole.plain, Nemotron.each, Model.is] using this
  simp only [two, if_false]
  by_cases src : s.1 = "sources"
  · obtain rfl : s = ("sources", Nemotron.each [X.Z.head, X.Z.source]) := by replace u := u.2; clear * - u src few; revert s; simp +contextual [shapes, few.whole i]
    refine ⟨fun e o => ?_, fun l n => if_neg fun y => n ?_⟩
    · have := o ⟨X.Z.heads - 1, 100⟩; simp [Bf16.Whole.plain, Nemotron.each, Model.is, Ix.top] at this ⊢; split_ifs <;> simp_all
    obtain _ | ⟨a, l⟩ := l; · simp at y
    obtain ⟨-, y, rfl⟩ := y; simpa [tops, Nemotron.each, Ix.top, Nemotron.Axis.limb] using y
  have one : s.1 ≠ "numbers1" := fun y => by rw [y, Core.keeps (by simp [lastingKeys])] at c; cases c
  have last : s.1 ≠ "last/numbers" := fun y => by rw [y, Core.keeps (by simp [lastingKeys])] at c; cases c
  have p (vs) : Bf16.Whole.plain s.1 vs = 0 := by unfold Bf16.Whole.plain; split <;> simp [*]
  simp [p, src]
/-- They have the format with any turns that the frame takes. -/
theorem blank_format (few : X.Total) (h : Lies (X.toWhole.blank ++ X.core.blank) W) {w} (F : X.toWhole.Format w) (same : ∀ i key, key ∉ movedKeys → w i key = W.weights i key) : X.Format w := by
  obtain ⟨V, D, rfl, -⟩ := F.2
  let U : World := fun n => if n.kind = .weight then V n else W n
  have l : Lies X.core.blank U := ⟨fun n l => by simp only [U]; split; exacts [D.1 .., h.1 ..], fun q m => by
    obtain ⟨a, b⟩ := few.plain q m
    have e : U q.1 = W q.1 := by simp only [U]; split; swap; rfl; generalize q.1 = n at *; obtain ⟨_, i, k⟩ := n; cases ‹_ = _›; exact same i k a
    rw [e, show q.2.2.val U = q.2.2.val W from funext fun e => q.2.2.val_congr e (b ▸ nofun)]; exact h.2 q (List.mem_append_right _ m)⟩
  obtain ⟨s, f⟩ := few.blank U l fun i hi key m => by
    obtain ⟨ixs, y⟩ : ∃ ixs, (key, ixs) ∈ shapes X.Z i := by revert key; simp [idleKeys, shapes, few.whole i]
    exact (same i key (by clear * - m; revert key; decide +kernel)).trans (Bf16.Whole.blank_zero (h.mono (List.subset_append_left ..))
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map_of_mem (List.mem_append_left _ y)⟩)) (by clear * - m; revert key; decide +kernel))
  obtain ⟨fill, k⟩ := ((F.2.fills (frame_reads _)).append f few.reads.2).world (D := X.onceData) fun q m a => by simpa [a.1] using Bf16.Whole.once_kind q m
  obtain ⟨D', k, u, -⟩ := k V D
  have e : (fill V).weights = V.weights := funext₂ fun i k => u ⟨.weight, i, k⟩ (nomatch ·.1)
  exact ⟨List.forall_mem_append.2 ⟨fun q m => F.1 q (Core.present_iff.1 m).1, s⟩, _, D', e, .all (List.forall_mem_cons.2 ⟨Core.kept_iff.2 (k.1 D' e).without, List.forall_mem_singleton.2 (k.2 e)⟩)⟩
end KL.Bf16.Mix.Whole
