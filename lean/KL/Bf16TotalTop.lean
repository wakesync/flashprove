-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Bf16TotalTop.lean: the exact function is total. -/
import KL.Bf16FillEnds
import KL.Bf16Top
namespace KL.Bf16.Whole
open Finset Function Spec Ends
open Model hiding early table tableKeys storeKeys honest Laid Format ok early_bits table_bits fills_laid verdict_lt total rules
section
variable (X : Whole) (S : Model) (w g : Tensors) (R : ℕ → ℕ → Request)
/-- The ordinary tables, for the ends S of a batch or of one run. -/
def early (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ := let r := R (l.getD 0 0) (l.getD 1 0); let t := l.getD 2 0
  if key = "safeguard/hits" then bit (carried (X.window w g (S.upTo g r t)) 19 + 2 ^ 100) else if key = "safeguard/answer" then bit (carried (X.lead w (S.upTo g r t) (S.nextAt (X.logits w) g r t)) 27 + 2 ^ 100)
  else S.common (X.logits w) g R 0 key i l
def table (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ :=
  if key = "safeguard/verdict" then bit (S.excessOf g (X.early S w g R) (l.getD 0 0) (l.getD 1 0) (l.getD 3 0) 100 100 0 + 2 ^ S.verdictBits) else X.early S w g R key i l
def tableKeys : List String := commonKeys ++ ["safeguard/hits", "safeguard/answer", "safeguard/verdict"]
def storeKeys : List String := ["noise#stored", "safeguard/steps"]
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
theorem long_keys : ∀ n ∈ X.late.longData.map (·.1), n.key ∈ ["powers", "words", "route/ones", "route/starts", "route/ends", "route/shares"] := by
  have old : ∀ n ∈ (longData X.Z X.B ++ [wordData 20 0 20, wordData 28 0 28, wordData 28 17 11, wordData 12 0 12]).map (·.1), n.key ∈ ["powers", "words", "route/ones", "route/starts", "route/ends", "route/shares"] := by
    simp [longData, Words.data, powers, wordData, stepData, onSteps, or_imp, forall_and, -Prod.exists, -Prod.forall]
  unfold late bodyLong; exact old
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
theorem ordered {Λ z} (A : Common S W R Λ z) : S.ordering.Hold W := fun e he => by
  unfold ordering; split_ifs with r; swap; exact ⟨nofun, nofun, nofun⟩
  have p := Nat.le_pow_clog one_lt_two S.lines; have := (A.lt (e S.card) (e S.slot) (e S.row)).2; have := (ranked_is r).2.2; have := A.ok.2.2.1.2.2.1; zify at p
  exact lay_fit (x := S.clear - 1 - S.nextAt Λ W.guard (R (e S.card) (e S.slot)) (e S.row) + 2 ^ Nat.clog 2 S.lines) (by simp [A.laid.1, commonKeys]; rfl) (by simp [(A.tokens (self_here he)).2.2.1]) (by rw [pow_succ]; omega)
theorem Laid.turns (l : X.Laid S W.weights W.guard R W) (A : Common S W R (X.logits W.weights) 0) (ok : X.ok) (F : X.Format W.weights) (k : S.rank = X.ends.rank ∧ S.clear = X.ends.clear ∧ S.vocabulary = X.ends.lines ∧ S.vocabulary = S.lines ∧ S.heats = 0) :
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
/-- Where the ceiling must be met, it is. -/
theorem tight {Λ z j c s t e} (A : Common S W R Λ z) (h : Here S c s t e) (g : S.first j + e (S.its j) = s) (cold : S.heats = 0 := by rfl) : let r := R c s; ((S.noise j).number 0 15).val W e = S.noised Λ W.guard r t (e S.word) ∧
    ((S.sign j 0).val W e = 0 ∧ S.closing.val W e = 0 ∨ S.best Λ W.guard r t = Λ (S.upTo W.guard r t) (S.nextAt Λ W.guard r t) + (S.ownNoise j + S.near j).val W e) := by
  have sc := A.score (A.gap cold) j c (e (S.its j)) t; have G := (A.gap cold c s t).imp_right (·.2 · (h.row ▸ (A.sizes h.ok).2.2.1))
  simp only [g] at sc
  simp [h.card, h.row, sc, A.noiseAt, g, A.closes h]
  simp only [farAt, Model.nearAt, Model.when, gapAt, if_neg (not_not.2 cold)] at G ⊢; split_ifs <;> omega
/-- The ordinary tables, beside any that give what the exact rules say. -/
theorem total_by (ok : X.ok) (flat : X.B.packed = false) {names : Nm → Prop} {In Out : World → World → Prop} {w g texts} (sh : X.ends.Shaped g) (apart : ∀ n, names n → ¬ Keyed (tableKeys ++ storeKeys) n)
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
  obtain ⟨M, unveil⟩ := A.asked (D := .plain _ _) ask O (fun _ _ => id) fun q c hc s hs => by
    obtain ⟨e, h⟩ := Model.here hc hs (Nat.mul_pos (by omega) hB.2.2.2.1)
    obtain ⟨U, V⟩ := rd h; rw [tx] at V
    simp only [honest, Nat.cast_sum]
    refine sum_congr rfl fun i m => ?_
    by_cases k : (request (texts.getD (X.ends.cards * s + c) ([], [])).1 (texts.getD (X.ends.cards * s + c) ([], [])).2).Valid X.ends.toTerms
    · have r : R c s = _ := if_pos k
      rw [(Marked.verdict ⟨⟨fine, A.data, hc, hs⟩, fun q => ⟨A.markRules q, A.patternRules q⟩⟩ V.toSpelt q (r ▸ k) (A.seen q c s 100) (l.verdict A q) (fun h => ⟨U.hit ex (vr q) V q h (A.markRules q), by simp [alarmAt]⟩)
        (U.answer ex (vr q) V q) (mem_range.1 m)).trans (X.flag_eq ..), r]; simp [-List.getD_eq_getElem?_getD]; exact @if_congr _ _ _ (_) (_) _ _ _ _ (if_pos k).to_iff.symm rfl rfl
    · rw [l.blank A q (if_neg k)]; simp only [k, if_false]; split <;> simp
  have K := l.turns A ok (rd (self_here ok_zero)).1.format ⟨rfl, rfl, rfl, rfl, rfl⟩
  have T (j) (m : j ∈ List.range X.ends.turns) := K.2 j (List.mem_range.1 m) M
  refine ⟨.all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨hot.1, List.forall_mem_cons.2 ⟨hot.2, List.forall_mem_map.2 fun j m e he =>
    at_iff.2 ⟨(T j m).1 e he, List.forall_mem_cons.2 ⟨A.bits _ _ _, List.forall_mem_singleton.2 (A.bits _ _ _)⟩⟩⟩⟩, ?_⟩), mo⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map]
  exact ⟨A.markRules q, A.patternRules q, vr q, unveil q, K.1, fun j m => (T j m).2 _ q⟩
theorem tags_apart : ∀ q ∈ allTags, q.1 = .cell ∧ q.2 ∉ tableKeys ++ storeKeys ∨ q.1 = .long ∧ q.2 ∉ ["powers", "words", "route/ones", "route/starts", "route/ends", "route/shares"] := by decide +kernel
/-- **The exact function is total.** -/
theorem total (ok : X.ok) (few : X.Z.sources < 2 ^ 100) (flat : X.B.packed = false) : X.late.Total X.honest X.more X.ends.toTerms (X.B.cards * X.B.slots) (2 ^ X.ends.flags) := by
  refine ⟨fun _ => id, fun w h => Format.once_fills h, fun w g texts F sh _ _ => ?_, X.verdict_lt _⟩
  have hB := ok.2.2.1
  refine (total_by ok flat (w := w) (In := Beside X.late.longData) (Out := fun _ L => X.exact.Hold L ∧ X.more.Hold L) sh (fun n a b => (tags_apart _ a).elim (·.2 b.2) fun c => by simp [b.1] at c) fun x y ν C =>
    (exact_fill ok few (hB.admits flat fun _ _ _ => false) F g x y ν C).mono (fun _ => id) fun L h W b D p q H => have z := h W b D p q H; ⟨z.1, says_of ok b z.2.1, ⟨z.2.1, z.2.2.1⟩, z.2.2.2⟩).mono ?_ fun L h W b D p q own a o =>
      have z := h W b b D p q own a o; ⟨z.1, fun _ _ => ⟨nofun, nofun, nofun⟩, z.2.1, z.2.2⟩
  rintro n (a | a); swap; · exact .inl a.1
  exact (tags_apart _ a).imp (·.1) (And.imp_right (mt (long_keys n)))
end KL.Bf16.Whole
