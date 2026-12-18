-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FarTotal.lean: the far function's total program is total, and its first program has tables for narrow batches. -/
import KL.FarFill
import KL.Bf16TotalTop
namespace KL.Far.Whole
open Finset Function Spec Ends Bf16
open Model hiding early table tableKeys storeKeys honest Laid Format ok early_bits table_bits fills_laid verdict_lt total rules blank turns picked told score noise sign near room planes
open Bf16.Whole (tableKeys storeKeys rowTags turnTags tight plainWord counted)
/-- A request on k chunks, with the logits and rows that its tables have. -/
structure Sight where
  (k : ℕ) (r : Request) (Λ : List ℕ → FlashProve.Row) (ρ : ℕ → ℕ → ℕ → ℚ)
section
variable (X : Whole) (w g : Tensors) (r : Sight)
abbrev alone : Model := X.lone X.B.parts
abbrev plainly (r : Request) : Sight := ⟨X.B.parts, r, X.logits w, fun t => X.seen w (X.alone.upTo g r t)⟩
/-- The ordinary tables of a request. -/
def early (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ := let t := l.getD 2 0; let S := X.lone r.k
  if key = "safeguard/hits" then bit (carried (X.windowOf g (r.ρ t)) 19 + 2 ^ 100) else if key = "safeguard/answer" then bit (carried (X.leadOf w (r.ρ t) (S.nextAt r.Λ g r.r t)) 27 + 2 ^ 100)
  else S.common r.Λ g (fun _ _ => r.r) 0 key i l
def table (key : String) (i : ℕ) (l : List ℕ) : ℕ → ℤ :=
  if key = "safeguard/verdict" then bit ((X.lone r.k).excessOf g (X.early w g r) 0 0 (l.getD 3 0) 100 100 0 + 2 ^ X.ends.verdictBits) else X.early w g r key i l
def ideal (key : String) (i : ℕ) (l : List ℕ) : ℤ := let x := if key ∈ tableKeys then X.table w g r key i l.tail (l.headD 0) else (X.lone r.k).store w r.Λ g (fun _ _ => r.r) key i l; if |x| ≤ 2 ^ 126 then x else 0
open Classical in
noncomputable def honest : Branch.Honest := ⟨X.Format, X.ends.Shaped, {}, fun w g text => let r := request text.1 text.2; ∑ b ∈ range X.ends.flags,
  if (if r.Valid X.ends.toTerms then X.Flag w g r b else 0 ≤ X.alone.excessOf g (X.early w g (X.plainly w g X.alone.blank)) 0 0 b 100 100 0) then 2 ^ b else 0⟩
variable (P : Plan) (R : ℕ → Sight)
/-- The tables of all requests, each row at its seat. -/
def strewn (key : String) (j : ℕ) (l : List ℕ) : ℤ := let d := if key ∈ storeKeys then 0 else 1; let c := l.getD d 0; let k := l.headD 0
  let at' (key : String) (first : List ℕ) (s t : ℕ) (more : List ℕ) := X.ideal w g (R (X.B.request P c s)) key 0 (first ++ 0 :: 0 :: (X.B.part P c s * X.B.rows + t) :: more)
  let u := j * X.piece + l.getD (d + 1) 0
  if key = "safeguard/words" then X.ideal w g (R 0) key 0 l else if key = "pads" then at' "score" [if k < 12 then 24 + k else 39] (l.getD 2 0) (l.getD 3 0) []
  else if key = "score" then at' key [if k < 24 then k else if k < 27 then k + 12 else k + 13] (u / X.B.rows) (u % X.B.rows) []
  else if key ∈ ["noise", "noise#stored"] then at' key (l.take d) (u / X.B.rows) (u % X.B.rows) (l.drop (d + 2)) else at' key (l.take d) (l.getD (d + 1) 0) (l.getD (d + 2) 0) (l.drop (d + 3))
/-- The request's own view, with its ideal tables. -/
def sight (W : World) (f : ℕ) : World := fun n l => if n.kind = .cell ∧ n.key ∈ tableKeys ++ storeKeys then X.ideal W.weights W.guard r n.key n.layer l else X.view W f n l
theorem early_bits (key i l n) : Bits (X.early w g r key i l) n := by unfold early; dsimp only; split_ifs; exacts [bit_bits _ _, bit_bits _ _, common_bits _ _ _ _ _ _ _ _ _]
theorem table_bits (key i l n) : Bits (X.table w g r key i l) n := by unfold table; split_ifs; exacts [bit_bits _ _, early_bits _ _ _ _ _ _ _ _]
theorem ideal_le (key i l) : |X.ideal w g r key i l| ≤ 2 ^ 126 := by unfold ideal; dsimp only; split_ifs <;> first | assumption | simp
theorem strewn_le (key i l) : |X.strewn w g P R key i l| ≤ 2 ^ 126 := by unfold strewn; dsimp only; split_ifs <;> exact ideal_le ..
theorem ideal_table {key} (h : key ∈ tableKeys) (i k l) : X.ideal w g r key i (k :: l) = X.table w g r key i l k := by
  rw [ideal]; simp only [if_pos h]; exact if_pos (AllBits.small (b := fun l => X.table w g r key i l) (fun l => X.table_bits w g r key i l) ..)
theorem ideal_at {key} (h : key ≠ "safeguard/words") (i x y t l) : (key ∈ tableKeys → ∀ p, X.ideal w g r key i (p :: x :: y :: t :: l) = X.ideal w g r key 0 (p :: 0 :: 0 :: t :: l)) ∧
    (key ∈ storeKeys → X.ideal w g r key i (x :: y :: t :: l) = X.ideal w g r key 0 (0 :: 0 :: t :: l)) :=
  ⟨fun m p => by simp [ideal, m, table, early, Model.common, h], fun m => by simp [ideal, (show ∀ k ∈ storeKeys, k ∉ tableKeys by decide) key m, store, bentAt]⟩
theorem verdict_lt (text) : X.honest.verdict w g text < 2 ^ X.ends.flags := by
  classical
  simp only [honest]; refine (sum_le_sum (g := (2 ^ ·)) fun b _ => by split_ifs <;> simp).trans_lt ?_
  rw [Nat.geomSum_eq le_rfl]; have := Nat.two_pow_pos X.ends.flags; omega
end
variable {X : Whole} {W V : World} {R : ℕ → Sight} {Q Q' : World → Prop} {P : Plan} {f k : ℕ}
section
variable {S : Model} {V : World} {r : Request} {Λ} {e : Env} (C : Common S V (fun _ _ => r) Λ 0)
include C
theorem earlier (q : S.question ≠ 0) (he : Ok e) : (lay S.earlier (Nat.clog 2 S.lines + 1) (.num (S.clear - 1) - S.next + Model.power (Nat.clog 2 S.lines))).At V e := by
  have y := (C.lt 0 0 (e S.row)).2; have k := Nat.le_pow_clog one_lt_two S.lines; have := (C.ok.2.2.2.2.2.2 q).1; have := C.ok.2.2.1.2.2.1
  zify at k
  exact lay_fit (x := S.clear - 1 - S.nextAt Λ V.guard r (e S.row) + 2 ^ Nat.clog 2 S.lines) (by simp [C.laid.1, commonKeys, Model.common, shared]) (by simp [(C.tokens (self_here he)).2.2.1]) (by rw [pow_succ]; omega)
/-- Where the answer's bit is right, so are the rules on ties. -/
theorem ties (all : S.vocabulary = S.lines) (b : S.question ≠ 0 → ∀ e, Ok e → let t := e S.row; let L := Λ (S.upTo V.guard r t); (S.beaten 40 100).val V e = if L S.clear < S.rank L (S.nextAt Λ V.guard r t) then 1 else 0) :
    (S.tieRules S.ranked).Hold V ∧ ∀ e, Ok e → (S.noiseValue 0 - if S.ranked then S.ownNoise 0 + S.closing * (1 - S.beaten 40 100) * S.under else S.ownNoise 0).val V e = (S.noiseValue 0 - S.there * S.ownNoise 0).val V e -
      Model.when ((S.ranked ∧ e S.word < S.clear) ∧ e S.row = r.length + S.question - 1 ∧ S.nextAt Λ V.guard r (e S.row) = S.clear) := by
  have there {e} (he : Ok e) : S.there.val V e = 1 := by have := (C.sizes he).2.2.2.1; simp [exists_at C.data this, all, this]
  unfold tieRules; dsimp only; split_ifs with z; swap; · exact ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, fun e he => by rw [Ex.val_sub, Ex.val_sub, Ex.val_mul, there he]; simp [z]⟩
  obtain ⟨-, q, c⟩ := ranked_is z
  have k {e} (he : Ok e) : (S.closing * (1 - S.beaten 40 100)).val V e = Model.when (e S.row = r.length + S.question - 1 ∧ S.nextAt Λ V.guard r (e S.row) = S.clear) := by
    rw [Ex.val_mul, C.closes (self_here he), Ex.val_sub, b q e he]; by_cases k : e S.row = r.length + S.question - 1; swap; · simp [k]
    have y := (S.answer_rank c (Λ (S.upTo V.guard r (e S.row)))).1; rw [← show S.nextAt _ _ _ _ = _ from if_pos ⟨q, k⟩] at y
    simp only [← y, Model.when, ← not_le, ite_not, and_iff_right k, if_pos (And.intro q k)]; split_ifs <;> rfl
  refine ⟨fun e he => all_at.2 (List.forall_mem_cons.2 ⟨earlier C q he, List.forall_mem_singleton.2 ⟨List.forall_mem_singleton.2 (zero_dvd ?_), nofun, nofun⟩⟩), fun e he => ?_⟩
  · rw [Ex.val_mul, k he]; simp +contextual [(C.tokens (self_here he)).2.2.1]
  rw [Ex.val_sub, Ex.val_sub, Ex.val_add, Ex.val_mul _ S.under, k he, Ex.val_mul, there he, Model.under_val C.ok (C.sizes he).2.2.2.1]; simp only [z, Model.when, true_and, ite_zero_mul_ite_zero, mul_one, one_mul, sub_sub, and_comm]
end
theorem Run.sooner {r Λ c s t} (U : Run X P W V f k) (C : Common (X.lone k) V (fun _ _ => r) Λ 0) (h : c < X.B.cards ∧ s < X.B.slots ∧ t < X.B.rows) (p : X.B.request P c s = f) :
    X.Sooner W c s t ((X.lone k).nextAt Λ V.guard r (X.B.part P c s * X.B.rows + t)) := fun z => by
  obtain ⟨y0, y1, y2, y3⟩ := U.row h p
  obtain ⟨e, g⟩ := Model.here (S := X.lone k) one_pos one_pos (y0.trans_eq sizes.2.2.2.symm)
  have := Model.earlier_val U.fine.2.2.1.2.2.2.1 (ranked_is z).2.2 (C.lt 0 0 _).2 (C.tokens g).2.2.1 (earlier C (ranked_is z).2.1 g.ok)
  simp only [Model.bits_eq, vals_cons, vals_nil, Ix.val_one, g.row, U.tables "safeguard/earlier" (by simp [rowTables]) _ _ _ _ _ y0, ← y1, ← y2, ← y3] at this; exact this
theorem Run.named' {r Λ} (U : Run X P W V f k) (C : Common (X.lone k) V (fun _ _ => r) Λ 0) (h : ((X.lone k).tieRules X.ends.ranked).Hold V) {e} (he : Ok e) (p : X.B.request P (e X.S.card) (e X.S.slot) = f) : X.namedRule.At W e :=
  let ⟨x, o⟩ := U.drop he p; (U.named x e o).1 (all_at.2 (List.forall_mem_cons.2 ⟨C.named x o.ok, List.forall_mem_singleton.2 (h x o.ok)⟩))
def keptKeys : List String := "pads" :: tableKeys ++ storeKeys
theorem long_keys : ∀ n ∈ X.late.longData.map (·.1), n.key ∈ ["powers", "words", "route/ones", "route/starts", "route/ends", "route/shares", "pairs/hi", "pairs/more"] := by
  simp [late, bodyLong, Far.longData, Bf16.longData, Words.data, powers, wordData, stepData, onSteps, or_imp, forall_and, -Prod.exists, -Prod.forall]
theorem Run.sighted (U : Run X P W (X.view W f) f k) (l : ∀ key ∈ keptKeys, ∀ i x, W (Model.cell key i) x = X.strewn W.weights W.guard P R key i x) : Run X P W (X.sight (R f) W f) f k := by
  have off {n : Nm} (h : n.kind ≠ .cell) : X.sight (R f) W f n = X.view W f n := funext fun _ => if_neg (h ·.1)
  have seat {t} (ht : t < k * X.B.rows) : X.B.request P (X.cardAt f t) (X.slotAt f t) = f ∧ X.B.part P (X.cardAt f t) (X.slotAt f t) * X.B.rows + t % X.B.rows = t := by
    obtain ⟨-, -, a, b⟩ := U.seat ht; exact ⟨a, by rw [b, Nat.div_add_mod']⟩
  refine ⟨U.toLaid, ⟨⟨fun n x => ?_, fun q m => by rw [off (by clear * - m; revert q; simp [Model.data, show (X.lone k).crossing = [] from crossing_nil, or_imp, forall_and, -Prod.forall])]; exact U.based.data q m⟩, fun i key x => by rw [off (by simp), off (by simp)]; exact U.fixed .., fun key m i x y t z ht => ?_, fun x y t z ht => ?_, fun z => ?_,
    fun x y t ht i hi => ?_, fun x y t v ht => ?_, by rw [off (by simp)]; exact U.own.1, fun key h => (off (by simp)).trans (U.own.2 key h)⟩, U.room, U.run⟩
  · unfold sight; split_ifs; exacts [by have := X.ideal_le W.weights W.guard (R f) n.key n.layer x; rw [prime_val]; omega, U.based.1 ..]
  · by_cases c : key ∈ tableKeys; swap
    · rw [← U.tables key m i x y t z ht]; funext p; exact if_neg fun g => (show ∀ k ∈ rowTables, k ∉ tableKeys → k ∉ tableKeys ++ storeKeys by decide) key m c g.2
    have n : key ∉ storeKeys ∧ key ≠ "safeguard/words" ∧ key ≠ "pads" ∧ key ≠ "score" ∧ key ∉ ["noise", "noise#stored"] ∧ key ∈ keptKeys := by clear * - m c; revert key; decide
    funext p; simp only [Model.planes, sight, List.mem_append, c, true_or, and_self, if_true, l key n.2.2.2.2.2, strewn, n, if_false, (X.ideal_at _ _ _ n.2.1 ..).1 c]; simp [seat ht]
  · rw [l _ (by decide), sight, if_pos ⟨rfl, by decide⟩, (X.ideal_at _ _ _ (by simp) ..).2 (by decide)]; simp [strewn, storeKeys, seat ht]
  · funext p; rw [Model.planes, Model.planes, l _ (by decide), sight, if_pos ⟨rfl, by decide⟩]; simp [strewn, ideal, table, early, Model.common, tableKeys, commonKeys]
  · have p := U.place ht
    rw [Model.planes, sight, if_pos ⟨rfl, by decide⟩, (X.ideal_at _ _ _ (by simp) ..).1 (by decide), scored]
    simp only [Model.planes, l "score" (by decide), l "pads" (by decide)]
    split_ifs <;> simp [strewn, storeKeys, Nat.div_add_mod', p, seat ht] <;> congr 2 <;> split_ifs <;> omega
  · have p := U.place ht
    refine ⟨funext fun q => ?_, ?_⟩
    · rw [Model.planes, Model.planes, l _ (by decide), sight, if_pos ⟨rfl, by decide⟩, (X.ideal_at _ _ _ (by simp) ..).1 (by decide)]; simp [strewn, storeKeys, Nat.div_add_mod', p, seat ht]
    · rw [l _ (by decide), sight, if_pos ⟨rfl, by decide⟩, (X.ideal_at _ _ _ (by simp) ..).2 (by decide)]; simp [strewn, storeKeys, Nat.div_add_mod', p, seat ht]
theorem strewn_bits (l : ∀ key ∈ keptKeys, ∀ i x, W (Model.cell key i) x = X.strewn W.weights W.guard P R key i x) {key} (m : key ∈ ["score", "noise", "pads"]) (i x n) : Bits (Model.planes W (Model.cell key i) x) n := fun p _ => by
  have b (r key i k l) (h : key ∈ tableKeys) : X.ideal W.weights W.guard r key i (k :: l) = 0 ∨ X.ideal W.weights W.guard r key i (k :: l) = 1 := X.ideal_table _ _ _ h .. ▸ X.table_bits _ _ _ _ _ _ _ k k.lt_succ_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl <;> rw [Model.planes, l _ (by decide)] <;> exact b _ _ _ _ _ (by decide)
theorem Laid.unheld (A : Laid X P W) {holder key a e} (N : ∀ i, W ⟨.own, 0, holder⟩ [i] = 0) : (X.totals holder key a).val W e = 0 := by simp [totals, held, N]
abbrev tokensAt (X : Whole) (g : Tensors) (texts : List (List ℕ × List ℕ)) (c s t : ℕ) : ℕ := X.alone.tokenAt g (X.alone.served (texts.getD (X.holder (X.B.request default c s)) ([], []))) (X.B.part default c s * X.B.rows + t)
set_option maxHeartbeats 800000 in
/-- The ends' tables, beside any filling of the exact rules. -/
theorem total_by (ok : X.ok) (flat : X.packed = false) {H : Tensors → Prop} {names : Nm → Prop} {In Out : World → World → Prop} {w g texts} (sh : X.ends.Shaped g) (few : List.length texts ≤ X.requests) (apart : ∀ n, names n → ¬ Keyed keptKeys n)
    (fill : let x := X.tokensAt g texts; ∀ y ν C, Fill names fun L => ∀ W, In W L → Based (X.data ++ X.layout default) W → W.weights = w → W.guard = g → Rowed X default W x y ν C →
      (∀ {c s t e}, Model.Here X.S c s t e → Fed X default W L ∧ Read X W L c s (x c s) (y c s) fun t => X.seen W.weights (X.textAt default x c s t)) ∧ X.Says W L ∧ Out W L ∧ (X.question ≠ 0 → (Rules.all X.signRules).Hold W)) :
    Fill (fun n => names n ∨ Keyed keptKeys n) fun L => ∀ W, In W L → Beside X.late.longData W L → Based X.late.data W → W.weights = w → W.guard = g → ∀ own, X.late.Asks { X.honest with Valid := H } X.ends.toTerms X.requests w g texts own →
      Spec.Owns X.ends.toTerms W own → X.late.rules.Hold W ∧ Out W L := by
  let R f := X.alone.served (texts.getD (X.holder f) ([], [])); let Λ := X.logits w
  let r c s := R (X.B.request default c s); let u c s t := X.B.part default c s * X.B.rows + t
  refine ((fill (fun c s t => X.alone.nextAt Λ g (r c s) (u c s t)) (fun c s t => X.alone.noised Λ g (r c s) (u c s t)) fun c s t => X.alone.best Λ g (r c s) (u c s t)).and
    (fills_keys keptKeys (X.strewn w g default fun f => X.plainly w g (R f))).fill apart).mono (fun _ => id) ?_
  rintro L ⟨E, l⟩ W b' b D rfl rfl own ask O
  simp only [fun key i => b.same (Model.cell key i) (by simp)] at l
  replace l key m i x := l key m i x (X.strewn_le ..)
  have same : X.alone.toTerms = X.ends.toTerms := by
    have : 32 * (X.B.parts * X.B.spans) = X.ends.rows := sizes.2.2.2.trans ok.2.2.2.1.1
    simp only [this]
  have v0 : 0 < X.S.vocabulary := let ⟨⟨_, _, _, _, _, a, _⟩, _, ⟨b, c, _⟩, _⟩ := ok.1; Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a b) c) (by omega)
  -- each slot lies in a run
  have A := (ok.fixed flat ok.1.1.2.2.1 D).1.toLaid
  have run' {n} (lt : n < X.requests) : let f := n * X.B.parts; let V := X.sight (X.plainly W.weights W.guard (R f)) W f
      (X.holder f < X.requests ∧ X.holder f = n) ∧ Run X default W V f X.B.parts ∧ X.B.Holds default f (X.B.parts * X.B.rows) ∧ Common X.alone V (fun _ _ => R f) Λ 0 ∧ (V.weights = W.weights ∧ V.guard = W.guard) ∧
      ∀ key ∈ tableKeys, ∀ i x, Model.planes V (Model.cell key i) x = X.table W.weights W.guard (X.plainly W.weights W.guard (R f)) key i x := by
    intro f V
    obtain ⟨U, o, all⟩ := ok.fixed flat lt D
    replace U := U.sighted l
    have g : V.weights = W.weights ∧ V.guard = W.guard := ⟨funext₃ fun i key l => (U.fixed i key l).1, funext₃ fun i key l => (U.fixed i key l).2⟩
    have tab key (m : key ∈ tableKeys) i x : Model.planes V (Model.cell key i) x = X.table W.weights W.guard (X.plainly W.weights W.guard (R f)) key i x := funext fun p => (if_pos ⟨rfl, List.mem_append_left _ m⟩).trans (X.ideal_table _ _ _ m ..)
    refine ⟨⟨o.symm ▸ lt, o⟩, U, all, ⟨U.fine, v0, g.2 ▸ sh, U.based, ⟨fun key m i x => ?_, fun key m i x h => ?_⟩, fun _ _ => by simp only [R, served]; split_ifs with k; exacts [.inl k, .inr rfl]⟩, g, tab⟩
    · have := (show ∀ k ∈ commonKeys, k ≠ "safeguard/verdict" ∧ k ≠ "safeguard/hits" ∧ k ≠ "safeguard/answer" by decide) key m
      simp only [tab key (List.mem_append_left _ m), table, early, this, if_false, g.2]; rfl
    · have := (show ∀ k ∈ storeKeys, k ∉ tableKeys by decide) key m
      rw [g.1, g.2] at h ⊢; exact (if_pos ⟨rfl, List.mem_append_right _ m⟩).trans (by rw [ideal]; simp only [if_neg this]; exact if_pos h)
  have run {c s} (hc : c < X.B.cards) (hs : s < X.B.slots) := by
    have lt : X.holder (X.B.request default c s) < X.requests := by simpa using (A.chunk ((ok_zero.update (v := X.S.card) (Nat.le_sub_one_of_lt hc)).update (v := X.S.slot) (Nat.le_sub_one_of_lt hs))).1
    have e : X.holder (X.B.request default c s) * X.B.parts = X.B.request default c s := by simp only [holder, Seats.request, Seats.owner, show X.B.packed = false from flat, flat, Bool.false_eq_true, if_false, Nat.mul_div_cancel _ A.seats.2.2.2.2.1]
    have := run' lt; simp only [e] at this; exact this
  have up {R' Q : Rules} (h : ∀ {V f r}, Run X default W V f X.B.parts → Common X.alone V (fun _ _ => r) Λ 0 → V.guard = W.guard → (∀ key ∈ tableKeys, ∀ i x, Model.planes V (Model.cell key i) x = X.table W.weights W.guard (X.plainly W.weights W.guard r) key i x) →
      Twin X W V f X.B.parts R' Q ∧ R'.Hold V) : Q.Hold W := fun e he => by
    obtain ⟨-, U, -, C, g, tab⟩ := run (A.spot he 0).1 (A.spot he 0).2.1
    obtain ⟨x, o⟩ := U.drop he rfl
    exact ((h U C g.2 tab).1 x e o).1 ((h U C g.2 tab).2 x o.ok)
  have verdict (q : X.question ≠ 0) {V f r} (U : Run X default W V f X.B.parts) (C : Common X.alone V (fun _ _ => r) Λ 0) (g : V.guard = W.guard) (tab : ∀ key ∈ tableKeys, ∀ i x, Model.planes V (Model.cell key i) x = X.table W.weights W.guard (X.plainly W.weights W.guard r) key i x) :
      (lay (X.alone.rowCell "safeguard/verdict" 40 [.on [X.alone.flag]]) (X.alone.verdictBits + 1) (X.alone.excess 100 100 0 + Model.power X.alone.verdictBits)).Hold V := fun e he => by
    have := abs_lt.1 (excess_le (c := 0) (s := 0) (b := e X.alone.flag) C.ok q C.shaped (X.early_bits W.weights W.guard (X.plainly W.weights W.guard r)) 100 100 0); have := two_pow_le C.ok.2.2.2.2.2.1.2.2.2.1
    have c : e X.alone.card = 0 := Nat.le_zero.1 (he _); have s : e X.alone.slot = 0 := Nat.le_zero.1 (he _)
    exact lay_fit (x := X.alone.excessOf V.guard (X.early W.weights W.guard (X.plainly W.weights W.guard r)) 0 0 (e X.alone.flag) 100 100 0 + 2 ^ X.alone.verdictBits) (by simp [tab, tableKeys, table, g])
      (by simp [C.excess_val q he fun _ _ _ _ => rfl, excessOf, watchedAt, Model.endedOf, tab, tableKeys, commonKeys, table, c, s]) (by rw [pow_succ _ X.alone.verdictBits]; omega)
  have tx {c s} (hc : c < X.B.cards) (hs : s < X.B.slots) {t} (ht : t < X.B.rows) : X.textAt default (fun c s t => X.alone.tokenAt W.guard (r c s) (u c s t)) c s t = X.alone.upTo W.guard (r c s) (u c s t) := by
    obtain ⟨-, U, -⟩ := run hc hs
    refine List.map_congr_left fun v m => ?_
    obtain ⟨-, -, a, p⟩ := U.seat (show v < X.B.parts * X.B.rows by have := (U.row ⟨hc, hs, ht⟩ rfl).1; have := List.mem_range.1 m; omega)
    simp only [r, u, a, p, Nat.div_add_mod']
  have here {c s t e} (h : Here X.S c s t e) : c < X.B.cards ∧ s < X.B.slots ∧ t < X.B.rows := ⟨h.card ▸ (A.spot h.ok 0).1, h.slot ▸ (A.spot h.ok 0).2.1, h.row ▸ (A.spot h.ok 0).2.2⟩
  have hot := And.intro (up fun U C _ _ => ⟨U.hots.1, fun e he => (C.tokens (self_here he)).1.1⟩) (up fun U C _ _ => ⟨U.hots.2, fun e he => (C.tokens (self_here he)).2.1⟩)
  have inTurn {j e} (hj : j < X.turns) (he : Ok e) : let s := (j * X.piece + e X.line) / X.B.rows; let f := X.B.request default (e X.S.card) s; ∃ x, X.Turn f X.B.parts j x e ∧
      x X.alone.row = u (e X.S.card) s ((j * X.piece + e X.line) % X.B.rows) ∧ Here X.alone 0 0 (x X.alone.row) x ∧ X.alone.first 0 + x (X.alone.its 0) = 0 := by
    intro s f
    obtain ⟨hs, ht, -⟩ := A.inPiece he hj
    obtain ⟨-, U, -⟩ := run (A.spot he 0).1 hs
    obtain ⟨x, o⟩ := U.dropTurn hj he rfl
    obtain ⟨g, -⟩ := U.moved hj o; obtain ⟨-, -, -, p⟩ := U.seat (U.lt o.ok 40)
    have a := g.slot; have c := g.row; simp only [update_self, Nemotron.update_other (u := X.S.slot) (v := X.S.row) (by simp)] at a c
    have z := o.ok (X.alone.its 0)
    exact ⟨x, o, (Nat.div_add_mod' ..).symm.trans (congrArg₂ (· * X.B.rows + ·) (p.symm.trans (congrArg₂ _ o.card.symm a.symm)) c.symm), ⟨o.ok, Nat.le_zero.1 (o.ok _), Nat.le_zero.1 (o.ok _), rfl⟩, by simp only [lone_turn] at z ⊢; omega⟩
  have rowed : Rowed X default W (fun c s t => X.alone.tokenAt W.guard (r c s) (u c s t)) (fun c s t => X.alone.nextAt Λ W.guard (r c s) (u c s t)) (fun c s t => X.alone.noised Λ W.guard (r c s) (u c s t)) fun c s t => X.alone.best Λ W.guard (r c s) (u c s t) := by
    refine ⟨⟨hot, fun {c s t e} h => ?_⟩, ⟨fun j hj c s t e he h => ?_, fun h => ?_, fun q => ?_⟩, fun h v m => let ⟨_, U, all, _⟩ := run (here h).1 (here h).2.1; all v (by have := (U.row (here h) rfl).1; omega)⟩
    · obtain ⟨-, U, -, C, g, -⟩ := run (here h).1 (here h).2.1
      obtain ⟨x, o⟩ := U.drop h.ok (by rw [h.card, h.slot])
      obtain ⟨a, b', c'⟩ := o.at0; obtain ⟨-, -, -, p⟩ := U.seat (U.lt o.ok 40)
      have : x X.alone.row = u c s t := by simp only [u]; rw [← h.card, ← h.slot, ← h.row, a, b', c', p, Nat.div_add_mod']
      rw [← U.spelt.1 x e o, ← U.spelt.2 x e o, ← this, ← g.2]; exact ⟨(C.tokens (self_here o.ok)).1.2.1, (C.tokens (self_here o.ok)).2.2.1⟩
    · obtain ⟨x, o, p, g, z⟩ := inTurn hj he
      have a := h.card; have b' := h.slot; have c' := h.row
      simp only [update_self, Nemotron.update_other (u := X.S.slot) (v := X.S.row) (by simp), Nemotron.update_other (u := X.S.card) (v := X.S.row) (by simp), Nemotron.update_other (u := X.S.card) (v := X.S.slot) (by simp)] at a b' c'
      subst a b' c'
      obtain ⟨-, U, -, C, k, -⟩ := run (here h).1 (here h).2.1
      obtain ⟨⟨s1, -, s3, -⟩, s5, s6, -⟩ := U.scores o
      have cl : X.alone.closing.val _ x = X.S.closing.val W (X.moved j e) := U.closing x _ (U.moved hj o).2
      have := tight C g z
      rw [tx (here h).1 (here h).2.1 (here h).2.2, Cell.val_number, ← s6, ← s5 0 (by omega), ← cl, Ex.val_add, ← s1, ← s3, ← p, o.still X.S.word (by simp [Still]), ← k.2]; exact this
    · obtain ⟨-, -, -, C, k, -⟩ := run (here h).1 (here h).2.1; have n := C.noised 0 0; rw [k.2] at n
      rw [tx (here h).1 (here h).2.1 (here h).2.2]; exact ⟨n _, fun _ => le_largest _, _, (first_spec ..).1 v0, rfl⟩
    · obtain ⟨-, U, -, C, g, -⟩ := run A.seats.1 A.seats.2.2.1
      refine ⟨fun i hi d hd => by simpa [g, U.words] using Model.word_bits U.based.1 (C.markRules q) (i := i) (d := d) hi (hd.trans_eq (Nat.sub_add_cancel ok.width.1).symm),
        g.2 ▸ bar_le U.fine q U.based.1 (C.markRules q), fun {c s t e} h => ?_⟩
      obtain ⟨-, U, -, C, g, tab⟩ := run (here h).1 (here h).2.1
      obtain ⟨y0, y1, y2, y3⟩ := U.row (here h) rfl
      have k (key m) := U.tables key m 0 0 0 _ [] y0
      rw [tx (here h).1 (here h).2.1 (here h).2.2]; rw [← y1, ← y2, ← y3] at k
      rw [← k _ (by simp [rowTables]), ← k _ (by simp [rowTables]), tab _ (by decide), tab _ (by decide)]; exact ⟨rfl, rfl, g.2 ▸ U.sooner C (here h) rfl⟩
  obtain ⟨rd, ex, mo, signs⟩ := E W b' A.data rfl rfl rowed
  have exact {key} (m : key ∈ X.ends.keys) (l) (h : |own key l| ≤ 1) : W ⟨.own, 0, key⟩ l = own key l := eq_of_small (O key m l) (D.1 ..) (h.trans (by norm_num))
  have num : "number" ∈ X.ends.keys := by unfold Terms.keys; split <;> simp
  have client : (∀ i, W ⟨.own, 0, "number"⟩ [i] = 0) ∨ ∃ n < X.requests, (∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = n then 1 else 0) ∧ let r := request (texts.getD n ([], [])).1 (texts.getD n ([], [])).2
      (r.Valid X.ends.toTerms ∧ r.Scored X.ends.vocabulary Λ) ∧ own = r.own X.ends.toTerms n := by
    rcases ask with rfl | ⟨n, text, m, cl, rfl⟩ | ⟨n, -, rfl⟩
    exacts [.inl fun _ => exact num _ (by simp), .inr ⟨n, (List.getElem?_eq_some_iff.1 m).1.trans_le few, fun i => (exact num _ (by simp only [Request.own, if_true]; split_ifs <;> simp)).trans (by simp [Request.own]),
      by rw [List.getD_eq_getElem?_getD, Option.mem_def.1 m]; exact ⟨⟨cl.1.more (min_le_left ..), cl.2⟩, rfl⟩⟩, .inl fun _ => (exact num _ (by simp [unveilOwn])).trans (by simp [unveilOwn])]
  have beat {V f} (U : Run X default W V f X.B.parts) (q : X.question ≠ 0) {t} (ht : t < X.alone.rows) (c s) : let L := Λ (X.alone.upTo V.guard (R f) t)
      Model.planes V (Model.cell "safeguard/answer") [c, s, t] 100 = if L X.ends.clear < X.alone.rank L (X.alone.nextAt Λ V.guard (R f) t) then 1 else 0 := by
    obtain ⟨⟨c0, s0, t0⟩, -, a, p⟩ := U.seat (ht.trans_eq sizes.2.2.2)
    obtain ⟨x, h⟩ := Model.here (S := X.S) c0 s0 t0
    rw [U.tables _ (by simp [rowTables]) _ _ _ _ _ (ht.trans_eq sizes.2.2.2), show V.guard = W.guard from funext₃ fun i key l => (U.fixed i key l).2, (rd h).1.answer (rd h).2 h ex (signs q) q ((rowed.guard q).2.2 h).2.2, tx c0 s0 t0]
    simp only [r, u, a, p, Nat.div_add_mod']; rfl
  have tied {V f} (U : Run X default W V f X.B.parts) (C : Common X.alone V (fun _ _ => R f) Λ 0) := ties C rfl fun q e he => by simpa using beat U q (C.sizes he).2.2.1 _ _
  have scoring {V f} (U : Run X default W V f X.B.parts) (C : Common X.alone V (fun _ _ => R f) Λ 0) := C.ranking (j := 0) (D := X.alone.noiseValue 0 - X.tied X.B.parts) (fun c hc s => by
      rcases client with N | ⟨n, -, N, v, rfl⟩; · exact .inl (by rw [U.own.1, N]; simp)
      by_cases z : X.alone.cards * s + c = 0 ∧ X.holder f = n; swap
      · refine .inl ?_; rw [U.own.1, N, List.headD_cons, ← ite_and, if_neg z]; exact dvd_zero _
      simp only [R, z, served, if_pos (same ▸ v.1)]
      refine .inr ⟨⟨same ▸ v.1, v.2⟩, fun key m l => show prime ∣ _ - Request.own _ _ _ _ _ from ?_⟩
      by_cases g : key = "number"
      · subst g; rw [U.own.1, N, if_pos z.2]; simp [Request.own]
      · rw [U.own.2 _ g]; simpa [Request.own, g] using O key (same ▸ m) l) (lone_turn.1 ▸ one_pos) (tied U C).2
  have of {V l l' e e'} (h : List.map (Ex.val V · e) l = List.map (Ex.val W · e') l') (g : ∀ a ∈ l, prime ∣ a.val V e) : ∀ a ∈ l', prime ∣ a.val W e' :=
    (List.forall_mem_map (P := (prime ∣ ·))).1 (h ▸ List.forall_mem_map.2 g)
  have turn (j) (m : j ∈ List.range X.turns) : (X.turnRules j).Hold W ∧ (X.question ≠ 0 → (X.turnGuard j).Hold W) := by
    have hj := List.mem_range.1 m
    refine ⟨fun e he => ?_, fun q e he => ?_⟩ <;> obtain ⟨x, o, -⟩ := inTurn hj he <;> obtain ⟨-, U, -, C, -⟩ := run (A.spot he 0).1 (A.inPiece he hj).1
    exacts [at_iff.2 ⟨of (U.turn hj o).1 fun a m => (scoring U C).1 x o.ok a ((List.mem_append.1 m).elim List.mem_of_mem_take List.mem_of_mem_drop),
      List.forall_mem_cons.2 ⟨strewn_bits l (by simp) _ _ _, List.forall_mem_singleton.2 (strewn_bits l (by simp) _ _ _)⟩⟩, ⟨of (U.turn hj o).2 ((scoring U C).2 100 q x o.ok).zero, nofun, nofun⟩]
  have totals : X.totalRules.Hold W := fun e he => at_iff.2 ⟨by
    rcases client with N | ⟨n, lt, N, -⟩; · simp [totalRules, A.unheld N]
    obtain ⟨⟨-, o⟩, U, -, C, -⟩ := run' lt
    exact of (U.shares (o.symm ▸ N) he).symm (List.forall_mem_cons.2 ⟨(scoring U C).1 e he _ (List.mem_of_getElem? (i := 3) rfl), List.forall_mem_singleton.2 ((scoring U C).1 e he _ (List.mem_of_getElem? (i := 4) rfl))⟩),
    List.forall_mem_singleton.2 (strewn_bits l (by simp) _ _ _)⟩
  refine ⟨.all (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨hot.1, List.forall_mem_cons.2 ⟨hot.2, List.forall_mem_cons.2 ⟨totals, List.forall_mem_map.2 (turn · · |>.1)⟩⟩⟩, ?_⟩), mo⟩
  split_ifs with q; · nofun
  simp only [List.forall_mem_cons, List.forall_mem_map]
  refine ⟨up fun U C _ _ => ⟨U.markRules, C.markRules q⟩, up fun U C _ _ => ⟨U.patternRules, C.patternRules q⟩, up fun U C g tab => ⟨U.verdict q, verdict q U C g tab⟩, fun e he => let ⟨_, U, _, C, _⟩ := run (A.spot he 0).1 (A.spot he 0).2.1; U.named' C (tied U C).1 he rfl, signs q,
    fun e he => at_iff.2 ⟨?_, nofun⟩, (turn · · |>.2 q)⟩
  have rdr : "reveal" ∈ X.ends.keys ∧ "verdict" ∈ X.ends.keys := by simp [Terms.keys, show X.ends.question ≠ 0 from q]
  rcases ask with rfl | ⟨n, text, m, cl, rfl⟩ | ⟨n, lt, rfl⟩
  iterate 2 simp [unveilRule, A.unheld fun _ => (exact rdr.1 _ (by simp [Request.own])).trans (by simp [Request.own])]
  obtain ⟨⟨-, o⟩, U, -, C, g, tab⟩ := run' lt
  refine List.forall_mem_singleton.2 ((dvd_sub_comm.1 (O _ rdr.2 [])).trans (dvd_of_eq (.trans ?_ (List.cons.inj (U.unveil A (fun _ _ => rfl) (fun i => (exact rdr.1 _ (by simp only [unveilOwn, if_true]; split_ifs <;> simp)).trans (by simp [unveilOwn, o])) he)).1.symm)))
  simp only [unveilOwn, honest, String.reduceEq, if_false, if_true, Nat.cast_sum]
  refine congrArg (· - _) (sum_congr rfl fun i m => ?_)
  by_cases k : (request (texts.getD n ([], [])).1 (texts.getD n ([], [])).2).Valid X.ends.toTerms
  · have e : R (n * X.B.parts) = request (texts.getD n ([], [])).1 (texts.getD n ([], [])).2 := by simp only [R, o]; exact if_pos (same ▸ k)
    have M : Marked X.alone _ 0 0 := ⟨⟨U.fine, U.based, one_pos, one_pos⟩, fun q => ⟨C.markRules q, C.patternRules q⟩⟩
    have row {t} (ht : t < X.alone.rows) := And.intro (U.seat (ht.trans_eq sizes.2.2.2)) fun key m => U.tables key m 0 0 0 t [] (ht.trans_eq sizes.2.2.2)
    rw [(M.verdict ⟨fun t _ => C.lt 0 0 t, fun h => ⟨(C.tokens h).1.2.1, (C.tokens h).2.2.1, (C.tokens h).1.2.2⟩⟩ q (same ▸ e ▸ k) (C.seen q 0 0 100) (caps := 0)
      (Hit := fun l => X.Passes W.guard (X.level W.weights W.guard l)) (Cap := fun _ => False) (verdict q U C g.2 tab) (fun h => ⟨?_, by simp [alarmAt]⟩) (fun h => ⟨(C.lt 0 0 _).2, beat U q h 0 0⟩) (mem_range.1 m)).trans (show _ = @ite _ (X.Flag W.weights W.guard (R (n * X.B.parts)) i) (Classical.propDecidable _) (1 : ℤ) 0 by rw [g.2]; exact flag_eq ..), e]
    · simp [-List.getD_eq_getElem?_getD]; exact @if_congr _ _ _ (_) (_) _ _ _ _ (if_pos k).to_iff rfl rfl
    obtain ⟨⟨⟨c0, s0, t0⟩, -, a, p⟩, tb⟩ := row h
    obtain ⟨x, h⟩ := Model.here (S := X.S) c0 s0 t0
    rw [tb _ (by simp [rowTables]), g.2, (rd h).1.hit (rd h).2 h ex (signs q) q (fun i a d b => ((rowed.guard q).1 i a d b).1) (rowed.guard q).2.1, tx c0 s0 t0]; simp only [r, u, a, p, Nat.div_add_mod']; rfl
  have e : R (n * X.B.parts) = X.alone.blank := by simp only [R, o]; exact if_neg (same ▸ k)
  have x := excess_le (c := 0) (s := 0) (b := i) C.ok q C.shaped (X.early_bits W.weights W.guard (X.plainly W.weights W.guard X.alone.blank)) 100 100 0
  have := abs_lt.1 x; have := two_pow_le C.ok.2.2.2.2.2.1.2.2.2.1
  rw [g.2] at *
  rw [tab _ (by decide), table, if_pos rfl, e, show X.ends.verdictBits = X.alone.verdictBits from rfl, show [0, 0, 0, i].getD 3 0 = i from rfl, top_bit ⟨zero_dvd (sub_eq_zero.2 (spell_fit (by rw [pow_succ _ X.alone.verdictBits]; omega))), bit_bits _ _⟩ C.ok.2.2.2.2.2.1.2.2.2.2 (x.le.trans (by norm_num))]
  simp only [k, if_false]; split <;> simp
theorem batch_on (ok : X.ok) (flat : X.packed = false) {H w g texts} (F : X.Format w) (tot : X.Within w default fun c s t d => trimmed w 0 "embedding/lines" [X.tokensAt g texts c s t, d]) (sh : X.ends.Shaped g) (few : List.length texts ≤ X.requests) :
    let H := { X.honest with Valid := H }; Fill (fun n => n.kind = .cell ∨ n.kind = .long ∧ n ∉ X.late.longData.map (·.1)) fun L => ∀ W, Beside X.late.longData W L → Based X.late.data W → W.weights = w → W.guard = g →
      ∀ own, X.late.Asks H X.ends.toTerms X.requests w g texts own → Spec.Owns X.ends.toTerms W own → X.late.Kept H X.more W L := by
  have k := (show ∀ q ∈ allTags, q.1 = .cell ∧ q.2 ∉ keptKeys ∨ q.1 = .long ∧ q.2 ∉ ["powers", "words", "route/ones", "route/starts", "route/ends", "route/shares", "pairs/hi", "pairs/more"] by decide +kernel)
  refine (total_by ok flat (In := Beside X.late.longData) (Out := fun _ L => X.exact.Hold L ∧ X.more.Hold L) sh few (fun n a b => (k _ a).elim (·.2 b.2) fun c => by simp [b.1] at c) fun y ν C =>
    (exact_fill ok tot (Seats.ok.fixed flat default) F g y ν C).mono (fun _ => id) fun L h W b D p q r => have a := h W b D p q r; ⟨a.1, said_of ok b a.2.1, ⟨a.2.1, a.2.2.1⟩, a.2.2.2⟩).mono ?_
    fun L h W b D p q own a o => have a := h W b b D p q own a o; ⟨a.1, fun _ _ => ⟨nofun, nofun, nofun⟩, a.2⟩
  rintro n (a | a); swap; · exact .inl a.1
  refine (k _ a).imp (·.1) (And.imp_right (mt ?_))
  clear a; exact long_keys n
theorem total_on (ok : X.ok) (flat : X.packed = false) : X.late.Total { X.honest with Valid := fun w => X.Format w ∧ (X.K.total ∨ Hushed X.Z.layers w) } X.more X.ends.toTerms X.requests (2 ^ X.ends.flags) :=
  ⟨fun _ => And.left, fun w h => Format.once_fills h.1, fun w g texts ⟨F, tot⟩ sh few _ => batch_on ok flat F (within_hushed tot _) sh few, X.verdict_lt⟩
/-- **A batch is narrow** if all layers are, on each slot's tokens: its text, the safeguard's question and zeros, or zeros alone. -/
def Narrow (X : Whole) (w g : Tensors) (texts : List (List ℕ × List ℕ)) : Prop := ∀ slot < X.requests, let token := X.ends.tokenAt g (X.ends.served (texts.getD slot ([], [])))
  ∀ i < X.Z.layers, Far.Narrow X.Z X.Z.turns (numbers w i) (stream X.Z X.Z.turns (numbers w) (X.near.looked w <| token ·) i) X.K.g X.K.offset X.ends.rows
theorem narrow_hushed {w} (h : Hushed X.Z.layers w) (g texts) : X.Narrow w g texts := fun _ _ i hi => Quiet.narrow (fun key m l => by simp [numbers, h i hi key m]) ..
theorem Narrow.within {w g texts} (h : X.Narrow w g texts) (ok : X.ok) (flat : X.packed = false) (plain : X.K = { g := X.K.g, offset := X.K.offset }) (F : X.Format w) (sh : X.ends.Shaped g) :
    X.Within w default fun c s t d => trimmed w 0 "embedding/lines" [X.tokensAt g texts c s t, d] := fun _ i hi => ⟨fun c hc s hs => by
  have o := ok.2.2.1; have p := o.2.2.2.2.1; have all := ok.2.2.2.1.2.1; have lt := o.number_lt hc hs; have flat' : X.B.packed = false := flat
  have len : 32 * (X.B.parts * X.B.spans) = X.ends.rows := sizes.2.2.2.trans ok.2.2.2.1.1
  have v0 : 0 < X.S.vocabulary := let ⟨⟨_, _, _, _, _, a, _⟩, _, ⟨b, c, _⟩, _⟩ := ok.1; Nat.mul_pos (Nat.mul_pos (Nat.mul_pos a b) c) (by omega)
  have own (k) (m : k < X.B.parts) : X.B.owner default (X.B.request default c s + k) = X.B.request default c s := by
    simp only [Seats.request, Seats.owner, flat', Bool.false_eq_true, if_false]; rw [add_comm, Nat.add_mul_div_right _ _ p, Nat.div_eq_of_lt m, zero_add]
  rw [if_neg (by simp [flat])] at all
  have := h (X.holder (X.B.request default c s)) (by
    simp only [holder, Seats.request, Seats.owner, flat', flat, Bool.false_eq_true, if_false, Nat.mul_div_cancel _ p]; exact Nat.div_lt_of_lt_mul (by rwa [mul_comm, ← all])) i hi
  rw [ok.2.1.2.2.1, show X.ends.rows = X.B.length from ok.2.2.2.1.1.symm] at this
  refine narrow_view ok.2.1 flat (F.fitted ok.2.1) own (fun t ht d hd => ?_) hi this
  have k := own (t / X.B.rows) (Nat.div_lt_of_lt_mul (ht.trans_eq (mul_comm ..))); generalize X.B.request default c s = f at k ⊢
  have same (y) : X.alone.served y = X.ends.served y := by simp only [served, Model.blank, len]
  simp only [Far.view, tokensAt, Seats.part, Seats.request, o.number_seat, k, Nat.add_sub_cancel_left, Nat.div_add_mod', same]
  generalize hr : X.ends.served _ = r
  have lt : X.ends.tokenAt g r t < X.S.lines := by
    have tk := Request.token_lt (r := r) v0 (by subst hr; unfold served; split_ifs with k; exacts [k.2.2.2.1, by simp [Model.blank, v0]])
    rw [tokenAt, withQuestion_at]; split_ifs
    exacts [tk t, by have := sh.2.2 (t - r.length) (by omega); change _ < X.ends.vocabulary; omega, v0]
  refine (if_pos ?_).trans (if_pos lt).symm
  simpa using! Bf16.Whole.among_le (X := X.near) ok.width.2 (F.last (s := ("embedding/lines", Nemotron.each [X.S.word, X.Z.d])) (by simpa [Bf16.Whole.endShapes] using .inr rfl))
    ((ok_zero.update (v := X.S.word) (Nat.le_sub_one_of_lt lt)).update (v := X.Z.d) (Nat.le_sub_one_of_lt hd)), fun _ _ _ => plain⟩
/-- **The total program is total.** -/
theorem total (ok : X.ok) (tot : X.K.total) (flat : X.packed = false) : X.late.Total X.honest X.more X.ends.toTerms X.requests (2 ^ X.ends.flags) :=
  have h := total_on ok flat; ⟨fun _ => id, fun w h => Format.once_fills h, fun w g texts F => h.batch w g texts ⟨F, .inl tot⟩, h.verdict⟩
end KL.Far.Whole
