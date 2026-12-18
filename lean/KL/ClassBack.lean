-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ClassBack.lean: a branch with a classifier can be filled, if the branch can. -/
import KL.ClassHears
import KL.SaysToldBack
import KL.Bf16TotalTop
namespace KL.Behind
open Finset Function Spec Ends Model Bridge Says
variable (S : Model) (K : Setting)
/-- The prompt's words are tokens, and the first is the start. -/
def Prompted (g : Tensors) : Prop := (∀ k < K.length, 0 ≤ S.number g (3 + S.question + k) ∧ S.number g (3 + S.question + k) < S.vocabulary) ∧ ∀ x ∈ S.start, S.number g (3 + S.question) = x
def other (n : Nm) : Bool := n ≠ table ∧ n ≠ heard
/-- The branch has the rules that the classifier changes, and no others read their tables. -/
def leaves (b : Late) (promised : Rules) (more : Both) : Bool := let V := verdict S S.flag K.excess
  ((S.unveilRule.zero ++ V.zero ⊆ b.rules.zero ∧ V.bits ⊆ b.rules.bits) ∧ ∀ j < S.turns, ∀ a ∈ K.calm j, S.told j "D" [.on [S.row], .on [S.word]] a ∈ b.rules.zero) ∧
  (∀ a ∈ S.token :: K.excess :: (List.range S.turns).flatMap K.calm, ∀ n ∈ a.names, n ≠ table ∧ n.kind ≠ .own) ∧ ((kept S b.rules).only other ∧ promised.only other ∧ b.exact.reads other ∧ more.reads other) ∧
  b.data.all (·.1.kind = .data) ∧ b.longData.all (·.1.kind = .long)
variable {S K} {W : World} {e : Env}
theorem closing_val (q : S.question ≠ 0) (p) : (S.closing p).val W e = W (cell "safeguard/marks") [0, e S.card, e S.slot, e (S.row p), S.question] := by simp [closing, q, planes]
/-- The rows of all slots spell these tokens and end with the mark. -/
structure Spells (S : Model) (K : Setting) (W : World) (l : ℕ → ℕ → List ℕ) : Prop where
  token : ∀ e, Ok e → S.token.val W e = (l (e S.card) (e S.slot)).getD (e S.row) 0
  mark : ∀ c < S.cards, ∀ s < S.slots, ∀ t < S.rows, W (cell "safeguard/marks") [0, c, s, t, S.question] = if t = (l c s).length - 1 then 1 else 0
  behind : ∀ c < S.cards, ∀ s < half S, l c (half S + s) = prompt S K W.guard ++ l c s ∧ 0 < (l c s).length ∧ K.length + (l c s).length ≤ S.rows
theorem last_val (D : Spec.Based (data S K) W) (o : Ok e) : (last S K).val W e = if e S.row = S.rows - K.length + e (word K) then 1 else 0 := by
  simpa [last] using D.data _ (.tail _ (.head _)) [_, _] (.cons (o (word K)) (.cons (o S.row) .nil))
theorem Spells.copies {b l} (A : Spells S K W l) (k : ok S K b) (D : Spec.Based (data S K) W) (P : Prompted S K W.guard) (o : Ok e) : ∀ a ∈ copies S K, prime ∣ a.val W e := by
  obtain ⟨⟨so, qu, near⟩, -, ⟨two, -, l0, l1, l2⟩, -⟩ := k
  have hc : e S.card < S.cards := Nat.lt_of_le_sub_one so.1.1 (o _); have s0 := so.1.2.2.1
  have hs : e (halfSlot S) < half S := Nat.lt_of_le_sub_one (by omega) (o _)
  have row (p) : e (S.row p) < S.rows := Nat.lt_of_le_sub_one (by omega) (o _)
  obtain ⟨x, y, z⟩ := A.behind _ hc _ hs; have len : (prompt S K W.guard).length = K.length := by simp [prompt]
  have up {e} (o : Ok e) {s} (h : s < S.slots) : Ok (update e S.slot s) := o.update (Nat.le_sub_one_of_lt h)
  refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun v m => zero_dvd (by simp [numberEx_val, P.2 v (Option.mem_toList.1 m)]), ?_⟩
  simp only [List.forall_mem_cons]; refine ⟨zero_dvd ?_, zero_dvd ?_, zero_dvd ?_, nofun⟩
  · have := row 42
    rw [Ex.val_sub, Ex.val_sum, sum_congr rfl (g := fun i => (if i = e (S.row 42) then ((l (e S.card) (half S + e (halfSlot S))).getD i 0 : ℤ) else 0) - if K.length ≤ e (S.row 42) ∧ i = e (S.row 42) - K.length then ((l (e S.card) (e (halfSlot S))).getD i 0 : ℤ) else 0) fun i m => by
      have o' := o.update (v := S.row) (Nat.le_of_lt_succ (mem_range.1 m))
      rw [Ex.val_sub, Ex.val_mul, Ex.val_mul, (halves (by simp) hs two).1, (halves (by simp) hs two).2, lagged_val D so near o' (p := 42) (q := 40) (by decide) (by decide), A.token _ (up o' (by omega)), A.token _ (up o' (by omega))]; simp,
      sum_sub_distrib, sum_ite_eq', if_pos (mem_range.2 (by simp only; omega)), ahead_val D l0 l2, x]
    generalize e (S.row 42) = t at *
    by_cases u : K.length ≤ t
    · rw [sum_eq_single_of_mem (t - K.length) (mem_range.2 (by simp only; omega)) fun i _ n => if_neg (by omega), if_pos ⟨u, rfl⟩, sum_eq_zero (s := range K.length) fun i m => by rw [if_neg (by have := mem_range.1 m; omega), zero_mul],
        List.getD_append_right _ _ _ _ (by omega), len]; simp
    rw [sum_eq_zero fun i _ => if_neg (by omega), sum_eq_single_of_mem t (mem_range.2 (by omega)) fun i _ n => by rw [if_neg n.symm, zero_mul], List.getD_append _ _ _ _ (by omega)]
    simp [prompt, not_le.1 u, (P.1 t (by omega)).1]
  · have t := row 40
    rw [Ex.val_sub, (halves rfl hs two).1, (halves rfl hs two).2, closing_val qu, show Ex.val W (.sum (S.row 41) _) _ = _ from sum_one (v := S.row 41) (d := (l (e S.card) (e (halfSlot S))).length - 1) (g := fun _ => if e S.row = K.length + (l (e S.card) (e (halfSlot S))).length - 1 then 1 else 0) (by simp only; omega) fun i m => by
      rw [Ex.val_mul, lagged_val D so near ((up o (by omega)).update m) (by decide) (by decide), closing_val qu]; simp only at m; simp [A.mark _ hc _ (show e (halfSlot S) < _ by omega) i (by omega)]; split_ifs <;> omega]
    simp [A.mark _ hc _ (show half S + e (halfSlot S) < _ by omega) _ t, x, len]
  rw [(halves rfl hs two).1, Ex.val_sum]
  refine sum_eq_zero fun i m => ?_
  rw [Ex.val_mul, closing_val qu, last_val D ((up o (by omega)).update (Nat.le_of_lt_succ (mem_range.1 m)))]; simp only [mem_range] at m; simp [A.mark _ hc _ (show e (halfSlot S) < _ by omega) i (by omega)]; omega
theorem Spells.cleared {b l} (A : Spells S K W l) (k : ok S K b) (o : Ok e) : (cleared S K).val W e =
    if e S.slot < half S then 1 - planes W (cell "safeguard/answer") [e S.card, half S + e S.slot, (l (e S.card) (half S + e S.slot)).length - 1] K.answer else 0 := by
  obtain ⟨⟨so, qu, -⟩, -, ⟨two, -, l0, l1, -⟩, -⟩ := k
  have hc : e S.card < S.cards := Nat.lt_of_le_sub_one so.1.1 (o _); have s0 := so.1.2.2.1
  split_ifs with hs; swap; · exact sum_eq_zero fun i m => mul_eq_zero_of_left (by simp only [mem_range] at m; simp; omega) _
  obtain ⟨x, y, z⟩ := A.behind _ hc _ hs
  refine sum_one (v := halfSlot S) (d := e S.slot) (g := fun _ => _) (Nat.le_sub_one_of_lt hs) fun i m => ?_
  rw [Ex.val_mul]; by_cases u : i = e S.slot; swap; · simp [u]
  rw [u, (halves (by simp) hs two).2, overRows_flat so, show Ex.val W (.sum (S.row 42) _) _ = _ from sum_one (v := S.row 42) (d := (l (e S.card) (half S + e S.slot)).length - 1) (g := fun t => 1 - planes W (cell "safeguard/answer") [e S.card, half S + e S.slot, t] K.answer)
    (by simp [x, prompt]; omega) fun t m => by rw [Ex.val_mul, closing_val qu]; simp only at m; simp [A.mark _ hc _ (show half S + e S.slot < _ by omega) t (by omega)]]
  simp
theorem told_any {j key ixs a} (ok : S.ok) (o : Ok e) (hj : j < S.turns) (N : ∀ i, W ⟨.own, 0, "number"⟩ [i] = if i = S.cards * (S.first j + e (S.its j)) + e S.card then 1 else 0) :
    (S.told j key ixs a).val W e = a.val W e - W ⟨.own, 0, key⟩ (vals e ixs) := by
  have hc : e S.card < S.cards := Nat.lt_of_le_sub_one ok.1.1 (o _); have := first_le (S := S) hj; have := first_lt ok.1.2.2.1 ok.2.2.2.1.2.2 hj
  rw [told_flat ok]
  let F (i k : ℕ) := (a - own key ixs).val W (update (update e S.card i) (S.its j) k)
  refine (sum_one (v := S.card) (g := fun i => F i (e (S.its j))) (o _) fun i hi => sum_one (g := fun k => _ * F i k) (o _) fun k hk => ?_).trans (by simp [F])
  simp only [Nat.succ_eq_add_one] at *
  rw [Ex.val_mul, picked_any (by simp; omega), ← mul_assoc]; congr 1
  simp [Ix.val_on, N, size_eq hc, slot_iff hc (show i < S.cards by omega), ite_and]; split_ifs <;> rfl
/-- The verdict's table with the further bit, which is off where x holds. -/
def widened (S : Model) (T : List ℕ → ℤ) (x : ℕ → ℕ → Bool) (l : List ℕ) : ℤ :=
  if l.getD 4 0 = S.flags - 1 then bit (2 ^ S.verdictBits - (x (l.getD 1 0) (l.getD 2 0)).toNat) (l.headD 0) else T (l.take 4 ++ [min (l.getD 4 0) (S.flags - 1)])
theorem nine {V x} (same : ∀ e, K.excess.val W e = K.excess.val V e) (H : (verdict S S.flag K.excess).Hold V) (T : W table = widened S (V table) x)
    (C : ∀ e, Ok e → (cleared S K).val W e = (x (e S.card) (e S.slot)).toNat) : (verdict S (flag S) (excess S K)).Hold W := fun e o => by
  have F : 0 < S.flags := by unfold flags; omega
  have le : e (flag S) ≤ S.flags := o _
  by_cases u : e (flag S) = S.flags - 1
  · have := (x (e S.card) (e S.slot)).toNat_le; have := two_pow_pos S.verdictBits
    refine lay_fit (x := 2 ^ S.verdictBits - (x (e S.card) (e S.slot)).toNat) (funext fun _ => by simp [planes, T, widened, u]) ?_ (by rw [pow_succ]; omega)
    rw [Ex.val_add, excess, Ex.val_sub, Ex.val_mul, C e o, Ex.val_sum, sum_eq_zero fun i m => by rw [Ex.val_mul]; refine mul_eq_zero_of_left ?_ _; simp [u] at m ⊢; split_ifs <;> omega]; simp [u]; ring
  have v := lay_at.1 (H _ (o.update (v := S.flag) (min_le_right (e (flag S)) _)))
  have cells : (S.rowCell "safeguard/verdict" 40 [.on [flag S]]).bits W e = (S.rowCell "safeguard/verdict" 40 [.on [S.flag]]).bits V (update e S.flag (min (e (flag S)) (S.flags - 1))) := funext fun _ => by simp [planes, T, widened, u]
  refine lay_at.2 ⟨?_, cells ▸ v.2⟩
  rw [cells]; refine v.1.trans (dvd_of_eq (congrArg _ ?_))
  rw [Ex.val_add, Ex.val_add, excess, Ex.val_sub, ← same, show Ex.val W (.sum S.flag _) _ = _ from sum_one (v := S.flag) (d := min (e (flag S)) (S.flags - 1)) (g := fun j => K.excess.val W (update e S.flag j)) (min_le_right ..) fun j m => by
    rw [Ex.val_mul]; congr 1; simp only at m; simp; split_ifs <;> omega]
  simp [u]
theorem read_at {c s f x} (so : S.ok) (hc : c < S.cards) (hs : s < S.slots) (N : ∀ j, W ⟨.own, 0, "reveal"⟩ [j] = if j = S.cards * s + c then 1 else 0) (v : ∀ e, e S.card = c → e S.slot = s → (f (.num 0)).val W e = x) : (unveilBy S f).val W e = x - W heard [] := by
  rw [unveilBy, so.2.2.2.2.2.1.2.1]
  refine sum_one (v := S.card) (d := c) (g := fun _ => _) (by simp only; omega) fun a ha => sum_one (v := S.slot) (d := s) (g := fun _ => _) (by simp only; omega) fun b hb => ?_
  simp only at ha; simp [Ix.val_on, N, size_eq hc, slot_iff hc (show a < S.cards by omega), ite_and]; split_ifs <;> first | rfl | rw [v _ (by simpa) (by simpa)]
theorem unveil {b c s} {V : World} {x : ℕ → ℕ → Bool} {all : ℕ} (k : ok S K b) (hc : c < S.cards) (hs : s < S.slots) (N : ∀ j, W ⟨.own, 0, "reveal"⟩ [j] = if j = S.cards * s + c then 1 else 0) (same : V ⟨.own, 0, "reveal"⟩ = W ⟨.own, 0, "reveal"⟩) (lt : all < 2 ^ S.flags)
    (v : V heard [] = all) (R : S.unveilRule.Hold V) (H : (verdict S S.flag K.excess).Hold V) (T : W table = widened S (V table) x) :
    (unveilBy S (gated S (allBits S))).val W e = (if s < half S then widen S.flags all (!x c s) else 0 : ℕ) - W heard [] := by
  obtain ⟨⟨so, q, -⟩, hb, ⟨two, -, l0, l1, -⟩, -⟩ := k
  have gate : gated S (allBits S) = said S := funext fun r => by simp only [gated, allBits, Says.wide, hb.1, Option.isSome_some, if_true, Bool.toNat_true]; rfl
  rw [gate]; refine read_at so hc hs N fun z a d => ?_
  rw [said, Ex.val_mul, early_val, d]; split_ifs with u; swap; · exact zero_mul _
  rw [one_mul]
  let f j := V table [S.verdictBits, c, s, 0, j]
  have F0 : 4 ≤ S.flags ∧ S.flags ≤ 96 := ⟨by unfold flags upper many; omega, (so.2.2.2.2.2.2 q).2.2.2.1.2.1.2.1⟩
  have B : Bits f S.flags := fun j hj => by
    obtain ⟨e, p⟩ := here hc hs (show 0 < S.rows by omega)
    simpa [p.card, p.slot, p.row, planes] using (lay_at.1 (H _ (p.set (v := S.flag) (Nat.le_sub_one_of_lt hj)).ok)).2 _ (Nat.lt_succ_self _)
  have r := (R _ ok_zero).zero _ (.head _)
  erw [read_at (f := fun r => .total ((List.range S.flags).map fun j => power j * flagAt S j r)) (x := spell f 0 S.flags) so hc hs (same ▸ N) fun z a d => by
    simp [flagAt, Says.entry, a, d, spell, f, planes, List.map_map, comp_def, sum_map_range], v] at r
  obtain ⟨F, e⟩ : ∃ n, S.flags = n + 1 := ⟨S.flags - 1, by omega⟩
  have pw := two_pow_le F0.2; have := B.spell 0 S.flags; zify at lt; replace r := near_eq r
  rw [e, spell_succ, zero_add] at r; have low := B.spell 0 F; have top := B.le (k := F) (by omega)
  have mid : bit (2 ^ S.verdictBits - (x c s).toNat) S.verdictBits = (!x c s).toNat := by
    have := two_pow_pos S.verdictBits; cases x c s <;> simp [bit]; rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp
  rw [widen, e, Nat.add_sub_cancel]; push_cast
  rw [← r, Int.add_mul_emod_self_left, Int.emod_eq_of_lt low.1 low.2, Int.add_mul_ediv_left _ _ (two_pow_pos F).ne', Int.ediv_eq_zero_of_lt low.1 low.2, zero_add, ← mid]
  simp [flagAt, Says.entry, a, d, e, spell, f, planes, List.map_map, comp_def, sum_map_range, sum_range_succ, T, widened]
  exact sum_congr rfl fun j m => by rw [if_neg (mem_range.1 m).ne, min_eq_left (mem_range.1 m).le]
/-- The text at the class that claims least, and the one behind the prompt. -/
def weakly (t : List ℕ × List ℕ) : List ℕ × List ℕ := (20 :: t.1.tail, t.2)
def after (S : Model) (K : Setting) (g : Tensors) (t : List ℕ × List ℕ) : List ℕ × List ℕ := (joined (prompt S K g) t.1, t.2)
open Classical in
/-- The classifier's bit on a text behind the prompt. -/
noncomputable def against (S : Model) (H : Branch.Honest) (w g : Tensors) (t : List ℕ × List ℕ) : Bool :=
  if S.differs = 0 then (H.verdict w g t).testBit S.many else decide (Beats (S.facing S.expects) (S.logits w) (S.withQuestion g (request t.1 t.2).text))
/-- The honest verdict at number i; a slot without a text runs the filler. -/
noncomputable def answered (S : Model) (K : Setting) (H : Branch.Honest) (filler : List ℕ × List ℕ) (w g : Tensors) (texts : Texts) (i : ℕ) : ℕ := let t := texts.getD i filler
  if i < S.cards * half S then widen S.flags (H.verdict w g t) (against S H w g (after S K g t)) else 0
/-- **What the function owes besides**, with its claim at the loose terms. -/
structure Backs (S : Model) (Q : World → Prop) (b : Late) (claim : Tensors → List ℕ → List ℕ → Prop) (H : Branch.Honest) : Prop where
  weaker : ∀ w p r, b.claim w p r → claim w p r
  weakest : ∀ w t r, (request (20 :: t) r).Valid (loose S) → claim w (20 :: t) r
  right : ∀ w g p r, (request p r).Valid (loose S) → b.IsRight w g p r (H.verdict w g (p, r))
  blind : ∀ w g c t r, H.verdict w g (20 :: t, r) = H.verdict w g (c :: t, r)
  format : ∀ w, H.Valid w → b.Format w
  met : ∀ W L, Beside b.longData W L → b.exact.Hold L → Q W
theorem weakly_valid {t : List ℕ × List ℕ} {Z} (v : (request t.1 t.2).Valid Z) : let u := weakly t; (request u.1 u.2).Valid Z ∧ (request u.1 u.2).text = (request t.1 t.2).text ∧ ∃ c, t = (c :: t.1.tail, t.2) := by
  obtain ⟨_ | _, _⟩ := t; exacts [absurd v.1 (lt_irrefl 0), ⟨v, rfl, _, rfl⟩]
theorem after_valid {b g} {t : List ℕ × List ℕ} (k : ok S K b) (P : Prompted S K g) (v : (request t.1 t.2).Valid S.toTerms) : let u := after S K g t
    (request u.1 u.2).Valid (loose S) ∧ (request u.1 u.2).text = prompt S K g ++ (request t.1 t.2).text := by
  obtain ⟨⟨-, q, -⟩, hb, ⟨-, -, l0, -⟩, -⟩ := k; obtain ⟨p, r⟩ := t
  have l : 10 < p.length := by have : 0 < p.length - 10 := v.1; omega
  have len : (prompt S K g).length = K.length := by simp [prompt]
  have e : request (joined (prompt S K g) p) r = { request p r with promptLength := K.length + (request p r).promptLength, text := prompt S K g ++ (request p r).text } := by
    iterate 10 obtain _ | ⟨_, p⟩ := p; · simp at l
    simp [joined, request, len]
  obtain ⟨a, b, c, d, ⟨-, f⟩, -, z⟩ := v; have f := (f _ hb.1).trans_eq hb.2
  simp only [after, e, and_true, Request.Valid, Request.length, List.length_append, len, if_neg q, hb.2, Manner.added, hb.1, Option.getD_some] at b f z ⊢
  refine ⟨by omega, by omega, c, List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun i m => by have := P.1 i (List.mem_range.1 m); omega, d⟩, ⟨fun s m => ?_, by rintro _ ⟨⟩; omega⟩, by omega, fun y => by have := z y; omega⟩
  rw [Request.token, List.getD_append _ _ _ _ (by omega)]; simp [prompt, l0, P.2 s m]
theorem widen_lt {F all c} (h : all < 2 ^ (F + 1)) : widen (F + 1) all c < 2 ^ (F + 1 + 1) := by
  have p := Nat.two_pow_pos F; have := Nat.mod_lt all p; have := Nat.mul_le_mul_left (2 ^ F) c.toNat_le
  have := Nat.mul_le_mul_left (2 ^ F * 2) (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (n := 2 ^ F) (k := 2) h)); simp only [widen, Nat.add_sub_cancel, pow_succ]; omega
/-- The honest side: the prompt is one, and a client's number lies in the first half. -/
def honestly (S : Model) (K : Setting) (H : Branch.Honest) : Branch.Honest := let all (key n) : Ex := .sum ⟨n - 1, 0⟩ (own key [.on [⟨n - 1, 0⟩]])
  { H with Shaped g := H.Shaped g ∧ Prompted S K g, promised := H.promised ++ { zero := [all "number" (S.cards * half S) + all "reveal" (S.cards * S.slots) - 1] } }
def reset (V O X : World) : World := fun n => if n = table then V n else if n.kind = .own then O n else X n
def centred (own : String → List ℕ → ℤ) : World := fun n l => (own n.key l + prime / 2) % prime - prime / 2
variable {p : ℕ} {M M₀ : Modes p} {X : Data} {J Q Given claim} {H : Branch.Honest} {filler : List ℕ × List ℕ} (hx : ∀ q ∈ X, q.1.kind = .data) (m₀ : M₀.Mode) (plain : ∀ r, M₀.own m₀ r = r.own S.toTerms)
  (own' : ∀ m r, r.Valid S.toTerms → M.own m r = ownUnder r S.toTerms (S.cards * half S)) (fits : (request filler.1 filler.2).Valid S.toTerms)
include hx plain own' fits
/-- **The way back.** Clients fill the first half of the slots. -/
theorem late_back {b : Late} {more} {said : Tensors → Tensors → Texts → ℕ → ℕ} (sd : ∀ w g t, ∀ i < S.cards * half S, said w g t i = H.verdict w g (t.getD i ([], []))) (given : ∀ W, Spec.Based (b.data ++ X) W → Given W) (k : ok S K b.toBranch) (lv : leaves S K b H.promised more) (Y : Hears S K J Q b.toBranch Given) (Z : Backs S Q b claim H)
    (h : FulfilsLate { b with claim } H more M₀ (fun _ => X) (fun _ t => ∀ x ∈ t, (request x.1 x.2).Valid (loose S)) (fun _ => said) S.toTerms (S.cards * S.slots) (2 ^ S.flags)) :
    FulfilsLate { b with toBranch := onto S K b.toBranch } (honestly S K H) more M (fun _ => X) (fun _ t => t.length ≤ S.cards * half S ∧ ∀ x ∈ t, (request x.1 x.2).Valid S.toTerms)
      (fun _ => answered S K H filler) S.toTerms (S.cards * S.slots) (2 ^ Says.wide S) := by
  classical
  have ⟨⟨so, q, _⟩, hb, ⟨two, _, l0, l1, _⟩, _⟩ := k
  obtain ⟨⟨⟨has, bits⟩, calms⟩, free, ⟨o1, o2, o3, o4⟩, kd, kl⟩ := of_decide_eq_true lv
  have few w g t : H.verdict w g t < 2 ^ S.flags := (sd w g [t] 0 (Nat.mul_pos so.1.1 (by have := so.1.2.2.1; omega))).symm.trans_lt (h.verdict m₀ w g [t] 0)
  have F0 : 4 ≤ S.flags ∧ S.flags ≤ 96 := ⟨by unfold flags upper many; omega, (so.2.2.2.2.2.2 q).2.2.2.1.2.1.2.1⟩
  refine ⟨h.once, fun m w g texts hv ⟨sh, P⟩ _ ⟨most, valid⟩ => ?_, fun _ w g t i => ?_⟩; swap
  · obtain ⟨F, e⟩ : ∃ n, S.flags = n + 1 := ⟨S.flags - 1, by omega⟩
    simp only [answered, Says.wide, hb.1, e] at few ⊢; split; exacts [widen_lt (few ..), Nat.two_pow_pos _]
  set n := S.cards * half S with hn; have all : S.cards * S.slots = n + n := by rw [two, two_mul, mul_add]
  let t i := texts.getD i filler
  have tv i : (request (t i).1 (t i).2).Valid S.toTerms := by simp only [t, List.getD_eq_getElem?_getD]; cases e : texts[i]?; exacts [fits, valid _ (List.mem_of_getElem? e)]
  let u i := if i < n then (if b.claim w (t i).1 (t i).2 then t i else weakly (t i)) else weakly (after S K g (t (i - n)))
  have uv i : let r := request (u i).1 (u i).2; let x := if i < n then t i else after S K g (t (i - n))
      (r.Valid (loose S) ∧ claim w (u i).1 (u i).2) ∧ r.text = (request x.1 x.2).text ∧ H.verdict w g (u i) = H.verdict w g x := by
    have weak {x : List ℕ × List ℕ} (v : (request x.1 x.2).Valid (loose S)) : let y := weakly x; let r := request y.1 y.2; (r.Valid (loose S) ∧ claim w y.1 y.2) ∧ r.text = (request x.1 x.2).text ∧ H.verdict w g y = H.verdict w g x :=
      let ⟨a, b, c, d⟩ := weakly_valid v; ⟨⟨a, Z.weakest _ _ _ a⟩, b, (Z.blind w g c ..).trans (congrArg _ d.symm)⟩
    simp only [u]; split_ifs with x y; exacts [⟨⟨loosen hb.1 (tv i), Z.weaker _ _ _ y⟩, rfl, rfl⟩, weak (loosen hb.1 (tv i)), weak (after_valid k P (tv _)).1]
  have at' i (hi : i < S.cards * S.slots) : ((List.range (S.cards * S.slots)).map u)[i]? = some (u i) := by simp [hi]
  obtain ⟨V, small, fill⟩ := h.batch m₀ w g ((List.range (S.cards * S.slots)).map u) hv sh (by simp) (List.forall_mem_map.2 fun i _ => (uv i).1.1)
  let x c s : Bool := s < half S ∧ ¬against S H w g (after S K g (t (S.cards * s + c)))
  refine ⟨update V table (widened S (V table) x), fun n l y => ?_, fun L laid W B D hw hg own ask O => ?_⟩
  · by_cases z : n = table; swap; · rw [update_of_ne z]; exact small n l y
    rw [z, update_self, widened]; split; exacts [by simp only [bit, prime_val, Int.abs_eq_natAbs]; omega, small _ _ nofun]
  have T : W table = widened S (V table) x := (B.same table nofun).symm.trans ((laid table (.inl rfl)).trans (update_self ..))
  have off (O X n) (a : n ≠ table) (b : n.kind ≠ .own) : reset V O X n = X n := (if_neg a).trans (if_neg b)
  have mine (O X key) : reset V O X ⟨.own, 0, key⟩ = O ⟨.own, 0, key⟩ := (if_neg nofun).trans (if_pos rfl)
  let Ask own := let us := (List.range (S.cards * S.slots)).map u; (∃ i, ∃ text ∈ us[i]?, claim w text.1 text.2 ∧ own = M₀.own m₀ (request text.1 text.2) i) ∨ ∃ i < S.cards * S.slots, own = unveilOwn i (said w g us i)
  have run (O : World) (tiny : ∀ n l, 2 * |O n l| < prime) (own) (ask : Ask own) (o : Owns S.toTerms O own) : let U := reset V O W
      (Given U ∧ U.weights = w ∧ U.guard = g) ∧ Beside b.longData U (reset V O L) ∧ b.Kept H more U (reset V O L) := by
    have d : Spec.Based (b.data ++ X) (reset V O W) := ⟨fun n l => by unfold reset; split_ifs with i; exacts [small _ _ (i ▸ nofun), tiny .., D.1 ..], fun y i l j => by
      have : y.1.kind = .data := (List.mem_append.1 i).elim (of_decide_eq_true <| List.all_eq_true.1 kd y ·) (hx y)
      rw [off _ _ _ (fun z => by rw [z] at this; cases this) (this ▸ nofun)]; exact D.2 y (by simp only [onto, ninth, List.mem_append] at i ⊢; tauto) l j⟩
    have a : (reset V O W).weights = w ∧ (reset V O W).guard = g := ⟨hw ▸ funext₂ fun _ _ => off _ _ _ nofun nofun, hg ▸ funext₂ fun _ _ => off _ _ _ nofun nofun⟩
    have c : Beside b.longData (reset V O W) (reset V O L) := ⟨fun n y => by simp only [reset, B.same n y], fun y i l j => by
      have := of_decide_eq_true (List.all_eq_true.1 kl y i); rw [off _ _ _ (fun z => by rw [z] at this; cases this) (this ▸ nofun)]; exact B.data y i l j⟩
    exact ⟨⟨given _ d, a⟩, c, fill _ (fun n y => by
      unfold reset; split_ifs with i j; exacts [rfl, by simp [j] at y, (laid n y).trans (update_of_ne i ..)]) _ c d a.1 a.2 own ask fun key m l => mine O W key ▸ o key m l⟩
  have keys : "reveal" ∈ S.keys ∧ "verdict" ∈ S.keys := by simp [Terms.keys, q]
  refine And.imp_right (.imp_left (append_hold · fun e _ => ⟨List.forall_mem_singleton.2 (zero_dvd ?_), nofun, nofun⟩)) (?_ : Spec.Late.Kept { b with toBranch := onto S K b.toBranch } H more W L)
  · have N key (m : key ∈ ["number", "reveal"]) j (y : |own key [j]| ≤ 2 ^ 126) := eq_of_small (O key (by simp only [Terms.keys, q]; clear y; revert key; decide) [j]) (D.1 ..) y
    rcases ask with ⟨i, text, a, -, rfl⟩ | ⟨i, hi, rfl⟩
    · have i1 : i < n := (List.getElem?_eq_some_iff.1 a).1.trans_le most
      rw [own' _ _ (valid _ (List.mem_of_getElem? a)), show ownUnder _ _ n i = _ from funext₂ fun _ _ => if_neg i1.not_ge] at N
      simp [fun j => N _ (.head _) j (by simp [Request.own]; split <;> simp), fun j => N _ (.tail _ (.head _)) j (by simp [Request.own]), Request.own]; omega
    simp [fun j => N _ (.head _) j (by simp [unveilOwn]), fun j => N _ (.tail _ (.head _)) j (by simp [unveilOwn]; split <;> simp), unveilOwn]; omega
  have lt {c s} (hc : c < S.cards) (hs : s < S.slots) : S.cards * s + c < S.cards * S.slots := by have := Nat.mul_le_mul_left S.cards (show s + 1 ≤ _ from hs); rw [mul_add_one] at this; omega
  let r i := request (u i).1 (u i).2; let l c s := S.withQuestion g (r (S.cards * s + c)).text
  have len c s : (l c s).length = (r (S.cards * s + c)).length + S.question := by simp [l, withQuestion, Request.length]
  have probe c s (hc : c < S.cards) (hs : s < S.slots) : ((∀ t e, Here S c s t e → S.token.val W e = (l c s).getD t 0 ∧ S.closing.val W e = if t = (l c s).length - 1 then 1 else 0) ∧
      ∀ e, Ok e → e S.card = c → e S.row = (l c s).length - 1 → ∀ j < S.turns, S.first j + e (S.its j) = s → ∀ a ∈ K.calm j, prime ∣ a.val W e) ∧
      (half S ≤ s → let y := planes W (cell "safeguard/answer") [c, s, (l c s).length - 1] K.answer; (y = 1 ∧ J w (l c s)) ∨ y = 0 ∧ ¬J w (l c s)) := by
    let i := S.cards * s + c; let O := centred ((r i).own S.toTerms i)
    have o : Owns S.toTerms O ((r i).own S.toTerms i) := fun key _ l => by simp only [O, centred, prime_val]; omega
    obtain ⟨⟨G, a, d⟩, B', R, -, E, -⟩ := run O (fun n l => by simp only [O, centred, prime_val, Int.abs_eq_natAbs]; omega) _ (.inl ⟨i, _, at' i (lt hc hs), (uv i).1.2, (congrFun (plain _) i).symm⟩) o
    have same (a m e) : Ex.val (reset V O W) a e = a.val W e := a.val_congr e fun n y => off _ _ _ (free a m n y).1 (free a m n y).2
    have C := Y.client _ c s (r i) hc hs (uv i).1.1 (fun key m l => mine O W key ▸ o key m l) G (a ▸ Z.format w hv) R (Z.met _ _ B' E)
    rw [d, ← len] at C
    have still e (o : Ok e) (ec : e S.card = c) (er : e S.row = (l c s).length - 1) j (hj : j < S.turns) (es : S.first j + e (S.its j) = s) a (m : a ∈ K.calm j) : prime ∣ a.val (reset V O W) e := by
      have := (R e o).zero _ (calms j hj a m)
      rw [told_any so o hj fun y => by rw [mine, es, ec]; simp only [O, centred, Request.own, if_true, List.headD_cons, prime_val]; split_ifs <;> rfl, mine] at this
      have z : ¬(r i).length + S.question - 1 < (r i).length - 1 := by omega
      simpa [O, centred, Request.own, er, len, prime_val, z, i] using this
    have ⟨_, p1, _, _, _, p4, _⟩ := (uv i).1.1; rw [if_neg q] at p4
    have A late := Y.answer _ c s (l c s) hc ⟨late, hs⟩ (by rw [len]; omega) (len c s ▸ p4) G (a ▸ Z.format w hv) R (Z.met _ _ B' E)
      (fun t _ e h => ⟨_, (C t e h).1.2.trans (by norm_num), zero_dvd (sub_self _), by rw [(C t e h).1.1, Int.toNat_natCast]⟩) fun e h => ⟨(C _ e h).2.trans (if_pos rfl), still e h.ok h.card h.row⟩
    rw [a, planes, off _ _ _ (by simp) (by simp)] at A
    refine ⟨⟨fun t e h => ⟨same _ (.head _) e ▸ (C t e h).1.1, ?_⟩, fun e o ec er j hj es a m => same a (.tail _ (.tail _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, m⟩))) e ▸ still e o ec er j hj es a m⟩, A⟩
    rw [← (C t e h).2, closing_val q, closing_val q, off _ _ _ (by simp) (by simp)]
  have sizes {e} (o : Ok e) : e S.card < S.cards ∧ e S.slot < S.slots := ⟨Nat.lt_of_le_sub_one so.1.1 (o _), Nat.lt_of_le_sub_one so.1.2.2.1 (o _)⟩
  have pair c s (hc : c < S.cards) (hs : s < half S) : S.cards * s + c < n ∧ ¬S.cards * (half S + s) + c < n ∧ S.cards * (half S + s) + c - n = S.cards * s + c := by
    have := Nat.mul_le_mul_left S.cards (show s + 1 ≤ _ from hs); rw [mul_add_one] at this; rw [mul_add]; omega
  have A : Spells S K W l := ⟨fun e o => ((probe _ _ (sizes o).1 (sizes o).2).1.1 _ e ⟨o, rfl, rfl, rfl⟩).1, fun c hc s hs t ht => by
      obtain ⟨e, y⟩ := here hc hs ht; rw [← ((probe c s hc hs).1.1 t e y).2, closing_val q, y.card, y.slot, y.row], fun c hc s hs => by
      obtain ⟨a, d, f⟩ := pair c s hc hs; have y := (uv (S.cards * s + c)).2.1; have z := (uv (S.cards * (half S + s) + c)).2.1; have := ((tv (S.cards * s + c)).2.2.2.2.1.2 _ hb.1).trans_eq hb.2
      simp only [if_pos a, if_neg d, f, (after_valid k P (tv _)).2] at y z
      exact ⟨by simp only [l, r, withQuestion, y, z, hg, List.append_assoc], by rw [len]; omega, by simp only [len, r, Request.length, y] at this ⊢; omega⟩⟩
  have C e (o : Ok e) : (cleared S K).val W e = (x (e S.card) (e S.slot)).toNat := by
    rw [A.cleared k o]; split_ifs with hs; swap; · simp [x, hs]
    obtain ⟨a, d, f⟩ := pair _ _ (sizes o).1 hs; have z := uv (S.cards * (half S + e S.slot) + e S.card)
    have y : against S H w g (after S K g (t (S.cards * e S.slot + e S.card))) ↔ J w (l (e S.card) (half S + e S.slot)) := by
      unfold against; split_ifs with v
      · have right := Z.right w g _ _ z.1.1; have ten := Nat.le_of_lt (Nat.lt_of_sub_pos z.1.1.1)
        have y := (Y.named w g _ (u _).2 ten).2 (H.verdict w g (u _)) (by rw [marked, if_pos v]; exact right); rwa [z.2.2, if_neg d, f] at y
      have := z.2.1; rw [if_neg d, f] at this; simp only [Y.own v, decide_eq_true_iff, l, r, this]
    rcases (probe _ _ (sizes o).1 (show half S + e S.slot < _ by omega)).2 (Nat.le_add_right ..) with ⟨i, j⟩ | ⟨i, j⟩ <;> rw [i]; exacts [by simp [x, y.2 j], by simp [x, hs, mt y.1 j]]
  suffices fin : ∀ y : List ℕ → ℤ, (∀ l, 2 * |y l| < prime) → ∀ old, Ask old → Owns S.toTerms (update W heard y) old → (b.rules.Hold (reset V (update W heard y) W) → ∀ e, prime ∣ (unveilBy S (gated S (allBits S))).val W e) →
      Spec.Late.Kept { b with toBranch := onto S K b.toBranch } H more W L by
    rcases ask with ⟨i, text, a, c, rfl⟩ | ⟨i, hi, rfl⟩
    · have i1 : i < n := (List.getElem?_eq_some_iff.1 a).1.trans_le most; have e : t i = text := by simp [t, Option.mem_def.1 a]
      rw [own' _ _ (e ▸ tv i), show ownUnder _ _ n i = _ from funext₂ fun _ _ => if_neg i1.not_ge] at O
      refine fin (W heard) (D.1 _) _ (.inl ⟨i, _, at' i (by omega), (uv i).1.2, ?_⟩) (by rwa [update_eq_self]) fun _ e => ?_
      · rw [plain]; simp only [u, if_pos i1, e, if_pos (show b.claim w text.1 text.2 from c)]
      simp [unveilBy, so.2.2.2.2.2.1.2.1, show ∀ l, W ⟨.own, 0, "reveal"⟩ l = 0 from fun l => eq_of_small (y := 0) (by simpa [Request.own] using O _ keys.1 l) (D.1 ..) (by simp)]
    let told := said w g ((List.range (S.cards * S.slots)).map u) i; have under : told < 2 ^ S.flags := h.verdict m₀ ..
    have v := under.trans_le (Nat.pow_le_pow_right two_pos F0.2)
    refine fin (fun _ => told) (fun _ => by rw [prime_val]; simp; omega) _ (.inr ⟨i, hi, rfl⟩) (fun key m l => ?_) fun R e => ?_
    · by_cases y : key = "verdict"; exacts [by simp [y, unveilOwn, told], by simpa [unveilOwn, y] using O key m l]
    have hc := Nat.mod_lt i so.1.1; have hs := Nat.div_lt_of_lt_mul hi; have ei := Nat.div_add_mod i S.cards
    rw [unveil (V := reset V (update W heard _) W) (x := x) k hc hs (fun j => eq_of_small (by simpa [unveilOwn, ei] using O _ keys.1 [j]) (D.1 ..) (by split_ifs <;> simp)) ((mine ..).trans (update_of_ne (by simp) ..)) under (by rw [mine, update_self])
      (fun e o => ⟨fun a m => (R e o).zero a (has (List.mem_append_left _ m)), nofun, nofun⟩) (fun e o => ⟨fun a m => (R e o).zero a (has (List.mem_append_right _ m)), fun a m => (R e o).bits a (bits m), nofun⟩) (T.trans (by rw [reset, if_pos rfl])),
      show ite _ _ _ = answered S K H filler w g texts i from if_ctx_congr ((Nat.div_lt_iff_lt_mul so.1.1).trans (by rw [mul_comm])) (fun y => by rw [show told = H.verdict w g (u i) from (sd _ _ _ i y).trans (by rw [List.getD_eq_getElem?_getD, at' i hi]; rfl), (uv i).2.2, if_pos y]; simp [x, ei, Nat.div_lt_of_lt_mul y, t]) fun _ => rfl]
    simpa [unveilOwn] using (O _ keys.2 []).neg_right
  intro y tiny old ask o R
  obtain ⟨-, -, a, c, d, f⟩ := run _ (fun n l => by by_cases z : n = heard; exacts [by rw [z, update_self]; exact tiny l, by rw [update_of_ne z]; exact D.1 ..]) old ask o
  have same {X : World} (e : ∀ n, n.kind = .own → X n = W n) (n) (z : other n) : X n = reset V (update W heard y) X n := by
    replace z := of_decide_eq_true z; rw [reset, if_neg z.1]; split; exacts [(e n ‹_›).trans (update_of_ne z.2 ..).symm, rfl]
  have s1 := same (X := W) fun _ _ => rfl; have s2 := same (X := L) fun n z => B.same n (z ▸ nofun)
  refine ⟨.all (List.forall_mem_cons.2 ⟨Rules.Hold.alike s1 o1 fun e o => ⟨fun z m => (a e o).zero z (List.mem_filter.1 m).1, fun z m => (a e o).bits z (List.mem_filter.1 m).1, (a e o).within⟩, List.forall_mem_cons.2
    ⟨nine (fun e => (K.excess.val_congr e fun n m => off _ _ _ (free _ (.tail _ (.head _)) n m).1 (free _ (.tail _ (.head _)) n m).2).symm) (fun e o => ⟨fun z m => (a e o).zero z (has (List.mem_append_right _ m)), fun z m => (a e o).bits z (bits m), nofun⟩) (T.trans (by rw [reset, if_pos rfl])) C,
    List.forall_mem_singleton.2 fun e o => ⟨List.forall_mem_cons.2 ⟨R a e, List.forall_mem_append.2 ⟨A.copies k (based_append (based_append D).1).2 (hg ▸ P) o, List.forall_mem_flatMap.2 fun j m => List.forall_mem_map.2 fun z i => ?_⟩⟩, nofun, nofun⟩⟩⟩), c.alike s1 o2, d.alike s2 o3, f.alike s2 o4⟩
  have hj := List.mem_range.1 (List.mem_filter.1 m).1; have hs := (turn_lt so.1.2.2.1 so.2.2.2.1.2.2 hj o).2
  rw [Ex.val_mul, picked_any hs, closing_val q]; simp only [update_self, update_of_ne (show S.card ≠ S.slot by simp), update_of_ne (show S.row ≠ S.slot by simp), A.mark _ (sizes o).1 _ hs _ (Nat.lt_of_le_sub_one (by omega) (o S.row))]
  split_ifs with z; exacts [((probe _ _ (sizes o).1 hs).1.2 e o rfl z j hj rfl _ i).mul_left _, by simp]
theorem fulfils {b : Branch} {said : Tensors → Tensors → Texts → ℕ → ℕ} (sd : ∀ w g t, ∀ i < S.cards * half S, said w g t i = H.verdict w g (t.getD i ([], []))) (given : ∀ W, Spec.Based (b.data ++ X) W → Given W) (k : ok S K b) (lv : leaves S K ⟨b, [], [], {}, [], []⟩ H.promised {}) (Y : Hears S K J Q b Given) (Z : Backs S Q ⟨b, [], [], {}, [], []⟩ claim H)
    (h : Fulfils ({ b with claim }, H) M₀ (fun _ => X) (fun _ t => ∀ x ∈ t, (request x.1 x.2).Valid (loose S)) (fun _ => said) S.toTerms (S.cards * S.slots) (2 ^ S.flags)) :
    Fulfils (onto S K b, honestly S K H) M (fun _ => X) (fun _ t => t.length ≤ S.cards * half S ∧ ∀ x ∈ t, (request x.1 x.2).Valid S.toTerms)
      (fun _ => answered S K H filler) S.toTerms (S.cards * S.slots) (2 ^ Says.wide S) := by
  have no {L} : Both.Hold {} L := fun _ _ => ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, nofun⟩
  have := late_back hx m₀ plain own' fits (b := ⟨b, [], [], {}, [], []⟩) sd given k lv Y Z ⟨h.once, fun m w g t a c d f => ((h.batch m w g t a c d f).beside fun _ x => x ▸ nofun).mono (fun _ => .inl)
    fun L u W B D x y own ask O => (u W B.same D x y own ask O).imp_right (⟨·, no, no⟩), h.verdict⟩
  refine ⟨h.once, fun m w g t a c d f => ?_, this.verdict⟩
  obtain ⟨V, small, fill⟩ := this.batch m w g t a c d f
  exact ⟨fun n => if n.kind = .long then 0 else V n, fun n l => by dsimp only; split; exacts [by simp [prime], small _ _ ‹_›], fun W u D x y own ask O => (fill (fun n => if n.kind = .long then V n else W n)
    (fun n j => by split; rfl; exact (u n (j.resolve_right (‹¬_› ·.1))).trans (if_neg ‹_›)) W ⟨fun _ => (if_neg ·), nofun⟩ D x y own ask O).imp_right And.left⟩
omit hx plain own' fits
theorem twenty {t r Z} (v : (request (20 :: t) r).Valid Z) (gap) : (request (20 :: t) r).ScoredBy gap := by
  have n : (request (20 :: t) r).judged.card = (request (20 :: t) r).replyLength := by have := v.1; have := v.2.1; simp only [Request.judged, Nat.card_Ico, Request.replyLength]; omega
  refine ⟨(sum_le_card_nsmul _ _ _ fun _ _ => min_le_right ..).trans ?_, (card_filter_le ..).trans ?_, by simp [Request.E, request]⟩ <;> rw [n]
  · have : (request (20 :: t) r).G = (request (20 :: t) r).replyLength * Request.clip := min_eq_left (by simp only [request, List.headD_cons]; exact Nat.mul_le_mul_right _ (Nat.le_add_right ..))
    simp [this]
  · simp [Request.K, request]
theorem right {H w g p r} (v : (request p r).Valid S.toTerms) : S.IsRight w g p r ((S.honest H).verdict w g (p, r)) := (right_cool v.2.2.1).2 fun _ => by simp only [Model.honest]; refine sum_congr rfl fun _ _ => ?_; exact @if_congr _ _ _ (_) (_) _ _ _ _ (if_pos v).to_iff rfl rfl
abbrev slack (S : Model) : Model := { S with prompted := some 0 }
theorem backs {n} (hp : S.prompted = some n) (whole : S.rows ≤ 32 * S.toBatch.longest) (H : Body.Honest) {b : Branch} (e : (b.Format, b.claim, b.IsRight) = (S.Format, S.claim, S.IsRight)) :
    Backs S (fun _ => True) ⟨b, [], [], {}, [], []⟩ (slack S).claim ((slack S).honest H) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := b; cases e
  have e : S = { S with prompted := some n } := by rw [← hp]
  rw [e]; exact ⟨fun w p r h => ⟨loosen (S := { S with prompted := some n, rows := min S.rows (32 * S.toBatch.longest) }) rfl h.1, h.2⟩, fun w t r v => ⟨(min_eq_left whole).symm ▸ v, twenty v _⟩, fun w g p r v => right (S := slack S) v,
    fun _ _ _ _ _ => rfl, fun _ h => h.2, fun _ _ _ _ => trivial⟩
/-- **Integer functions**, short or long, fill the loose terms. -/
theorem slack_total {n most} {H : Body.Honest} (hp : S.prompted = some n) (ok : S.ok) (F : S.fits H most) (forced : S.body.ForcedOn S.toBatch S.Lined) (T : S.body.TotalOn H S.toBatch S.Lined) (reach : S.Reaches H most ∧ (S.gauged → S.bears S.rows)) (lim : S.Limited)
    {b : Branch} (e : (b.onceData, b.once, b.rules) = (S.branch.onceData, S.branch.once, S.rules)) (given : ∀ W, Spec.Based (b.data ++ X) W → Spec.Based S.branch.data W) (plain : ∀ m r, M₀.own m r = r.own S.toTerms) : let H := (slack S).honest H
    Fulfils ({ b with claim := (slack S).claim }, H) M₀ (fun _ => X) (fun _ t => ∀ x ∈ t, (request x.1 x.2).Valid (loose S)) (fun _ w g t i => H.verdict w g (t.getD i ([], []))) S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := b; cases e
  have e : S = { S with prompted := some n } := by rw [← hp]
  revert ok F forced T reach lim given plain; rw [e]; intro ok F forced T reach lim plain given
  have h := Model.total (S := slack S) ok F forced T reach lim
  exact ⟨h.once, fun m w g texts a b c f => (h.batch w g texts a b c f).imp fun W k D x y own ask => k (given W D) x y own (.inr (by simp only [plain] at ask; exact ask)), fun _ _ _ _ _ => h.verdict ..⟩
section
open Bf16
variable {A : Whole} {n : ℕ} (hp : A.manner.prompted = some n) {b : Late}
theorem right_floats {w g p r} (v : (request p r).Valid A.ends.toTerms) : A.IsRight w g p r (A.honest.verdict w g (p, r)) := fun _ => by simp only [Whole.honest]; refine sum_congr rfl fun _ _ => ?_; exact @if_congr _ _ _ (_) (_) _ _ _ _ (if_pos v).to_iff rfl rfl
abbrev slackly (A : Whole) : Whole := { A with manner := { A.manner with prompted := some 0 } }
include hp
theorem backs_floats (whole : A.ends.rows ≤ 32 * A.B.longest) (e : (b.Format, b.claim, b.IsRight) = (A.Format, A.claim, A.IsRight)) : Backs A.ends (b.exact.Met b.longData) b (slackly A).claim (slackly A).honest := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩ := b; cases e
  have e : A = { A with manner := { A.manner with prompted := some n } } := by rw [← hp]
  rw [e]; exact ⟨fun w p r h => ⟨loosen (S := { A.ends with prompted := some n, rows := min A.ends.rows (32 * A.B.longest) }) rfl h.1, h.2⟩, fun w t r v => ⟨(min_eq_left whole).symm ▸ v, twenty v _⟩,
    fun w g p r v => right_floats (A := slackly A) v, fun _ _ _ _ _ => rfl, fun _ => id, fun _ L B E => ⟨L, B, E⟩⟩
/-- So does bf16 without keys. -/
theorem slackly_total (ok : A.ok) (few : A.Z.sources < 2 ^ 100) (flat : A.B.packed = false) (e : (b.onceData, b.once, b.rules, b.longData, b.exact) = (A.late.onceData, A.late.once, A.late.rules, A.late.longData, A.late.exact))
    (given : ∀ W, Spec.Based (b.data ++ X) W → Spec.Based A.late.data W) (plain : ∀ m r, M₀.own m r = r.own A.ends.toTerms) : let H := (slackly A).honest
    FulfilsLate { b with claim := (slackly A).claim } H A.more M₀ (fun _ => X) (fun _ t => ∀ x ∈ t, (request x.1 x.2).Valid (loose A.ends)) (fun _ w g t i => H.verdict w g (t.getD i ([], []))) A.ends.toTerms (A.B.cards * A.B.slots) (2 ^ A.ends.flags) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _⟩ := b; cases e
  have e : A = { A with manner := { A.manner with prompted := some n } } := by rw [← hp]
  revert ok given plain; rw [e]; intro ok plain given
  have h := Whole.total (X := slackly A) ⟨ok.1, ok.2.1, ok.2.2.1, fun p => nomatch flat.symm.trans p⟩ few flat
  exact ⟨h.once, fun m w g texts a b c f => (h.batch w g texts a b c f).mono (fun _ => id) fun L k W B D x y own ask => k W B (given W D) x y own (.inr (by simp only [plain] at ask; exact ask)), fun _ _ _ _ _ => h.verdict ..⟩
end
end KL.Behind
