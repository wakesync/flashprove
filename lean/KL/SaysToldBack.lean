-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysToldBack.lean: the policy's tables can be filled, and a branch that tells some bits owes no more for completeness. -/
import KL.SaysTold
import KL.BridgeLateBackOk
import KL.SpecBeside
import KL.ModelFill
namespace KL.Says
open Finset Function Spec Ends Model Bridge
open StatementLanguage (Policy)
variable {S : Model} {place : String → ℕ} {β : ℕ → ℕ → ℕ → ℕ → Bool} {x y : Sum} {n : ℕ}
def tables (a b : ℕ) : List Nm := (List.range' a (b - a)).map fun i => cell ("safeguard/policy" ++ i.repr)
theorem mem_tables {a b m} : m ∈ tables a b ↔ ∃ i, (a ≤ i ∧ i < b) ∧ cell ("safeguard/policy" ++ i.repr) = m := by
  simp only [tables, List.mem_map, List.mem_range'_1]; exact exists_congr fun i => and_congr_left' (by omega)
theorem join {a b c Q Q'} (h : Fills (· ∈ tables a b) Q) (h' : Fills (· ∈ tables b c) Q') (le : a ≤ b ∧ b ≤ c) : Fills (· ∈ tables a c) fun W => Q W ∧ Q' W := by
  simp only [mem_tables] at *
  refine (h.and h' ?_).mono (by rintro _ (⟨i, _, e⟩ | ⟨i, _, e⟩) <;> exact ⟨i, by omega, e⟩) fun _ => id
  rintro _ ⟨i, _, rfl⟩ ⟨j, _, e⟩; have := Nat.repr_injective (String.append_right_inj _ |>.1 (Nm.mk.inj e).2.2); omega
def Flagged (S : Model) (β : ℕ → ℕ → ℕ → ℕ → Bool) (W : World) : Prop := ∀ c ≤ S.cards - 1, ∀ s ≤ S.slots - 1, ∀ t ≤ S.rows - 1, ∀ j < wide S, W (cell "safeguard/verdict") [S.verdictBits, c, s, t, j] = (β c s t j).toNat
def Lays (S : Model) (β : ℕ → ℕ → ℕ → ℕ → Bool) (x : Sum) (n : ℕ) : Prop := (n ≤ x.next ∧ 0 < x.count) ∧ ∃ f : ℕ → ℕ → ℕ → ℤ, (∀ c s t, 0 ≤ f c s t ∧ f c s t ≤ x.count) ∧
  Fills (· ∈ tables n x.next) fun W => Flagged S β W → x.rules.Hold W ∧ ∀ c ≤ S.cards - 1, ∀ s ≤ S.slots - 1, ∀ t ≤ S.rows - 1, Is S W c s t x.sum (f c s t)
theorem Lays.table {least} (h : Lays S β x n) (le : least ≤ x.count) : Lays S β (x.table S least) n := by
  obtain ⟨a, f, b, F⟩ := h
  let g c s t := bit (f c s t - least + 2 ^ x.count.size)
  have T : Fills (· ∈ tables x.next (x.next + 1)) fun W => ∀ k c s t, W (cell ("safeguard/policy" ++ x.next.repr)) [k, c, s, t] = g c s t k :=
    ⟨fun _ l => g (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) (l.getD 0 0), fun _ _ => by simp only [g, bit, prime_val, Int.abs_eq_natAbs]; omega, fun W w k c s t => by rw [w _ (mem_tables.2 ⟨_, by omega, rfl⟩)]; rfl⟩
  refine ⟨⟨a.1.trans (Nat.le_succ _), one_pos⟩, (g · · · x.count.size), fun c s t => (bit_bits _ _).le (Nat.lt_succ_self _), (join F T ⟨a.1, Nat.le_succ _⟩).imp fun W ⟨u, v⟩ k =>
    ⟨append_hold (u k).1 fun e o => lay_fit (funext fun k => by simpa [entry, planes] using v k ..) (by rw [Ex.val_add, Ex.val_sub, (u k).2 _ (o S.card) _ (o S.slot) _ (o S.row) e _ rfl rfl (by simp)]; rfl) ?_, fun c _ s _ t _ e r i j l => (entry_is (more := []) e r i j l).trans (v ..)⟩⟩
  have := b (e S.card) (e S.slot) (e S.row); have : (x.count : ℤ) < 2 ^ x.count.size := by exact_mod_cast Nat.lt_size_self _
  rw [pow_succ]; omega
theorem Lays.add (h : Lays S β x n) (h' : Lays S β y x.next) (one : y.count = 1) : Lays S β (x.add y) n := by
  obtain ⟨a, f, b, F⟩ := h; obtain ⟨a', f', b', F'⟩ := h'
  exact ⟨⟨a.1.trans a'.1, Nat.succ_pos _⟩, f + f', fun c s t => by have := b c s t; have := b' c s t; simp [Sum.add]; omega, (join F F' ⟨a.1, a'.1⟩).imp fun W ⟨u, v⟩ k =>
    ⟨append_hold (u k).1 (v k).1, fun c i s j t l e r o p q => congrArg₂ (· + ·) ((u k).2 c i s j t l e r o p q) ((v k).2 c i s j t l e r o p q)⟩⟩
theorem lays (eight : ∀ x, place x < wide S) : ∀ p n, let x := summed S place p n; Lays S β x n ∧ (x.close S p).count = 1 ∧ Lays S β (x.close S p) n := by
  intro p; induction p with intro n
  | constant b => have : Lays S β (summed S place (.constant b) n) n := ⟨⟨le_rfl, one_pos⟩, fun _ _ _ => b.toNat, by cases b <;> simp [summed], .none fun _ _ => ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩⟩
                  exact ⟨this, rfl, this⟩
  | bit a => have : Lays S β (summed S place (.bit a) n) n := ⟨⟨le_rfl, one_pos⟩, fun c s t => (β c s t (place a)).toNat, fun c s t => by simp [summed, Bool.toNat_le],
                .none fun _ k => ⟨fun _ _ => ⟨nofun, nofun, nofun⟩, fun c i s j t l e r o p q => (entry_is (more := [_]) e r o p q).trans (k c i s j t l _ (eight a))⟩⟩
             exact ⟨this, rfl, this⟩
  | not a ih =>
    obtain ⟨-, o, a', f, b, F⟩ := ih n
    have : Lays S β (summed S place (.not a) n) n := ⟨a', 1 - f, fun c s t => by have := b c s t; simp [summed, o] at *; omega, F.imp fun W u k => ⟨(u k).1, fun c i s j t l e r o p q => by simp [summed, (u k).2 c i s j t l e r o p q]⟩⟩
    exact ⟨this, o, this⟩
  | and a b iha ihb | or a b iha ihb =>
    intro x; suffices k : Lays S β x n from ⟨k, rfl, k.table (by have := k.1.2; simp only [needs]; omega)⟩
    exact .add (by split_ifs; exacts [(iha n).1, (iha n).2.2]) (ihb _).2.2 (ihb _).2.1
theorem chained (eight : ∀ x, place x < wide S) : ∀ l n, n ≤ pastParts S place l n ∧ Fills (· ∈ tables n (pastParts S place l n)) fun W => Flagged S β W → ∀ x ∈ partsFrom S place l n, x.rules.Hold W
  | [], _ => ⟨le_rfl, .none fun _ _ => nofun⟩
  | x :: l, n => by
    obtain ⟨⟨a, -⟩, _, -, F⟩ : Lays S β (onePart S place x n) n := by
      obtain x | p := x; · exact (lays eight (.bit x) n).1
      have := lays (S := S) (β := β) eight p n; simp only [onePart, _root_.Sum.elim_inr]; unfold decided; split_ifs; exacts [this.1.table this.1.1.2, this.2.2]
    obtain ⟨b, F'⟩ := chained eight l (onePart S place x n).next
    exact ⟨a.trans b, (join F F' ⟨a, b⟩).imp fun W u k => List.forall_mem_cons.2 ⟨(u.1 k).1, u.2 k⟩⟩
variable (K : Telling) (S place)
def Telling.spare (n : Nm) : Bool := n ∉ heard :: tables 0 (pastParts S place K.items 0)
/-- The branch has the bit check's rule, and leaves the policy's tables alone. -/
def Telling.apart (b : Branch) (A : Seat := .of S) : Bool := A.form (gated S (allBits S)) ∈ b.rules.zero ∧ b.rules.only (fun n => n = heard ∨ K.spare S place n) ∧ b.data.all (K.spare S place ·.1) ∧ 0 < S.slots
def Telling.reset (V : World) (u : List ℕ → ℤ) (W : World) : World := fun n => if K.spare S place n then W n else if n = heard then u else V n
abbrev Telling.share (all : ℕ) : ℕ := number (K.bits (all.testBit <| place ·))
abbrev Telling.shareAt (i all : ℕ) : ℕ := if S.prompted.isSome ∧ S.cards * (S.slots / 2) ≤ i then 0 else K.share place all
variable {K S place}
theorem Telling.shareAt_none (h : S.prompted = none) : K.shareAt S place = fun _ => K.share place := by funext i all; simp [shareAt, h]
theorem Telling.refill {b A D slots} (k : K.ok S b A) (apart : K.apart S place b A) (eight : ∀ x, place x < wide S) (V : World) (reads : A.Reads S D slots) (deaf : heard ∉ D.map (·.1)) : ∃ U : World, (∀ n l, 2 * |V n l| < prime → 2 * |U n l| < prime) ∧ (∀ n, K.spare S place n → U n = V n) ∧
    ∀ W : World, (∀ n, n.kind = .cell → W n = U n) → Spec.Based D W → ∀ own old, Owns A.terms W own →
      (old = own ∧ ∀ l, own "reveal" l = 0) ∨ (∃ i < slots, ∃ all < 2 ^ wide S, old = unveilOwn i all ∧ own = unveilOwn i (K.shareAt S place i all)) →
      ∃ u, (∀ l, 2 * |u l| < prime) ∧ Owns A.terms (K.reset S place V u W) old ∧ (b.rules.Hold (K.reset S place V u W) → (K.on S place b A).rules.Hold W) := by
  obtain ⟨only, away, bits, ⟨fl, two⟩, few, small, q, sz⟩ := k; have := wide_le fl; obtain ⟨has, quiet, -, some⟩ := of_decide_eq_true apart
  have keys : "reveal" ∈ A.terms.keys ∧ "verdict" ∈ A.terms.keys := by simp [Terms.keys, q]
  let β c s t j : Bool := V (cell "safeguard/verdict") [S.verdictBits, c, s, t, j] = 1
  obtain ⟨T, tiny, fill⟩ : Fills (· ∈ tables 0 (pastParts S place K.items 0)) fun W => Flagged S β W → ∀ x ∈ K.parts S place, x.rules.Hold W := (chained eight K.items 0).2
  have cells {n} (m : ¬K.spare S place n) : n = heard ∨ n.kind = .cell := (List.mem_cons.1 (by simpa only [spare, decide_eq_true_eq, not_not] using m)).imp_right fun m => by obtain ⟨_, _, rfl⟩ := mem_tables.1 m; rfl
  refine ⟨fun n => if K.spare S place n then V n else T n, fun n l h => by dsimp only; split; exacts [h, tiny ..], fun _ => (if_pos ·), fun W c BD own old O ask => ?_⟩
  have tiny := BD.1
  have flag : K.spare S place (cell "safeguard/verdict") := by
    simp only [Rules.only, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at quiet; exact (quiet.1.2 _ bits).resolve_left nofun
  have mine {key} (m : key ≠ "verdict") : K.spare S place ⟨.own, 0, key⟩ := by_contra fun n => (cells n).elim (m <| Nm.mk.inj · |>.2.2) nofun
  have lost : ¬K.spare S place heard := by simp [spare]
  suffices h : ∀ u, b.rules.Hold (K.reset S place V u W) → b.rules.Hold (update W heard u) ∧ Flagged S β W ∧ (∀ x ∈ K.parts S place, x.rules.Hold W) ∧
      ((∀ e, Ok e → prime ∣ (A.form (gated S (spelt ((K.parts S place).map (·.sum))))).val W e) → (K.on S place b A).rules.Hold W) by
    rcases ask with ⟨rfl, mute⟩ | ⟨i, lt, all, lt', rfl, rfl⟩
    · refine ⟨W heard, tiny _, fun key m l => by by_cases y : key = "verdict"; exacts [by simpa [reset, y, lost] using O key m l, by simpa [reset, mine y] using O key m l], fun H => (h _ H).2.2.2 fun e _ => ?_⟩
      exact (reads.1 W _ e fun l => eq_of_small (mute l ▸ O _ keys.1 l) (tiny ..) (by simp)).symm ▸ dvd_zero _
    refine ⟨fun _ => all, fun _ => by rw [prime_val]; simp; omega, fun key m l => by by_cases y : key = "verdict"; exacts [by simp [reset, y, lost, unveilOwn], by simpa [reset, mine y, unveilOwn, y] using O key m l], fun H => ?_⟩
    obtain ⟨H, F, P, done⟩ := h _ H
    obtain ⟨c, s, t, at', half, read⟩ := reads.2 i lt
    have N (j) : W ⟨.own, 0, "reveal"⟩ [j] = if j = i then 1 else 0 := eq_of_small (by simpa [unveilOwn] using O _ keys.1 [j]) (tiny ..) (by split_ifs <;> simp)
    replace F := F c (by omega) s (by omega) t (by omega)
    have cut : (S.prompted.isSome ∧ S.cards * (S.slots / 2) ≤ i) = (S.prompted.isSome ∧ S.slots / 2 ≤ s) := propext (and_congr_right fun y => by have := half y; omega)
    have same (y : ¬(S.prompted.isSome ∧ S.slots / 2 ≤ s)) : Nat.ofBits (fun j : Fin (wide S) => β c s t j) = all := by
      have z := (H _ ok_zero).zero _ has; have : Nat.ofBits (fun j : Fin (wide S) => β c s t j) < 2 ^ wide S := Nat.ofBits_lt_two_pow _
      rw [read _ _ _ _ ⟨fun n l => by by_cases y : n = heard; exacts [by rw [y, update_self, prime_val]; simp; omega, by simpa [y] using tiny n l], fun d o l w => (congrFun (update_of_ne (fun e : d.1 = heard => deaf (List.mem_map.2 ⟨_, o, e⟩)) ..) l).trans (BD.2 d o l w)⟩ ok_zero (by simpa using N) ((all_is fun n o => .trans (by simp) (F n o)).gated (two · |>.2)), update_self, if_neg y] at z
      have := near_eq z; omega
    refine done fun e he => ?_
    rw [read W _ _ _ BD he N ((parts_are at' (bit := (β c s t <| place ·)) (fun x => F _ (eight x)) small P).gated (two · |>.2)), show ite _ _ _ = (K.shareAt S place i all : ℤ) by
      simp only [shareAt, cut]; split_ifs with y; rfl; simp only [share, ← same y, Nat.testBit_ofBits_lt _ _ (eight _)]]
    simpa [unveilOwn] using (O _ keys.2 []).neg_right
  intro u H
  replace H : b.rules.Hold (update W heard u) := H.alike (fun n m => by
    rcases of_decide_eq_true m with rfl | m; exacts [by simp [reset, lost], by rw [reset, if_pos m, update_of_ne (by rintro rfl; exact lost m)]]) quiet
  have F : Flagged S β W := fun a i s j t l f m => by simpa [β, c (cell _) rfl, flag] using flag_bit H bits ⟨i, j, l⟩ m
  have P := fill W (fun n m => have : ¬K.spare S place n := by simp [spare, m]
    let ⟨_, _, e⟩ := mem_tables.1 m; (c n (e ▸ rfl)).trans (if_neg this)) F
  simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at away
  exact ⟨H, F, P, fun R => .all (List.forall_mem_cons.2 ⟨fun e o => ⟨List.forall_mem_cons.2 ⟨R e o, fun a m => a.val_congr e (fun n x => update_of_ne (ne_of_mem_of_not_mem x (of_decide_eq_true (List.mem_filter.1 m).2)) u W) ▸ (H e o).zero a (List.mem_filter.1 m).1⟩,
    fun x m => by simpa only [Cell.bits, update_of_ne (away.1.1 x m)] using (H e o).bits x m, fun x m => update_of_ne (away.1.2 x m) u W ▸ (H e o).within x m⟩, List.forall_mem_map.2 P⟩)⟩
variable {p slots few : ℕ} {M : Modes p} {E : M.Mode → Data} {places : M.Mode → Texts → Prop} {said : M.Mode → Tensors → Tensors → Texts → ℕ → ℕ} {H : Branch.Honest} (eight : ∀ x, place x < wide S)
  (z : slots = (if S.packed then S.spans else 1) * (S.cards * S.slots) ∧ 2 ^ (K.bits fun _ => false).length ≤ few) (mute : ∀ m, (∀ q ∈ E m, q.1.kind = .data) ∧ ∀ r i l, M.own m r i "reveal" l = 0)
include eight mute
theorem Telling.lateAt {b : Late} {more A} (z : (∀ m, A.Reads S (b.data ++ E m) slots) ∧ 2 ^ (K.bits fun _ => false).length ≤ few) (k : K.ok S b.toBranch A) (apart : K.apart S place b.toBranch A) (quiet : (H.promised.only (K.spare S place) ∧ b.longData.all (·.1.kind = .long)) ∧ b.exact.reads (K.spare S place) ∧ more.reads (K.spare S place))
    (h : FulfilsLate b H more M E places said A.terms slots (2 ^ wide S)) : FulfilsLate { b with toBranch := K.on S place b.toBranch A } H more M E places (fun m w g t i => K.shareAt S place i (said m w g t i)) A.terms slots few := by
  refine ⟨h.once, fun m w g texts a c d f => ?_, fun _ _ _ _ _ => lt_of_lt_of_le (by unfold shareAt; split; exacts [Nat.two_pow_pos _, (number_lt _).trans_eq (by simp [Telling.bits])]) z.2⟩
  obtain ⟨V, small, fill⟩ := h.batch m w g texts a c d f
  obtain ⟨U, tiny, same, back⟩ := K.refill k apart eight V (z.1 m) fun y => by
    obtain ⟨q, o, e⟩ := List.mem_map.1 y; exact (List.mem_append.1 o).elim (fun o => k.2.1 (List.mem_append_right _ (List.mem_map.2 ⟨_, o, e⟩))) fun o => by have := (mute m).1 q o; rw [e] at this; cases this
  have kind {n : Nm} (x : n.kind ≠ .own ∧ n.kind ≠ .cell) : K.spare S place n := decide_eq_true fun m => (List.mem_cons.1 m).elim (x.1 <| · ▸ rfl) fun m => let ⟨_, _, e⟩ := mem_tables.1 m; x.2 (e ▸ rfl)
  refine ⟨U, fun n l x => tiny n l (small n l x), fun L laid W B D hw hg own ask O => ?_⟩
  replace back old := back W (fun n x => (B.same n (x ▸ nofun)).symm.trans (laid n (.inl x))) D own old O
  obtain ⟨old, ask', u, y, O', done⟩ : ∃ old, ((∃ i, ∃ text ∈ texts[i]?, b.claim w text.1 text.2 ∧ old = M.own m (request text.1 text.2) i) ∨ ∃ i < slots, old = unveilOwn i (said m w g texts i)) ∧
      ∃ u, (∀ l, 2 * |u l| < prime) ∧ Owns A.terms (K.reset S place V u W) old ∧ (b.rules.Hold (K.reset S place V u W) → (K.on S place b.toBranch A).rules.Hold W) :=
    ask.elim (fun x => ⟨own, .inl x, back own (.inl ⟨rfl, let ⟨_, _, _, _, e⟩ := x; e ▸ (mute m).2 _ _⟩)⟩) fun ⟨i, lt, e⟩ => ⟨_, .inr ⟨i, lt, rfl⟩, back _ (.inr ⟨i, lt, _, h.verdict .., rfl, e⟩)⟩
  have off (X n) (x : K.spare S place n) : X n = K.reset S place V u X n := (if_pos x).symm
  have := fill (K.reset S place V u L) (fun n x => by unfold reset; split_ifs with i j; exacts [(laid n x).trans (same n i), by subst j; simp at x, rfl]) (K.reset S place V u W)
    ⟨fun n x => by simp only [reset, B.same n x], fun q x l j => off L q.1 (kind (by simp [of_decide_eq_true (List.all_eq_true.1 quiet.1.2 q x)])) ▸ B.data q x l j⟩
    ⟨fun n l => by unfold reset; split_ifs with i; exacts [D.1 .., y _, small _ _ fun x => i (kind (by simp [x]))], fun q x l j => off W _ ((List.mem_append.1 x).elim (List.all_eq_true.1 (of_decide_eq_true apart).2.2.1 q) fun x => kind (by simp [(mute m).1 q x])) ▸ D.2 q x l j⟩
    (hw ▸ funext₂ fun _ _ => (off W _ (kind (by simp))).symm) (hg ▸ funext₂ fun _ _ => (off W _ (kind (by simp))).symm) old ask' O'
  exact ⟨done this.1, this.2.1.alike (off W) quiet.1.1, this.2.2.1.alike (off L) quiet.2.1, this.2.2.2.alike (off L) quiet.2.2⟩
include z
theorem Telling.late {b : Late} {more} (k : K.ok S b.toBranch) (apart : K.apart S place b.toBranch) (quiet : (H.promised.only (K.spare S place) ∧ b.longData.all (·.1.kind = .long)) ∧ b.exact.reads (K.spare S place) ∧ more.reads (K.spare S place))
    (h : FulfilsLate b H more M E places said S.toTerms slots (2 ^ wide S)) : FulfilsLate { b with toBranch := K.on S place b.toBranch } H more M E places (fun m w g t i => K.shareAt S place i (said m w g t i)) S.toTerms slots few :=
  Telling.lateAt eight mute ⟨fun _ => k.reads z.1, z.2⟩ k apart quiet h
theorem Telling.fulfils {b} (k : K.ok S b) (apart : K.apart S place b) (quiet : H.promised.only (K.spare S place)) (h : Fulfils (b, H) M E places said S.toTerms slots (2 ^ wide S)) :
    Fulfils (K.on S place b, H) M E places (fun m w g t i => K.shareAt S place i (said m w g t i)) S.toTerms slots few := by
  have no {L} : Both.Hold {} L := fun _ _ => ⟨⟨nofun, nofun, nofun⟩, nofun, nofun, nofun⟩
  have := K.late eight z mute (b := ⟨b, [], [], {}, [], []⟩) (more := {}) k apart ⟨⟨quiet, rfl⟩, rfl, rfl⟩ ⟨h.once, fun m w g t a c d f => ((h.batch m w g t a c d f).beside fun _ x => x ▸ nofun).mono (fun _ => .inl)
    fun L u W B D x y own ask O => (u W B.same D x y own ask O).imp_right (⟨·, no, no⟩), h.verdict⟩
  refine ⟨h.once, fun m w g t a c d f => ?_, this.verdict⟩
  obtain ⟨V, small, fill⟩ := this.batch m w g t a c d f
  exact ⟨fun n => if n.kind = .long then 0 else V n, fun n l => by dsimp only; split; exacts [by simp [prime], small _ _ ‹_›], fun W u D x y own ask O => (fill (fun n => if n.kind = .long then V n else W n)
    (fun n j => by split; rfl; exact (u n (j.resolve_right (‹¬_› ·.1))).trans (if_neg ‹_›)) W ⟨fun _ => (if_neg ·), nofun⟩ D x y own ask O).imp_right And.left⟩
end KL.Says
