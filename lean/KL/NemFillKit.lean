-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NemFillKit.lean: settings that meet the gadgets' rules. -/
import KL.NemKit
import KL.SpecTotal
namespace KL.Nemotron
open Finset Function Spec
variable {W : World} {e : Env} {t : Cell} {b : ℕ → ℤ} {w f n k i : ℕ} {A x y : ℤ} {a : Ex}

/-- The planes from f on spell these numbers, where they fit, and then nothing. -/
def Spells (b : ℕ → ℤ) : ℕ → List (ℕ × ℤ) → Prop
  | f, [] => ∀ m, spell b f m = 0
  | f, q :: l => (0 ≤ q.2 → q.2 < 2 ^ q.1 → spell b f q.1 = q.2) ∧ Spells b (f + q.1) l
theorem spells_pack : ∀ l f {b : ℕ → ℤ}, (∀ k, b (f + k) = pack l k) → Spells b f l
  | [], _, _, h => fun _ => by simp [spell, h, pack]
  | (n, x) :: l, f, b, h => ⟨fun h0 h1 => (spell_congr fun k _ => by rw [h, zero_add]).trans (spell_pack_head.trans (Int.emod_eq_of_lt h0 h1)),
      spells_pack l _ fun k => by rw [add_assoc, h, pack, if_neg (by omega), Nat.add_sub_cancel_left]⟩
def Filled (W : World) (n : Nm) (g : List ℕ → List (ℕ × ℤ)) : Prop := ∀ (t : Cell) e l, t.table = n → vals e t.ixs = l → (∀ w, Bits (t.bits W e) w) ∧ Spells (t.bits W e) 0 (g l)
theorem fills_table (key g) : Fills (KeyedAt i [key]) (Filled · ⟨.cell, i, key⟩ g) :=
  (Fills.table key (P := fun l b => Spells b 0 (g l)) fun l => ⟨pack (g l), pack_bit _, spells_pack _ _ (by simp)⟩).imp fun W h t e l p q => by
    subst q; unfold Cell.bits; rw [p]; exact ⟨fun _ k _ => (h _).1 k, (h _).2⟩
def Stored (W : World) (n : Nm) (g : List ℕ → ℤ) : Prop := ∀ l, |g l| ≤ 2 ^ 126 → W n l = g l
/-- Tables and stored tensors under distinct keys. -/
theorem fills_all (ts : List (String × (List ℕ → List (ℕ × ℤ)))) (ss : List (String × (List ℕ → ℤ))) (h : (ts.map (·.1) ++ ss.map (·.1)).Nodup) :
    Fills (KeyedAt i (ts.map (·.1) ++ ss.map (·.1))) fun W => (∀ q ∈ ts, Filled W ⟨.cell, i, q.1⟩ q.2) ∧ ∀ q ∈ ss, Stored W ⟨.cell, i, q.1⟩ q.2 := by
  have all {α} {Q : String × α → World → Prop} (one : ∀ q, Fills (KeyedAt i [q.1]) (Q q)) (l : List (String × α)) (h : (l.map (·.1)).Nodup) : Fills (KeyedAt i (l.map (·.1))) fun W => ∀ q ∈ l, Q q W := by
    induction l with
    | nil => exact .none (by simp)
    | cons q l ih => exact ((one q).appendAt (ih h.of_cons) (by simpa using (List.nodup_cons.1 h).1)).imp fun W => (List.forall_mem_cons (p := (Q · W))).2
  exact (all (fun q => fills_table q.1 q.2) ts h.of_append_left).appendAt (all (fun q => Fills.tensor q.1 q.2) ss h.of_append_right) fun x p q => List.disjoint_of_nodup_append h p q
theorem laid_of {s z r} (h : ∀ w, Bits (t.bits W e) w) (hs : s ≠ 0 → spell (t.bits W e) w s = 0) (hz : ∀ a ∈ z, a.val W e = 0)
    (hr : ∀ q ∈ r, q.2.2.1 ≤ W q.1 (vals e q.2.1) ∧ W q.1 (vals e q.2.1) ≤ q.2.2.2 := by simp) : (laid t w s z r).At W e :=
  ⟨List.forall_mem_append.2 ⟨by split_ifs with c <;> simp [hs, c], fun a m => hz a m ▸ dvd_zero _⟩, List.forall_mem_singleton.2 (h _), hr⟩
theorem dvd_of {z : List Ex} (h : ∀ a ∈ z, a.val W e = 0) : ∀ a ∈ z, prime ∣ a.val W e := fun a m => h a m ▸ dvd_zero _
theorem none_of (h : ∀ w, Bits b w) (z : spell b f n = 0) : ∑ k ∈ range n, b (f + k) = 0 := sum_eq_zero fun _ hk => (h _).zero z (mem_range.1 hk) le_rfl

namespace Pieces
variable {P : Pieces}
def fields (P : Pieces) (A : ℤ) (l : List (ℕ × ℤ)) : List (ℕ × ℤ) := (P.widest, A - P.start (P.piece A)) :: (P.last, 2 ^ P.piece A / 2) :: l
theorem piece_is (ho : P.ok) (h0 : P.start 0 ≤ A) (h1 : A < P.start P.last + 2 ^ P.width P.last) : P.piece A ≤ P.last ∧ P.start (P.piece A) ≤ A ∧ A < P.start (P.piece A) + 2 ^ P.width (P.piece A) := by
  have a : P.piece A ≤ P.last := Nat.findGreatest_le _
  refine ⟨a, Nat.findGreatest_spec (P := (P.start · ≤ A)) (Nat.zero_le _) h0, ?_⟩
  rcases a.lt_or_eq with c | c
  · have := Nat.findGreatest_is_greatest (P := (P.start · ≤ A)) (k := P.piece A + 1) (Nat.lt_succ_self _) c
    rw [ho.1 _ c] at this; omega
  · rwa [c]
theorem lay_of {l} (ho : P.ok) (h : ∀ w, Bits b w) (s : Spells b f (P.fields A l)) (h0 : P.start 0 ≤ A) (h1 : A < P.start P.last + 2 ^ P.width P.last) : P.Lay b f A := by
  obtain ⟨p, q, r⟩ := piece_is ho h0 h1
  have := two_pow_le (ho.2.1 _ p).1; have := two_pow_le p; have := two_pow_pos (P.piece A); have := ho.2.2
  refine ⟨p, q, r, s.1 (by omega) (by dsimp only; omega), fun j hj => ?_⟩
  rw [(h _).bit_spell hj le_rfl, show spell b (f + P.widest) P.last = _ from s.2.1 (by omega) (by dsimp only; omega)]
  exact (show ∀ E ≤ 128, ∀ j < 128, bit (2 ^ E / 2) j = if j + 1 = E then 1 else 0 by decide +kernel) _ (by omega) _ (by omega)
theorem Lay.keeps (ho : P.ok) (h : ∀ w, Bits (t.bits W e) w) (L : P.Lay (t.bits W e) f A) : ∀ a ∈ P.entry t f, a.val W e = 0 := by
  simp only [entry, List.forall_mem_append, List.forall_mem_map, Ex.val_mul, L.pick, val_ones]
  refine ⟨?_, fun w _ => ?_⟩
  · split_ifs; · simp
    simp only [List.forall_mem_singleton, Ex.val_mul, Ex.val_sub, val_ones, sum_congr rfl fun j hj => L.marks j (mem_range.1 hj)]
    cases P.piece A <;> simp +contextual
  · split_ifs with c; swap; · simp
    have := L.low; have := L.high
    rw [none_of h (by rw [← (spell_cut (h _) f P.widest w (c ▸ (ho.2.1 _ L.le).1) le_rfl).1, L.offset, Int.ediv_eq_zero_of_lt (by omega) (by rw [← c]; omega)]), mul_zero]
end Pieces

theorem round_of {total cut l} (h : ∀ w, Bits (t.bits W e) w) (s : Spells (t.bits W e) f ((total + 1, A + (2 ^ total + 2 ^ cut / 2)) :: l)) (ha : a.val W e = A)
    (hA : |A| + 2 ^ cut / 2 < 2 ^ total) (hc : cut ≤ total ∧ total ≤ 100 := by omega) : (roundRule t f total cut a).val W e = 0 ∧ (rounded t f total cut).val W e = near A cut := by
  have := le_abs_self A; have := neg_abs_le A; have := two_pow_pos cut; have := two_pow_le hc.2
  have z : (roundRule t f total cut a).val W e = 0 := by
    have := s.1 (by omega) (by rw [pow_succ]; omega)
    simp only [roundRule, Ex.val_sub, Ex.val_add, Ex.val_num, Cell.val_number, ha] at *; omega
  exact ⟨z, ha ▸ round_forces (h _) (z ▸ dvd_zero _) (by rw [ha]; omega) hc le_rfl⟩
def divided (q r : ℕ) (N D : ℤ) : List (ℕ × ℤ) := [(q, N / D), (r, N % D), (r, D - 1 - N % D)]
theorem divide_of {q r N D} {n d : Ex} (s : Spells (t.bits W e) f (divided q r N D)) (hn : n.val W e = N) (hd : d.val W e = D) (h0 : 0 ≤ N) (h1 : 0 < D) (h2 : D ≤ 2 ^ r) (h3 : N < 2 ^ q * D) :
    (∀ a ∈ divide t f q r n d, a.val W e = 0) ∧ spell (t.bits W e) f q = N / D := by
  have := Int.emod_nonneg N h1.ne'; have := Int.emod_lt_of_pos N h1
  have p : spell _ f q = N / D := s.1 (Int.ediv_nonneg h0 h1.le) (Int.ediv_lt_of_lt_mul h1 h3)
  have u : spell _ (f + q) r = N % D := s.2.1 (by omega) (by dsimp only; omega)
  have v : spell _ (f + q + r) r = D - 1 - N % D := s.2.2.1 (by omega) (by dsimp only; omega)
  simp only [divide, List.forall_mem_cons, Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_one, Cell.val_number, p, u, v, hn, hd]
  exact ⟨⟨by ring, by linear_combination Int.mul_ediv_add_emod N D, by simp⟩, trivial⟩
def rectifying (low coarse fine : ℕ) (A : ℤ) : List (ℕ × ℤ) := let b := A + (2 ^ (low - 1) + 2 ^ (low - fine - 1))
  [(low, b % 2 ^ low), (coarse, max (b / 2 ^ low) 0), (coarse, max (-(b / 2 ^ low)) 0)]
end KL.Nemotron
