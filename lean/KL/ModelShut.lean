-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ModelShut.lean: what the rule on the shut row forces by itself, for a verifier that doesn't refuse long requests. -/
import KL.Bf16Packed
import KL.ClassRules
namespace KL.Ends.Model
open Finset Function Spec
variable {S : Model} {L : Starts} {W : World} {c s t j n : ℕ} {r : Request}
/-- The rule, for row n. -/
def shutAt (S : Model) (n : ℕ) : Ex := S.byPosition 40 (fun l => .tie (radix l) (num n)) * (S.closing + S.judged)
/-- The rules on marks and clients that all functions share. -/
structure Ended (S : Model) (W : World) : Prop where
  marks : S.markRules.Hold W
  patterns : S.patternRules.Hold W
  told : ∀ j < S.turns, ∀ e, Ok e → Bits ((S.score j).bits W e) (36 + S.high) ∧ prime ∣ (S.told j "G" [] (S.near j + S.pad j) (.sum S.row)).val W e ∧
    prime ∣ (S.told j "judged" [.on [S.row]] (S.sign j 0 + S.sign j 1)).val W e ∧ (S.question ≠ 0 → prime ∣ (S.told j "closing" [.on [S.row]] (S.picked j S.sixth)).val W e)
theorem ended_of (q : S.question ≠ 0) (H : S.rules.Hold W) : Ended S W := by
  have G : S.guardRules.Hold W := H.of_all (by simp [q])
  refine ⟨G.of_all (.head _), G.of_all (.tail _ (.head _)), fun j m e o => ?_⟩
  have X := (head_of H m).1; have Y (q) := ((head_of H m).2 q e o).zero _ (.tail _ (.tail _ (.head _)))
  unfold headRules at X; split_ifs at X
  on_goal 1 => replace X := (bent_iff.1 X).1
  all_goals replace X := X e o; simp only [turnRules, raceRules, show S.counted j = [_, _, _, _, _, _, _, _] from rfl, all_at, List.forall_mem_cons, at_iff] at X
  exacts [⟨fun k l => X.2.1.2.1 k (by omega), X.2.1.1.2.2.2.2.2.1, X.2.1.1.2.2.2.2.2.2.2.2.2.1, Y⟩, ⟨fun k l => X.2.2.1.2.1 k (by omega), X.2.2.1.1.2.2.2.1, X.2.2.1.1.2.2.2.2.2.2.2.1, Y⟩]
theorem shutAt_zero (H : S.markRules.Hold W) (z : S.shut ≠ 0) (e) (o : Ok e) : prime ∣ (S.shutAt S.shut).val W e :=
  (H.of_all (.tail _ (.tail _ (.head _))) e o).zero _ (by simp [shutting, z, shutAt])
/-- The question's last mark isn't in that row. -/
theorem Marked.beside (A : Marked S W c s) (q : S.question ≠ 0) (H : ∀ e, Ok e → prime ∣ (S.shutAt n).val W e) (ht : t < S.rows) (last : Model.marks W c s t S.question = 1) : t ≠ n := by
  rintro rfl
  obtain ⟨e, h, -⟩ := A.here ht
  have b := (judged_bits (A.marking q).2 (h.set (v := two) (i := 1) (by simp)).ok).le one_pos
  have d := H e h.ok
  simp [shutAt, byPosition_flat A.ok, closing, q, planes, h.card, h.slot, h.row, last] at d b
  have := zero_of_le d (by omega) (by omega); omega
/-- A client's number fixes the last mark. -/
theorem Marked.last (A : Marked S W c s) (q : S.question ≠ 0) (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) (room : r.length + S.question ≤ S.rows)
    (T : ∀ j < S.turns, ∀ e, Ok e → prime ∣ (S.told j "closing" [.on [S.row]] (S.picked j S.sixth)).val W e) : Model.marks W c s (r.length + S.question - 1) S.question = 1 := by
  obtain ⟨j, j0, j1, j2⟩ := turn_of A.ok.2.2.2.1.2.2 A.slot
  obtain ⟨e, h, -⟩ := A.here (t := r.length + S.question - 1) (by omega)
  replace h := h.set (v := S.its j) (i := s - S.first j) (by simp; omega)
  generalize hg : update e (S.its j) (s - S.first j) = e' at h
  have g : e' (S.its j) = s - S.first j := by simp [← hg]
  have d := A.told O j1 j2 h g (by simp [Terms.keys, q]) (T j j0 _ h.ok)
  have b1 := (((A.marking q).1.of_all (.tail _ (.head _)) _ (h.set (v := S.step) (i := S.question) (by simp)).ok).bitsOf (.head _)).le one_pos
  have b2 := (judged_bits (A.marking q).2 (h.set (v := two) (i := 0) (by simp)).ok).le one_pos
  rw [id, picked_val h A.slot (by omega)] at d
  simp [sixth, closing, q, planes, h.card, h.slot, h.row, Request.own, Request.closer, apply_ite (Ex.val W · e')] at d b1 b2
  have d := near_eq d (by split_ifs <;> omega) (by split_ifs <;> omega)
  simp only [Model.marks]; split_ifs at d <;> omega
/-- The terms of a verifier that doesn't know of the shut row. -/
abbrev _root_.KL.Ends.Terms.opened (Z : Terms) : Terms := { Z with shut := 0 }
/-- **In a slot of its own.** -/
theorem Ended.flat (E : Ended S W) (A : Seat S W c s) (q : S.question ≠ 0) (z : S.shut ≠ 0) (few : S.rows ≤ S.shut + 1) (V : r.Valid S.toTerms.opened)
    (O : Owns S.toTerms W (r.own S.toTerms (S.cards * s + c))) : r.length + S.question ≤ S.shut := by
  have M : Marked S W c s := ⟨A, fun _ => ⟨E.marks, E.patterns⟩⟩
  have room : r.length + S.question ≤ S.rows := V.2.2.2.2.2.1.trans_eq (congrArg (_ + ·) (if_neg q))
  have := M.beside q (shutAt_zero E.marks z) (by omega) (M.last q O room fun j m e o => (E.told j m e o).2.2.2 q); omega
theorem Run.shutAt {V f k} (A : Run S L W V c s f k j) (n) : Same S W V c s f k j ((S.alone k).shutAt n) (S.shutAt n) := .mul (fun e o => by
  rw [byPosition_flat A.fine, A.byPosition (A.lift_ok o) (F := fun t => if t = n then 1 else 0) (by omega) fun _ _ => rfl]; simp [lift, Batch.start, A.inside o]) (by same)
/-- **Under a layout.** -/
theorem Ended.packed (E : Ended S W) (A : Shared S L W) (ap : S.apart) (q : S.question ≠ 0) (z : S.shut ≠ 0) (few : 32 * S.toBatch.longest ≤ S.shut + 1) {i} (hi : i < S.cards * S.slots * S.spans)
    (O : Owns S.toTerms W (r.ownAt S.toTerms.opened S.spans i)) : r.length + S.question ≤ S.shut := by
  obtain ⟨c, hc, s, hs, f, hf, rfl⟩ := placed A.batch hi
  obtain ⟨k, j, k0, ⟨U, N⟩, v, O⟩ := Shared.fits (S := { S with shut := 0 }) ⟨A.ok, A.batch, A.admits, A.rows, A.packed, A.data, A.layout, A.straight, A.short⟩ ap E.told hc hs hf O
  have M : Marked _ _ c 0 := ⟨⟨U.fine, U.based, hc, one_pos⟩, fun _ => ⟨(U.markRules (X := True)).1 trivial fun e o => all_at.2 (List.forall_mem_cons.2 ⟨(E.marks e o).of_all (.head _),
    List.forall_mem_cons.2 ⟨(E.marks e o).of_all (.tail _ (.head _)), List.forall_mem_singleton.2 ⟨nofun, nofun, nofun⟩⟩⟩), (U.patternRules (X := True)).1 trivial E.patterns⟩⟩
  have room : r.length + S.question ≤ 32 * k := v.2.2.2.2.2.1.trans_eq (congrArg (_ + ·) (if_neg q))
  have := k0.2.trans (min_le_right _ (32 * S.toBatch.longest))
  have : r.length + S.question - 1 ≠ S.shut := M.beside q (fun e o => (shutAt_zero E.marks z _ (U.lift_ok o)).trans (dvd_of_eq (U.shutAt _ e o).symm)) (show r.length + S.question - 1 < 32 * k by omega) (M.last q O room fun i m => by
    have t := U.telling N m; simp only [Model.telling, if_neg q] at t
    exact (List.forall₂_cons.1 (List.forall₂_drop 7 t)).1.1 fun e o => (E.told j U.turn.1 e o).2.2.2 q)
  omega
end KL.Ends.Model
namespace KL.Bf16.Whole
open Spec Ends Model
variable {X : Whole} {W : World}
theorem ended (q : X.question ≠ 0) (H : X.rules.Hold W) : Ended X.ends W := ⟨H.of_all (by simp [q]), H.of_all (by simp [q]), fun j m e o =>
  have T : (X.turnRules j).At W e := H.of_all (.tail _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.2 m))))) e o
  ⟨fun k l => T.bitsOf (.head _) k (l.trans (by decide : 36 < 55)), T.zero _ (List.mem_of_getElem? (i := 3) rfl), T.zero _ (List.mem_of_getElem? (i := 7) rfl), fun _ =>
    (H.of_all (R := X.ends.turnGuard j 100) (by simp [q]; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, m, rfl⟩)))))))) e o).zero _ (.tail _ (.tail _ (.head _)))⟩⟩
theorem ends_ok (ok : X.ok) (flat : X.B.packed = false) : X.ends.ok := let ⟨_, _, a, b, c, ⟨d, _, e⟩, f⟩ := ok.1; let hB := ok.2.2.1
  ⟨⟨hB.1, hB.2.1, hB.2.2.1, hB.2.2.2.1, show X.B.spans ≤ _ by have := hB.2.2.2.2; omega, hB.1, nofun⟩, rfl, a, b, c, ⟨d, flat, e⟩, f⟩
theorem shut_is (z : X.ends.shut ≠ 0) : 32 * X.B.longest ≤ X.ends.shut + 1 := by simp only [ends] at *; split_ifs at * <;> omega
end KL.Bf16.Whole
namespace KL.Behind
open Finset Function Spec Ends Model Says
/-- **With a classifier**, the prompt counts too. -/
theorem shut {S : Model} {K b W i} {X : Data} {r : Request} (k : ok S K b) (hx : ∀ q ∈ X, q.1.kind = .data) (given : ∀ W, Based (b.data ++ X) W → Based S.data W) (ends : ∀ W, b.rules.Hold W → Ended S W)
    (z : S.shut ≠ 0) (few : S.rows ≤ S.shut + 1) (v : r.Valid S.toTerms.opened) (O : Owns S.toTerms W (ownUnder r S.toTerms (S.cards * half S) i)) (D : Based ((b.data ++ data S K) ++ X) W)
    (H : (onto S K b).rules.Hold W) : r.length + S.added ≤ S.shut := by
  have ⟨⟨so, q, near⟩, hb, ⟨two, _, l0, _⟩, ⟨_, _, apart, _⟩, _, _, _, _, free⟩ := k
  simp only [List.forall_mem_cons, List.mem_append, not_or] at apart
  have lt : i < S.cards * half S := not_le.1 fun x => barred k H D.1 x O
  set V := narrow S W with hV
  have small (n l) : 2 * |V n l| < prime := by unfold V narrow; by_cases y : n = table; exacts [by rw [y, update_self]; exact D.1 .., by rw [update_of_ne y]; exact D.1 ..]
  have based {E : Data} (a : ∀ x ∈ E, x.1 ≠ table) (m : E ⊆ (b.data ++ data S K) ++ X) : Based E V := ⟨small, fun x u l y => (congrFun (update_of_ne (a x u) ..) l).trans (D.2 x (m u) l y)⟩
  have D₁ := given V (based (fun x m u => (List.mem_append.1 m).elim (fun m => apart.1.2 (List.mem_map.2 ⟨x, m, u⟩)) fun m => by have := hx x m; rw [u] at this; cases this) fun _ m => by simp only [List.mem_append] at m ⊢; tauto)
  have D₂ : Based (data S K) V := based (fun x m u => by have := data_kind x m; rw [u] at this; cases this) fun _ m => by simp [m]
  replace O : Owns S.toTerms V (r.own S.toTerms i) := fun key m l => by simpa [ownUnder, lt.not_ge, V, narrow] using O key m l
  have c0 := so.1.1
  have E := ends V (back k H (fun _ _ => rfl) (fun j m e o => by
    obtain ⟨a, b⟩ := List.mem_filter.1 m; have c := o S.card
    rw [numbered, picked_any (turn_lt so.1.2.2.1 so.2.2.2.1.2.2 (List.mem_range.1 a) o).2]
    have := Nat.mul_le_mul_left S.cards ((of_decide_eq_true b).trans (Nat.le_add_right _ (e (S.its j))))
    simp only at c; simp [Ix.val_on, size_eq c0]
    exact eq_of_small (y := 0) ((O "number" (by simp [Terms.keys, q]) [S.cards * (S.first j + e (S.its j)) + e S.card]).trans (dvd_of_eq (by simp [Request.own]; omega))) (small ..) (by simp)) fun e _ => by
    cases p : S.packed <;> simp [unveilRule, p, atRow, Ex.sums, show ∀ l, V ⟨.own, 0, "reveal"⟩ l = 0 from fun l => eq_of_small (y := 0) (by simpa [Request.own] using O "reveal" (by simp [Terms.keys, q]) l) (small ..) (by simp)])
  have hs : i / S.cards < half S := Nat.div_lt_of_lt_mul lt
  have hc := Nat.mod_lt i c0
  rw [← Nat.div_add_mod i S.cards] at O
  generalize i % S.cards = c at *; generalize i / S.cards = s at *
  have fits : K.length + r.length + S.question ≤ S.rows := (v.2.2.2.2.1.2 _ hb.1).trans_eq hb.2
  have M (s) (h : s < S.slots) : Marked S V c s := ⟨⟨so, D₁, hc, h⟩, fun _ => ⟨E.marks, E.patterns⟩⟩
  have one := (M s (by omega)).last q O (by omega) fun j m e o => (E.told j m e o).2.2.2 q
  have ht : K.length + r.length + S.question - 1 < S.rows := by omega
  have := (M (half S + s) (by omega)).beside q (shutAt_zero E.marks z) ht (by
    have bit := ((M (half S + s) (by omega)).markBits q _ ht).le (k := S.question) (by omega)
    obtain ⟨e, h⟩ := here hc (show half S + s < S.slots by omega) ht
    have ec := h.card; have er := h.row
    replace h := h.set (v := halfSlot S) (Nat.le_sub_one_of_lt hs)
    have cl (p e) : (S.closing p).val V e = V (cell "safeguard/marks") [0, e S.card, e S.slot, e (S.row p), S.question] := by simp [closing, q, planes]
    have m : second S S.closing - first S (.sum (S.row 41) (lagged S K 40 41 * S.closing 41)) ∈ copies S K ++ quiet S K := List.mem_append_left _ (List.mem_append_right _ (.tail _ (.head _)))
    have d := (H.of_all (.tail _ (.tail _ (.head _))) _ h.ok).zero _ (.tail _ m)
    rw [← Ex.val_congr (W' := V) _ _ fun n x => update_of_ne (by rintro rfl; exact free _ (.tail _ m) x) .., Ex.val_sub, (halves (by simp) hs two).1, (halves (by simp) hs two).2, cl,
      show Ex.val V (.sum (S.row 41) _) _ = _ from sum_one (v := S.row 41) (d := r.length + S.question - 1) (g := fun _ => 1) (by simp only; omega) fun i m => by
        rw [Ex.val_mul, lagged_val D₂ so near ((h.ok.update (v := S.slot) (i := s) (by simp only; omega)).update m) (by decide) (by decide), cl]
        simp [ec, er]; split_ifs <;> first | rfl | omega | (subst i; exact one)] at d
    simp [ec, er] at d
    exact near_eq d (by unfold Model.marks at *; omega) (by unfold Model.marks at *; omega))
  simp only [Manner.added, hb.1, Option.getD_some]; omega
end KL.Behind
