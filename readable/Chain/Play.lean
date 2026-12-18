-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The rounds. -/
import Prover.ChainRun
import Chain.Folded
import Chain.Held
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open KL hiding State
open Finset Direct Sumcheck
local notation "𝔽" => Direct.F
variable [Setting] [M : Far] {x : Start.V} {drawn : Array LeafV} {s : State} {r n : ℕ}
twin exponents stack Start.exponents playRound playRounds Exponents.all
def Words (y : Values) : Prop := ∀ l, (y l).val < 2 ^ 64
omit M in
theorem wp_exponents [J : Judge] {risk Q} (E : (ℕ → ZMod ell) → Prop) (luck : n ≤ 2 ^ 60 → Pr [n] (fun raw => ¬E (expoOf <| raw 0 ·)) ≤ up risk)
    (h : ∀ (y : LeafV) t, Words y → (∀ i < n, halvesOf y [i] = t i) → (Strictly → E t) → Q y s) : wp (exponents.V n risk) s Q := by
  have k z (e : Strictly → E (expoOf <| z ·)) : wp (V.made { size := n, raw := z } (.expo n)) s Q := wp_made fun y _ a _ _ => h y _ (fun l => by
    simp only [a, Made.val, clip]; split; exacts [(halves_val ..).trans_lt (Nat.mod_lt _ (by positivity)), by simp])
    (fun i m => (RulesKit.viewL_halves (σ := fun _ => y) 0 _).symm.trans (expo_val _ m a)) e
  by_cases e : J = strict
  · subst e; exact wp_bind (wp_strings _ luck fun z u => k z fun _ => u)
  · exact wp_bind (wp_strings_all fun z _ => k z (absurd · e))
theorem logsBy_upto {a b t t'} (h : ∀ ρ < r, t' ρ = t ρ) : (logsBy a b t).Upto (logsBy a b t') r := ⟨rfl, rfl, fun ρ m => by simp only [logsBy, h ρ m]⟩
theorem upto_push (e : drawn.size = r) (y) : (x.logs drawn).Upto (x.logs (drawn.push y)) r := logsBy_upto fun ρ m => by
  rw [getElem!_def, getElem!_def, Array.getElem?_push, if_neg (by omega)]
section
variable [Judge]
omit M in
theorem gives_stack {name shape f} : Gives (stack.V name n shape f) fun y =>
    (∀ i < n, ∀ l, InBox l shape → y (i :: l) = f i l) := fun _ => wp_define fun _ _ e => ⟨rfl, fun i m l u => (e _ (.cons m u)).trans 
  (show ∑ j ∈ range n, (if i = j then 1 else 0) * f j l = _ by simp [m])⟩
/-- The stacked exponents are those drawn. -/
def Stacked (x : Start.V) (drawn : Array LeafV) (e : Exponents.V) : Prop := (e.limbs = x.limbs ∧ e.bases = x.bases) ∧
  ∀ m < g, ∀ h < 2, e.other [m, h] = drawn[pushes * m]! [1, h] ∧ ∀ i < pushes, e.t [m, i, h] = drawn[pushes * m + i]! [0, h]
theorem gives_exponents : Gives (Start.exponents.V x drawn) (Stacked x drawn) :=
  (gives_mapM fun _ _ => gives_stack).bind fun l a => gives_stack.bind fun _ b => gives_stack.bind fun _ c => gives_pure ⟨⟨rfl, rfl⟩, fun m u h v =>
    ⟨c m u _ (.cons v .nil), fun i w => (b m u _ (.cons w (.cons v .nil))).trans (by
      have lt : m < l.length := by simpa [← a.length_eq]
      simpa [lt] using a.get (by simpa) lt i w _ (.cons v .nil))⟩⟩
variable {e : Exponents.V} (h : Stacked x drawn e)
include h
theorem Stacked.upto : (x.logs drawn).Upto e.logs rounds := ⟨by simp only [Exponents.V.logs, h.1]; rfl, congrArg (·.entry) h.1.1, fun ρ m => funext fun a => by
  have k := h.2 _ (Nat.div_lt_of_lt_mul m); have := Nat.div_add_mod ρ pushes
  simp only [Start.V.logs, Exponents.V.logs, logsBy, halvesOf, List.cons_append, List.nil_append, (k 0 two_pos).1, (k 1 one_lt_two).1, this,
    (k 0 two_pos).2 _ (Nat.mod_lt _ pushes_le.1), (k 1 one_lt_two).2 _ (Nat.mod_lt _ pushes_le.1), if_true, one_ne_zero, if_false]
  exact if_congr .rfl rfl (if_ctx_congr .rfl (fun z => by rw [show pushes * _ = ρ by omega]) fun _ => rfl)⟩
theorem Stacked.all (words : ∀ i < rounds, Words drawn[i]!) : Gives (Exponents.all.V e) (e.logs.Halved ·) := fun _ => wp_bind <| wp_define fun t _ a => by
  have is m (u : m < g) i (v : i < pushes) b (w : b < 2) k (z : k < 2) : t [m, i, b, k] = if b = 0 then e.t [m, i, k] else if i = 0 then e.other [m, k] else 0 := by
    rw [a _ (.cons u (.cons v (.cons w (.cons z .nil))))]; interval_cases b <;> simp
  have small m (u : m < g) i (v : i < pushes) b (w : b < 2) k (z : k < 2) : (t [m, i, b, k]).val < 2 ^ 64 := by
    rw [is m u i v b w k z, (h.2 m u k z).1, (h.2 m u k z).2 i v]; split_ifs
    exacts [words _ (by unfold rounds; nlinarith) _, words _ (by unfold rounds; nlinarith) _, by simp]
  refine wp_pure ⟨rfl, fun m u i v b w c => ?_, small⟩
  have least k (z : k < 2) : (((t [m, i, b, k]).val : ℕ) : ZMod ell) = (t [m, i, b, k]).valMinAbs := by
    rw [ZMod.valMinAbs_def_pos, if_pos ((small m u i v b w k z).le.trans (by decide)), Int.cast_natCast]
  rw [sum_range_succ, sum_range_one, least 0 two_pos, least 1 one_lt_two]
  simp only [one_ne_zero, if_false, two_pos, one_lt_two, is m u i v b w, Exponents.V.logs, logsBy, halvesOf,
    Nat.mul_add_div pushes_le.1, Nat.mul_add_mod, Nat.div_eq_of_lt v, Nat.mod_eq_of_lt v]
  split_ifs <;> first | omega | simp [mul_comm]
end

/-- The trees after r rounds. -/
def shelf (f : ℕ → Trees.V) (ys : ℕ → Tree.V) (r i : ℕ) : Trees.V := { f i with made := ((List.range r).filter (· % pushes = i)).map ys }
variable {f : ℕ → Trees.V} {ys : ℕ → Tree.V}
theorem shelf_succ (y) : ((List.range pushes).map (shelf f ys r)).set (r % pushes) { shelf f ys r (r % pushes) with
    made := (shelf f ys r (r % pushes)).made ++ [y] } = (List.range pushes).map (shelf f (Function.update ys r y) (r + 1)) := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  have old i : ((List.range r).filter (· % pushes = i)).map (Function.update ys r y) = ((List.range r).filter (· % pushes = i)).map ys :=
    List.map_congr_left fun a m => Function.update_of_ne (List.mem_range.1 (List.mem_of_mem_filter m)).ne ..
  simp only [List.getElem_set, List.getElem_map, List.getElem_range, shelf, List.range_succ, List.filter_append, List.map_append, old]
  split <;> simp [*]
theorem shelf_end {i} (h : i < pushes) : (shelf f ys rounds i).made = (List.range g).map (ys <| pushes * · + i) := by
  unfold shelf rounds; induction g with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, List.range_add, List.filter_append, List.map_append, List.range_succ, List.map_append, ← ih, List.filter_map,
      List.filter_congr (l := .range pushes) (q := (· = i)) fun a m => by simp [Nat.mod_eq_of_lt (List.mem_range.1 m)], List.filter_eq, List.count_range, if_pos h]; rfl
/-- New trees. -/
def Empty (f : ℕ → Trees.V) : Prop := ∀ i < pushes, (f i).Sized ∧ (f i).size = (lengths i).sum / M.cards
theorem gives_trees [Judge] : Gives ((List.range pushes).mapM fun i => Trees.new.V ((lengths i).sum / M.cards)) fun l =>
    ∃ f ys, Empty f ∧ l = (List.range pushes).map (shelf f ys 0) := by
  refine (gives_mapM (r := fun i x => (x.Sized ∧ x.size = _) ∧ x.made = []) fun _ _ _ => wp_newTrees fun _ a b c => ⟨rfl, ⟨a, b⟩, c⟩).mono fun l a => ?_
  have len : l.length = pushes := by simpa using a.length_eq.symm
  have k i (m : i < l.length) := a.get (i := i) (by simpa [← len]) m
  refine ⟨(l.getD · (l[0]'(len ▸ pushes_le.1))), fun _ => ⟨default, default, default⟩, fun i m => by simpa [len, m] using (k i (len ▸ m)).1,
    List.ext_getElem (by simpa) fun i m _ => ?_⟩
  simp [shelf, m, ← show l[i].made = [] from (k i m).2]
/-- What the rounds leave. h has the tables by round. -/
structure Played (x : Start.V) (y : Exponents.V × List Trees.V) (f ys drawn) : Prop where
  (tabular : Tabular) (empty : Empty f) (trees : y.2 = (List.range pushes).map (shelf f ys rounds))
  (stacked : Stacked x drawn y.1) (words : ∀ i < rounds, Words drawn[i]!)
omit M in
theorem words_push {y : LeafV} (e : drawn.size = r) (h : ∀ i < r, Words drawn[i]!) (u : Words y) (i) (lt : i < r + 1) : Words (drawn.push y)[i]! := by
  have := h i; simp only [getElem!_def, Array.getElem?_push] at *; split_ifs; exacts [u, this (by omega)]
omit M in
theorem exists_imp_comm {α} [Zero α] {p : Prop} {q : α → Prop} (h : p → ∃ a, q a) : ∃ a, p → q a :=
  if c : p then (h c).imp fun _ u _ => u else ⟨0, (absurd · c)⟩
/-- **The rounds are sound.** -/
theorem wp_playRounds (sane : Sane) (P : Pairs) (T R β) : wp (playRounds.V x) s fun y s' => (∃ u o, s' = s.at u o) ∧ ∃ f ys drawn,
    Played x y f ys drawn ∧ (∀ z ∈ y.2, z.Fine) ∧ (P.Keyed T → R + P.states T y.1.logs rounds β + ∑ r ∈ range rounds, y.1.logs.adds r (fun e =>
      (f (r % pushes)).table (ys r) (cardOfEntry e) (placeOfEntry e)) = 0 → R + P.states T (x.logs #[]) 0 β = 0) := by
  refine wp_bind (wp_require fun tab => wp_bind (gives_trees.wp ?_)); rintro _ ⟨f, ys, empty, rfl⟩
  let h (ys : ℕ → Tree.V) ρ e := (f (ρ % pushes)).table (ys ρ) (cardOfEntry e) (placeOfEntry e)
  refine wp_then (wp_foldlM (fun l y s' => (∃ u o, s' = s.at u o) ∧ y.2.size = l.length ∧ (∀ i < l.length, Words y.2[i]!.entry) ∧ (∀ z ∈ y.1, z.Fine) ∧ ∃ ys,
    y.1 = (List.range pushes).map (shelf f ys l.length) ∧ (P.Keyed T → R + ∑ ρ ∈ range l.length, (x.logs y.2).adds ρ (h ys ρ) +
      P.states T (x.logs y.2) l.length β = 0 → R + P.states T (x.logs #[]) 0 β = 0)) ⟨⟨_, _, rfl⟩, rfl, nofun,
      List.forall_mem_map.2 fun i m => ⟨{ (empty i (List.mem_range.1 m)).1 with }, nofun⟩, ys, rfl, by simp⟩ ?_) ?_
  · rintro l r _ ⟨_, drawn⟩ _ e ⟨⟨u, o, rfl⟩, size, words, fine, ys, rfl, k⟩
    obtain ⟨lt, rfl⟩ : l.length < rounds ∧ l.length = r := by simpa [List.getElem?_eq_some_iff] using congrArg (·[l.length]?) e
    have i := Nat.mod_lt l.length pushes_le.1
    unfold playRound.V; simp only [List.getElem?_map, List.getElem?_range i, Option.map, Option.elim, List.length_append, List.length_singleton]
    refine wp_bind (wp_ghost (wp_then (wp_commitTree (fine _ (List.mem_map_of_mem (List.mem_range.2 i)))) ?_))
    rintro _ _ ⟨rfl, new, y, rfl⟩
    obtain ⟨D, a⟩ : ∃ D, P.Keyed T → _ := exists_imp_comm fun c => Pairs.round_sound (L := x.logs drawn) (β := β) sane c lt
      (R + ∑ ρ ∈ range l.length, (x.logs drawn).adds ρ (h ys ρ)) (h (fun _ => y) l.length)
    obtain ⟨c, len, few⟩ : ∃ c, (lengths (l.length % pushes)).length = c + 1 ∧ (c = 0 ∨ c = 1 ∧ l.length % pushes = 0) := by
      unfold lengths; split <;> simp [*]
    refine wp_bind (wp_work fun u o => wp_bind (wp_exponents (fun z => let n := (pushOf (l.length % pushes)).count
      ∑ a ∈ range (c + 1), ∑ b ∈ range (n + 1), D a b * (Gf.exp (z 0) ^ b * Gf.exp (z (min c 1)) ^ a) = 0 → ∀ a ≤ c, ∀ b ≤ n, D a b = 0)
      (fun _ => (round_catch 0 c _ (by simp; omega) (by simpa) D).trans (up_mono (by unfold errThird degree; rw [add_comm c]; gcongr; omega))) fun t z w is luck =>
      wp_pure ⟨⟨_, _, rfl⟩, by simp [size], words_push size words w,
      fun _ m => (List.mem_or_eq_of_mem_set m).elim (fine _) (· ▸ new), _, shelf_succ y, fun c e => k c ((a c).1 fun _ m => luck strictly ?_ _ (by omega))⟩))
    have up := upto_push (x := x) size t
    rw [sum_range_succ, sum_congr rfl fun ρ m => by rw [up.adds (mem_range.1 m), show h _ ρ = h ys ρ by
      simp only [h, Function.update_of_ne (mem_range.1 m).ne]], ← add_assoc, add_right_comm, show h _ _ = h (fun _ => y) l.length by simp [h],
      ← (a c).2 _ up, len] at e
    refine Eq.trans (sum_congr rfl fun b m => ?_) e
    rw [mem_range] at m
    obtain rfl | ⟨rfl, zero⟩ := few
    · simp [Start.V.logs, logsBy, ← size, is 0 (by omega), show b = 0 by omega]
    · simp [Start.V.logs, logsBy, zero]; simp [← size, is 0 (by omega), is 1 (by omega)]
  rintro ⟨_, drawn⟩ _ ⟨e, -, words, fine, ys, rfl, k⟩
  rw [List.length_range] at *
  refine wp_bind (gives_exponents.wp fun y st => wp_pure ⟨e, f, ys, drawn, ⟨by simpa [Tabular] using tab, empty, rfl, st, words⟩, fine, fun c e => k c ?_⟩)
  rw [← e, add_right_comm, Pairs.states, Pairs.states, Pairs.state_upto st.upto]
  exact congrArg _ (sum_congr rfl fun ρ m => by rw [st.upto.adds (mem_range.1 m)])
end Readable.Chain
