-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Folded trees are sound. -/
import Chain.Trees
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL hiding State Trees
open KL.RulesKit Finset Readable.Chain HashCore
variable [Setting] {x : Trees.V} {s : State} {μ : Meanings} {Ω : Hashes} {b : Binary.V} {q : QueryState.V} {o : Oracles.V}
local notation "c" => Setting.parameters.cards
theorem wp_commitTree (fine : x.Fine) : wp (Trees.commit.V x) s fun x' s' => s' = s.at none false ∧ x'.Fine ∧ ∃ y, x' = { x with made := x.made ++ [y] } := by
  refine wp_bind (wp_ghost (wp_bind (wp_commit fun w n rows _ _ _ => wp_bind (wp_toss (wp_bind (wp_bind (wp_strings (fun u => let on := Fold.lst x.code (Bin.leafWords w.word)
    let v (a i) := Fold.evK x.code.len (Fold.past x.code.skip a) (Bin.ext ((Made.ext 7).val Setting.ground.gen u) [i])
    ∀ a ∈ on, ∀ d ∈ on, (∀ i < 7, v a i = v d i) → Fold.past x.code.skip a = Fold.past x.code.skip d) (fun _ =>
    (Fold.outside_catch (counts := [7]) (m := 7) Setting.ground.gen fine.ok (Bin.leafWords w.word) 0 (by decide)).trans (up_mono ?_)) fun u apart =>
      wp_made fun z _ e _ _ => wp_bind (wp_bind (wp_send fun _ _ _ => wp_pure (wp_pure ⟨rfl, ⟨{ fine with }, ?_⟩, _, rfl⟩))))))))))
  · rw [div_le_iff₀ (by positivity)]; exact (Nat.cast_le.2 fine.few).trans_eq (by decide +kernel)
  exact List.forall_mem_append.2 ⟨fine.made, List.forall_mem_singleton.2 ⟨n, rows, fun u u' a d =>
    fine.skip ▸ apart u a.1 u' d.1 fun i h => e ▸ (a.2 i h).symm.trans (d.2 i h)⟩⟩
theorem wp_openTree (fine : x.Fine) {U : ℕ → ℕ → Bf} (short : ∀ m k, x.code.len ≤ k → U m k = 0) : wp (Trees.open.V x) s fun z s' =>
    (x.Gapless z U → ∀ m, ∀ y ∈ x.made[m]?, x.Has y (U m)) ∧ ∃ u v, s' = s.at u v := by
  obtain ⟨-, -, -, -, top, le⟩ := of_decide_eq_true fine.ok
  simp only [Trees.open.V, pure_bind]
  generalize 2 ^ (x.code.n / x.t).log2 = cell
  by_cases fit : (Made.cells x.code.n x.t cell).fits x.t
  swap; · exact wp_bind (wp_strings_all fun _ _ => wp_bind (wp_made fun _ _ _ _ h => absurd h fit))
  have pos := (of_decide_eq_true fit).1
  refine wp_bind (wp_strings (fun u => (∀ a ∈ x.made.zipIdx, ∀ q < x.t, Fold.Agree x.code.len (Bin.leafWords a.1.word.word) (U a.2) (cellPlace x.code.n cell u q)) →
    ∀ a ∈ x.made.zipIdx, U a.2 ∈ Fold.lst x.code (Bin.leafWords a.1.word.word)) (fun few =>
    (Fold.leaves_catch (counts := [x.t]) (l := 0) x.made.zipIdx (fun _ => x.code) (Bin.leafWords ·.1.word.word) (U ·.2) fit
    (by simpa) (fun _ _ => ⟨rfl, le⟩) fun _ _ => short _).trans (up_mono (List.max_le_of_forall_le _ _ (by simp))))
    fun u listed => wp_bind (wp_made fun M shape hM _ _ => wp_then (wp_mapM_each (∃ u v, · = s.at u v) (fun y v => ∀ q < x.t, ∀ j < 16,
      v [q, j] = .ofB (Bin.leafWords y.word.word (cellPlace x.code.n cell u q) j)) ⟨_, _, rfl⟩ ?_) fun vs _ ⟨a, d⟩ => wp_pure ⟨fun gap m y e => ?_, d⟩))
  all_goals replace hM : M.entry = (Made.cells _ _ cell).val _ u := hM
  · rintro y m _ ⟨_, _, rfl⟩
    refine wp_bind (wp_query (t := x.t) (by simp [shape, placing, Made.shape]; omega) fun v _ _ e => wp_pure ⟨fun q hq j hj => ?_, _, _, rfl⟩)
    simp only [e, hM, wordsOf, V.columns, (fine.made y m).1, (fine.made y m).2.1]
    rw [clip, if_pos (by simp; omega), List.headD_cons, placeOf_cells fit hq]; rfl
  refine ⟨listed (fun z m q hq j hj => Ef.ofB_injective ?_) (y, m) (List.mem_zipIdx_iff_getElem?.2 e), fun p hp => ?_⟩
  · obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 m)
    have := (gap _ lt).1 (16 * q + j) (by omega)
    dsimp only [Trees.V.leafGap] at this
    rw [hM, sub_eq_zero, leaf_point fit top (by omega), Fold.evK_ofB, show (16 * q + j) / 16 = q by omega, show (16 * q + j) % 16 = j by omega,
      List.getD_eq_getElem _ _ (a.length_eq ▸ lt)] at this
    exact e ▸ (a.get lt _ q hq j hj).symm.trans this
  · simpa [Trees.V.pointGap, sub_eq_zero, show x.made[m]? = _ from e, fine.skip] using (gap m (List.getElem?_eq_some_iff.1 e).1).2 p hp
/-- The message that the pieces have for tree m. -/
def messageIn (Ω : Hashes) (z : Trees.V × List (List Table.V)) (m k : ℕ) : Bf :=
  let at' (j k : ℕ) := let t := (z.2[m / 32]!)[j]!; (Ω (Table.asHashed.V t) (k / 2 / t.A) 0 (k / 2 % t.A) (2 * (m % 32) + k % 2)).c0
  if k < 352 then at' 0 k else if k < 384 then at' 1 (k - 352) else if k < z.1.code.len then at' 2 (k - 384) else 0
theorem message_spelt {own} (sized : x.Sized) (laid : x.Laid own) (ok : b.Fine Ω s) (u : ∀ t ∈ own.flatten, b.Open (Table.asHashed.V t)) :
    Trees.V.Spelt Ω own (messageIn Ω (x, own)) := fun ⟨g, n⟩ m j hj p hp card hc i hi h hh => by
  rw [ok.low (u _ (List.mem_flatten_of_mem (List.fst_mem_of_mem_zipIdx m) (List.of_mem_zip hp).1)) _ hc]
  obtain ⟨_, _, _, rfl⟩ := laid.2.2 g (List.fst_mem_of_mem_zipIdx m)
  have lt : p.1.A * card + i < c * p.1.A := by nlinarith
  have := Nat.mul_div_cancel' laid.2.1; have := Nat.mul_div_cancel' (laid.2.1.trans (by decide : 16 ∣ 176)); have := mul_assoc 2 c x.size ▸ sized.len
  have e : (p.1.A * card + i) / p.1.A = card ∧ (p.1.A * card + i) % p.1.A = i := by simp [Nat.mul_add_div (Nat.zero_lt_of_lt hi), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  simp only [messageIn, show (32 * n + j) / 32 = n by omega, show (32 * n + j) % 32 = j by omega, getElem!_def, List.mem_zipIdx_iff_getElem?.1 m]
  generalize p.1.A * card + i = k at *
  rcases hp with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩ <;> dsimp only [pairsTable] at * <;> split_ifs <;> try omega
  all_goals simp [add_assoc, show (2 * k + h) / 2 = k by omega, Nat.mod_eq_of_lt hh, e]
theorem spec_testTrees {all : List (Trees.V × List (List Table.V))} (fine : ∀ z ∈ all, z.1.Fine ∧ z.1.Laid z.2) :
    SpecB (testTrees.V all) μ Ω b q o s (fun _ μ' Ω' _ o' s' => μ' = μ ∧ Ω' = Ω ∧ o' = o ∧ Gains s s' 0)
      (∀ z ∈ all, ∀ θ, (∀ t ∈ z.2.flatten, θ t.id = Ω.bits (Table.asHashed.V t)) → z.1.Repeats z.2 θ z.1.table) := fun i r below ok => by
  delta testTrees.V; wp_steps
  refine wp_mono (wp_mapM_each (∃ u v, · = (b, q, i, o, s.at u v)) (fun z w => z.1.Gapless w (messageIn Ω z) → ∀ m, ∀ y ∈ z.1.made[m]?, z.1.Has y (messageIn Ω z m))
    ⟨_, _, rfl⟩ ?_) ?_
  · rintro z m _ ⟨_, _, rfl⟩
    have := (fine z m).1.len
    wp_use wp_openTree (fine z m).1 (U := messageIn Ω z) fun _ _ _ => by simp (disch := omega) only [messageIn, if_neg]
    rintro _ _ ⟨a, _, _, rfl⟩; exact ⟨a, _, _, rfl⟩
  rintro opened _ ⟨a, _, _, rfl⟩
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_pure (wp_bind (wp_lift (wp_lift (wp_lift (wp_lift (wp_toss (wp_mono (wp_weighPushes (lucky := True) (μ := μ) (Ω := Ω) (W := (·.value)) (U₀ := messageIn Ω)
    (fun a u h => wp_laterCoinsE a u fun k e => h k fun _ => e) (fun z m => (fine _ (List.of_mem_zip m).1).imp_left (·.toSized)) { ok with }) ?_))))))))))))
  rintro - _ ⟨terms, known, rfl, shaped, opens, -, back⟩
  have g := (Gains.refl below.state.1).to_at none false
  have spelt z m := have f := fine _ (List.of_mem_zip m).1; message_spelt f.1.toSized f.2 ok (opens z m)
  refine ⟨μ, Ω, _, o, _, rfl, (fine_gains below g).2, fun _ m => ⟨m, rfl⟩, (fine_gains below g).1, ⟨shaped, ok.laid, ok.good⟩, ⟨rfl, rfl, rfl, g⟩, fun ⟨u, v, w⟩ =>
    ⟨g.holds u, ⟨(back trivial spelt v).1, w⟩, fun z m θ bits => ?_⟩⟩
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem m
  have mem := List.mem_of_getElem? (List.getElem?_zip_eq_some (z := (_, _)).2 ⟨List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (a.length_eq ▸ lt : n < opened.length)⟩)
  refine trees_repeated (fine _ m).2 (spelt (_, _) mem) (fun t u _ _ => congrFun (bits t u) _) fun k y e card _ j _ => ?_
  have has := a.get lt _ ((back trivial spelt v).2 _ mem) k y e
  have same n (h : 352 ≤ n) := (if_pos h).symm.trans ((congrFun (((fine _ m).1.made y (List.mem_of_getElem? e)).2.2 _ _ (Exists.choose_spec ⟨_, has⟩) has) n).trans (if_pos h))
  rw [Trees.V.table, dif_pos ⟨_, has⟩, Trees.V.element, same _ (by omega), same _ (by omega)]; rfl
end Readable.Direct
