-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a class's batch are sound. -/
import Direct.ClassKind
import Direct.Batch
import Direct.TilesServing
noncomputable section
namespace Readable.Menu.Class
open KL KL.Spec Direct Model Stand List
attribute [local instance] strictWalk
variable [Setting] [Booked] {K : Class} {Y b G T promised x n r m l} (P : K.Plans Y b G T promised x n r m l)
include P
theorem Plans.proves {Q own all w g w₀ g₀ θ₀ θ} {One : Prop} {stack : Array Stack.V} : let _ := K.ends; Hears Q G T →
    KeepsValue (@Hybrid.scanWays.V _ (K.outline allChannels) x.scans) → Coherent b.data → (∀ q ∈ b.tabs, q.One b.data b.Format) →
    K.cards = 8 ∧ cardCount = 8 → (Paging ∧ ∀ T ∈ K.trees Y, ∀ x ∈ T.areas, x.Padded) → Distant → all.length ≤ requests.V Q * (42 + verdicts) →
    Lodged r (x.guard + 1) w₀ g₀ θ₀ → (One → b.Format w ∧ Lodged r (x.guard + 1) w g θ) → stack[1]!.limbs = 1 ∧ stack[1]!.oracle.code.length = 2 ^ 23 →
    InTrees (x.oracles.zip (K.trees Y)) x.guard (stackRows stack[0]!) (stackRows stack[1]!) θ → ProvesStages (stages.V K Y K.ends x Q own) stack
      (fun cs => One → ServesBranch b w g (Accepting all own fun h => ∀ c ∈ cs, Passes (own "verdict") c h)) n := by
  intro _ hears keeps c one cards ⟨paging, padded⟩ far few k₀ k second lies least spare widest lastMasks μ i o s fine index st le
  have := Fact.mk keeps; have R := P.renders
  unfold stages.V
  refine .bind (.require fun order => .bind (.lift (wp_fromP (wp_ghost ?_))))
  let first := x.guard + 1; let ys := closings x.stages; let Ref Ω := reference ys (rooted ys θ Ω)
  have tables : Tables first ys := .of_order order (R.good c k₀).1 (R.good c k₀).2.1
  have low Ω i (h : i < first) : Ref Ω i = θ i := (tables.low h).trans (rooted_low tables h)
  have room : first ≤ s.count := le_trans P.room le
  let X : Course := ⟨.first μ default (Ref default) s.count, ({ Stages.start.V spare with widest, lastMasks }, (All.start spare i o s).2), Ref, One⟩
  have rest : X.Rest default [] (· < first) _ (Descent.start.V least) X.w := .start { Ghost.fine_first (spare := spare) fine index le_rfl with } trivial
    ⟨rfl, rfl, rfl, fun _ => rfl⟩ (fun i h => ⟨h.trans_le room, rfl⟩) (stands_start (I := fun _ _ _ => True) (w := X.w) (r := 0) trivial).1
    ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  let I (ts : List Table.V) (d : Descent.V) w := (∀ n, (d.commitments n).isSome → n < first) ∧
    ∃ Ω H, ts.map Table.asHashed.V ⊆ H ∧ X.Rest Ω H (· < first) (X.γ.Holds X.w 0) d w
  have add {j q d w} (lt : j < first) (v : Serves' (θ j) q X.γ.μ X.γ.Ω X.w.2) : I [] d w → Goes (registerRows.V j q) d w fun _ => I [] :=
    fun ⟨a, Ω, H, u, h⟩ => (h.registerRows lt ((show X.Ref Ω j = _ from low _ j lt).symm ▸ v)).mono fun _ _ _ ⟨e, h⟩ => ⟨fun n k => by
      by_cases z : n = j; exacts [z ▸ lt, a n (by simpa [e, z] using k)], Ω, H, u, h⟩
  refine (Goes.forIn (d := Descent.start.V least) (Q := fun _ => I []) (fun _ _ => I []) ⟨fun _ k => absurd k Bool.false_ne_true, _, _, nofun, rest⟩ (fun _ q _ _ _ _ e h => ?_) fun _ _ _ => id).then
    fun _ _ _ h => (add (Nat.lt_succ_self _) ?_ h).then fun _ _ _ ⟨a, Ω, H, _, h⟩ => h.setPages.then fun _ d w ⟨e, h⟩ => ?_
  · have u : q ∈ x.oracles.zip (K.trees Y) := by simp [e]
    obtain ⟨a, b⟩ := of_mem_zip u
    exact (add ((P.low _ a).trans (Nat.lt_succ_self _)) (lies.1 q u ▸ st ▸ serving_tree (u := X.w.2) (P.fine _ b) ((P.fine _ b).tame (padded _ b))) h).then fun _ _ _ h => .pure h
  · rw [lies.2]; subst st
    exact serving_plain (k := guardLayout) nofun second.1 fun _ _ => by erw [second.2, cards.2]; rfl
  refine (Goes.forIn (Q := fun _ => I x.roots.flatten) (fun l _ => I l.flatten) ⟨e ▸ a, _, _, nofun, h⟩ ?_ fun _ _ _ => id).then fun _ d w ⟨a, Ω, H, u, h⟩ => ?_
  · rintro done root _ _ d w e ⟨a, Ω, H, u, h⟩
    refine (h.hashRegions (fun _ _ i h => (low _ i h).trans (low _ i h).symm) fun t v => ?_).then fun _ _ _ h => h.then fun _ _ _ ⟨e, _, _, h⟩ =>
      .pure ⟨e ▸ a, _, _, by simpa using subset_append_of_subset_right _ u, h⟩
    obtain ⟨y, p, q⟩ := P.roots t (mem_flatten.2 ⟨root, by simp [e], v⟩)
    exact ⟨housable_base q ((tables.each y p).1.grid.housable fun _ => paging) (tables.each y p).1.grid.plain.2.1, (congrArg (·.id) q).symm.trans_lt ((P.below y p).trans_le le)⟩
  refine (goes_plans (X := X) R hears c one (cards.1.trans cards.2.symm) paging far few k₀ k order rfl ⟨fun _ i => i.trans_le room, fun y p => (P.below y p).trans_le le⟩ (fun y q v => ?_)
    (fun _ _ _ _ _ _ _ _ h k => h.setPages.then fun _ _ _ ⟨e, h⟩ => e ▸ k _ (e ▸ h)) a h).mono fun _ _ _ ⟨μ', Ω', ⟨_, later, _⟩, f⟩ => ⟨μ', Ω', st ▸ later.stack, f⟩
  obtain ⟨t, p, i⟩ := mem_map.1 v; obtain ⟨z, j, e⟩ := P.roots t p
  rw [inj_on_of_nodup_map tables.nodup q j (i.symm.trans (congrArg (·.id) e).symm), asHashed_base e]; exact u (mem_map_of_mem p)
end Readable.Menu.Class
