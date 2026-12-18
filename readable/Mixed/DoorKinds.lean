-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The job of a batch with all kinds in all layers. -/
import Mixed.DoorInside
import Floats.Doors
noncomputable section
namespace Readable.Roll
open KL KL.Spec KL.Ends KL.Bridge KL.Klv KL.Says
local notation "Z" => ZMod HashCore.F128.p128
variable (T : Papers) (L : Setup) (Y : Bf16.Mix.Whole)
def flatMix : Job := ⟨⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩, fun _ => [], [], fun _ _ => #[],
  Y.late.toBranch, Y.honest, fun _ t => ∀ y ∈ t, (request y.1 y.2).Valid T.terms, fun _ w g t i => Y.honest.verdict w g (t.getD i ([], [])),
  fun V => ∀ q ∈ Y.late.sets, q.Holds V.weights, Y.exact.Met Y.late.longData, Beyond Y.late Y.more⟩
/-- The function at whole slots. -/
structure Blended : Prop where
  (blend : L.lineup.blend (unshared T L) T.terms.toManner = some Y) (word : L.word = []) (all : Y.Z.mix = [])
variable {T L Y} {P : PairPlans} (k : Blended T L Y)
include k
namespace Blended
theorem sizes : ∃ S b e n, L.lineup = .hybrid Y.Z S b e n ∧ Y.core = S.core Y.Z := by
  obtain ⟨a, -, c⟩ := k; revert a; cases L.lineup <;> rintro ⟨⟩; exact ⟨_, _, _, _, rfl, if_pos c⟩
theorem branch (w : List ℕ → Z) : L.branch w = 0 := by simp [Layout.branch, k.word, sumT]
theorem pair : pairAt T L (unshared T L) = [Y.player] := (Lineup.blend_is k.blend).2.2.2.1
theorem read (kind) (w s : List ℕ → Z) : L.at kind w s = tensors kind (L.laid.getD 0 []) s := by rw [Layout.at, k.branch]
theorem late : L.lineup.late (unshared T L) T.terms.toManner = some (Y.player, Y.late) := (Lineup.blend_is (three := false) k.blend).2.2.1
theorem unplain : honestyAt T L (unshared T L) = [] := honesty_nil T L k.late
theorem shaped (s) (g : guards T L s) : Y.honest.Shaped (guardAt L s) := by
  have := g.2 0 (by omega); have e := k.blend; unfold guarding pairAt Setup.members at this
  obtain ⟨_, U⟩ := L; clear k; cases U <;> cases e; exact (this _ rfl :)
theorem honests_eq (w : List ℕ → Z) : (Bridge.honests T L)[L.branch w]? = some Y.honest := by
  rw [k.branch, Bridge.honests, Bridge.honesty, k.unplain, k.late, (Lineup.late_blend k.blend).2.1]; rfl
variable (c : flatSizes T L = [])
include c
theorem ok : (Y.B = unshared T L ∧ Y.ok ∧ Y.ends.toTerms = T.terms) ∧ Y.toWhole.ok ∧ ∃ S : Bf16.Mix.Sizes, Y.core = S.core Y.Z ∧ S.ok Y.Z Y.B := by
  obtain ⟨⟨-, z, -⟩, -⟩ := flat_facts T L c; obtain ⟨⟨e, o, x, -⟩, f⟩ := blend_sized T L z k.blend
  obtain ⟨S, _, _, _, u, v⟩ := k.sizes; have := Lineup.suits_ok z.1 (.inl (Lineup.blend_is (three := false) k.blend).2.2.2.2.1)
  rw [u] at this; exact ⟨⟨e, o, x⟩, f, S, v, e ▸ (Bool.and_eq_true_iff.1 this).2⟩
theorem flat_means : (flatMix T Y).Means T L (pairMeaning T L) := by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts T L c; obtain ⟨⟨e, o, x, y⟩, -⟩ := blend_sized T L z k.blend
  have h := Bf16.Mix.Whole.forced o (e ▸ rfl); rw [x, y, show Y.B.cards * Y.B.slots = T.slots by rw [e]; exact n] at h
  have m : pairMeaning T L = meaning L.toLayout [Y.player.branch] (guards T L) := by rw [pairMeaning, Bridge.pair, k.pair]; rfl
  refine ⟨⟨h.format, fun _ t m => Bf16.Mix.Whole.tabs_one o t m, by simpa [flatMix] using! h.claim, by simpa [flatMix] using! h.right⟩,
    ?_, ?_, ?_, fun _ _ _ => rfl, fun _ w => w.1.2⟩ <;>
  simp +contextual [m, flatMix, Bridge.meaning, Whole, Bridge.Format, Branched, funext_iff, Bridge.claim, IsRight, Layout.at, k.branch,
    weightsAt, guardAt, Bf16.Mix.Whole.player]
variable (s : L.lineup.served)
include s
theorem flat_fills : (flatMix T Y).Fills T L (pairMeaning T L) := by
  obtain ⟨⟨n, z, -⟩, -⟩ := flat_facts T L c; obtain ⟨⟨e, o, x, y⟩, f⟩ := blend_sized T L z k.blend
  have h := (congr (congr (congrArg _ x) (show _ = T.slots by rw [e]; exact n)) y).mp
    (Bf16.Mix.Whole.total o ((Lineup.late_blend k.blend).2.2 s z.1 f) (e ▸ rfl))
  obtain ⟨_, _, _, _, -, core⟩ := k.sizes
  exact ⟨(mixLongs core).fulfils ⟨h.once, fun _ w g t a b c f => (h.batch w g t a b c f).mono (fun _ => id) fun V u U B D x y own asks =>
    u U B (List.append_nil (Branch.data _) ▸ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩, nofun, (k.flat_means c).format, k.shaped,
    fun _ _ _ => ⟨_, le_rfl, fun _ _ => rfl⟩, (of_decide_eq_true (Even.need_nil.1 (List.append_eq_nil_iff.1 c).1)).imp_right And.left⟩
theorem flat_total (a : (flatMix T Y).Placed T L) (b : (flatMix T Y).Backed T L (pairMeaning T L) P) : Bridge.FlatTotal T L P :=
  fun x => (a.total (k.flat_means c) (k.flat_fills c s) b x).imp fun _ u => ⟨u.1, fun m r =>
    (u.2.1 m r).trans (and_congr_right' List.forall_mem_map),
    fun m x _ _ => ⟨_, k.honests_eq .., by rw [k.read, k.read]; exact congrFun₂ (u.2.2 m x) _ _⟩⟩
end Blended
end Readable.Roll
