-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedAny.lean: soundness under a key for any files and any seal, brought with each proof. After KL/FinalAny. -/
import KL.FinalAny
import KL.PathsMember
namespace KL.Final.Keyed
open KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
noncomputable section
/-- Files as in the statement for any files, whose schedule has the form that a key asks, and whose index reads no list of places. -/
abbrev Brings := {picked : Picked // picked.files.Formed ∧ picked.files.Unlisted}
def errorForAnyFiles (queries checks : ℕ) : ℝ≥0∞ :=
  queries / 2 ^ 128 + checks / 2 ^ 119 + 4 * collisionError (queries + checks * 2 ^ 49) + 1 / 2 ^ 250 + setupError

namespace Brought
open Final.Proof AnyFiles
open HashCore.Game (seen)
local notation "Good" => HashCore.Game.Good
theorem fewer {X Y : Bytes → List HashCore.Dig} (sub : ∀ x, X x ⊆ Y x) : ∀ {H : HashCore.Game.Log}, (seen X H ⊆ seen Y H) ∧ (Good Y H → Good X H) := by
  have one x : (HashCore.Game.places X x).toFinset ⊆ (HashCore.Game.places Y x).toFinset := fun d m => List.mem_toFinset.2 (by
    have := List.mem_toFinset.1 m; simp only [HashCore.Game.places, List.mem_append] at this ⊢; exact this.imp_right (sub x ·))
  intro H; induction H with
  | nil => exact ⟨fun _ => id, id⟩
  | cons e L ih => exact ⟨by simp only [seen]; gcongr; exacts [one _, ih.1], fun g => ⟨g.1, fun m => g.2.1 (Finset.union_subset_union (one _) ih.1 m), ih.2 g.2.2⟩⟩
section
variable {S : Guarded p128} (F : S.Formed) (n : ℕ)
include F
theorem tagF : (S.tagged n).Formed := F.pointed
theorem tagV {r t} (c : S.Vouched r t) : (S.tagged n).Vouched r t := c.pointed F.free F.none
theorem tagRows (s m) : ((S.tagged n).at s).trueRows m = (S.at s).trueRows m.1 := F.rows_pointed s m
end
def more (x : Bytes) : List HashCore.Dig := Tie.spelled x ++ Guarded.tagPlace 128 x
theorem narrow {H} (good : Good (AnyFiles.places more) H) : Good (AnyFiles.places Tie.spelled) H := (fewer fun _ _ m => (List.mem_append.1 m).elim (List.mem_append_left _) fun m => List.mem_append_right _ (List.mem_append_left _ m)).2 good
/-- What is asked of programs and their index. -/
structure Seated (c : Chair) : Prop where
  vouched : c.1.kernel.Vouched (1 / 2 ^ 128) perCheck ∧ c.1.kernel.calls ≤ 2 ^ 48
  told : ∀ σ, Fine σ → ∀ F, let S := c.1.kernel.at (c.1.kernel.index.pieces.map (σ · |>.bytes)); ∀ f ∈ S.index.sure ++ S.index.far, f.Says { S.toGround with Format := F } (S.batchData c.2) 0
  indexed : c.1.files.Indexed
  tied : (dataOf c.1.files.schedules).length ≤ 32 ∧ ∀ q ∈ c.1.files.schedules.index.labels.head?, 2 ≤ q.1.length
variable {I : Type} (f : I → Chair)
def kern (i : I) : Guarded p128 := (f i).1.kernel
def mode (i : I) : (kern f i).Mode := (f i).2
def stamp (q : I × Tag × Bytes) : Option Guarded.Stamp := if (f q.1).1.batch.length = 128 then some ⟨(f q.1).1.indexFrame, q.2.1.1, q.2.2⟩ else none
def Knows (q : I × Tag × Bytes) (H : HashCore.Game.Log) : Prop := Tie.Deep (f q.1).1.files.schedules H
def Known (q : I × Tag × Bytes) (k : AnyFiles.Step) (H : HashCore.Game.Log) : Prop := let x := (f q.1).1; Tie.Known x.texts x.files.schedules x.files.layout k H ∧ (k = none → Knows f q H)
abbrev system (q : I × Tag × Bytes) : Guarded p128 := (kern f q.1).tagged (f q.1).1.batch.length
variable {f}
theorem long {q k H} (a : Known f q k H) : (f q.1).1.batch.length = 128 := by
  have := a.1.1; simp only [List.range, List.range.loop, List.map_cons, List.cons.injEq] at this; exact this.2.2.1
theorem described (q) : (system f q).describe (mode f q.1, q.2.1) = (f q.1).1.batch ++ q.2.1.1 ++ Quick.Run.L (seats _ (f q.1).2) := by
  show ((f q.1).1.files.kernel.describe (f q.1).2).take _ ++ _ ++ ((f q.1).1.files.kernel.describe (f q.1).2).drop _ = _
  rw [(at_seats _ _).1]; exact congrArg₂ (· ++ _ ++ ·) (List.take_left' rfl) (List.drop_left' rfl)
theorem cut {i j H} (u : Known f i none H) (v : Known f j none H) (e : (system f i).describe (mode f i.1, i.2.1) = (system f j).describe (mode f j.1, j.2.1)) :
    (f i.1).1.kernel.describe (f i.1).2 = (f j.1).1.kernel.describe (f j.1).2 ∧ i.2.1 = j.2.1 := by
  rw [described, described] at e
  obtain ⟨a, b⟩ := List.append_inj e (by simp [long u, long v, i.2.1.2, j.2.1.2])
  obtain ⟨a, d⟩ := List.append_inj a (by rw [long u, long v])
  exact ⟨(at_seats _ _).1.trans ((congrArg₂ _ a b).trans (at_seats (f j.1).1.files _).1.symm), Subtype.ext d⟩
variable (ok : ∀ i, Seated (f i))
include ok
theorem formed (i) : (kern f i).Formed := have k := (ok i).indexed.formed; ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7, k.8⟩
theorem vouched (i) : (kern f i).Vouched (1 / 2 ^ 128) perCheck := (ok i).vouched.1
theorem alike : Guarded.Alike (system f) (fun q => (mode f q.1, q.2.1)) (fun q => Final.Proof.wide (f q.1)) more (Known f) := by
  refine ⟨fun q => chairs.wider (f q.1), fun q σ k e l K good s => ?_, fun i j σ b l K good u v => ?_, fun i j σ b K good u v => ?_, fun i j σ K good u v x y z => ?_⟩
  · rintro ⟨r, a⟩ known; obtain ⟨y, d⟩ := e
    have top {x} (e : y = x) : (x, d) ∈ (y, d) :: l := e ▸ .head _
    rcases k with _ | ⟨_ | _, _ | _⟩; rotate_left
    iterate 4 exact ⟨Tie.Known.early (narrow good) s (f q.1).1.taken.2.1 ⟨r, a.1, rfl⟩ (top (by first | exact a.2 | exact a.2.1)) known.1, nofun⟩
    have k := Tie.Known.early (k := none) (narrow good) s (f q.1).1.taken.2.1 ⟨_, (congrArg (· ++ r) (described q)).trans (by rw [List.append_assoc, List.append_assoc]; rfl), Bool.rec ⟨_, a.2.2.1⟩ ⟨_, a.2.2.2.1⟩⟩ (top a.2.1) known.1
    exact ⟨k, fun _ => (Tie.Deep.early (narrow good) s (ok _).tied.1 (ok _).tied.2 (known.2 rfl)).1 k.2.1⟩
  · have := chairs.once (f i.1) (f j.1) σ b l K (narrow good) u.1 v.1; cases b <;> exact this
  · have := chairs.point (f i.1) (f j.1) σ b K (narrow good) u.1 v.1; cases b <;> exact this
  obtain ⟨x, t⟩ := cut u v x
  have q := chairs.batch (f i.1) (f j.1) σ K (narrow good) u.1 v.1 x y z
  exact ⟨q.1, q.2, q.3, q.4, ⟨(Guarded.fed_update (formed ok _).free _ (.head _) ..).trans ((congrArg₂ (Function.update · indexZ ·) q.5.1 (congrArg (fun t : Tag => readLeaf [1] (t.1.drop 32)) t)).trans (Guarded.fed_update (formed ok _).free _ (.head _) ..).symm), q.5.2⟩, q.6⟩
theorem same {i j} (e : indexBytes (f i).1.files.schedules = indexBytes (f j).1.files.schedules) (d : dataOf (f i).1.files.schedules = dataOf (f j).1.files.schedules) : let S := kern f
    ((S i).indexSizes, (S i).index.words) = ((S j).indexSizes, (S j).index.words) ∧ (S i).index.pieces = (S j).index.pieces ∧ ∀ string, ((S i).at string).trueRows (mode f i) = ((S j).at string).trueRows (mode f j) := by
  obtain ⟨l, a, b⟩ := PublicFiles.sameIndex (ok i).indexed (ok j).indexed e d
  exact ⟨a, congrArg (List.flatMap _) l, fun s => b s (f i).2 (f j).2⟩
theorem stamps : Guarded.Stamps (system f) (fun q => (mode f q.1, q.2.1)) (stamp f) (Knows f) more (Known f) := by
  have F (q) : (system f q).Formed := tagF (formed ok q.1) _
  refine ⟨fun q => ⟨(F q).free, (F q).none⟩, fun q t m => ?_, fun q H a => a.2 rfl, fun q t m r d L H good l s a => ?_, fun i j L good u v e _ _ => ?_, fun i j L good u v t m t' m' e => ?_⟩
  · obtain ⟨n, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
    refine ⟨F q, Function.update_self indexZ _ ((kern f q.1).batchData (mode f q.1)), fun r => HashCore.Game.extra_mem (List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.2 (.symm ?_))))⟩
    rw [described, ← List.take_append_drop 32 q.2.1.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [n]; rfl) (List.length_take_of_le (by rw [q.2.1.2]; decide))
  · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m
    exact (Tie.Deep.early (src := (f q.1).1.texts) (narrow good) s (ok _).tied.1 (ok _).tied.2 a).2 r d l (.head _)
  · rw [stamp, stamp, if_pos (long u), if_pos (long v)]; exact congrArg (fun t : Tag => some t.1) (cut u v e).2
  · obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 m'
    obtain ⟨a, b⟩ := Tie.Deep.one (narrow good) u v e
    obtain ⟨x, y, z⟩ := same ok a b
    refine ⟨congrArg (fun q => (q.1, q.2, Word.point)) x, fun σ => (tagRows (formed ok i.1) _ _ (mode f i.1, i.2.1)).trans (.trans ?_ (tagRows (formed ok j.1) _ _ (mode f j.1, j.2.1)).symm)⟩
    exact (z _).trans (congrArg (fun l : List Bytes => ((kern f j.1).at (l.map (σ · |>.bytes))).trueRows (mode f j.1)) y)
variable {P : I → Σ S : Guarded p128, S.Mode} (is : P = fun i => ⟨(f i).1.kernel, (f i).2⟩)
include is
theorem programs : ∀ i, (P i).1.Formed ∧ (P i).1.Vouched (1 / 2 ^ 128) perCheck ∧ (P i).1.calls ≤ 2 ^ 48 := by subst is; exact fun i => ⟨formed ok i, (ok i).vouched⟩
omit ok is
theorem told {gate frame c log} : Told more gate frame c log → Told Tie.spelled gate frame c log := fun ⟨h, L, H, g, r⟩ => ⟨h, L, H, narrow g, r⟩
abbrev Stool := Σ x : Brings, x.1.files.Places
def chair (i : Stool) : Chair := ⟨sourced i.1.1, i.2⟩
theorem seated (i : Stool) : Seated (chair i) := have k := i.1.1.named; have v := (Final.Proof.renamed i.1.1).1
  ⟨v, toldAt i.1.1 i.2, ⟨v.1.passes, (grantsOf i.1.1.setup :), i.1.2.1, i.1.2.2⟩, (tied_few k :), (tied_label k :)⟩
end Brought
end
end KL.Final.Keyed
