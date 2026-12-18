-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedTold.lean: KL/ArchBatchTold with picks after queries. If a smaller value fixes the declared one on the batches that a key takes, all properties hold with the smaller value declared. General steps; the limits of both files hold. -/
import KL.ArchBatchTold
import KL.ArchBatchPicked
import KL.ArchPickedFrom
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
open Preprocessing.Proof (bind_assoc pure_bind withTrace_map)
open FromKeyed (within)
variable {lam : ℕ}
section
variable {Input : Type} {blocks : Input → ℕ} {Key Request Shown Less : Input → Type} {Data : ∀ i, Part (blocks i) → Type} {F : Family lam Key Data Request}
  {R : ∀ i, Relation (Key i) (Data i) (Request i) (Shown i)} {R' : ∀ i, Relation (Key i) (Data i) (Request i) (Less i)}
theorem Family.mean_map {tI tW tV} (φ : ∀ i d, Choice (R' i) (F.argument i d) tV → Choice (R i) (F.argument i d) tV) (picker : F.Picker R' tI tW tV) (value) :
    Family.mean (R := R) (within (fun a => ⟨a.1, fun d keys => (a.2 d keys).map (within (φ _ d))⟩) picker) value = Family.mean picker fun i d keys c => value i d keys (φ i d c) := by
  refine congrArg (fun p : OracleAlgorithm lam (Option (Oracle lam → ℝ≥0∞)) => ∫⁻ f, ∑' out, p.run f (some out) * out f ∂U lam) ?_
  simp only [Family.afterPick, within, withTrace_map, bind_eq, bind_assoc, pure_bind]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => congrArg _ (funext₂ fun keys _ => ?_)))
  cases a.1.2 d.1 keys; · rfl
  simp only [Option.map_some, Option.elim_some, within, withTrace_map, bind_assoc, pure_bind]
theorem Family.toldLess {more : ∀ i, Key i → Less i → Option (Shown i)} (holds : ∀ i, (R' i).holds = (R i).holds) (takes : ∀ i, (R' i).takes = (R i).takes)
    (same : ∀ i key data x, (R i).takes key x → more i key ((R' i).shown key data x) = some ((R i).shown key data x)) {budget α ζ} {S : F.Simulator Shown} (k : F.Completeness R budget α ∧ F.ZeroKnowledge R S ζ) :
    F.Completeness R' budget α ∧ F.ZeroKnowledge R' (fun i d l => (S i d l).toldLess (more i)) ζ := by
  let φ {tV} i d (c : Choice (R' i) (F.argument i d) tV) : Choice (R i) (F.argument i d) tV := { c with fair := fun v x e => holds i ▸ takes i ▸ c.fair v x e }
  have ideal {tV} i d keys (c : Choice (R' i) (F.argument i d) tV) l : c.ideal keys (fun l => (S i d l).toldLess (more i)) l = (φ i d c).ideal keys (S i d) l := by
    have loop (U : AdvVerifier lam (Key i × Request i) (Option (F.argument i d).Proof)) : ∀ v st, idealLoop _ (((S i d l).toldLess (more i)).after keys l) (fun x => (R' i).shown x.1 c.data x.2) c.environment U v st =
        idealLoop _ ((S i d l).after keys l) (fun x => (R i).shown x.1 c.data x.2) c.environment U v st := by
      induction U with
      | halt => exact fun _ _ => rfl
      | query q n ih => exact fun v st => congrArg (PMF.bind _) (funext fun _ => ih ..)
      | sample m n ih => exact fun v st => congrArg (PMF.bind _) (funext fun _ => ih ..)
      | request n ih =>
        intro v st; simp only [idealLoop]
        cases e : c.environment v with
        | none => rfl
        | some x => simp only [Simulator.after, Simulator.toldLess, same _ _ c.data _ ((φ i d c).fair v x e).2, Option.elim_some]; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
    exact congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => congrArg (PMF.map some) (loop ..))
  refine ⟨fun tI tW tV picker => ?_, fun tI tW tV picker => ?_⟩
  · have := k.1 _ _ _ (within (fun a => ⟨a.1, fun d keys => (a.2 d keys).map (within (φ _ d))⟩) picker); rw [Family.mean_map, Family.mean_map] at this; exact this
  · have := k.2 _ _ _ (within (fun a => ⟨a.1, fun d keys => (a.2 d keys).map (within (φ _ d))⟩) picker); dsimp only at this ⊢; rw [Family.mean_map, Family.mean_map] at this; simp only [ideal]; exact this
end
variable {C : Claims} {D : C.OnBatches} {Less : C.PublicParameters → Type} (less : ∀ pp, C.Key pp → (∀ part, C.Data pp part) → List (C.Request pp) → Less pp)
/-- **The same steps and extractor**; the simulators are told the new value alone. -/
def HashedBatches.declaring (X : HashedBatches lam D) : HashedBatches lam (D.declaring less) :=
  { X with
    simulator := fun pp d l => (X.simulator pp d l).toldLess (D.more less pp)
    linkedSimulator := fun pp d l => (X.linkedSimulator pp d l).toldLess fun key told => told.elim (some none) fun t => (D.more less pp key t).map some }
variable {less}
/-- **All properties carry over**, at the same errors. -/
theorem HashedBatches.IsSecure.declaring {X : HashedBatches lam D} {Admits α β ε ζ} (secure : X.IsSecure Admits α β ε ζ) (fixed : D.FixedBy less) : (X.declaring less).IsSecure Admits α β ε ζ := by
  have found pp key data l (room : D.room pp key l) : D.more less pp key (less pp key data l) = some (D.shown pp key data l) := by
    have some' : ∃ x : (∀ part, C.Data pp part) × List (C.Request pp), D.room pp key x.2 ∧ less pp key x.1 x.2 = less pp key data l := ⟨(data, l), room, rfl⟩
    exact (dif_pos some').trans (congrArg some (fixed _ _ _ _ _ _ some'.choose_spec.1 room some'.choose_spec.2))
  obtain ⟨⟨keys, gives, sound, a, b⟩, blind, places, onLinks⟩ := secure
  let R i := D.claims.relation (X.at' i); let R' i := (D.declaring less).claims.relation (X.at' i)
  refine ⟨⟨keys, gives, sound, Family.toldLess (F := X.hashed.onInputs) (R := R) (R' := R') (fun _ => rfl) (fun _ => rfl) (fun i key data x => found _ key data x.requests) a,
    Family.toldLess (F := X.hashed.linked) (R := (R · |>.withLinks)) (R' := (R' · |>.withLinks)) (more := fun i key told => told.elim (some none) fun t => (D.more less _ key t).map some) (fun _ => rfl) (fun _ => rfl) (fun i key data x t => ?_) b⟩,
    fun pp d l => ⟨(blind pp d l).1.toldLess, (blind pp d l).2.toldLess⟩, places, onLinks⟩
  cases x with
  | none => rfl
  | some x => exact congrArg (Option.map some) (found _ key data _ (t x rfl))
end CommitAndProve.Architecture
