-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchTold.lean: a scheme with batches whose simulators are told another value. If it fixes the declared one on the batches that a key takes, all properties hold with it declared; it bounds what shows, and may tell more. General steps.
Limits. The new simulator picks any batch and data with the value that it is told; as in KL/ArchNotion, its time isn't bounded. -/
import KL.ArchBatchOne
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
variable {lam blocks : ℕ} {Key Request Shown Less : Type} {Data : Part blocks → Type} {A : Argument lam Key Data Request}
/-- It finds the larger value from key and smaller value. -/
def Simulator.toldLess (S : Simulator A Shown) (more : Key → Less → Option Shown) : Simulator A Less :=
  { S with prove := fun st x t => (more x.1 t).elim (.pure (none, st)) (S.prove st x) }
/-- The same, reading the request too. -/
def Simulator.toldAt (S : Simulator A Shown) (more : Key × Request → Less → Option Shown) : Simulator A Less :=
  { S with prove := fun st x t => (more x t).elim (.pure (none, st)) (S.prove st x) }
theorem IsArgument.toldAt {R : Relation Key Data Request Shown} {R' : Relation Key Data Request Less} {more : Key × Request → Less → Option Shown} (holds : R'.holds = R.holds) (takes : R'.takes = R.takes)
    (same : ∀ key data x, R.takes key x → more (key, x) (R'.shown key data x) = some (R.shown key data x)) {budget E S α β ε ζ} (k : IsArgument R A budget E S α β ε ζ) : IsArgument R' A budget E (S.toldAt more) α β ε ζ := by
  have fair {data Z} (y : Fair R' A data Z) : Fair R A data Z := fun v x e => holds ▸ takes ▸ y v x e
  refine ⟨k.keys, ⟨k.completeness.opens, fun data V Z y => k.completeness.serves data V Z (fair y)⟩, k.binding, by have := k.soundness; unfold Soundness at this ⊢; rwa [holds], fun data t V Z y b => ?_⟩
  have loop (U : AdvVerifier lam (Key × Request) (Option A.Proof)) : ∀ v st, idealLoop A (S.toldAt more) (fun x => R'.shown x.1 data x.2) Z U v st = idealLoop A S (fun x => R.shown x.1 data x.2) Z U v st := by
    induction U with
    | halt => exact fun _ _ => rfl
    | query q n ih => exact fun v st => congrArg (PMF.bind _) (funext fun _ => ih ..)
    | sample m n ih => exact fun v st => congrArg (PMF.bind _) (funext fun _ => ih ..)
    | request n ih =>
      intro v st; simp only [idealLoop]
      cases e : Z v with
      | none => rfl
      | some x => simp only [Simulator.toldAt, same _ data _ (fair y v x e).2, Option.elim_some]; exact congrArg (PMF.bind _) (funext fun _ => ih ..)
  have e : idealExp R' A (S.toldAt more) data V Z = idealExp R A S data V Z := congrArg (PMF.bind _) (funext fun | none => rfl | some (_, _) => congrArg (PMF.map some) (loop ..))
  exact e ▸ k.zeroKnowledge data t V Z (fair y) b
theorem IsArgument.toldLess {R : Relation Key Data Request Shown} {R' : Relation Key Data Request Less} {more : Key → Less → Option Shown} (holds : R'.holds = R.holds) (takes : R'.takes = R.takes)
    (same : ∀ key data x, R.takes key x → more key (R'.shown key data x) = some (R.shown key data x)) {budget E S α β ε ζ} (k : IsArgument R A budget E S α β ε ζ) : IsArgument R' A budget E (S.toldLess more) α β ε ζ :=
  k.toldAt (more := (more ·.1)) holds takes same
theorem Simulator.ReadsOnly.toldLess {Seen} {seen : Request → Seen} {S : Simulator A Shown} {more : Key → Less → Option Shown} (k : S.ReadsOnly seen) : (S.toldLess more).ReadsOnly seen := fun st key x x' t e => by
  simp only [Simulator.toldLess]; cases more key t; exacts [rfl, k st key x x' _ e]
variable {C : Claims} (D : C.OnBatches) {Less : C.PublicParameters → Type} (less : ∀ pp, C.Key pp → (∀ part, C.Data pp part) → List (C.Request pp) → Less pp)
/-- The same rooms and content, with another declared value. -/
abbrev Claims.OnBatches.declaring : C.OnBatches := { D with Told := Less, shown := less }
/-- On the batches that a key takes, the new value fixes the old. -/
def Claims.OnBatches.FixedBy : Prop := ∀ pp key data data' l l', D.room pp key l → D.room pp key l' → less pp key data l = less pp key data' l' → D.shown pp key data l = D.shown pp key data' l'
def Claims.OnBatches.more (pp) (key : C.Key pp) (told : Less pp) : Option (D.Told pp) :=
  if some' : ∃ x : (∀ part, C.Data pp part) × List (C.Request pp), D.room pp key x.2 ∧ less pp key x.1 x.2 = told then some (D.shown pp key some'.choose.1 some'.choose.2) else none
variable {D} in
/-- **The same steps and extractor**; the simulators are told the new value alone. -/
def WithBatches.declaring (X : WithBatches lam D) : WithBatches lam (D.declaring less) :=
  { X with
    simulator := fun pp => (X.simulator pp).toldLess (D.more less pp)
    linkedSimulator := fun pp => (X.linkedSimulator pp).toldLess fun key told => told.elim (some none) fun t => (D.more less pp key t).map some }
variable {D less}
/-- **All properties carry over**, at the same errors. -/
theorem WithBatches.IsSecure.declaring {X : WithBatches lam D} {Admits α β ε ζ} (secure : X.IsSecure Admits α β ε ζ) (fixed : D.FixedBy less) : (X.declaring less).IsSecure Admits α β ε ζ := by
  have found pp key data l (room : D.room pp key l) : D.more less pp key (less pp key data l) = some (D.shown pp key data l) := by
    have some' : ∃ x : (∀ part, C.Data pp part) × List (C.Request pp), D.room pp key x.2 ∧ less pp key x.1 x.2 = less pp key data l := ⟨(data, l), room, rfl⟩
    exact (dif_pos some').trans (congrArg some (fixed _ _ _ _ _ _ some'.choose_spec.1 room some'.choose_spec.2))
  refine ⟨fun spec par => ?_, fun spec par => let ⟨⟨a, b⟩, c⟩ := secure.2 spec par; ⟨⟨a.toldLess, b.toldLess⟩, c⟩⟩
  obtain ⟨a, b, c⟩ := secure.1 spec par
  let R' := (D.declaring less).claims.relation (X.derive spec par)
  let R := D.claims.relation (X.derive spec par)
  refine ⟨IsArgument.toldLess (R := R) (R' := R') rfl rfl (fun key data x => found _ key data x.requests) a, IsArgument.toldLess (R := R.withLinks) (R' := R'.withLinks) (more := fun key told => told.elim (some none) fun t => (D.more less _ key t).map some) rfl rfl (fun key data x t => ?_) b, c⟩
  cases x with
  | none => rfl
  | some x => exact congrArg (Option.map some) (found _ key data _ (t x rfl))
section
variable (D less)
def Claims.OnBatches.moreAlone (pp) (x : C.Key pp × C.Request pp) (told : Less pp) : Option (D.Told pp) :=
  if some' : ∃ data, less pp x.1 data [x.2] = told then some (D.shown pp x.1 some'.choose [x.2]) else none
variable {D}
/-- **One client**, with simulators that are told the new value and read the request. -/
def WithBatches.aloneDeclaring (X : WithBatches lam D) (spare : ∀ pp, (X.batching pp).Shared → (X.batching pp).Own) : Named lam (D.declaring less).alone := let Y := X.alone spare
  { Y with
    simulator := fun pp => (Y.simulator pp).toldAt (D.moreAlone less pp)
    linkedSimulator := fun pp => (Y.linkedSimulator pp).toldAt fun x told => x.2.elim (some none) fun request => told.bind fun t => (D.moreAlone less pp (x.1, request) t).map some }
end
theorem WithBatches.aloneDeclaring_isSecure {X : WithBatches lam D} {spare Admits α β ε ζ} (secure : (X.alone spare).IsSecure Admits α β ε ζ)
    (fixed : ∀ pp key data data' x, D.room pp key [x] → less pp key data [x] = less pp key data' [x] → D.shown pp key data [x] = D.shown pp key data' [x]) : (X.aloneDeclaring less spare).IsSecure Admits α β ε ζ := fun spec par => by
  have found pp key data x (room : D.room pp key [x]) : D.moreAlone less pp (key, x) (less pp key data [x]) = some (D.shown pp key data [x]) :=
    have some' : ∃ other, less pp key other [x] = less pp key data [x] := ⟨data, rfl⟩
    (dif_pos some').trans (congrArg some (fixed _ _ _ _ _ room some'.choose_spec))
  obtain ⟨a, b, c⟩ := secure spec par
  let R' := (D.declaring less).alone.relation (X.derive spec par); let R := D.alone.relation (X.derive spec par)
  refine ⟨IsArgument.toldAt (R := R) (R' := R') rfl rfl (fun key data x => found _ key data x) a, IsArgument.toldAt (R := R.withLinks) (R' := R'.withLinks)
    (more := fun x told => x.2.elim (some none) fun request => told.bind fun t => (D.moreAlone less _ (x.1, request) t).map some) rfl rfl (fun key data x t => ?_) b, c⟩
  cases x with
  | none => rfl
  | some x => exact congrArg (Option.map some) (found _ key data _ (t x rfl))
end CommitAndProve.Architecture
