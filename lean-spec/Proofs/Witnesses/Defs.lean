-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Provider
import KL.RoomsServe
import Proofs.Setup.Facts
import Proofs.Verdicts.Defs

/-! What accepted plans guarantee, and what it means that the page's tables are the implementation's. -/

noncomputable section
open scoped Classical
namespace Proofs.Witnesses
open Statements HashCore.F128
open KL.Klv (Scrolls)

/-- What accepted plans guarantee for one set of files. `KL.Klv.honest_plain` unpacks `honest`. -/
structure Sane (T : KL.Klv.Papers) (proofs : KL.Run.Proofs) (X : Scrolls) : Prop where
  honest : ∃ most ≤ 2 ^ 51, KL.Klv.honest T X proofs most
  fills : (X.core T.pair).fills T.pair X.fills

theorem Sane.passes {T proofs X} (h : Sane T proofs X) : (X.plans T.pair).passes T.pair :=
  h.honest.elim fun _ k => (KL.Klv.honest_plain (S := T.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) k.2 rfl rfl rfl).1.1

theorem tier_le (S) : KL.Klv.tier S ≤ 2 ^ 51 := by unfold KL.Klv.tier; split <;> norm_num

theorem planned_parts {F : KL.Final.PublicFiles} {X} (h : F.Planned X) :
    KL.Klv.honest F.schedules X F.certificates (KL.Klv.tier F.schedules.pair) ∧
      (X.core F.schedules.pair).fills F.schedules.pair X.fills ∧ 2 ^ 13 ≤ X.serves F.schedules.pair := by
  have k {a b c d : Bool} (h : (a && ((b && c) && d)) = true) : a ∧ b ∧ c := by simp_all
  obtain ⟨F, _ | ⟨x, _⟩, _ | _⟩ := F <;> exact (k h).imp_right (·.imp_right of_decide_eq_true)

theorem sane_of_planned {F : KL.Final.PublicFiles} {X} (h : F.Planned X) : Sane F.schedules F.certificates X :=
  ⟨⟨_, tier_le _, (planned_parts h).1⟩, (planned_parts h).2.1⟩

section
variable (S : KL.Spun p128)

/-- At the secrets `x`, the implementation's one-time tables are `once`, and its safeguard's rows are `rows`. -/
structure OnceFor (W : S.Witnesses) (x : S.Secrets) (rows : List Bytes → List ℕ → Scalar)
    (once : Bool → List Bytes → Arrays Scalar) : Prop where
  branch : W.model.branch x.1 = 0
  safeBranch : ∀ s, (W.safe s).branch (W.load s x).2 = 0
  rows : ∀ s, (W.load s x).2.1 = rows s
  model : ∀ s, S.model.beside false S.model.onceData x.1 (W.model.once x.1) = once false s
  safe : ∀ s, (S.at s).safe.beside false (S.at s).safe.onceData (W.load s x).2 ((W.safe s).once (W.load s x).2) = once true s
  rawModel : ∀ s, W.model.once x.1 = once false s
  rawSafe : ∀ s, (W.safe s).once (W.load s x).2 = once true s

/-- A batch's tables already hold what the implementation puts beside them. -/
structure Settled (data : Arrays Scalar) (w rows : List ℕ → Scalar) (σ : Arrays Scalar) : Prop where
  weights : σ 5 = w
  rows : σ 12 = rows
  data : ∀ i ∈ S.batch.book.base, σ i = data i

variable {S} in
theorem Settled.beside_eq {data rows σ} {w : S.toSystem.Weights} (h : Settled S data w.1 rows σ) :
    S.beside true data w (Function.update σ KL.guardWts rows) = σ := by
  refine (congrArg (S.beside true data w) (Function.update_eq_self_iff.2 h.rows.symm)).trans ?_
  funext i; unfold KL.System.beside; split_ifs with a b
  · rw [a]; exact h.weights.symm
  · exact (h.data i b).symm
  · rfl
end

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} (files : ParsedVerifierDescription scope) (contents : Fin (files.last + 1) → Scrolls)

/-- What plans guarantee in every room, under either check. -/
structure Accepted : Prop where
  sane : ∀ i, Sane (files.contents i).schedules (files.contents i).certificates (contents i)
  fit : ∀ i, ((contents i).plans (files.contents i).schedules.pair).fit ((contents 0).plans (files.contents 0).schedules.pair) =
    (contents i).plans (files.contents i).schedules.pair
  filler : ∀ i, Proofs.Verdicts.FillerFits (files.contents i).schedules.terms

variable {files contents}

theorem accepted_of_one (one : files.last = 0) (h : (files.rooms.setup 0).Planned (contents 0)) : Accepted files contents :=
  ⟨fun i => files.room_eq_zero i one ▸ sane_of_planned h, fun i => files.room_eq_zero i one ▸ rfl,
    files.fillerFits (X := contents) (first := fun _ => false) (.inl ⟨one, h⟩)⟩

theorem accepted_of_rooms {first} (h : files.rooms.Planned contents first) : Accepted files contents :=
  have each := (KL.Final.Rooms.Proof.sizes h).2
  ⟨fun i => have k := KL.Final.Rooms.Proof.parts (each i).2; ⟨⟨_, le_rfl, k.2.1⟩, k.2.2⟩, fun i => (each i).1.1,
    files.fillerFits (.inr h)⟩

theorem accepted_of_plans (plans : ProverSetup files) : Accepted files plans.description :=
  plans.accepted.elim (fun h => accepted_of_one h.1 h.2) accepted_of_rooms

/-- The implementation's secrets. -/
abbrev src [files.Faithful] (secrets : files.iop.Secrets) : (files.rooms.setup 0).kernel.Secrets :=
  (files.weightsEquiv secrets.1, files.safeguardEquiv secrets.2)

/-- The page's requests, from texts whose prompts begin with a class. -/
abbrev requestsOf (texts : List (List Token × List Token)) : List ClientRequest := texts.map fun t => ⟨t.1.tail, t.2, 0⟩

variable (T : Tables files)

/-- The one-time tables and spare rows of `T` are those of `W`. -/
def Once [files.Faithful] (W : (files.rooms.setup 0).kernel.Witnesses) : Prop := ∀ secrets,
  OnceFor _ W (src secrets) (T.matrix secrets true) fun g s => T.oneTime g ((files.format g).arrays s) (T.matrix secrets g s)

/-- The tables of `T` for this batch hold the secrets and the public arrays. -/
def SettledAt (secrets : files.iop.Secrets) (p : files.iop.BatchLayout) (texts : List (List Token × List Token)) : Prop := ∀ s,
  Settled ((files.rooms.setup p.1).kernel.at s) (((files.rooms.setup p.1).kernel.at s).batchData (files.placeEquiv p.1 p.2))
    (arrayOf secrets.1.1) (T.matrix secrets true s) (T.batch p secrets texts s)

variable (contents)

/-- These tables and plans are this provider's, for one set of files. `provider.meets` then gives `Met`. -/
structure OfProvider [files.Faithful] (provider : KL.Final.Provider (files.rooms.setup 0)) : Prop where
  one : files.last = 0
  plans : provider.plans = contents 0
  once : Once T provider.tables
  batch : ∀ p secrets texts s, provider.tables.batch s (files.placeEquiv 0 p) (src secrets) texts = T.batch ⟨0, p⟩ secrets texts s
  settled : ∀ secrets p texts, files.iop.Admitted p (requestsOf texts) → SettledAt T secrets p texts

/-- These tables and plans are this staff's. By `KL.Troupe.Met.own`, `troupe.best` keeps them where `met` holds. -/
structure OfStaff [files.Faithful] (batches : files.iop.Secrets → files.iop.BatchLayout → List (List Token × List Token) → Prop) (staff : files.rooms.Staff) : Prop where
  plans : staff.plans = contents
  once : Once T staff.tables
  batch : ∀ p secrets texts s, staff.fill s (files.placementEquiv p) (src secrets) texts = T.batch p secrets texts s
  settled : ∀ secrets p texts, batches secrets p texts → SettledAt T secrets p texts
  met : ∀ secrets p requests, batches secrets p (KL.System.texts requests) →
    staff.troupe.Met (src secrets) (files.placementEquiv p) requests

end Proofs.Witnesses
