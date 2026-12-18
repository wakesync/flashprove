-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOne.lean: what KL/ArchBatch gives for each client, for one client, and for the requests of the others. General steps. -/
import KL.ArchBatch
import KL.ArchBatchRead
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
open Preprocessing.Proof (Pr_map PrCoins_map prob_map)
variable {lam blocks : ℕ} {Key Request Shown Told Group : Type} {Data : Part blocks → Type} {R : Relation Key Data Request Shown} {A : Argument lam Key Data Request} {B : Batching A}
  {room : Key → List Request → Prop} {shown : Key → (∀ part, Data part) → List Request → Told} {E : Extractor A}
/-- One request, marked. -/
abbrev BatchOf.one (request : Request) : BatchOf Request := [(request, true)]
theorem both_congr {x y y' : OracleAlgorithm lam Bool} (e : y = y') : (x.bind fun a => y.bind fun b => .pure (a && b)) = x.bind fun a => y'.bind fun b => .pure (a && b) := e ▸ rfl
theorem eachMarked_one {Own : Type} (check : Request → Own → OracleAlgorithm lam Bool) (request own) : eachMarked check (BatchOf.one request).marked [own] = check request own := by
  refine Eq.trans ?_ (bind_pure_right _); exact congrArg (OracleAlgorithm.bind _) (funext fun a => congrArg OracleAlgorithm.pure (Bool.and_true a))
theorem passes_one {Own : Type} {check : Request → Own → OracleAlgorithm lam Bool} {f request} {spare : Own} : ∀ {owns}, Passes f (eachMarked check (BatchOf.one request).marked owns) → Passes f (check request (owns.headD spare))
  | [own], k => eachMarked_one check request own ▸ k
  | [], k => absurd ((prob_pure ..).symm.trans k) (by simp)
  | own :: next :: rest, k => by
    have e : eachMarked check (BatchOf.one request).marked (own :: next :: rest) = (check request own).bind fun _ => .pure false := congrArg (OracleAlgorithm.bind _) (funext fun a => congrArg OracleAlgorithm.pure (Bool.and_false a))
    rw [e, Passes, PrCoins_map] at k; exact le_antisymm ((prob_mono _ fun _ _ => rfl).trans k.le) zero_le
theorem holds_one (key data request) : (R.inBatches room shown).holds key data (BatchOf.one request) ↔ R.holds key data request := List.forall_mem_singleton
variable {group : Key → Group} {L : Links A Group}
theorem verify_one (vk cm request link shared own) : (L.argument group).verify vk cm (some request) (.inr (link, B.proof shared own)) = ((B.links L).argument group).verify vk cm (some (BatchOf.one request)) (.inr (link, shared, [own])) := by
  cases link
  · exact (eachMarked_one (fun r o => A.verify vk.2 cm r (B.proof shared o)) ..).symm
  · exact both_congr (eachMarked_one (fun r o => L.verifyOn vk.2 cm _ r (B.proof shared o)) ..).symm

/-! ## One client -/

/-- The relation of a batch of one. -/
def Relation.alone (R : Relation Key Data Request Shown) (room : Key → List Request → Prop) (shown : Key → (∀ part, Data part) → List Request → Told) : Relation Key Data Request Told :=
  ⟨R.holds, fun key request => room key [request], fun key data request => shown key data [request]⟩
section
variable (B) (spare : B.Shared → B.Own)
/-- The proof of the first marked client. The spare part is read only where there is none. -/
def Batching.first (π : B.Shared × List B.Own) : A.Proof := B.proof π.1 (π.2.headD (spare π.1))
/-- The simulator of batches, on batches of one marked request. -/
def Batching.simulatorAlone (S : Simulator B.argument Told) : Simulator B.alone Told := Reading.simulator (A := B.argument) BatchOf.one (B.first spare) S
def Batching.linksAlone (L : Links A Group) : Links B.alone Group := { L with }
def Batching.linkedSimulatorAlone (S : Simulator ((B.links L).argument group) Told) : Simulator ((B.linksAlone L).argument group) Told :=
  Reading.simulator (A := (B.links L).argument group) (Option.map BatchOf.one) (Sum.map id (Prod.map id (B.first spare))) S
end
variable (onto : ∀ π, ∃ shared own, B.proof shared own = π) (spare : B.Shared → B.Own)
include onto
/-- **One client**: batches of one are secure in the notion, with the declared value of batches, at the same errors, if every proof has a shared part and an own, and the budget counts a batch as one request. -/
theorem Batching.oneClient {budget : Budget Key Request} {budget' : Budget Key (BatchOf Request)} (same : ∀ served x, budget' (served.map (Prod.map id BatchOf.one)) (x.1, BatchOf.one x.2) ↔ budget served x) {S α β ε ζ}
    (secure : IsArgument (R.inBatches room shown) B.argument budget' E S α β ε ζ) : IsArgument (R.alone room shown) B.alone budget E (B.simulatorAlone spare S) α β ε ζ := by
  choose shared own parts using onto
  exact Reading.isArgument (A := B.argument) (back := fun b => b.head?.map (·.1)) (fun _ => rfl) (fun _ _ _ => Eq.symm ((Preprocessing.Proof.bind_assoc ..).trans (congrArg _ (funext fun out => by obtain ⟨_ | _, _⟩ := out <;> rfl))))
    (fun _ vk cm _ π k => passes_one (check := fun r o => A.verify vk cm r (B.proof π.1 o)) k) (fun _ π => (shared π, [own π])) (fun vk cm _ π => (congrArg _ (parts π).symm).trans (eachMarked_one (fun r o => A.verify vk cm r (B.proof (shared π) o)) ..).symm)
    (fun _ _ _ => (holds_one ..).symm) (fun _ _ => id) (fun _ _ _ => rfl) same secure
/-- **The same with links.** -/
theorem Batching.oneClient_withLinks {budget : Budget Key (Option Request)} {budget' : Budget Key (Option (BatchOf Request))}
    (same : ∀ served x, budget' (served.map (Prod.map id (Option.map BatchOf.one))) (x.1, x.2.map BatchOf.one) ↔ budget served x) {S α β ε ζ}
    (secure : IsArgument (R.inBatches room shown).withLinks ((B.links L).argument group) budget' E S α β ε ζ) :
    IsArgument (R.alone room shown).withLinks ((B.linksAlone L).argument group) budget E (B.linkedSimulatorAlone spare S) α β ε ζ := by
  choose shared own parts using onto
  refine Reading.isArgument (A := (B.links L).argument group) (back := fun b => b.elim (some none) (·.head?.map (some ·.1))) (fun | none | some _ => rfl) (fun _ _ x => ?_) (fun f vk cm x π k => ?_)
    (fun _ => Sum.map id (Prod.map id fun π => (shared π, [own π]))) (fun vk cm x π => ?_) (fun _ _ x => ?_) (fun _ x k _ e => ?_) (fun _ _ x => by cases x <;> rfl) same secure
  · cases x <;> simp only [Links.argument, Batching.alone, Batching.argument, Batching.links, Batching.linksAlone, Option.map_some, Option.map_none, Preprocessing.Proof.bind_assoc, Preprocessing.Proof.pure_bind] <;>
      exact congrArg _ (funext fun out => by obtain ⟨_ | _, _⟩ := out <;> rfl)
  · match x, π with
    | none, .inl _ | none, .inr _ | some _, .inl _ => exact k
    | some _, .inr (none, p) => exact passes_one (check := fun r o => A.verify vk.2 cm r (B.proof p.1 o)) k
    | some r, .inr (some l, sh, owns) =>
      match owns with
      | [o] => exact (congrArg (Passes f) (verify_one (B := B) (L := L) (group := group) vk cm r (some l) sh o)).mpr k
      | [] | _ :: _ :: _ =>
        refine absurd k fun k => ?_
        simp only [Passes, PrCoins, Links.argument, Batching.links, Option.map_some, BatchOf.marked, List.zipIdx, List.filter, List.map, eachMarked, run_bind, OracleAlgorithm.run, PMF.pure_bind, Bool.and_false, PMF.bind_const, prob_pure] at k
        simp at k
  · match x, π with
    | none, .inl _ | none, .inr _ | some _, .inl _ => rfl
    | some r, .inr (l, π) => exact Eq.trans (by cases l <;> rfl) ((congrArg (fun p => (L.argument group).verify vk cm (some r) (.inr (l, p))) (parts π).symm).trans (verify_one ..))
  · cases x; exacts [iff_of_true nofun nofun, ⟨fun k _ e => by cases e; exact (holds_one ..).2 (k _ rfl), fun k _ e => by cases e; exact (holds_one ..).1 (k _ rfl)⟩]
  · cases x <;> cases e; exact k _ rfl
omit onto
section
variable {C : Claims} {D : C.OnBatches} (X : WithBatches lam D) (spare : ∀ pp, (X.batching pp).Shared → (X.batching pp).Own)
abbrev Claims.OnBatches.alone (D : C.OnBatches) : Claims := { C with Shown := D.Told, relation := fun pp => (C.relation pp).alone (D.room pp) (D.shown pp) }
/-- The scheme whose provider proves each request in a batch of one. -/
def WithBatches.alone : Named lam D.alone :=
  { X with
    argument := fun pp => (X.batching pp).alone
    links := fun pp => (X.batching pp).linksAlone (X.links pp)
    simulator := fun pp => (X.batching pp).simulatorAlone (spare pp) (X.simulator pp)
    linkedSimulator := fun pp => (X.batching pp).linkedSimulatorAlone (spare pp) (X.linkedSimulator pp) }
/-- **For all inputs**: a scheme that is secure with batches is secure in the notion. -/
theorem WithBatches.IsSecure.alone {X : WithBatches lam D} (spare) (onto : ∀ pp π, ∃ shared own, (X.batching pp).proof shared own = π) {Admits α β ε ζ} (secure : X.IsSecure Admits α β ε ζ) : (X.alone spare).IsSecure Admits α β ε ζ := fun spec par => by
  obtain ⟨a, b, c⟩ := secure.1 spec par
  refine ⟨Batching.oneClient (onto _) _ (fun _ _ => ?_) a, Batching.oneClient_withLinks (onto _) _ (fun _ x => ?_) b, c⟩
  · simp [byGroup, upTo, List.filter_map, Function.comp_def, WithBatches.named, WithBatches.alone]; exact fun _ => .rfl
  · obtain ⟨_, _ | _⟩ := x <;> simp [byGroup, renewing, List.filter_map, Function.comp_def, WithBatches.named, WithBatches.alone, ← List.map_reverse, List.takeWhile_map] <;> exact fun _ => .rfl
end
end CommitAndProve.Architecture
