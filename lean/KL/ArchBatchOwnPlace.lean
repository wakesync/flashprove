-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchOwnPlace.lean: an honest part names its own place. A clause beside KL/ArchBatch, and the general steps that carry it.
Limits. The clause is apart from WithBatches.IsSecure. It speaks of batches that the key has room for. -/
import KL.ArchBatchFrom
import KL.ArchBatchMoved
import KL.ArchBatchTries
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve
namespace Architecture
variable {lam blocks : ℕ} {Key Request Group : Type} {Data : Part blocks → Type} {A : Argument lam Key Data Request} (B : Batching A) (L : Links A Group)
/-- No check takes this part: under no key, commitments, request, shared part or link. -/
def Batching.Refused (own : B.Own) : Prop :=
  ∀ f vk cm x shared, true ∉ ((A.verify vk cm x (B.proof shared own)).run f).support ∧ ∀ link, true ∉ ((L.verifyOn vk cm link x (B.proof shared own)).run f).support
/-- **An honest part names its own place.** Under the indexer's keys, in any state, on a batch that the key has room for: the part made for place i names i, or no check takes it.
With completeness at error 0, the part of each right request that is served names the request's number in the batch. -/
def Batching.NamesItsPlace (room : Key → List Request → Prop) : Prop :=
  ∀ f keys, some keys ∈ (A.index.run f).support → ∀ key requests, room key requests → ∀ st, ∀ out ∈ ((B.prove (keys.2 key).1 st requests).run f).support, ∀ made ∈ out.1,
    ∀ i < requests.length, B.place (made.2 i) = i ∨ B.Refused L (made.2 i)
/-- At all public parameters. -/
def WithBatches.PartsNameTheirPlace {C : Claims} {D : C.OnBatches} (X : WithBatches lam D) : Prop := ∀ pp, (X.batching pp).NamesItsPlace (X.links pp) (D.room pp)
end Architecture
theorem mem_after {lam : ℕ} {α β : Type} {f} {x : OracleAlgorithm lam α} {k : α → OracleAlgorithm lam β} {b} (m : b ∈ ((x.bind k).run f).support) : ∃ a ∈ (x.run f).support, b ∈ ((k a).run f).support := by
  rwa [run_bind, PMF.mem_support_bind_iff] at m
theorem mem_ended {lam : ℕ} {α : Type} {f} {a b : α} (m : b ∈ ((OracleAlgorithm.pure a : OracleAlgorithm lam α).run f).support) : b = a := (PMF.mem_support_pure_iff ..).1 m
theorem mem_keys {lam : ℕ} {α β : Type} {f} {x : OracleAlgorithm lam (Option α)} {g : α → β} {b} (m : some b ∈ ((x.bind fun o => .pure (o.map g)).run f).support) : ∃ a, some a ∈ (x.run f).support ∧ b = g a := by
  obtain ⟨_ | a, u, v⟩ := mem_after m <;> cases mem_ended v; exact ⟨a, u, rfl⟩
namespace Preprocessing.BatchedByKey
variable {lam : ℕ} {Key M G Rq Told Group Room Asked : Type} (X : BatchedByKey lam Key M G Rq Told Group)
def Refuses (own : X.batching.Own) : Prop := ∀ f vk cm cm' x shared,
  true ∉ ((X.argument.verify vk cm cm' x (X.batching.proof shared own)).run f).support ∧ ∀ link, true ∉ ((X.linking.verifyOn vk cm cm' link x (X.batching.proof shared own)).run f).support
/-- Under any prover key, for the places below a bound. -/
def Numbers (most : ℕ) : Prop := ∀ f pk st l, ∀ out ∈ ((X.batching.prove pk st l).run f).support, ∀ i < most, X.batching.place (out.1.2 i) = i ∨ X.Refuses (out.1.2 i)
def Names (room : Key → List Rq → Prop) : Prop := ∀ f keys, some keys ∈ (X.argument.index.run f).support → ∀ key l, room key l → ∀ st, ∀ out ∈ ((X.batching.prove (keys.2 key).1 st l).run f).support,
  ∀ i < l.length, X.batching.place (out.1.2 i) = i ∨ X.Refuses (out.1.2 i)
variable {X}
theorem Numbers.names {most room} (k : X.Numbers most) (short : ∀ key l, room key l → l.length ≤ most) : X.Names room := fun f _ _ key l y st out m i lt => k f _ st l out m i (lt.trans_le (short key l y))
theorem Names.mono {room room'} (k : X.Names room) (sub : ∀ key l, room' key l → room key l) : X.Names room' := fun f keys a key l y => k f keys a key l (sub key l y)
theorem ifPasses_names {Passes} {keyed : Passes → BatchedByKey lam Key M G Rq Told Group} {room} (k : ∀ passes, (keyed passes).Names room) : (ifPasses Passes keyed).Names room := by
  unfold ifPasses; split
  exacts [k _, fun _ _ a => nomatch mem_ended a]
theorem Names.moved [Inhabited Told] {Q : Seats Key Rq Room Asked} {P : RoomKeys X.argument Q.room} {room} (k : X.Names room) (faithful : P.Faithful) : (X.moved Q P).Names (Q.takes room) := by
  intro f keys a ρ l y st out m i lt
  obtain ⟨below, a', rfl⟩ := mem_keys a
  obtain ⟨r, -, m₁⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨o, m₂, e'⟩ := mem_after m₁; cases mem_ended e'
  have e : P.prover (Q.seat ρ l r) ((Q.stays ..).symm ▸ (P.made below ρ).1) = (below.2 (Q.seat ρ l r)).1 := by
    erw [Moves.cast_made (fun ρ => (P.made below ρ).1)]; exact congrArg (·.1) (faithful f below a' _)
  refine (k f below a' _ _ (y r (Nat.le_of_lt_succ r.2)) st o (e ▸ m₂ :) i (by rwa [List.length_map])).imp_right fun no f vk cm cm' x shared => ?_
  have step {c : X.argument.VerifierKey → OracleAlgorithm lam Bool} (n : ∀ key, true ∉ ((c key).run f).support) : true ∉ ((Q.moves.check P vk x shared.1 c).run f).support := by
    unfold Moves.check; split
    exacts [n _, fun z => nomatch mem_ended z]
  exact ⟨step fun key => (no f key cm cm' _ shared.2).1, fun link => step fun key => (no f key cm cm' _ shared.2).2 link⟩
/-- A try is bound on batches that are taken: without marks they hold. -/
theorem Numbers.inOrder {X : BatchedByKey 256 Key M G Rq Unit Group} {Sh} {R : Relation Key M G Rq Sh} {room kept} {T : X.batching.Try (R.inBatches room kept)} {tried most} (k : X.Numbers most) (short : ∀ key l, room key l → l.length ≤ most) :
    (X.inOrder T tried).Names room := by
  intro f keys a key l y st out m i lt
  obtain ⟨below, -, rfl⟩ := mem_keys a
  have lift {own} (z : X.batching.place own = i ∨ X.Refuses own) : (X.inOrder T tried).batching.place own = i ∨ (X.inOrder T tried).Refuses own := z.imp_right fun no f vk cm cm' x shared => no f (vk shared.1) cm cm' x shared.2
  have lt := lt.trans_le (short key l y)
  obtain ⟨_ | made, u, m₁⟩ := mem_after m
  · obtain ⟨o, m₂, e⟩ := mem_after m₁; cases mem_ended e; exact lift (k f _ _ l o m₂ i lt)
  cases mem_ended m₁
  let batch : BatchOf Rq := l.map (·, false)
  have e : batch.requests = l := by simp [batch, BatchOf.requests, Function.comp_def]
  have ends := T.ends f key st.1.1 st.1.2 (below.2 (ranAt tried key true)).1 st.2 batch (fun member mem => by simp [batch, BatchOf.marked, List.zipIdx_map] at mem) (e.symm ▸ y : room key batch.requests)
  rw [e] at ends; erw [ends] at u
  split at u
  · obtain ⟨o, v, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 u; exact lift (k f _ _ l _ v i lt)
  · cases (PMF.mem_support_pure_iff ..).1 u
end Preprocessing.BatchedByKey
namespace Architecture.FromKeyed
/-- **The clause**, for the provider that counts. -/
theorem byKeyInBatches_names {lam : ℕ} {C : Preprocessing.Claims} {D : (claims C).OnBatches} {derive} {Group : C.PublicParameters → Type} {group : ∀ pp, C.Key pp → Group pp}
    {X : ∀ pp, Preprocessing.BatchedByKey lam (C.Key pp) (C.Model pp) (C.Safeguards pp) (C.Request pp) (D.Told pp) (Group pp)} {N most turns} (k : ∀ pp, (X pp).Names (D.room pp)) :
    (byKeyInBatches D derive group X N most turns).PartsNameTheirPlace := by
  intro pp f keys a key l y st out m made is i lt
  obtain ⟨below, a', rfl⟩ := mem_keys a
  obtain ⟨first, _ | now⟩ := st
  · cases mem_ended m; cases is
  simp only [byKeyInBatches, batching, ifAllowed, Option.elim_some] at m
  split at m; swap
  · cases mem_ended m; cases is
  obtain ⟨o, m₁, e⟩ := mem_after m; cases mem_ended e
  obtain ⟨o', m₂, e'⟩ := mem_after m₁; cases mem_ended e'; cases is
  exact (k pp f below a' key l y _ o' m₂ i lt).imp_right fun no f vk cm x shared => no f vk.2 _ _ x shared
end Architecture.FromKeyed
end CommitAndProve
