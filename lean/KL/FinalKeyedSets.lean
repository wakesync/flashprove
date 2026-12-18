-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalKeyedSets.lean: statements 1 to 3 for several kits of rooms on one commitment to the weights, for the verifier under a key. After KL/FinalSetsSound and KL/FinalSetsMany. -/
import KL.FinalRootKits
import KL.FinalKeyed
noncomputable section
namespace KL.Final
open KL.Klv KL.Main KL.Bridge KL.Bond KL.Cards KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
namespace Sets
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- All rooms have the form that a key asks, and rooms with one frame of the index have one index. -/
def AllFormed : Prop := ∀ kit room, let setup := (sets kit).setup room; setup.Formed ∧ ∀ kit' room', let other := (sets kit').setup room'
  setup.indexFrame = other.indexFrame → setup.schedules.index.labels = other.schedules.index.labels ∧ setup.SameIndex other
abbrev KeyedProof : Type := Σ kit, (sets kit).KeyedProof
abbrev KeyedProver : Type := RandomizedOracleAlgorithm (Randomness sets) × (Weights sets → Randomness sets → List Token → List Token → RandomizedOracleAlgorithm (KeyedProof sets))
namespace Keyed
namespace Proof
open Final.Keyed.Proof
variable {A : Type}
def Right (ids : Commitment × A → Fin (last + 1) → Ids) (aim : Commitment × A → Ids) (c : Commitment) (x : A × QueryLog) (p o : List Token) (v : Sets.Reading sets) : Prop :=
  ids (c, x.1) v.1 = aim (c, x.1) → ∃ w ∈ (sets v.1).extractor (aim (c, x.1)).1 x.2, (sets v.1).TrueOf w ((sets v.1).safeguardExtractor (aim (c, x.1)).2 x.2) p o v.2
variable {sets}
theorem someProof (kit) : Nonempty (sets kit).KeyedProof := let π := Sets.Proof.some (sets := sets) kit; ⟨(π.1, ⟨List.replicate 64 0, List.length_replicate⟩), [], π.2⟩
abbrev each (sets : ∀ kit, Rooms (kinds kit)) (j : Σ kit, (sets kit).Room) : Setup := (sets j.1).setup j.2
theorem kin (kept : Kept sets) (formed : AllFormed sets) : Kin (each sets) := by
  obtain ⟨texts, read, apart⟩ := kept; choose _ _ _ read using read
  have long (j : Σ kit, (sets kit).Room) : (each sets j).schedules.describe.length = 128 := by
    have := Final.Proof.first (read j.1 j.2); simp only [firstTied, Bool.and_eq_true, decide_eq_true_eq, List.range, List.range.loop, List.map_cons, hashedFirst, List.cons.injEq] at this; exact this.2.1.2.2.1
  refine ⟨fun j => (formed j.1 j.2).1, fun i j => (long i).trans (long j).symm, fun i j => (formed i.1 i.2).2 j.1 j.2, ?_⟩
  let f (m : Seat (each sets)) : Final.Proof.Chair := let S := each sets m.1; let T := S.schedules; let a := read m.1.1 m.1.2
    ⟨⟨S, texts _ m.1.2, S.meaning, ⟨a.read.1, Final.Proof.first a, a.kind⟩, Final.Proof.unfed _, T.model.frame, T.guard.frame, T.model.bound, T.guard.bound, T.describe, T.states, T.indexFrame, none⟩, m.2⟩
  let all := (List.finRange _).flatMap fun i => (List.finRange _).flatMap fun r => Tie.digested (texts i r) ((sets i).files r).schedules ((sets i).files r).layout
  refine ⟨_, Final.Proof.fixedAlike (K := all.map fun x => (x, HashCore.Game.fn blake2b x)) (fun x y d u v => ?_) f fun m => Tie.known (Final.Proof.first (read ..)) (Final.Proof.tie (each sets m.1)) (read ..).named fun x u =>
    List.mem_map_of_mem (List.mem_flatMap.2 ⟨m.1.1, List.mem_finRange _, List.mem_flatMap.2 ⟨m.1.2, List.mem_finRange _, u⟩⟩)⟩
  obtain ⟨_, a, ⟨⟩⟩ := List.mem_map.1 u; obtain ⟨_, b, e⟩ := List.mem_map.1 v; obtain ⟨rfl, z⟩ := Prod.mk.inj e
  simp only [all, List.mem_flatMap, List.mem_finRange, true_and] at a b
  exact apart a b (by rw [← Tie.hex_blake, ← Tie.hex_blake, evaluate_hash', evaluate_hash', z])
theorem drawn (one : OneFrame sets) {s : ℕ} (exact : s % 7 = 0) {k : Fin (last + 1)} (w : Weights sets) (p o) : ValidAs sets k w (s :: p) o → ∀ i (hi : i < o.length), (sets k).nextToken (w.1 k) (p ++ o.take i) = some o[i] :=
  fun ⟨⟨j, r, e, fit⟩, v⟩ i hi => (congrFun ((Rooms.roomsAgree _ _ r).1.trans (Sets.Proof.agree one w j k e).1) _).symm.trans ((validOutput_atExactClass ((sets j).setup r) _ _ exact p o).1 (v j r e fit) i hi)
end Proof
end Keyed
end Sets
end KL.Final
