-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceKitsCounts.lean: what the indexers of kits under commit keys make and ask, and what pasting asks. -/
import KL.KeyedOnceKitsSteps
import KL.KeyedOnceKitsBeside
import KL.KeyedKitsTaggedServes
import KL.OnceSchemeRooms
import KL.FinalOnceSets
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped Classical
local notation "Det" => DeterministicOracleAlgorithm
namespace Each
theorem few {c} : ∀ {n} {α : Fin n → Type} {f : ∀ i, Det (α i)}, (∀ i, FewAlg (f i) c Any) → FewAlg (DeterministicOracleAlgorithm.each f) (n * c) Any
  | 0, _, _, _ => trivial
  | n + 1, _, _, b => FewAlg.bind (b 0) (fun _ _ => FewAlg.bind (few fun i => b i.succ) (fun _ _ => trivial) (by rw [Nat.succ_mul]; omega)) (by rw [Nat.succ_mul]; omega)
theorem plain : ∀ {n} {α : Fin n → Type} {f : ∀ i, Det (α i)}, (∀ i, (f i).underRule endRule = f i) → (DeterministicOracleAlgorithm.each f).underRule endRule = .each f
  | 0, _, _, _ => rfl
  | _ + 1, _, _, b => by rw [DeterministicOracleAlgorithm.each, Once.Proof.ruled_bind, b]; simp only [Once.Proof.ruled_bind, plain fun i => b (Fin.succ i)]; rfl
theorem asks (h) : ∀ {n} {α : Fin n → Type} (f : ∀ i, Det (α i)), Compiler.asks h (DeterministicOracleAlgorithm.each f) = (List.finRange n).flatMap fun i => Compiler.asks h (f i)
  | 0, _, _ => rfl
  | _ + 1, _, f => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map, ← asks h fun i => f i.succ]
    exact (asks_bind ..).trans (congrArg _ ((asks_bind ..).trans (List.append_nil _)))
end Each
namespace Beside
variable {J : Final.Beside} {Key : Type}
variable (J) in
/-- The check of the seals of a kit's one-time indexes. -/
def onceTakes (kit : (tagged J).Kit) : (Bool → Paths.Indexed Tag) → Check Unit := let first := (J.sets kit).setup 0; Paths.takeBoth (first.kernel.takeOnce first.onceFrame)
theorem formedOnce (all : Sets.AllFormedOnce J.sets) : J.FormedOnce ∧ J.Formed := ⟨all.2.1, fun kit => (all.2.1 kit).1⟩
theorem fewKits (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) : J.last + 1 ≤ 32 :=
  le_trans (by simpa using Finset.card_nsmul_le_sum Finset.univ (fun kit => (J.sets kit).last + 1) 1 fun _ _ => Nat.le_add_left ..) rooms
/-- A seal that is taken, packed with one-time seals that are taken, is taken and gives their keys. -/
theorem oncePacks (h kit mode sealed made) (own : Check.at h (((outers J).outer kit).inner.take mode sealed) = some ()) (once : Check.at h (onceTakes J kit made) = some ()) :
    let Y := (outers J).outer kit; let packed := Y.pack mode.1 sealed made; Y.own mode.1 packed = sealed ∧ Y.once mode.1 packed = Y.keys made ∧ Check.at h (Y.take mode.1 packed) = some () := by
  let A := (J.sets kit).setup 0; let S := A.kernel
  obtain ⟨_, t, t'⟩ := Option.bind_eq_some_iff.1 ((Check.at_bind ..).symm.trans once)
  have taken guard : Check.at h (Guarded.takeOnce S A.onceFrame guard ((made guard).tag, (made guard).sealed)) = some () := by cases guard; exacts [t, t']
  obtain ⟨a, b, c⟩ := Guarded.packed (S := S) (made := made) (sealed := sealed) (fun guard has => by
    have k := taken guard
    simp only [Guarded.takeOnce, has, if_true, System.unsealsOnce, Check.at_bind, Check.at_guard, Check.at_liftM, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at k
    obtain ⟨_, -, _, -, ⟨-, long, -⟩, -⟩ := k; exact long) (show _ = Guarded.ownLength ((J.sets kit).setup mode.1.1).kernel from Guarded.unseals_length own)
  generalize e : sealed ++ Guarded.stampsOf S made false ++ Guarded.stampsOf S made true = all at a b c
  generalize e' : Guarded.ownLength ((J.sets kit).setup mode.1.1).kernel = n at a b c
  have key guard : Guarded.onceKey S guard (Guarded.stampAt S n guard all) = Guarded.onceKey S guard ((made guard).tag, (made guard).sealed) := by unfold Guarded.onceKey; split; exacts [by rw [c _ ‹_›], rfl]
  have took guard : Check.at h (Guarded.takeOnce S A.onceFrame guard (Guarded.stampAt S n guard all)) = some () := by
    have := taken guard; unfold Guarded.takeOnce at this ⊢; split; swap; · rfl
    rw [c _ ‹_›]; rwa [if_pos ‹_›] at this
  have last : Check.at h (Guarded.takePacked S A.onceFrame n all) = some () := by simp only [Guarded.takePacked, Check.at_bind, Check.at_guard, if_pos b, Option.bind_some, took]
  subst e e'; exact ⟨a, Prod.ext (key false) (key true), last⟩
variable (formed : J.FormedOnce)
include formed
theorem onceHonest : (outers J).Honest (onceTakes J) := fun h kit => Once.Rooms.Proof.honest (formed kit) h
theorem make_plain : (outers J).make.underRule endRule = (outers J).make := Each.plain fun kit => (Once.Proof.fewOnce ((formed kit).2 0).1.2.1 ((J.sets kit).setup 0).onceFrame).2
theorem held_few (made place index heads proof) : FewAlg (((outers J).heldSeals made).pasted place index heads proof) (4 + (2 ^ 49 + 4 + 2 ^ 47)) Any := let rooms := J.sets place.1
  Indexed.Proof.fewPasted (modes := Paths.held (Indexed.Rooms.modes rooms) (rooms.outer.direct (made place.1))) (place := Indexed.Rooms.place rooms) (X := rooms.sealing.held _) (Once.Rooms.Proof.fewHeld (formed place.1) (made place.1)) ..
section
variable (kits : J.last + 1 ≤ 32)
include kits
theorem make_few : FewAlg (outers J).make (2 ^ 47) Any :=
  (Each.few fun kit => (Once.Proof.fewOnce ((formed kit).2 0).1.2.1 ((J.sets kit).setup 0).onceFrame).1).mono (fun _ => id) (show (J.last + 1) * 2 ^ 42 ≤ _ by omega)
theorem pastes_few {provider} {key : Key → (outers J).seals.Place × ℕ} {index} (made) : let O := (outers J).ahead provider key index; let keys := (outers J).keysOf made
    (∀ c π, FewAlg (O.pasteModel keys.1 c π) (2 ^ 54) Any) ∧ ∀ c π, FewAlg (O.pasteSafeguards keys.2 c π) (2 ^ 54) Any :=
  have k kit := let A := (J.sets kit).setup 0; let c := Final.Proof.checked A.accepted
    Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := (J.sets kit).fronts 0) (made kit) c.1.passes c.2.1 ((formed kit).2 0).1.2.1
  have m kit := (Once.Proof.fewOnce ((formed kit).2 0).1.2.1 ((J.sets kit).setup 0).onceFrame).1
  ⟨fun c π => (Each.few (c := 2 ^ 49) fun kit => FewAlg.bind (m kit) (fun y _ => ((k kit y).1 (c kit) (π kit)).mono (fun _ => id) (by norm_num)) (by norm_num)).mono (fun _ => id) (show (J.last + 1) * 2 ^ 49 ≤ _ by omega),
    fun c π => (Each.few (c := 2 ^ 49) fun kit => FewAlg.bind (m kit) (fun y _ => ((k kit y).2 (c kit) (π kit)).mono (fun _ => id) (by norm_num)) (by norm_num)).mono (fun _ => id) (show (J.last + 1) * 2 ^ 49 ≤ _ by omega)⟩
end
theorem index_few [Lifetime] (room : Key → Σ kit, (J.sets kit).Room) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) : FewAlg (index J room) (2 ^ 53) Any := by
  refine (Indexed.Proof.few_map _ (Indexed.Rooms.Proof.few_each (c := fun kit => ((J.sets kit).last + 1) * 2 ^ 48) (fun kit => ?_) _)).mono (fun _ => id) ?_
  · refine (Indexed.Proof.few_map _ (Indexed.Rooms.Proof.few_each (c := fun _ => 2 ^ 48) (fun i => (Indexed.Proof.fewIndex ((formed kit).1 i).1 _).mono (fun _ => id) ?_) _)).mono (fun _ => id) (by simp)
    have := (Guarded.Formed.positive ((formed kit).1 i).1).2.1; have := ((J.sets kit).setup i).kernel.index.length_pieces
    have : _ + 2 * ((J.sets kit).setup i).kernel.index.counts.sum ≤ 2 ^ 48 := (Final.Proof.checked ((J.sets kit).setup i).accepted).2.1; omega
  rw [List.sum_map_mul_right, ← Fin.sum_univ_def]; omega
end Beside
end KL.Keyed
