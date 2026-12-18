-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnBinds.lean: each digest opens, under the commitment scheme of any kit that reads it, to what that kit extracts alone; and the tie leaves no fixed parts. -/
import KL.KeyedGOwnMet
noncomputable section
namespace KL.Keyed
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted
open Keyed.Proof Keyed.Proof.OneGame Keyed.Proof.Sound
open scoped ENNReal Classical
theorem Proof.OneGame.GameOn.onDigests {P C X R : Type} {pre : DeterministicOracleAlgorithm P} {answer : C → X → DeterministicOracleAlgorithm R} {bad ε} (game : GameOn pre (fun c x => (answer c x).underRule endRule) bad ε) :
    OnDigests pre (fun h c log x => bad c log x ((answer c x).evaluate h)) ε := fun _ _ _ _ _ _ _ few few' name sent => by
  have k := game.rare few few' name sent
  simp only [evaluate_underRule] at k; exact k
namespace Beside
variable [Lifetime] {J : Final.Beside} {Key : Type}
theorem bindsOnDigests (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce J.sets) (room : Key → Σ kit, (J.sets kit).Room) (few : J.guards ≤ 16) (one : Sets.OneFrame J.sets) :
    let pre := Once.both (index J room) (outers J).make; OnDigests pre (OpensOtherModel J) indexedError ∧ OnDigests pre (OpensOtherSafeguard J) indexedError := by
  intro pre
  have first := (Proof.indexingOnce rooms formed room).1.1
  let S kit := ((J.sets kit).setup 0).kernel; have c kit := Final.Proof.checked ((J.sets kit).setup 0).accepted
  have calls kit : (S kit).queries + (S kit).guard.queries + 2 * (S kit).index.counts.sum ≤ 2 ^ 48 := (c kit).2.1
  have small q : collisionErrorAt (10 + (J.guards - 7)) (2 ^ 54 + 2 ^ 47 + q + 2 ^ 48) + 1 / 2 ^ 250 ≤ indexedError q :=
    (Proof.collide (k := 1) few (q := q) (m := q + 2 ^ 55) (by omega)).trans_eq (by rw [Nat.cast_one, one_mul, indexedError])
  have a := ((openGame digests (Proof.digests · |>.1) first (fun kit => ((J.sets kit).setup 0).protocols.model) (fun kit => (S kit).index.pieces) (fun kit => (S kit).model.scheme.extract)
    (fun kit => Final.Proof.opened (one := (S kit).spun.model) ((S kit).model.decodes (Guarded.sides (c kit).1.passes).1) trivial) (fun _ => rfl) (fun c _ => c.1) (fun c _ => (Proof.digests c).2.1) (Q := 2 ^ 48) fun kit _ _ => by
      have a : 41 * (S kit).code.n + 46 ≤ (S kit).queries := le_max_right _ _; have n := (S kit).index.length_pieces; have := calls kit
      exact few_le (few_commit _ (small_salted ((S kit).model.sizes (Guarded.sides (c kit).1.passes).1).1) rfl (Nat.zero_le _) ..) (show 41 * (S kit).code.n + 46 + (S kit).index.pieces.length ≤ _ by omega)).ruled.more small).onDigests
  have b := ((openGame digests (Proof.digests · |>.1) first (fun kit => ((J.sets kit).setup 0).safeguardPart) (fun kit => (S kit).index.pieces) (fun kit => (S kit).indexScheme.extract)
    (fun kit => Final.Proof.opened (one := (S kit).spun.safeguard) (Guarded.index_decodes (c _).1.passes) trivial) (fun _ => rfl) (fun c kit => c.2 (J.guardOf kit)) (fun c _ => (Proof.digests c).2.2 _) (Q := 2 ^ 48) fun kit _ _ => by
      have b : 41 * (S kit).guard.code.n + 46 ≤ (S kit).guard.queries := le_max_right _ _; have n := (S kit).index.length_pieces; have := calls kit
      exact few_le (few_commit _ (small_salted ((S kit).safe.sizes (Guarded.sides (c _).1.passes).2).1) rfl (Nat.zero_le _) ..) (show 41 * (S kit).guard.code.n + 46 + (S kit).index.pieces.length ≤ _ by omega)).ruled.more small).onDigests
  refine ⟨?_, b⟩
  have e : OpensOtherModel J = fun h c log x => (((J.sets x.1).setup 0).protocols.model.commit ((J.sets x.1).setup 0).protocols.randomString x.2.1 x.2.2).evaluate h = c.1 ∧ (J.sets x.1).extractor c.1 log ≠ some x.2.1 := by
    funext h c log x; rw [OpensOtherModel, (Sets.kitsShare one x.1).1]
  rw [e]; exact a
end Beside
open KL.Main KL.Bridge KL.Klp KL.Klp.Rooms in
theorem Own.Proof.copy_eq {proofs once batch plans first text tokens pin src T laid x F} (texts : papers src = .ok (T, true) ∧ laidBy (laidOf src) = laid) (told : ∀ y ∈ settings T laid text tokens, y.map (·.1) = F)
    (run : room proofs once batch plans first text tokens pin src = some x) : x.copy = copyOf T laid F := by
  simp only [room, KL.Main.pinned, texts.1, texts.2, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at run
  obtain ⟨-, y, z, _, -, run⟩ := run; rw [told y z] at run; generalize plans.map Klp.Rooms.wide = Y at run; cases Y
  · cases run; rfl
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 run).2; rfl
theorem Own.Proof.noFixedParts {room : Own.Given} {spec parameters} (yes : room.Yes spec parameters) {setup : Setup} (read : setup.Read room.pin room.texts (some room.statement) room.tokens) : room.line.copy.2.2.idle := by
  have copy := Own.Proof.copy_eq read.read (Final.Proof.settled read) yes.lined
  rw [copy]
  rcases m : setup.further with _ | ⟨X, a⟩; · rfl
  have s := read.stated; split at s; · cases s.symm.trans m
  obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 (s.2.symm.trans m)
  rfl
end KL.Keyed
