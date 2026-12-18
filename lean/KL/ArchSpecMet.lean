-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchSpecMet.lean: the relation of an accepted spec isn't empty. -/
import KL.ArchRequestMet
import KL.FinalSpecAlone
import KL.FinalWholeRead
namespace KL.Arch
open KL.Klv KL.Final
/-- The spec has a member, and at each listed score and temperature a request that holds, wrong bits, and a wrong reply that fits the key if the score allows no gap. -/
def HasRequests (setup : Setup) (inputs : Dsl.Inputs) : Prop := (∃ member, Eval.IsMember inputs.read member) ∧ ∃ weights numbers, ∀ (score : Fin 42) temperature, inputs.own.decoding.lists score → temperature ≤ min inputs.own.decoding.hottest 320 →
  ∃ x : Request, (x.score = score ∧ x.temperature = temperature) ∧ inputs.Holds weights numbers x.text x.reply x.bits ∧ ¬inputs.Holds weights numbers x.text x.reply (x.bits + 1) ∧
    (score.1 % 7 = 0 → ∃ other, setup.WellFormed x.text other ∧ ∀ bits, ¬inputs.Holds weights numbers x.text other bits)
theorem Proof.hasRequests [Lifetime] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text)
    (w : setup.Weights) (s : setup.Safeguard) (room : Klp.roomy setup.schedules setup.layout) : HasRequests setup inputs := by
  obtain ⟨⟨M, -, member⟩, k⟩ := theSpecsRelation setup read inputs tie w
  refine ⟨⟨M, member⟩, w.tensors, s.tensors w, fun score heat listed mild => ?_⟩
  obtain ⟨-, ⟨_ | ⟨c, words⟩, reply⟩, fit, -⟩ := (nothingIsEmpty setup).2.2.2.2.1 (of_decide_eq_true room) w
  · have := fit.2.2.1; simp [Ends.request] at this
  obtain ⟨x, rfl, right, other, wrong⟩ := Proof.warm setup w fit (le_min_iff.1 mild).2
  have ok : setup.schedules.allows (score :: x.words) := (allows_iff tie (score :: x.words) [] nofun).2 ⟨listed, .trans (by simp [Ends.request, Request.words, List.ofFn_succ]) (le_min_iff.1 mild).1⟩
  obtain ⟨bits, is, one⟩ := Final.Proof.oneVerdict setup w s (right score).1
  exact ⟨{ x with score, bits }, ⟨rfl, rfl⟩, (k s _ _ _ (right score).1 nofun).1 ⟨ok, right score, is⟩, fun y => absurd (one _ ((k s _ _ _ (right score).1 nofun).2 y).2.2) (Nat.succ_ne_self bits),
    fun exact => ⟨other, (wrong score score.2).1, fun _ y => (wrong score score.2).2 exact ((k s _ _ _ (wrong score score.2).1 nofun).2 y).2.1⟩⟩
/-- **Behind klq's yes.** -/
theorem specHasRequests [Lifetime] (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) (inputs : Dsl.Inputs) (tie : inputs.Ties setup.schedules setup.layout text)
    {plans} (planned : setup.Planned plans) (room : Klp.roomy setup.schedules setup.layout) : HasRequests setup inputs :=
  have k := nothingIsEmpty setup; let ⟨⟨s⟩, a, _⟩ := k.2.2.2.2.2 plans planned; let ⟨w, _⟩ := a 0 k.2.2.1 (unfixed_ofRead read 0); Proof.hasRequests setup read inputs tie w s room
/-- **Behind klr's yes**, in each room. -/
theorem specHasRequests_inRooms [Lifetime] {kinds} (rooms : Final.Rooms kinds) {pin : rooms.Room → _} {texts : rooms.Room → _} {text tokens : rooms.Room → String} (read : ∀ i, (rooms.setup i).Read (pin i) (texts i) (some (text i)) (tokens i))
    {plans first} (planned : rooms.Planned plans first) (i) (inputs : Dsl.Inputs) (tie : inputs.Ties (rooms.setup i).schedules (rooms.setup i).layout (text i)) (room : Klp.roomy (rooms.setup i).schedules (rooms.setup i).layout) : HasRequests (rooms.setup i) inputs :=
  let ⟨_, _, _, _, w, s, _⟩ := Final.Rooms.nothingIsEmpty plans first planned (.inl (unfixed_ofRead (read 0) 0)) fun _ => []; Proof.hasRequests _ (read i) inputs tie (w.at i) (s.at i) room
end KL.Arch
