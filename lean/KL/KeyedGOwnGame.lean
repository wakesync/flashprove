-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGOwnGame.lean: the game on digests for kits, from the one game of KL/KeyedOnceKitsGame. -/
import KL.KeyedGOwnScheme
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open Keyed.Proof Keyed.Proof.OneGame Keyed.Proof.Sound
open scoped ENNReal Classical
/-- The check of a batch doesn't read the client's file. -/
theorem Own.Proof.blind {Mode Tag W S V : Type} {modes : Modes (Mode × Tag) W S V} (Y : Outer modes) (cs m sealed) (files : ProofFiles) (links client) :
    Y.batch cs (m, sealed, { files with client }, links) = Y.batch cs (m, sealed, files, links) := by
  simp only [Outer.batch, Outer.front, Paths.resolve, bind_assoc, pure_bind]; rfl
namespace Kits.Outers
variable {K : Kits} {Y : K.Outers} {takes e e'} {Valid : ∀ kit, Y.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, Y.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
/-- What is brought, as a message of the one game. -/
def asked {kit} : Y.Brought kit → ((Bool → Paths.Indexed Y.Tag) × Bool × Bytes) ⊕ Asked (Y.Named kit) := Sum.map id fun x => ⟨(x.2.2.1.1, x.2.2.1.2.1), x.1, x.2.1, x.2.2.1.2.2.1, x.2.2.1.2.2.2, x.2.2.2⟩
theorem wrong_iff (h kit c log) (x : Y.Brought kit) : Y.WrongAt takes e e' Valid IsVerdict h kit c log x ↔
    lost (e kit) (e' kit) (fun m => Valid kit m.1.1) (fun m => IsVerdict kit m.1.1) c log ((asked x).map (·.2) id) ((Y.answer takes kit c (asked x)).evaluate h) := by
  have yes {x y : Check Unit} : ([], true) ∈ (((x >>= fun _ => y).run >>= fun r => pure ([([], r.isSome)], []) : DeterministicOracleAlgorithm Said).evaluate h).1 ↔ Check.at h x = some () ∧ Check.at h y = some () := by
    rw [evaluate_bind, evaluate_pure, List.mem_singleton, Prod.mk.injEq, eq_self, true_and, eq_comm]
    refine isSome_unit.trans ((iff_of_eq (congrArg (· = _) (Check.at_bind ..))).trans (Option.bind_eq_some_iff.trans ⟨fun ⟨_, k⟩ => k, fun k => ⟨(), k⟩⟩))
  obtain ⟨seals, _ | _, file⟩ | ⟨p, o, ⟨m, sealed, files, links⟩, y⟩ := x
  · exact and_congr_left' yes.symm
  · exact and_congr_left' yes.symm
  have one := (thenAll_yes (protocol := (Indexed.paired (K.modes kit) (Y.place kit)).at m) (check := (Y.outer kit).batch (c.1, files.safeguardCommitment) (m, sealed, files, links)) (textOnly := false) (o := o) (files := files)
    (evidence := OwnSlot.padded ((Indexed.paired (K.modes kit) (Y.place kit)).at m).slots y) h (List.mem_singleton_self p)).trans isSome_unit
  have two := OwnSlot.padded_read (protocol := (Indexed.paired (K.modes kit) (Y.place kit)).at m) (check := (Y.outer kit).batch (c.1, files.safeguardCommitment) (m, sealed, files, links)) (textOnly := false) (ps := [p]) (o := o) (files := files)
    (evidence := y) h (number ((files.client.drop 1).take 4))
  refine (and_congr (and_comm.trans (and_congr_left' ((iff_of_eq (congrArg (· = _) (Check.at_bind ..))).trans one.symm))) .rfl).trans (and_congr_right fun same => ?_)
  have read : readAt h c ((m, sealed, files, links) : (Y.outer kit).Proof) y = _ := .trans (by rw [readAt, Outer.readSome, Own.Proof.blind, Check.at_bind, same.2]; rfl) two
  rw [read]; rfl
/-- The one game, in the form on digests. -/
theorem GameAt.onDigests {C P : Type} {under : C → K.Kit → Commitment × Commitment} {pre : DeterministicOracleAlgorithm P} {ε}
    (game : Y.GameAt takes e e' (fun kit m => Valid kit m.1.1) (fun kit m => IsVerdict kit m.1.1) under pre ε) :
    OnDigests pre (fun h c log (x : Σ kit, Y.Brought kit) => Y.WrongAt takes e e' Valid IsVerdict h x.1 (under c x.1) log x.2) ε := fun a b C St A committer prover few few' name sent => by
  have k := GameOn.rare game few few' name fun c r => ⟨(sent c r).1, asked (sent c r).2⟩
  simp only [evaluate_underRule] at k
  simp only [wrong_iff]
  exact k
end Kits.Outers
namespace Beside
open KL.Final KL.Klv
variable {J : Final.Beside} {Key : Type}
theorem Proof.sameGuard {a b : PublicFiles} (g : a.schedules.guard = b.schedules.guard) (x : a.schedules.index.onWord = b.schedules.index.onWord) (s : a.meaning.Shaped = b.meaning.Shaped) {c log} :
    ∀ y ∈ a.safeguardExtractor c log, ∃ z ∈ b.safeguardExtractor c log, z.1 = y.1 := fun y m => by
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  have k := (Guarded.bare_extracted (S := a.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) (S' := b.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) (congrArg Half.frame g) (congrArg Half.code g) (congrArg Half.rows g) (congrArg Half.tail g) (congrArg Index.spare x :)
    (Eq.refl Word.point) rfl U f c log).symm.trans (Final.Proof.extractedAny a U c log y m)
  obtain ⟨_, u, e⟩ := Option.map_eq_some_iff.1 k
  obtain ⟨_, v, u⟩ := Option.bind_eq_some_iff.1 u; cases v
  obtain ⟨w, v, u⟩ := Option.bind_eq_some_iff.1 u; obtain ⟨t, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 u
  exact ⟨_, Option.bind_eq_some_iff.2 ⟨w, v, dif_pos ⟨t.1, (congrFun s _).mp ((congrArg a.meaning.Shaped e).mpr y.2.2)⟩⟩, e⟩
/-- Kits on one master extract one vector, or none does. -/
theorem oneVector (common : J.Common) (c log) {i j} (same : J.guardOf i = J.guardOf j) : ((J.sets i).safeguardExtractor c log).map (·.1) = ((J.sets j).safeguardExtractor c log).map (·.1) := by
  have k i : ((J.sets i).safeguardExtractor c log).map (·.1) = ((J.sets (J.keeper (J.guardOf i))).safeguardExtractor c log).map (·.1) := by
    obtain e | ⟨⟨g, x, s⟩, -⟩ := common i; · exact congrArg (fun k => ((J.sets k).safeguardExtractor c log).map (·.1)) e
    refine Option.ext fun v => ⟨fun m => ?_, fun m => ?_⟩ <;> obtain ⟨y, n, rfl⟩ := Option.map_eq_some_iff.1 m
    exacts [Option.map_eq_some_iff.2 (Proof.sameGuard g x s y n), Option.map_eq_some_iff.2 (Proof.sameGuard g.symm x.symm s.symm y n)]
  rw [k i, k j, same]
/-- **The game on digests**, at the error of one kit. -/
theorem onDigests [Lifetime] (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (formed : Sets.AllFormedOnce J.sets) (room : Key → Σ kit, (J.sets kit).Room) (few : J.guards ≤ 16) (one : Sets.OneFrame J.sets) (kept : Sets.Kept J.sets) :
    OnDigests (Once.both (index J room) (outers J).make) (WrongOnDigests J) indexedError := by
  have game := sealedGameOnce rooms formed room few kept
  rw [(Proof.indexingOnce rooms formed room).1.2] at game
  have e : (J.sets · |>.extractor) = fun kit c log => (Sets.extractor J.sets c log).map (·.1 kit) := funext fun kit => funext₂ (Sets.kitsShare one kit).1
  have k := Kits.Outers.GameAt.onDigests (Y := outers J) (Valid := fun kit places w => ((J.sets kit).setup places.1).ValidOutput (Rooms.Weights.at w places.1))
    (IsVerdict := fun kit places w s => ((J.sets kit).setup places.1).IsVerdict (Rooms.Weights.at w places.1) (Rooms.Safeguard.at s places.1)) game
  unfold WrongOnDigests; erw [← show _ = fun kit c log => (Sets.extractor J.sets c log).map (·.1 kit) from e]; exact k
end Beside
end KL.Keyed
