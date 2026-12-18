-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedKitsSealedSound.lean: binding and soundness for kits whose verifier holds the seal of an index, from one game over all rooms, tags and seals, after the honest indexer. After KL/KeyedKitsSound and KL/PathsTight. -/
import KL.KeyedKitsWrap
import KL.FinalKeyedSets
import KL.KeyedKitsTaggedServes
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve.Preprocessing (Binding Soundness)
open scoped ENNReal Classical
open Proof Proof.OneGame Proof.Sound
namespace Indexed.Proof
variable {M Mode Tag W G : Type} {modes : Modes M W G ℕ} {place : Mode × Tag → M} (X : Sealing (paired modes place))
/-- All checks of a request, that of the seal among them. -/
def reply (c : Commitment × Commitment) (x : Asked ((Mode × Tag) × Bytes)) : DeterministicOracleAlgorithm Said := let P := (paired modes place).at x.mode.1
  P.thenAll (X.batch (c.1, x.files.safeguardCommitment) (x.mode.1, x.mode.2, x.files, x.links)) false [x.prompt] x.output x.files (OwnSlot.padded P.slots x.evidence)
variable {X}
/-- A wrong request that passes step 7 under an honest seal is a loss in the game. -/
theorem asked_bad {part} (has : modes.safeguard = some part) {Fits h} {model safeguard : Sealed × Bytes} {e : _ → _ → Option W} {e' : _ → _ → Option G} {Valid IsVerdict log}
    (once : Check.at h (checkOnce modes.model modes.randomString 0 model.1 model.2) = some () ∧ Check.at h (checkOnce part modes.randomString 0 safeguard.1 safeguard.2) = some ()) {vk : (Mode × ℕ) × Tag × Bytes} {r : Request} {π}
    (taken : Check.at h (X.take (vk.1.1, vk.2.1) vk.2.2) = some ()) (last : lastStep X part Fits h vk model.1 safeguard.1 (some r) π = true) : let named := ((vk.1.1, vk.2.1), vk.2.2)
    (¬∃ w ∈ e model.1.1 log, ∃ s ∈ e' safeguard.1.1 log, Valid named w (vk.1.2 :: r.words) r.reply ∧ ∀ bits ∈ r.bits, IsVerdict named w s (vk.1.2 :: r.words) r.reply bits) →
    let x := askedOf (named, vk.1.2) model safeguard r (Sound.given π); bad e e' Valid IsVerdict (model.1.1, safeguard.1.1) log (.inr x) ((reply X (model.1.1, safeguard.1.1) x).evaluate h) := by
  intro named wrong
  obtain _ | ⟨link, proof⟩ := π; · cases last
  obtain ⟨linked, last⟩ := lastStep_iff.1 last
  obtain ⟨-, outcome, batch, client, bitChecked⟩ := request_iff.1 last
  have full := (batch_eq has once linked taken proof proof.client).trans batch
  refine ⟨⟨(thenAll_yes h (.head _)).2 (isSome_unit.2 (Option.bind_eq_some_iff.2 ⟨_, full, client⟩)), rfl⟩, fun ⟨w, a, s, b, valid, right⟩ => wrong ⟨w, a, s, b, valid, fun bits shown => right bits ((OwnSlot.padded_read h _).symm.trans ?_)⟩⟩
  obtain ⟨verdicts, read, looked⟩ := bitChecked bits shown
  exact Option.bind_eq_some_iff.2 ⟨verdicts, Option.bind_eq_some_iff.2 ⟨_, full, read⟩, looked⟩
end Indexed.Proof
namespace Kits.Seals
variable {K : Kits} {X : K.Seals} {provider : K.Provider} {Key : Type} {key : Key → X.Place × ℕ} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed X.Tag)}
theorem Proof.lastStep_at {h} {vk : (X.Place × ℕ) × X.Tag × Bytes} {model safeguard request} : ∀ {π}, Proof.lastStep X h vk model safeguard (some request) π = true → let kit := vk.1.1.1
    Indexed.Proof.lastStep (X.sealing kit) (K.part kit) (K.Fits kit) h ((vk.1.1.2, vk.1.2), vk.2) (model kit) (safeguard kit) (some request) (Kits.Proof.narrow kit π) = true
  | .inr (none, _), yes => yes
  | .inr (some _, _), yes => by
    obtain ⟨a, b⟩ := Bool.and_eq_true_iff.1 yes
    exact Bool.and_eq_true_iff.2 ⟨isSome_unit.2 (at_forM.1 (isSome_unit.1 a) _ (List.mem_finRange _)), b⟩
variable {e e' model safeguards ε} (joins : K.Joins e e' model safeguards) {Valid IsVerdict} (game : K.OneGame e e' (fun kit => Indexed.Proof.reply (X.sealing kit)) Valid IsVerdict (index.underRule endRule) ε)
include joins game
/-- **Binding, after the indexer.** -/
theorem bound (opened : K.Opened e e' (index.underRule endRule) ε) : Binding (X.linking provider key index).argument ((X.linking provider key index).extractor (X.extractor provider key index model safeguards)) fun a b => ε (a + b) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Indexed.Proof.cheats_of (A := (X.linking provider key index).argument) (keys := fun made => (Proof.keys X provider key index endRule made).withCommitKeys) (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
    (fun hash _ _ _ _ => run_decides ..) fun a b St committer prover few few' => ?_
  · exact noModel joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) game id fun _ _ m => m.2
  · exact noSafeguards joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) game id fun _ _ m => m.2
  · exact otherModel joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) opened id fun _ _ m => m.2
  · exact otherSafeguards joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) opened id fun _ _ m => m.2
/-- **Soundness with links, under the indexer's seals.** -/
theorem soundness (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
    (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash ((X.sealing (key name).1.1).take ((key name).1.2, made.tag) made.sealed) = some ())
    {Holds : X.Place → K.Model → List Token → List Token → Prop} {Tells : X.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits}
    (valid : ∀ kit m w x y, Valid kit m (K.weights w kit) x y → Holds ⟨kit, m.1.1⟩ w x y) (right : ∀ kit m w s x y v, IsVerdict kit m (K.weights w kit) (K.safeguard s kit) x y v → Tells ⟨kit, m.1.1⟩ w s x y v) :
    Soundness (relation key Holds Tells Admits).withLinks (X.linking provider key index).argument ((X.linking provider key index).extractor (X.extractor provider key index model safeguards)) fun a b => ε (a + b) := by
  refine Indexed.Proof.cheats_of (A := (X.linking provider key index).argument) (keys := fun made => (Proof.keys X provider key index endRule made).withCommitKeys) (CommitAndProve.Preprocessing.Proof.bind_assoc ..)
    (fun hash _ _ _ _ => run_acceptsAll hash (run_decides ..) (run_decides ..) (Proof.run_verify ..)) fun a b St committer prover few few' => ?_
  refine seldom joins (pre := index.underRule endRule) (committer := committer) (prover := fun c => prover c.2.2) few (fun c => few' c.2.2) (·.1) (·.2.1) game (·.2.1.1) (·.2.1.2) (fun c x => let kit := (key x.1).1.1; let made := c.2.2.1 x.1
    ⟨kit, askedOf ((((key x.1).1.2, made.tag), made.sealed), (key x.1).2) (c.1 kit, x.2.1.1 kit) (c.2.1 kit, x.2.1.2 kit) (x.2.2.1.getD ⟨[], [], none⟩) (Sound.given (Kits.Proof.narrow kit x.2.2.2))⟩) ?_
  rintro hash ⟨⟨⟨cm, cm', made, st⟩, log⟩, name, ⟨π, π'⟩, request, proof⟩ ⟨honest, yes, wrong⟩
  simp only [Bool.and_eq_true] at yes
  refine ⟨yes.1, fun w a s b u v => ?_⟩
  rcases request with _ | r; · exact (wrong ⟨w, a, s, b, nofun⟩).elim
  refine Indexed.Proof.asked_bad (has _) (model := (cm _, π _)) (safeguard := (cm' _, π' _)) (vk := (((key name).1.2, (key name).2), (made name).tag, (made name).sealed))
    ⟨(Kits.Proof.model_at yes.1.1 _).2, (Kits.Proof.safeguard_at yes.1.2 _).2⟩ (by rw [show made = _ from honest]; exact taken ..) (Proof.lastStep_at yes.2) fun ⟨w', a', s', b', x, y⟩ => ?_
  cases a'.symm.trans u; cases b'.symm.trans v
  exact wrong ⟨w, a, s, b, by rintro _ ⟨⟩; exact ⟨valid _ _ _ _ _ x, fun bits m => right _ _ _ _ _ _ _ (y bits m)⟩⟩
end Kits.Seals
namespace Beside
open KL.Final KL.Klv
variable {J : Final.Beside} {Key : Type}
theorem taggedJoins (one : Sets.OneFrame J.sets) : (tagged J).Joins (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) (Sets.extractor J.sets) (safeguardsExtractor J) :=
  have k := joins one; ⟨k.1, k.2, k.3, k.4⟩
variable [Lifetime]
section
variable (few : J.guards ≤ 16) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (kept : Sets.Kept J.sets) (formed : Sets.AllFormed J.sets) (room : Key → Σ kit, (J.sets kit).Room)
include rooms formed in
/-- The indexer's queries: few, none in a search for work, and those of the rooms' indexers. -/
theorem Proof.indexing : (FewAlg (index J room) (2 ^ 54) Any ∧ (index J room).underRule endRule = index J room) ∧ ∃ made : List (Final.Keyed.Proof.Seat (Sets.Keyed.Proof.each J.sets)), made.length ≤ 32 ∧
    ∀ h, Compiler.asks h (index J room) = made.flatMap fun m => Compiler.asks h ((Sets.Keyed.Proof.each J.sets m.1).sealing.make m.2) := by
  refine ⟨⟨(Indexed.Proof.few_map _ (Indexed.Rooms.Proof.few_each (fun kit => Indexed.Proof.few_map _ (Indexed.Rooms.Proof.few_each (fun i => Indexed.Proof.shortIndex ((J.sets kit).setup i) (formed kit i).1 _) _)) _)).mono (fun _ => id) ?_,
    Credit.Only.ruled (Q := Any) ((Credit.Only.each (P := Any) fun kit _ => show Credit.Only _ (Indexed.Rooms.index (J.sets kit) (Key := ℕ) (.ofNat _)) Any from
      (Credit.Only.each fun i _ => Final.Keyed.Proof.plainIndex (formed kit i).1 _).seq fun _ _ => trivial).seq fun _ _ => trivial)⟩,
    (List.finRange _).flatMap fun kit => (List.finRange _).map fun i => ⟨⟨kit, i⟩, (Final.Proof.facts ((J.sets kit).setup i)).2.1.some⟩, ?_, fun h => ?_⟩
  · rw [Fin.sum_univ_def] at rooms
    simp only [List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, List.sum_map_mul_right]; omega
  · rw [Fin.sum_univ_def] at rooms; simpa only [List.length_flatMap, List.length_map, List.length_finRange] using rooms
  simp only [index, Indexed.Rooms.index, asks_bind, asks_pure, List.append_nil, asks_mapM, List.flatMap_assoc, List.flatMap_map]
omit [Lifetime] in
include kept formed in
theorem Proof.eachFormed : J.Formed := fun kit room => ⟨(formed kit room).1, (Sets.Keyed.Proof.kin kept formed).front ⟨kit, room⟩ ⟨kit, 0⟩, fun other e => ((formed kit room).2 kit other e).2⟩
include few rooms kept formed
/-- **The one game under seals.** The prover names kit, room, places, tag and seal. The indexer pays one sample for each index. -/
theorem sealedGame : (tagged J).OneGame (J.sets · |>.extractor) (J.sets · |>.safeguardExtractor) (fun kit => Indexed.Proof.reply ((seals J).sealing kit))
    (fun kit m w => ((J.sets kit).setup m.1.1.1).ValidOutput (Rooms.Weights.at w m.1.1.1)) (fun kit m w s => ((J.sets kit).setup m.1.1.1).IsVerdict (Rooms.Weights.at w m.1.1.1) (Rooms.Safeguard.at s m.1.1.1))
    ((index J room).underRule endRule) indexedError := by
  obtain ⟨⟨short, plain⟩, made, count, runs⟩ := Keyed.Beside.Proof.indexing rooms formed room
  rw [plain]
  let f := Sets.Keyed.Proof.each J.sets; have kin := Sets.Keyed.Proof.kin kept formed
  have c (m : Final.Keyed.Proof.Seat f) := Final.Proof.checked (f m.1).accepted
  obtain ⟨wide, front, e, R⟩ := Final.Keyed.Proof.roster kin fun j => (Final.Proof.checked (f j).accepted).1.count.1
  have g := memberGame digests (Keyed.Beside.Proof.digests · |>.1) short R (fun _ _ _ => trivial) (fun c q => (kits J).under c q.1.1.1)
    (fun c _ => ⟨(Keyed.Beside.Proof.digests c).2.1, (Keyed.Beside.Proof.digests c).2.2 _⟩) Final.Proof.rare (fields := 1) (Q := 2 ^ 48 + 4 + 2 ^ 47) (fun _ => le_rfl)
    (fun q _ _ _ => few_le (Guarded.underSeal_few (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (c · |>.1) (fun m => kin.formed m.1) ..) (Nat.add_le_add_right (Nat.add_le_add_right (c q.1).2.1 _) _))
    (fun q d file => have k := Keyed.Beside.Proof.lone_few (f q.1.1) d file; ⟨few_le k.1 (by norm_num), few_le k.2 (by norm_num)⟩) (fun _ _ => ⟨⟨1, [], le_rfl, le_rfl, rfl⟩, 1, [], le_rfl, le_rfl, rfl⟩)
    (Keyed.Beside.Proof.found (S := fun q : Final.Keyed.Proof.Seat f × Tag × Bytes => (f q.1.1).kernel.tagged front) (m := fun q => (q.1.2, q.2.1)) (wide := (wide ·.1)) fun q => (c q.1).1.pointed (kin.formed _).free (kin.formed _).none)
    (extra := up (32 / 2 ^ 140)) fun h H good bad logged => by
      rw [runs] at logged ⊢
      rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
      refine (List.sum_le_card_nsmul _ (up (1 / 2 ^ 140)) (List.forall_mem_map.2 fun m mm => Final.Keyed.Proof.paysIndex (kin.formed _) _ (fun _ => Family.weight_silent _ _ H) (fun r l => R.sample_costs good bad (s := none) (i := (m, someTag, [])) rfl l)
        fun y hy => logged y (List.mem_flatMap.2 ⟨m, mm, hy⟩))).trans ?_
      rw [List.length_map, nsmul_eq_mul]
      exact (mul_le_mul_left (Nat.cast_le.2 count) _).trans_eq (by simp [up, div_eq_mul_inv])
  refine (GameOn.ruled (g.via (fun x => x.2.elim (fun y => ((⟨⟨x.1, 0⟩, (Final.Proof.facts _).2.1.some⟩, someTag, []), .inl y)) fun y => ((⟨⟨x.1, y.mode.1.1.1⟩, y.mode.1.1.2⟩, y.mode.1.2, y.mode.2), .inr { y with mode := () })) ?_ ?_)).more fun q =>
    (Keyed.Beside.Proof.summed (k := 1) (m := q + 2 ^ 55) (le_of_eq (by ring)) (by omega) (by omega)).trans_eq (by rw [Nat.cast_one, one_mul, indexedError])
  · rintro h c ⟨kit, ⟨_ | _, file⟩ | ⟨⟨⟨⟨room, places⟩, tag⟩, sealed⟩, p, o, files, links, evidence⟩⟩
    iterate 2 rfl
    obtain rfl := e ⟨kit, room⟩
    have k := Guarded.underSeal_batch (S := fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (m := (·.2)) (wide := wide) (front := (f ⟨kit, room⟩).schedules.describe.length) (frame := fun m => (f m.1).indexFrame)
      (f ⟨kit, room⟩).kernel.bareKinds id (fun m => kin.formed m.1) h ⟨⟨kit, room⟩, places⟩ tag sealed (c.1, files.safeguardCommitment) files links
    have k' := congrArg (Check.at h) (Rooms.Keyed.Proof.batch_eq (J.sets kit) (c.1, files.safeguardCommitment) ((⟨room, places⟩, tag), sealed, files, links))
    refine (thenAll_evaluate h).trans (.trans ?_ (thenAll_evaluate (protocol := (Guarded.underSeal (fun m : Final.Keyed.Proof.Seat f => (f m.1).kernel) (·.2) wide _ (fun m => (f m.1).indexFrame) (⟨⟨kit, room⟩, places⟩, tag, sealed)).protocol.toProtocol) h).symm)
    exact congrArg (Option.elim · _ _) (k'.trans k.symm)
  · rintro c log ⟨kit, ⟨_ | _, file⟩ | x⟩ r
    exacts [id, id, And.imp_right (mt (Keyed.Beside.Proof.inRoom (J.sets kit) x.mode.1.1.1 x.mode.1.1.2))]
end
end Beside
end KL.Keyed
