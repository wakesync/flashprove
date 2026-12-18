-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PickedKitsMet.lean: the check of KL/PickedKitsTop can be met at each hash function, and under the files' own bytes all steps are those of KL/KeyedOnceKitsSealed. -/
import KL.PickedKitsTop
noncomputable section
namespace KL.Picked.Kits
open KL.Klv KL.Final KL.Keyed FlashProve FlashProve.Compiler VerifiableInference Counted
open CommitAndProve CommitAndProve.Preprocessing
open SeveralKits (PublicParameters)
open scoped Classical
local notation "Det" => DeterministicOracleAlgorithm
variable [Lifetime] {copies : ℕ}
/-- The rooms of each kit pin one text. All kits state the same of the model, and kits on one master the same of its safeguard. -/
def OneText (pp : PublicParameters) : Prop := ∀ kit, let first kit := (pp.kit kit).room 0; let statement kit := some ((pp.kit kit).pinned 0).statement; let other := pp.keeper (pp.guardOf kit)
  Rooms.OneText (pp.kit kit) ∧ (first kit).modelPart (statement kit) = (first 0).modelPart (statement 0) ∧ (first kit).part (statement kit) = (first other).part (statement other)
omit [Lifetime] in
theorem sealing_eq {J : Final.Beside} (read : ∀ kit, (J.sets kit).Read) (one : Sets.OneFrame J.sets) (text : Sets.OneText read) (kept : Sets.Kept J.sets)
    (parts : ∀ kit, let other := J.keeper (J.guardOf kit); ((J.sets kit).setup 0).part ((read kit).statement 0) = ((J.sets other).setup 0).part ((read other).statement 0)) (h kit) :
    ((Final.Beside.onceSealing read).evaluate h).1 kit = (read kit).onceSealing.evaluate h := by
  obtain ⟨_, -, apart⟩ := kept
  have c := (Sets.sealing_ties read).2.2 one text h; simp only [Sets.sealing, Sets.Proof.inTurn_eq, ← (Final.Rooms.onceSealing_frames ..).1] at c
  have same : ((read (J.keeper (J.guardOf kit))).onceSealing.evaluate h).safeguardFrame = ((read kit).onceSealing.evaluate h).safeguardFrame := by
    have e := apart ⟨kit, 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩ ⟨J.keeper (J.guardOf kit), 0, List.mem_append_right _ (List.mem_append_left _ (.tail _ (.head _)))⟩
      (Bridge.tied_eq (Final.Proof.tie ((J.sets kit).setup 0)) (Final.Proof.tie ((J.sets _).setup 0)) true (congrArg (·.2.2.2) (J.alike kit).2.1))
    simp only [Final.Rooms.Read.onceSealing, guardFraming, evaluate_bind, evaluate_pure, ← parts kit, ← e]
  simp only [Final.Beside.onceSealing, evaluate_bind, evaluate_pure, Sets.Proof.inTurn_eq]
  rw [same, ← c kit]
omit [Lifetime] in
theorem inTurn_few : ∀ {n} {α : Fin n → Type} {f : ∀ i, Det (α i)} {c : Fin n → ℕ}, (∀ i, FewAlg (f i) (c i) Any) → FewAlg (Sets.inTurn f) (∑ i, c i) Any
  | 0, _, _, _, _ => trivial
  | _ + 1, _, _, _, k => by rw [Fin.sum_univ_succ]; exact FewAlg.bind (k 0) (fun _ _ => FewAlg.mono (fun _ => id) (Indexed.Proof.few_map _ (inTurn_few fun i => k i.succ)) (by omega)) le_self_add
omit [Lifetime] in
theorem sealing_few {kinds} {rooms : Final.Rooms kinds} (read : rooms.Read) : FewAlg read.onceSealing ((rooms.last + 1) * 203) Any := by
  let x i : Final.Picked := ⟨rooms.setup i, _, _, read.read i, [], [], [], [], [], [], [], none⟩; have few i := (Final.Proof.taken (x i)).2.1
  refine FewAlg.mono (fun _ => id) (?_ : FewAlg _ ((rooms.last + 1) * 65 + 138) Any) (by omega)
  exact Counted.step (few_le (few_mapM (c := 65) fun i _ => Counted.step (Final.Proof.deepKeying_few (rooms.setup i) _) (fun _ _ => Counted.step (Final.Proof.batchUnder_few (by exact few i 2 (by decide)) _) (fun _ _ => Counted.done trivial) (by decide)) (by decide))
    (show _ ≤ (rooms.last + 1) * 65 by simp)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x 0) false :)) (fun _ _ => Counted.step (Final.Once.Proof.framing_few (Final.Once.Brought.briefOf (x 0) true :))
    (fun _ _ => Counted.step (Final.Proof.modelFraming_few ..) (fun _ _ => Counted.step (Final.Proof.guardFraming_few ..) (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few 0 0 (by decide)) _)
    (fun _ _ => Counted.step (Final.Proof.firstUnder_few (by exact few 0 1 (by decide)) _) (fun _ _ => Counted.done trivial) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
/-- Own bytes if they pass their ties, and else bytes from the hash function of the game. -/
theorem sealing {J : Final.Beside} (read : ∀ kit, (J.sets kit).Read) (one : Sets.OneFrame J.sets) (text : Sets.OneText read) (kept : Sets.Kept J.sets)
    (parts : ∀ kit, let other := J.keeper (J.guardOf kit); ((J.sets kit).setup 0).part ((read kit).statement 0) = ((J.sets other).setup 0).part ((read other).statement 0))
    (formed : J.FormedOnce) (rooms : ∑ kit, ((J.sets kit).last + 1) ≤ 32) (unlisted : ∀ kit room, ((J.sets kit).setup room).Unlisted) : let T : Texts J := ⟨(read · |>.texts), (read · |>.statement), (read · |>.read)⟩
    ∃ step : {step : Det J.Seal // FewAlg step 10912 Any}, step.1.evaluate blake2b = J.own ∧ ∀ h, let bytes := step.1.evaluate h
      (∀ kit room, (Final.Once.tie (T.picked bytes kit room)).evaluate h = true) ∧ ∀ kit room, ((J.sets kit).sealed (bytes.1 kit) room).FormedOnce := by
  intro T; have := Beside.fewKits rooms
  let step : Det J.Seal := (T.test J.own).bind fun tied => bif tied then .done J.own else Final.Beside.onceSealing read
  have runs h : step.evaluate h = if ∀ kit i, (Final.Once.tie (T.picked J.own kit i)).evaluate h = true then J.own else (Final.Beside.onceSealing read).evaluate h := by
    rw [through_evaluate_bind, test_eq]
    split <;> rename_i t
    · rw [decide_eq_true t]; rfl
    · rw [decide_eq_false t]; rfl
  refine ⟨⟨step, FewAlg.bind (test_few _ _ rooms) (fun b _ => ?_) (by decide : 4416 ≤ 10912)⟩, (runs _).trans (if_pos fun kit i => ?_), fun h => ?_⟩
  · cases b; exacts [(Indexed.Proof.few_map _ (inTurn_few fun kit => sealing_few (read kit))).mono (fun _ => id) (by rw [← Finset.sum_mul]; omega), trivial]
  · obtain ⟨_, _, r⟩ := (read kit).read i
    obtain ⟨x, same, u, ⟨v, w⟩, t⟩ := Final.Once.anyFiles_atTheProgram ((J.sets kit).setup i) r ⟨((formed kit).2 i).1, unlisted kit i⟩
    rw [Final.Once.tie, Final.Picked.part, Final.Picked.modelPart, same, u, v, w] at t
    have e : (T.picked J.own kit i).files = ((J.sets kit).setup i).toPublicFiles := congrArg ((J.sets kit).setup i).sealed (Rooms.Proof.own_at _ i)
    rw [Final.Once.tie, e]; exact t
  dsimp only; rw [runs]; split
  · exact ⟨‹_›, fun kit i => (congrArg (fun b => (((J.sets kit).setup i).sealed b).FormedOnce) (Rooms.Proof.own_at _ i)).mpr ((formed kit).2 i).1⟩
  have t kit i := Final.Rooms.Once.Proof.sealing_tied (read kit) h i
  simp only [← sealing_eq read one text kept parts h] at t
  exact ⟨fun kit i => (t kit i).1, fun kit i => (t kit i).2 ((formed kit).2 i).1 (formed_sealed _ ((formed kit).1 i).1)⟩
/-- **Some sealer serves all such kits that pass**, at each hash function, and under BLAKE2b it writes the files' own bytes. -/
theorem someSealer : ∃ sealer : Sealer 10912, ∀ pp, Checked copies pp → OneText pp → Admitted copies sealer pp ∧ (digests copies sealer pp).evaluate blake2b = (fun are => are.beside.own, true) := by
  have some {pp} (c : Checked copies pp ∧ OneText pp) := let T := pinned c.1.toAreKits
    sealing (J := c.1.toAreKits.beside) (fun kit => ⟨T.texts kit, T.statement kit, T.read kit, (c.2 kit).1⟩) c.1.oneFrame (c.2 · |>.2.1) c.1.kept (c.2 · |>.2.2) c.1.formed c.1.rooms c.1.unlisted
  let sealer : Sealer 10912 := fun pp are => if c : Checked copies pp ∧ OneText pp then (some c).choose else ⟨.done are.beside.noBytes, trivial⟩
  refine ⟨sealer, fun pp c one => ?_⟩
  have e : sealer pp c.toAreKits = _ := dif_pos ⟨c, one⟩
  obtain ⟨own, all⟩ := (some ⟨c, one⟩).choose_spec; rw [← e] at own all
  refine ⟨fun h => ?_, ?_⟩ <;> rw [Proof.digests_eq c]
  exacts [⟨c, decide_eq_true (all h).1, (all h).2⟩, Prod.ext (funext fun _ => own) (decide_eq_true (all _).1)]
namespace Proof
variable {J : Final.Beside} (x : ∀ kit room, Names ((J.sets kit).setup room).kernel.Mode)
omit [Lifetime]
def kitsBy : Keyed.Kits := let S kit room := ((J.sets kit).setup room).kernel; let n kit room := ((J.sets kit).files room).schedules.describe.length
  { Beside.kits J with
    Mode kit := J.Tagged kit, part kit := Once.partAt (S kit 0) (x kit 0) (n kit 0), Fits kit mode := ((J.sets kit).setup mode.1).WellFormed
    modes kit := { (S kit 0).modesAt (x kit 0) (n kit 0) with Name := ℕ, Proof := ProofFiles, batch m := ((S kit m.1).modesAt (x kit m.1) (n kit m.1)).batch m.2 } }
def outersBy : (kitsBy x).Outers := ⟨fun kit => (J.sets kit).Places, Tag, fun kit => Indexed.Rooms.place (J.sets kit), fun kit => let rooms := J.sets kit
  rooms.outerBy (x kit) (fun room => (rooms.files room).schedules.describe.length) (fun room => (rooms.setup room).indexFrame) (rooms.setup 0).onceFrame⟩
def indexBy {Key : Type} (room : Key → Σ kit, (J.sets kit).Room) : Det (Key → Paths.Indexed Tag) := do
  let none : Paths.Indexed Tag := ⟨someTag, [], fun _ => [], default⟩
  let made ← (List.finRange _).mapM fun kit => let rooms := J.sets kit
    DeterministicOracleAlgorithm.bind ((List.finRange _).mapM fun i => ((rooms.setup i).kernel.sealingAt (x kit i) (rooms.files i).schedules.describe.length (rooms.setup i).indexFrame).make (Final.Proof.facts _).2.1.some) fun own =>
      .done fun i : ℕ => own.getD (Fin.ofNat (rooms.last + 1) i) none
  pure fun name => made.getD (room name).1 (fun _ => none) (room name).2
def providerBy (rule : Beside.Rule J) (made : J.Made) : (kitsBy x).Provider := let P := rule.onceProvider made
  Keyed.Kits.Provider.ofEach (K := kitsBy x) (fun kit => cast (by computes) (rule.onceAt kit (made kit))) (cast (by computes) P.sample)
def stepsBy (rule : Beside.Rule J) {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) : Σ A : Argument 256 Key J.Weights (Keyed.Beside.Safeguards J) Request, Linking A × Extractor A :=
  let O := (outersBy x).ahead (providerBy x rule) key (indexBy x (roomOf key)); ⟨O.argument, O.linking, O.extractor ((outersBy x).seals.extractor _ key _ (Sets.extractor J.sets) (Beside.safeguardsExtractor J))⟩
theorem names_own : (fun kit room => ((J.sets kit).setup room).names ((J.sets kit).own.at room)) = fun kit room => ((J.sets kit).setup room).kernel.ownNames :=
  funext₂ fun _ room => (congrArg _ (Rooms.Proof.own_at _ room)).trans (PublicFiles.names_own _)
end Proof
/-- **Under the files' own bytes all steps are those of KL/KeyedOnceKitsSealed**, whose verifier is the program's. -/
theorem atOwnBytes {J : Final.Beside} (rule : Beside.Rule J) {Key : Type} (key : Key → (Σ kit, (J.sets kit).Places) × ℕ) (inner) (standIn : J.StandIn) : let X := keyed J.own rule key inner; let Y := Beside.once key rule standIn
    (⟨X.argument, X.linking, X.extractor⟩ : Σ A, Linking A × Extractor A) = ⟨Y.argument, Y.linking, Y.extractor⟩ :=
  .trans (by computes) ((congrArg (Proof.stepsBy · rule key) Proof.names_own).trans (by computes))
end KL.Picked.Kits
