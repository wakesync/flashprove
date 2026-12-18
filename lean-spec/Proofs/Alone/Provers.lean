-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Alone.Source
import Proofs.Batch.Files
import Proofs.Earlier.EqualityService
import Proofs.Masters.Circle
import Proofs.Masters.Prove
import Proofs.Own.Extend
import Proofs.Under.Sides

open scoped Proofs.Conditions

/-! Honest provers of the equality protocol, which write what the implementation's write. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical
namespace Proofs.Alone
open Statements Proofs.Prover Proofs.Masters HashCore.F128
open Proofs.Plans (tapesOf)
open Proofs.Witnesses (src)
open Top (tapeOf)
variable {files : ParsedVerifierDescription} {X : KL.Klv.Scrolls} (E : SameWeightsProverDescription files X) (T : Tables files)
  (secrets : files.iop.Secrets) (matrix : E.sameWeights.reference.Secret) (σ : Fill)

abbrev format (second : Bool) : CommitmentFormat := formatOf E.sameWeights.joint.schedules second fun _ => True
def matrices (second : Bool) (_ : List Bytes) : List ℕ → Scalar := if second then arrayOf matrix else arrayOf secrets.1.1
def tables (second : Bool) (string : List Bytes) : Arrays Scalar :=
  if second then Function.update σ.1 5 (arrayOf matrix) else T.oneTime false ((files.format false).arrays string) (arrayOf secrets.1.1)
abbrev program (second : Bool) := oneTimeProgramOf E.sameWeights.joint E.joint second false (files.IsWeights, ⊤)
def secretAt (second : Bool) (string : List Bytes) : (format E second).Secret := ⟨fun r c => matrices E secrets matrix second string [c, r], trivial⟩
def pair : E.sameWeights.iop.Secrets := (secretAt E secrets matrix false [], secretAt E secrets matrix true [])
def committer (second : Bool) := (format E second).committer false (program E second) (matrices E secrets matrix second) (tables E T secrets matrix σ second)

def provers : HonestProvers E.sameWeights.iop where
  Tape := Bool → RandomTape
  LinkTape := Unit
  BatchTape := RandomTape
  sampleTape := do
    let ρ ← RandomTape.sample (program E false).lines (program E false).cells
    let ρ' ← RandomTape.sample (program E true).lines (program E true).cells
    pure fun second => if second then ρ' else ρ
  sampleLinkTape := pure ()
  sampleBatchTape _ := RandomTape.sample (batchProgramOf E.sameWeights.joint E.joint).lines (batchProgramOf E.sameWeights.joint E.joint).cells
  modelCommitter _ ρ _ := committer E T secrets matrix σ false (ρ false)
  safeguardCommitter _ ρ _ := committer E T secrets matrix σ true (ρ true)
  onlineProver _ _ ρ _ τ _ := E.onlineProver secrets.1 (arrayOf matrix) σ.2 (ρ false) (ρ true) τ
  onlineRunsPerCopy := 0
  alone _ := ()
  scoresToTry _ := [E.text.1.headD 0]

theorem secretAt_eq (second string) : secretAt E secrets matrix second string = secretAt E secrets matrix second [] := rfl

abbrev spun : KL.Spun p128 := kernel (files.rooms.setup 0) E.sameWeights.contents false

/-- The implementation's tables and secrets are the page's. -/
structure Stands (W : (spun E).Witnesses) (x : (spun E).Secrets) : Prop where
  meets : Meets (files.rooms.setup 0) E.sameWeights.contents false X E.own W
  valid : E.sameWeights.contents.Valid (files.contents 0).schedules false (files.rooms.setup 0).meaning x
  verdict : ∀ m x t s, W.verdict m x t s = 0
  admits : ∀ m requests, W.admits m requests ↔ requests.length ≤ (spun E).slots
  branch : W.model.branch x.1 = 0
  safeBranch : ∀ s, (W.safe s).branch (W.load s x).2 = 0
  first : ∀ s, matrices E secrets matrix false s = x.1.1
  second : ∀ s, matrices E secrets matrix true s = (W.load s x).2.1
  model : ∀ s, W.model.once x.1 = tables E T secrets matrix σ false s
  safe : ∀ s, (W.safe s).once (W.load s x).2 = tables E T secrets matrix σ true s
  batch : ∀ s t, W.batch s () x t = twoTables (σ.2 s) x.1.1 (W.load s x).2.1
  faithful : files.Faithful

variable {E T secrets matrix σ}

theorem usable {W} (meets : Meets (files.rooms.setup 0) E.sameWeights.contents false X E.own W) : Plans.Usable E.sameWeights.joint.schedules E.joint := by
  refine ⟨⟨_, _, MasterSound.prepared E.sameWeights⟩, (KL.Klv.honest_plain (S := E.sameWeights.reading) (honest E) rfl rfl rfl).1.1, ?_⟩
  rintro (_ | _)
  · exact (Nat.zero_le _).trans_lt ((meets.1 W.model.blank).1.trans_eq (List.length_map _))
  · exact (Nat.zero_le _).trans_lt ((meets.2.1 [] (W.safe []).blank).1.trans_eq (List.length_map _))

theorem full_bare {S : KL.Guarded p128} {y index} (e : S.toPair.bare = S.guard.shape) (c : KL.clip S.guard.shape y = y) : S.full y index = y := by
  refine Eq.trans (funext fun l => ?_) c
  simp only [KL.Guarded.full, KL.clip, e]
  split <;> rfl

theorem stands [files.Faithful] {W₀ : (files.rooms.setup 0).kernel.Witnesses}
    (meets : (files.rooms.setup 0).kernel.Meets (X.plans (files.contents 0).schedules.pair) W₀) (once : Witnesses.Once T W₀)
    (tied : E.sameWeights.Matches secrets.1 (arrayOf matrix)) : ∃ W x, Stands E T secrets matrix σ W x := by
  have k := once secrets
  have c := clip_master E.sameWeights matrix
  have m := (tablesOf_meets (M := (files.rooms.setup 0).meaning) (W₀ := ⟨{ W₀.model with blank := (src secrets).1 }, W₀.safe, W₀.index, W₀.carries, (src secrets).2, 0, fun _ _ => False, 0⟩)
    (KL.Final.Proof.owed (files.rooms.setup 0)) E.sameWeights.accepted E.passes.1 (by exact ⟨meets.1, meets.2.1⟩) σ ⟨_, c⟩ tied).1
  have e (index) : (spun E).full (arrayOf matrix) index = arrayOf matrix := full_bare rfl c
  exact ⟨_, ((src secrets).1, ⟨_, c, trivial⟩), m.1, tied, m.2.1, m.2.2, k.branch, fun _ => rfl, fun _ => rfl, fun _ => (e _).symm, k.rawModel,
      fun s => congrArg (Function.update σ.1 5 ·) (e _), fun s _ => congrArg (twoTables (σ.2 s) _) (e _).symm, ‹_›⟩

theorem stands_of_setup [files.Faithful] (plans : ProverSetup files) (same : plans.description 0 = X) (tied : E.sameWeights.Matches secrets.1 (arrayOf matrix)) :
    ∃ W x, Stands E plans.tables secrets matrix σ W x := by
  subst same
  rcases plans.accepted with ⟨one, planned⟩ | planned
  · obtain ⟨provider, of, -⟩ := Witnesses.provider_exists files.outputsAgree files.verdictsAgree ⟨secrets.1⟩ plans one planned
    exact stands (by have := provider.meets; rwa [of.plans] at this) of.once tied
  · obtain ⟨staff, of, -⟩ := Witnesses.staff_of_plans files.outputsAgree files.verdictsAgree ⟨secrets.1⟩ plans planned
    exact stands (by have := staff.meets; rwa [of.plans] at this) of.once tied

theorem stands_of_own [files.Faithful] (plans : ProverSetup files {secrets}) (same : plans.description 0 = X) (tied : E.sameWeights.Matches secrets.1 (arrayOf matrix)) :
    ∃ W x, Stands E plans.tables secrets matrix σ W x := by
  obtain ⟨W, x, A⟩ := stands_of_setup (σ := σ) (Own.total plans) same tied
  have t : tables E (Own.total plans).tables secrets matrix σ = tables E plans.tables secrets matrix σ := by
    funext second s
    cases second; swap; · rfl
    exact if_pos ((plans.areWitnesses secrets rfl s).1 false)
  exact ⟨W, x, { A with model := t ▸ A.model, safe := t ▸ A.safe }⟩

theorem one_slot (E : SameWeightsProverDescription files X) : (spun E).slots = 1 := (of_decide_eq_true E.passes.2).1.1

theorem related (E : SameWeightsProverDescription files X) (w) : (spun E).relation w () E.text.1 E.text.2 := by
  obtain ⟨⟨-, formed, valid⟩, -⟩ := of_decide_eq_true E.passes.2
  exact ⟨trivial, decide_eq_true formed, fun _ _ => Option.isSome_map.trans (Option.isSome_of_eq_some (if_pos valid))⟩

variable (E) (h : Hash)
abbrev made := (making (files.rooms.setup 0) E.sameWeights.contents false).evaluate (ruledHash h)
abbrev keys := E.sameWeights.iop.commitKeys (ruledHash h)
abbrev tagged := under (files.rooms.setup 0) E.sameWeights.contents false (made E h)

theorem formed : (spun E).FormedOnce := MasterSound.formed E.sameWeights _

theorem sides : Under.Sides E.sameWeights.iop (spun E) (ruledHash h) (made E h) :=
  have yes := (kernel_ok (setup := files.rooms.setup 0) E.sameWeights.accepted).1
  Under.sides_of (frames := frames (files.rooms.setup 0) E.sameWeights.contents false) (formed E) (Iop.side_model yes rfl (formed E) (MasterSound.weights_eq E.sameWeights _))
    (Iop.side_safe yes rfl (formed E) (MasterSound.safeguard_eq E.sameWeights _)) ⟨rfl, id⟩ ⟨rfl, id⟩ rfl

theorem same_protocol : (E.sameWeights.iop.direct (keys E h)).Matches () (FlashProve.Iop.Family.linked (T := (tagged E h).kinds (tagged E h).bareKinds id) (tagged E h).strings (tagged E h).spun ()) :=
  have m := Under.Sides.matches (S := spun E) (x := (spun E).ownNames) (made := made E h) (P := E.sameWeights.iop) (h := ruledHash h) (byKernel% (sides E h))
  have b := MasterSound.batchMatches E.sameWeights (E.sameWeights.contents.meant (files.contents 0).schedules false (files.rooms.setup 0).meaning.Format ⊤)
  byKernel% (HolographicProtocol.Matches.mk (P := E.sameWeights.iop.direct (keys E h)) (p := ()) E.sameWeights.iop.randomString _ _ _ _ _ _ rfl rfl m.1.1 m.1.2 m.2.1 m.2.2 { b with })

variable {E} {W x} (A : Stands E T secrets matrix σ W x)
include A

omit h in
set_option maxHeartbeats 1000000 in
theorem hands_at {y : KL.Names (spun E).Mode} {keys : IndexKey × IndexKey} (pt : Plans.Pointed (format E false) y.bound (keys.1.sample.take 32)) (pt' : Plans.Pointed (format E true) y.guardBound (keys.2.sample.take 32)) :
    Batch.Hands ((provers E T secrets matrix σ).direct keys) (pair E secrets matrix) ((spun E).named y) (plansOf E) (W.named y) x (2 ^ 26) tapesOf tapeOf := by
  have u := usable A.meets
  have := A.faithful
  have k := (KL.Klv.honest_plain (S := spun E) (honest E) rfl rfl rfl).1
  have ok := kernel_ok (setup := files.rooms.setup 0) E.sameWeights.accepted
  have b : Batch.Begins (spun E) (plansOf E) W := ⟨ok.1, k.1, fun s => (ok.2.1 s).1, A.meets.1, A.meets.2.1, k.2.2.1⟩
  have one (drawn : (spun E).Both (plansOf E)) (s) : Writer.Commits (2 ^ 26) (format E false).encoding (secretAt E secrets matrix false [])
      ((committer E T secrets matrix σ false (tapesOf drawn false)).at (keys.1.sample.take 32)) (Plans.modelProver ((spun E).named y) (plansOf E) (W.named y) x drawn) s := by
    dsimp only [committer, program]; rw [conditions_eq]
    exact ((u.model _ (fun _ => True) s).named y.bound y.frame).commits drawn.1 (W.named y).model x.1 (fun r c => (congrFun (A.first []) _).symm) (A.first s) A.branch (A.model s) (.inr rfl) pt
  have two (drawn : (spun E).Both (plansOf E)) (s) : Writer.Commits (2 ^ 26) (format E true).encoding (secretAt E secrets matrix true [])
      ((committer E T secrets matrix σ true (tapesOf drawn true)).at (keys.2.sample.take 32)) (((spun E).named y).guardProver (plansOf E) (W.named y) x drawn.2) s := by
    dsimp only [committer, program]; rw [conditions_eq]
    exact ((u.safe _ (fun _ => True) s).named y.guardBound y.guardFrame).commits drawn.2 ((W.named y).safe s) (W.load s x).2
      (fun r c => (congrFun (A.second s) _).symm.trans (congrFun₂ (congrArg Subtype.val (secretAt_eq E secrets matrix true s)) r c)) (A.second s) (A.safeBranch s) (A.safe s) (.inr rfl) pt'
  exact ⟨Batch.begins_named b y ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩, fun h => byKernel% (Plans.run_sampleTwo (program E false).lines (program E false).cells (program E true).lines (program E true).cells h),
    fun _ _ => Plans.run_sample .., fun drawn s => (one drawn s).direct, fun drawn s => (two drawn s).direct⟩

theorem hands : Batch.Hands ((provers E T secrets matrix σ).direct (keys E h)) (pair E secrets matrix) (tagged E h) (plansOf E) (W.named _) x (2 ^ 26) tapesOf tapeOf :=
  have has g (a : (format E g).index.isSome) : (spun E).hasIndex g := by
    cases g <;> obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 a <;> obtain ⟨_, k, -⟩ := Option.map_eq_some_iff.1 k <;> exact Option.isSome_of_eq_some (Option.filter_eq_some_iff.1 k).1
  hands_at A ((sides E h).pointed (g := false) (has false) _) ((sides E h).pointed (g := true) (has true) _)

omit h in
theorem batches (drawn) : Batch.SpunBatches (provers E T secrets matrix σ) (pair E secrets matrix) (spun E) (plansOf E) W x (2 ^ 26) tapeOf (fun _ => ())
    (fun _ texts => texts = [E.text]) (tapesOf drawn) none drawn := by
  rintro p _ rfl t
  have u := usable A.meets
  have := A.faithful
  have ruled := Batch.ruled_batch (S := E.sameWeights.reading) u.passes A.meets.1
  have met s := A.meets.2.2.2 s x () [⟨0, E.text.1, E.text.2⟩] A.valid (.inl ((A.admits _ _).2 (one_slot E).ge))
  have k s := online_eq E u ruled (s := s) (W := W.at s x) (y := W.load s x) A.branch (met s) secrets.1 (arrayOf matrix) σ.2 (tapesOf drawn false) (tapesOf drawn true) t
  have sides := KL.Guarded.sides (ready E []).passes
  have plans := KL.Guarded.planSides (S := E.sameWeights.reading) u.passes
  refine ⟨fun slot lt => ?_, fun s second a b => ?_, fun s a b ind second => ?_⟩
  · obtain rfl : slot = 0 := Nat.lt_one_iff.1 (lt.trans_eq (one_slot E))
    exact (k []).1
  · refine Writer.plays_kernel ((k s).2 drawn (related E _) (A.verdict ..) (A.batch s _) ?_ ?_ ?_ ?_ second a b) (.inr rfl)
    · refine .trans ?_ (A.first s); rfl
    · refine .trans ?_ (A.second s); rfl
    · refine .trans ?_ (Top.array_eq drawn.1 _ _ (room_of sides.1 plans.1)); rfl
    · refine .trans ?_ (Top.array_eq drawn.2 _ _ (room_of sides.2 plans.2)); rfl
  · have := Writer.accepts_mono (agree' := fun _ _ => True) (fun _ _ _ => trivial) _ _ _ ((ready E s).accepts (W := W.at s x) (x := W.load s x) (A.branch.trans_lt ruled) (met s) ind t second)
    cases second <;> exact this

theorem realizes : Realizes (T := (tagged E h).dressedTypes (plansOf E)) ((provers E T secrets matrix σ).direct (keys E h)) (pair E secrets matrix) (fun _ => ()) (fun _ texts => texts = [E.text]) x
    ((tagged E h).dressed (plansOf E) (W.named _) () (2 ^ 26)).toStrategies ((tagged E h).dressed (plansOf E) (W.named _) () (2 ^ 26)).sample := by
  have fits : Batch.SpunFits (P := E.sameWeights.iop.direct (keys E h)) (tagged E h) (2 ^ 26) fun _ => () := ⟨⟨()⟩, fun _ => same_protocol E h, fun _ => rfl, Batch.enough_page _⟩
  have := Batch.spun_dressed (Good := fun _ texts => texts = [E.text]) fits (hands h A) (fun drawn => byKernel% (batches A drawn)) ()
  exact this

end Proofs.Alone
