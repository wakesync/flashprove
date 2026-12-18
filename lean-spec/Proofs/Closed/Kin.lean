-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.OwnSlots

/-! The implementation's game for fixed programs, of which the prover picks one for each proof. -/

noncomputable section
namespace Proofs.Closed
open KL KL.Final KL.Final.Once.Proof KL.Klv KL.Bridge FlashProve FlashProve.Compiler VerifiableInference
open KL.Final.Keyed.Proof (Brought Seat)
open scoped ENNReal Classical
variable {J : Type} (f : J → Final.Setup)

abbrev side (j : J) (g : Bool) : Half := Tie.halfAt (f j).schedules g

/-- Labels of one kind have one length, and equal labels stand on equal programs. -/
structure LabelsApart : Prop where
  batch : ∀ i j, let a := (f i).schedules.describe; let b := (f j).schedules.describe; a.length = b.length ∧ (a = b → i = j)
  index : ∀ i j, (f i).indexFrame = (f j).indexFrame → (f i).schedules.index.labels = (f j).schedules.index.labels ∧ (f i).toPublicFiles.SameIndex (f j)
  once : ∀ i j g, let a := side f i g; let b := side f j g
    (a.bound.length = b.bound.length ∧ a.part.near.isSome = b.part.near.isSome) ∧ (a.frame = b.frame → (a.code = b.code ∧ a.rows = b.rows) ∧
      (a.bound = b.bound → a = b ∧ drawnKinds (f i).schedules.kinds (movesOf a) = drawnKinds (f j).schedules.kinds (movesOf a)))
  onceIndex : ∀ i j g, (f i).kernel.hasIndex g → (f i).onceFrame g ≠ (f j).indexFrame ∧ ∀ g', (f j).kernel.hasIndex g' → (f i).onceFrame g = (f j).onceFrame g' →
    let A := Guarded.stack (f i).kernel g; let B := Guarded.stack (f j).kernel g'; A.once.near = B.once.near ∧ A.onceRows = B.onceRows

variable {f}
theorem LabelsApart.kin (k : LabelsApart f) (formed : ∀ j, (f j).FormedOnce) : Kin f := by
  refine ⟨⟨(formed · |>.1), (k.batch · · |>.1), k.index, fun m => (f m.1).kernel.inputs m.2, fun m => ⟨(Final.Proof.checked (f m.1).accepted).1.distance.2.2.1 m.2, fun _ _ _ => id⟩,
      fun _ _ _ _ _ _ _ _ _ => id, fun i j σ g _ _ _ _ _ e => ?_, fun i j σ g _ _ _ _ e => ?_, fun i j σ _ _ _ _ e _ _ => ?_⟩,
    fun g => ⨆ j, (side f j g).bound.length, (formed · |>.2.1), fun i j g => ?_, fun j g _ => ?_,
    fun i j g g' u v e => let x := (k.onceIndex i j g u).2 g' v e; ⟨congrArg (·, Word.point) x.1, x.2⟩, fun i j g u => (k.onceIndex i j g u).1⟩
  · obtain ⟨x, y⟩ := List.append_inj (show (side f i.1 g).bound ++ (side f i.1 g).frame = (side f j.1 g).bound ++ (side f j.1 g).frame by cases g <;> exact e) (k.once ..).1.1
    obtain ⟨h, d⟩ := ((k.once ..).2 y).2 x
    have draws l s : Draws (f i.1).kernel.toGround (f j.1).kernel.toGround _ := draws_eq d (tries_mem _ l s) rfl rfl
    have sizes := congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, ([] : List ℕ))) h; have texts := congrArg (fun h : Half => (h.part, h.ties.at, (h.tries true).at, h.bound, h.frame)) h
    have data := congrArg (fun h : Half => h.data.leaves h.part) h
    cases g
    · exact ⟨sizes, texts, Eq.refl Word.point, data, fun l s => by have := @draws l s; cases l <;> exact @this⟩
    · exact ⟨sizes, texts, Eq.refl Word.point, Final.Proof.unfed_eq (Final.Proof.unfed _) (Final.Proof.unfed _) h, fun l s => by have := @draws l s; cases l <;> exact @this⟩
  · have := ((k.once i.1 j.1 g).2 (by cases g <;> exact e)).1
    cases g <;> exact ⟨this.1, this.2, Eq.refl Word.point⟩
  · obtain ⟨i, m⟩ := i; obtain ⟨j, m'⟩ := j
    obtain rfl := (k.batch i j).2 (List.append_inj ((Final.Proof.at_seats _ m).1.symm.trans (e.trans (Final.Proof.at_seats _ m').1)) (k.batch i j).1).1
    cases Final.Proof.apart _ e
    exact ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, fun _ _ _ => id, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩
  · have := (k.once i j g).1.2; cases g <;> exact this
  · have : Nonempty J := ⟨j⟩
    exact .trans (by cases g <;> rfl) ((iSup_congr fun i => (k.once i j g).1.1).trans ciSup_const).symm

theorem kin_along (k : Kin f) {I : Type} (g : I → J) : Kin (f <| g ·) := by
  obtain ⟨⟨a, b, c, wide, A⟩, n, K⟩ := k
  let s (m : Seat (f <| g ·)) : Seat f := ⟨g m.1, m.2⟩
  exact ⟨⟨(a <| g ·), fun i j => b (g i) (g j), fun i j => c (g i) (g j), (wide <| s ·), (A.1 <| s ·), fun _ _ _ _ _ _ _ _ _ => id, fun i j σ b => by have := A.3 (s i) (s j) σ b; cases b <;> exact this,
    fun i j σ b => by have := A.4 (s i) (s j) σ b; cases b <;> exact this, fun i j => A.5 (s i) (s j)⟩, n, (K.1 <| g ·), fun i j => K.2 (g i) (g j), (K.3 <| g ·), fun i j => K.4 (g i) (g j), fun i j => K.5 (g i) (g j)⟩

variable (f) in
/-- Slots are read under the commitment that the proof names. -/
def kinCheck (A : Type) : BitCheck A where
  ClientFiles := Brought f ⊕ Empty
  Shared := Brought f
  Evidence := List Bytes
  Reading := Σ j, Commitment × Option ((f j).Places × ℕ)
  shared π := π.elim id Empty.elim
  slot π := number (((π.elim id Empty.elim).2.2.2.1.client.drop 1).take 4)
  check c p o π := let π := π.elim id Empty.elim; do pure (← ((f π.1).outer.check false c.1 p o π.2).run).isSome
  read c π y := do
    let r ← ((f π.1).outer.bitCheckSome false).read (c.1, π.2.2.2.1.safeguardCommitment) π.2 y
    pure fun slot => some ⟨π.1, π.2.2.2.1.safeguardCommitment, r slot⟩

def TrueIn {A} (weights : ∀ j, Option (f j).Weights) (safeguard : List Commitment × ∀ j, Commitment → Option (f j).Safeguard) (prompt output : List Token) (r : (kinCheck f A).Reading) : Prop :=
  ∃ w ∈ weights r.1, (f r.1).ValidOutput w prompt output ∧ ∀ x ∈ r.2.2, r.2.1 ∈ safeguard.1 → ∃ s ∈ safeguard.2 r.1 r.2.1, (f r.1).IsVerdict w s prompt output x.2

attribute [local irreducible] PublicFiles.outer in
theorem kinSlots (kin : Kin f) {A} (told : A → List Commitment) {l} (count : ∀ a, (told a).length ≤ l) :
    VerdictsSoundAdaptiveAtEach ((kinCheck f A).underRule endRule) ([·]) (fun c log => some fun j => (f j).extractor c log) (fun a log => some (told a, fun j c => (f j).safeguardExtractor c log))
      (TrueIn (A := A)) (OnRequests.errorForBrought (l - 1)) := by
  obtain ⟨wide, front, fronts, e, R⟩ := roster kin (total := perCheck) fun j => (Final.Proof.checked (f j).accepted).1.count.1
  have all := R.besideUntold (J := Empty) (fun j => j.elim) Final.Proof.rare (variants := ([·])) (n := 42) (fun _ => by simp) (fun q _ _ _ => (brief kin q).few ..) (fields := 43)
    (fun _ => (show _ ≤ 1 from le_rfl).trans (by decide)) (fun _ => pure true) (tests := 138) (fun _ => Counted.done trivial) (fun _ _ _ _ _ _ => trivial) (t := l - 1 - 6)
    (F := Brought f) told (fun a => (count a).trans (by omega)) (fun c π => (c.1, π.2.2.2.1.safeguardCommitment)) (fun _ _ => .head _) (X := Empty) (fun _ x => x.elim) (seat f) (·.2.2.2)
    (fun π r => (⟨π.1, π.2.2.2.1.safeguardCommitment, r.join.map (π.2.1.1, ·)⟩ : (kinCheck f A).Reading)) (fun x => x.elim) (shared := (kinCheck f A).shared) (slot := (kinCheck f A).slot)
    (check := (kinCheck f A).check) (read := (kinCheck f A).read) (e := fun c log => some fun j => (f j).extractor c log) (e' := fun a log => some (told a, fun j c => (f j).safeguardExtractor c log))
    (IsRight := TrueIn (A := A)) (fun _ => rfl) (fun h c p o π => ?_) (fun h c π y slot => ?_) (fun _ _ x => x.elim) (fun c log π p o r w a b k => ?_) fun _ x => x.elim
  · simp only [Fintype.card_empty, zero_add, Nat.cast_one, one_mul] at all
    exact (Final.Proof.offRule (A := (kinCheck f A).underRule endRule) all fun h k => ⟨fun _ _ _ _ => Core.rule_idle _ k, fun _ _ _ => Core.rule_idle _ k⟩).fromOne
      fun q n _ => OnRequests.Proof.summedBrought (by norm_num)
  · obtain rfl := e π.1
    exact (evaluate_bind ..).trans (congrArg _ (.trans (Check.at_bind ..) (.symm ((Check.at_bind ..).trans (congrArg (Option.bind · _) (batch_at kin h _ π))))))
  · obtain rfl := e π.1
    refine (congrFun (evaluate_bind ..) slot).trans (congrArg (fun x => some (⟨π.1, π.2.2.2.1.safeguardCommitment, x⟩ : (kinCheck f A).Reading)) ?_)
    rw [if_pos rfl, if_pos (show (pure true : DeterministicOracleAlgorithm Bool).evaluate h = true from rfl), AnyFiles.Member.opened, Check.at_bind, batch_at kin h _ π]
    exact (congrFun (evaluate_bind ..) slot).trans (congrArg (Option.map _ <| Option.bind · _) (Check.at_bind ..))
  · refine ⟨_, rfl, _, rfl, w, a, (Final.Proof.relation_iff _ w π.2.1.1 p o).1 b.2, fun _ q named => ?_⟩
    obtain ⟨v, z, rfl⟩ := Option.map_eq_some_iff.1 q
    obtain ⟨-, s, d, k⟩ := k _ (Option.join_eq_some_iff.1 z) named
    exact ⟨s, d, (Final.Proof.right_iff ..).1 (k v rfl)⟩

end Proofs.Closed
