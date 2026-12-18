-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceTextOwn
import Proofs.Judges.Picked
import Proofs.Policy.Value

open scoped Proofs.Conditions

/-! The joint game is the implementation's. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical
namespace Proofs.Policy
open Statements Proofs.Judges Proofs.Games
open KL.Final.Once (bitCheckOfOwnReports bitCheckOfAnyFiles bitCheckOfSomeSlots)

theorem rare_comap {C C' M R : Type} {reply : Hash → C' → M → R} {bad ε} (rare : RareMany reply bad ε) (f : C → C') :
    RareMany (fun h c => reply h (f c)) (fun h c => bad h (f c)) ε := by
  intro n n' k State committer few adversary bound
  refine le_of_eq_of_le ?_ (rare n n' k State (Prod.map f id <$> committer) ((Games.queryBound_map ..).2 few) adversary bound)
  congr 1; funext h; rw [log_map, RandomizedAlgorithm.run_map, PMF.bind_map]; rfl

def answer (h : Hash) (passed : Bool) (P : HolographicProtocol) (C : Commitment × Commitment) (r : Submission) (π : P.Proof) (b : SlotRequest) : JointReply :=
  bif passed then ⟨r.prompts.filter fun x => (P.verify C.1 x r.output π).evaluate h,
    π.2.2.safeguardCommitment = C.2 ∧ (P.readOpenings C π [b.opening] false).evaluate h b.slot = some b.bits⟩ else {}

variable {j : ℕ}

def reply (h : Hash) (A : Announcement j) : JointMessage j → JointReply
  | .served F r π e => answer h (F.validateDigests.evaluate h) F.iop A.served r π e
  | .judged i J r π e => answer h (J.validateDigests.evaluate h) J.iop (A.judge i) r π e
  | .published i J files => { passed := J.validateDigests.evaluate h && (J.iop.checkPublished (A.judge i) files).evaluate h }

def decode {R : Type} (unwrap : R → Option ℕ) (b : SlotRequest) (seen : List (List Token × Bool) × (ℕ → Option R)) : JointReply :=
  ⟨(seen.1.filter (·.2)).map (·.1), (seen.2 b.slot).bind unwrap = some b.bits⟩

/-- Files and judges are answered alike: the page's answer is decoded from the implementation's. -/
theorem answer_eq {X R : Type} (unwrap : R → Option ℕ) (wrap : Option (Option (X × ℕ)) → R) (place : X) (back : ∀ o, unwrap (wrap o) = o.join.map (·.2))
    (h passed P C r π) (b : SlotRequest) (check : List Token → Bool) (read : ℕ → Option R)
    (checks : ∀ x, check x = (passed && (HolographicProtocol.verify P (Prod.fst C) x (Submission.output r) π).evaluate h))
    (reads : ∀ slot, read slot = some (wrap (if π.2.2.safeguardCommitment = C.2 then
      some (if passed then ((P.readOpenings C π [b.opening] false).evaluate h slot).map (place, ·) else none) else none))) :
    answer h passed P C r π b = decode unwrap b ((variants (codeOf r)).map fun x => (x, check x), read) ∧
    ∀ x ∈ (answer h passed P C r π b).prompts, x ∈ variants (codeOf r) ∧ check x = true ∧ ∀ slot, let v := (P.readOpenings C π [b.opening] false).evaluate h slot
      read slot = some (wrap (if π.2.2.safeguardCommitment = C.2 then some (v.map (place, ·)) else none)) ∧
      ((answer h passed P C r π b).passed → b.slot = slot → b.bits ∈ v) := by
  constructor <;> cases passed <;> by_cases same : π.2.2.safeguardCommitment = C.2 <;>
    simp +contextual [answer, decode, same, checks, reads, back, variants_codeOf, List.filter_map, Function.comp_def, eq_comm (a := b.slot)]

def told (A : Announcement j) : Commitment × KL.Final.ToldAhead j := (A.served.1, ⟨A.served.2, A.name, A.judge⟩)

abbrev bitCheck (j : ℕ) : VerifiableInference.BitCheck (KL.Final.ToldAhead j) := bitCheckOfOwnReports j

def unwrap : (bitCheck j).Reading → Option ℕ := Sum.elim (Sum.elim (·.2.join.map (·.2)) (·.2.2.join.map (·.2))) fun _ => none

def joint : JointExtractors where
  served := Picked.extractors
  judges := Judges.extractors

/-- The submission that goes with a message that has no request. -/
def blank : Submission := ⟨[[]], by decide, []⟩

/-- Each message is answered at once, or passed on. -/
def Steps {C M M' R R' : Type} {reply' : Hash → C → M' → R'} {bad' ε} (_ : RareMany reply' bad' ε) (reply : Hash → C → M → R) (bad : Hash → C → Trace → M → Prop) : Prop :=
  ∀ c m, (∃ r, ∀ h, reply h c m = r ∧ ∀ log, ¬bad h c log m) ∨ ∃ (m' : M') (g : R' → R), ∀ h, reply h c m = g (reply' h c m') ∧ ∀ log, bad h c log m → bad' h c log m'

theorem joint_steps {ε} (source : VerifiableInference.VerdictsSoundAdaptiveAtEach (bitCheck j) variants (fun c log => some (c, log))
    (fun told _ => some told) (fun x told => KL.Final.TrueOfEach (x.1, told) x.2) ε) :
    Steps (rare_comap (src_verdictsAdaptive_iff_rare.1 source) told) (reply) fun h (A : Announcement j) Q m => ¬m.IsTrue A joint Q (reply h A m) := by
  rintro A (⟨F, r, proof, b⟩ | ⟨i, J, r, proof, b⟩ | ⟨i, J, files⟩)
  · let x := Picked.picked F
    let sent : (bitCheck j).ClientFiles := .inl (.inl ⟨Picked.brought F, Picked.proofOf F proof⟩)
    refine .inr ⟨(codeOf r, r.output, sent, [b.opening]), decode (unwrap) b, fun h => ?_⟩
    simp only [reply]; rw [Picked.validateDigests_eq F]
    have lift (a : Option bitCheckOfAnyFiles.Reading) (o) (e : a = some ⟨Picked.brought F, o⟩) :
        (a.map fun r => .inl (.inl ⟨r.1.1, r.2⟩) : Option (bitCheck j).Reading) = some (.inl (.inl ⟨x, o⟩)) := by rw [e]; rfl
    obtain ⟨same, each⟩ := answer_eq (unwrap (j := j)) (fun o => .inl (.inl ⟨x, o⟩)) (Picked.placementEquiv F proof.1) (fun _ => rfl)
      h ((KL.Final.Once.tie x).evaluate h) F.iop A.served r proof b (fun p => ((bitCheck j).check (told A) p r.output sent).evaluate h)
      (((bitCheck j).read (told A) ((bitCheck j).shared sent) [b.opening]).evaluate h)
      (fun p => by rw [Picked.verify_eq F]; exact (Src.evaluate_bind ..).trans (Src.evaluate_bind ..)) fun slot => by
        · refine (congrFun (Src.evaluate_bind h (bitCheckOfSomeSlots.read A.served _ [b.opening]) _) slot).trans (lift _ _ ?_)
          refine Eq.trans ?_ (congrArg (fun o : Option x.files.onceBitCheck.Reading => (some ⟨Picked.brought F,
            if proof.2.2.safeguardCommitment = A.served.2 then some (if (KL.Final.Once.tie x).evaluate h then o else none) else none⟩ : Option bitCheckOfAnyFiles.Reading))
            (congrFun ((Picked.outers F proof.1).bitCheckSomeRead_eq h A.served proof.2.1 proof.2.2 [b.opening] []) slot))
          exact (congrFun (Src.evaluate_bind h (KL.Final.Once.tie x) _) slot).trans
            (congrFun (Src.evaluate_bind h (x.files.onceBitCheckSome.read A.served (x.files.onceBitCheck.shared (Picked.proofOf F proof)) [b.opening]) _) slot)
    refine ⟨same, fun Q bad => by_contra fun right => bad fun p mem => ?_⟩
    obtain ⟨listed, passed, read⟩ := each p mem
    have here : (bitCheck j).slot sent = slotOf proof.2.2 := (congrFun number_eq_old _).symm
    obtain ⟨_, ⟨⟩, _, ⟨⟩, w, found, valid, rest⟩ := not_not.1 fun no => right ⟨p, listed, passed, _, (congrArg _ here).trans (read (slotOf proof.2.2)).1, no⟩
    have own := (Picked.arrayOf_weightsOf F w).symm
    replace valid := (Picked.validOutput_iff F own _ _).2 valid
    refine ⟨_, Picked.mem_of_source F found, valid, fun told => ?_⟩
    obtain ⟨g, found', rest⟩ := rest _ (if_pos told)
    obtain ⟨g, rfl⟩ := (Picked.safeguardEquiv F).surjective g
    exact ⟨g, (Picked.mem_safeguard F).2 found', fun yes at' =>
      (Picked.isVerdict_iff F _ own g valid.1 _).1 (rest (_, _) (Option.mem_map_of_mem (Picked.placementEquiv F proof.1, ·) ((read _).2 yes at')))⟩
  · let x := picked J
    let π : x.outer.Proof := (framesOf J).proofOf proof
    let sent : (bitCheck j).ClientFiles := .inl (.inr (i, ⟨brought J, π⟩))
    refine .inr ⟨(codeOf r, r.output, sent, [b.opening]), decode (unwrap) b, fun h => ?_⟩
    simp only [reply]; rw [validateDigests_eq J]
    have checks (p) : ((bitCheck j).check (told A) p r.output sent).evaluate h =
        (x.onceTie.evaluate h && (x.onceBitCheck.check ((A.judge i).1, proof.2.2.safeguardCommitment) p r.output π).evaluate h) :=
      (Src.evaluate_bind h x.onceTie _).trans (Src.evaluate_bind h (x.onceBitCheck.check ((A.judge i).1, proof.2.2.safeguardCommitment) p r.output π) _)
    obtain ⟨same, each⟩ := answer_eq (unwrap (j := j)) (fun o => .inl (.inr (i, x, o))) () (fun _ => rfl)
      h (x.onceTie.evaluate h) J.iop (A.judge i) r proof b (fun p => ((bitCheck j).check (told A) p r.output sent).evaluate h)
      (((bitCheck j).read (told A) ((bitCheck j).shared sent) [b.opening]).evaluate h)
      (fun p => (checks p).trans (congrArg (x.onceTie.evaluate h && ·)
        (Bool.eq_iff_iff.2 (((framesOf J).check_iff h ((A.judge i).1, proof.2.2.safeguardCommitment) p _ proof).trans (and_iff_left rfl))))) fun slot => by
        · refine Eq.trans ?_ (congrArg (fun o : Option (Unit × ℕ) => (some (.inl (.inr (i, x,
            if proof.2.2.safeguardCommitment = (A.judge i).2 then some (if x.onceTie.evaluate h then o else none) else none))) : Option (bitCheck j).Reading))
            (congrFun ((framesOf J).readSome_eq h (A.judge i) proof [b.opening]) slot))
          exact (congrFun (Src.evaluate_bind h x.onceTie _) slot).trans (congrFun (Src.evaluate_bind h (((x.outer.bitCheckSome false).underRule FlashProve.Compiler.endRule).read (A.judge i) (x.onceBitCheck.shared π) [b.opening]) _) slot)
    refine ⟨same, fun Q bad => by_contra fun right => bad fun p mem => ?_⟩
    obtain ⟨listed, passed, read⟩ := each p mem
    have here : (bitCheck j).slot sent = slotOf proof.2.2 := (congrFun number_eq_old _).symm
    obtain ⟨_, ⟨⟩, _, ⟨⟩, w, found, rest⟩ := not_not.1 fun no => right ⟨p, listed, passed, _, (congrArg _ here).trans (read (slotOf proof.2.2)).1, no⟩
    obtain ⟨w, rfl⟩ := (weightsEquiv J.judge).surjective w
    refine ⟨w, (mem_weights J).2 found, fun told => ?_⟩
    obtain ⟨g, found', rest⟩ := rest _ (if_pos told)
    obtain ⟨g, rfl⟩ := (safeguardEquiv J.judge).surjective g
    exact ⟨g, (mem_safeguard J).2 found', fun yes at' => right_of_reading J.judge (rest ((), _) (Option.mem_map_of_mem ((), ·) ((read _).2 yes at')))⟩
  · let x := picked J
    by_cases suit : files.Suit J.iop; swap
    · have no (h) : reply h A (.published i J files) = {} := by
        simp only [reply]; erw [(framesOf J).published_eq h, decide_eq_false suit, Bool.false_and, Bool.and_false]
      exact .inl ⟨{}, fun h => ⟨no h, fun Q bad => bad (by rw [no h]; exact nofun)⟩⟩
    let sent : (bitCheck j).ClientFiles := .inr ((i, brought J), (fun g => bif g then files.safeguard.key.src else files.weights.key.src), files.src)
    refine .inr ⟨(codeOf blank, [], sent, []), fun seen => { passed := seen.1.any (·.2) }, fun h => ?_⟩
    have checks : ((bitCheck j).check (told A) [] [] sent).evaluate h = (reply h A (.published i J files)).passed := by
      refine (Src.evaluate_bind h x.onceTie _).trans ((Src.evaluate_bind ..).trans (congrArg₂ and (validateDigests_eq J h).symm ?_))
      refine (congrArg Option.isSome (Src.evaluate_endRuled ..)).trans (.symm (((framesOf J).published_eq h (A.judge i) files).trans ?_))
      erw [decide_eq_true suit]; rfl
    dsimp only; rw [variants_codeOf]
    refine ⟨congrArg (JointReply.mk _) ((Bool.or_false _).trans checks).symm, fun Q bad => ?_⟩
    obtain ⟨passed, bad⟩ := Classical.not_imp.1 bad
    refine ⟨[], .head _, checks.trans passed, .inr (i, x), rfl, ?_⟩
    rintro ⟨_, ⟨⟩, _, ⟨⟩, k⟩
    exact bad (by simp only [joint, extractors, Option.isSome_map]; exact k)

end Proofs.Policy

