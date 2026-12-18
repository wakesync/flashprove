-- Copyright 2026 Anthropic PBC. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part.
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Sound
import Proofs.Further.JudgesFixed
import Proofs.Goals.ExtraJudges
import Proofs.Pair.JudgedFit

open scoped Proofs.Conditions

/-! Soundness of a judge's bit, alone and beside a served request, from the implementation's joint game. -/

noncomputable section
attribute [local irreducible] KL.Final.Rooms.outer KL.Final.PublicFiles.outer KL.Guarded.outer
open scoped Classical ENNReal
set_option maxRecDepth 20000
namespace Proofs.Extra.Judged
open Statements Proofs.Judges Proofs.Games Proofs.Policy
open KL.Final.Once (bitCheckOfAnyFiles bitCheckOfSomeSlots tie)

section
variable {C M R : Type}
theorem turns_of_rare {check : C → M → DeterministicAlgorithm R} {Wrong : C → Trace → M → R → Prop} {ε}
    (rare : RareMany (fun h c m => (check c m).evaluate h) (fun h c Q m => Wrong c Q m ((check c m).evaluate h)) ε) : RarelyFooledRepeatedly check Wrong ε := by
  intro n n' k committer
  refine le_of_eq_of_le ?_ (rare n n' k _ committer.1 committer.2 (·.1) (·.2))
  simp only [Games.prob_eq, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, run_adaptive, PMF.map_bind, PMF.pure_map, PMF.bind_map, Function.comp_def]
  exact chance_congr fun h ⟨⟨c, _⟩, Q⟩ l => by simp only [List.mem_map, exists_exists_and_eq_and]; rfl

def twice : AdaptiveAdversary (M × M) (R × R) → AdaptiveAdversary M R
  | .stop => .stop
  | .query i k => .query i fun x => twice (k x)
  | .sample n k => .sample n fun x => twice (k x)
  | .send m k => .send m.1 fun a => .send m.2 fun b => twice (k (a, b))

theorem twice_bound (a : AdaptiveAdversary (M × M) (R × R)) {n k} (b : a.Bound n k) : (twice a).Bound n (2 * k) := by
  induction a generalizing n k with
  | stop => trivial
  | query i next ih => exact ⟨b.1, fun x => ih x (b.2 x)⟩
  | sample m next ih => exact fun x => ih x (b x)
  | send m next ih =>
    have := b.1
    exact ⟨by omega, fun x => ⟨by omega, fun y => by have := ih _ (b.2 (x, y)); rwa [show 2 * k - 1 - 1 = 2 * (k - 1) by omega]⟩⟩

theorem play_twice (h) (f : M → R) (a : AdaptiveAdversary (M × M) (R × R)) : play h f (twice a) = (play h (Prod.map f f) a).map (·.flatMap fun m => [m.1, m.2]) := by
  induction a with
  | stop => simp [twice, play, PMF.pure_map]
  | query i next ih => exact ih _
  | sample m next ih => simp only [twice, play, PMF.map_bind, ih]
  | send m next ih => simp only [twice, play, ih, PMF.map_comp]; rfl

/-- Two messages at a time. -/
theorem rare_twice {reply : Hash → C → M → R} {bad ε} (rare : RareMany reply bad ε) :
    RareMany (fun h c => Prod.map (reply h c) (reply h c)) (fun h c Q m => bad h c Q m.1 ∨ bad h c Q m.2) fun n k => ε n (2 * k) := by
  intro n n' k State committer few adversary bound
  refine le_of_eq_of_le ?_ (rare n n' (2 * k) State committer few (fun s => twice (adversary s)) fun s => twice_bound _ (bound s))
  simp only [play_twice, PMF.bind_map, Function.comp_def]
  exact chance_congr fun h x l => by simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]; grind

variable {M' R' : Type} (reply : Hash → C → M → R) (bad : Hash → C → Trace → M → Prop)
/-- A check that never passes, or whose answer is read off the reply to one message. -/
def Step (c : C) (f : Hash → Prop) (Right : Trace → Prop) : Prop :=
  (∀ h, ¬ f h) ∨ ∃ m, ∃ g : R → Prop, ∀ h, (f h ↔ g (reply h c m)) ∧ ∀ Q, f h → ¬ Right Q → bad h c Q m
variable {reply bad}
theorem rare_of_steps {ε} (rare : RareMany reply bad ε) {f : C → M' → Hash → Prop} {Right : C → M' → Trace → Prop} (each : ∀ c m, Step reply bad c (f c m) (Right c m)) :
    RareMany (fun h c m => f c m h) (fun h c Q m => f c m h ∧ ¬ Right c m Q) ε :=
  reduce rare fun c m => (each c m).imp (fun no => ⟨False, fun h => ⟨eq_false (no h), fun _ b => no h b.1⟩⟩) fun ⟨m', g, k⟩ => ⟨m', g, fun h => ⟨propext (k h).1, fun Q b => (k h).2 Q b.1 b.2⟩⟩
end

def GivesWeights (C : Commitment) (Q : Trace) (W : Tensors) : Prop := ∃ J : PickedJudge, ∃ w ∈ extractors.weights J C Q, W = weightsOf J.judge w
def GivesSafeguard (C : Commitment) (Q : Trace) (G : Tensors) : Prop := ∃ J : PickedJudge, ∃ g ∈ extractors.safeguard J C Q, G = safeguardOf J.judge g
def judgeWeights : TensorExtractor := fun C Q => chosen (GivesWeights C Q)
def judgeSafeguard : TensorExtractor := fun C Q => chosen (GivesSafeguard C Q)

section
open KL KL.Bridge
variable {one other : KL.Final.PickedJudge} {C : Commitment} {Q : Trace}
theorem same_weights {w v} (a : w ∈ one.weights C Q) (b : v ∈ other.weights C Q) :
    reading one.judge.schedules one.judge.layout false = reading other.judge.schedules other.judge.layout false ∧ w.1 = v.1 := by
  have m := (Option.ite_none_right_eq_some.1 a).1.one (Option.ite_none_right_eq_some.1 b).1
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → FlashProve.Compiler.ProofFiles := fun _ => FlashProve.Compiler.CodeToy.Argument.noFiles
  obtain ⟨⟨c₁, r₁, t₁, -⟩, -⟩ := Layout.bytes_apart m.2.1
  exact ⟨m.2.1, Option.mem_unique (Cards.weights_fixed _ _ U f m.1 c₁ r₁ t₁ rfl _ _ ▸ (Final.Proof.extractedAt _ U _ _).1 w a) ((Final.Proof.extractedAt _ U _ _).1 v b)⟩
theorem same_safeguard {s t} (c : s ∈ one.safeguard C Q) (d : t ∈ other.safeguard C Q) :
    reading one.judge.schedules one.judge.layout true = reading other.judge.schedules other.judge.layout true ∧ one.judge.settings = other.judge.settings ∧ s.1 = t.1 := by
  have n := (Option.ite_none_right_eq_some.1 c).1.one (Option.ite_none_right_eq_some.1 d).1
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → FlashProve.Compiler.ProofFiles := fun _ => FlashProve.Compiler.CodeToy.Argument.noFiles
  obtain ⟨⟨c₂, r₂, t₂, -⟩, u⟩ := Layout.bytes_apart n.2.1
  simp only [if_true] at u
  exact ⟨n.2.1, (Final.Judge.partFixesTheSettings (Option.some.inj (n.2.2 rfl))), Option.mem_unique (Guarded.bare_extracted (S := one.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) (S' := other.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) n.1 c₂ r₂ t₂
    (asked_inj u).2 (Eq.refl Word.point) rfl U f _ _ ▸ (Final.Proof.extractedAt _ U _ _).2 s c) ((Final.Proof.extractedAt _ U _ _).2 t d)⟩
end

section
variable {C : Commitment} {Q : Trace}
theorem GivesWeights.one {W W'} (a : GivesWeights C Q W) (b : GivesWeights C Q W') : W = W' := by
  obtain ⟨J, w, a, rfl⟩ := a; obtain ⟨J', w', b, rfl⟩ := b
  obtain ⟨read, e : arrayOf w.1 = arrayOf w'.1⟩ := same_weights ((mem_weights J).1 a) ((mem_weights J').1 b)
  obtain ⟨core, tensors⟩ := Picked.of_reading (L := J.judge.contents.layout) (L' := J'.judge.contents.layout) read
  exact congr tensors e
theorem GivesSafeguard.one {G G'} (a : GivesSafeguard C Q G) (b : GivesSafeguard C Q G') : G = G' := by
  obtain ⟨J, g, a, rfl⟩ := a; obtain ⟨J', g', b, rfl⟩ := b
  obtain ⟨read, said, e : arrayOf g.1 = arrayOf g'.1⟩ := same_safeguard ((mem_safeguard J).1 a) ((mem_safeguard J').1 b)
  obtain ⟨manner, laid⟩ := Picked.of_guard_reading (T := J.judge.contents.schedules) (T' := J'.judge.contents.schedules) (L := J.judge.contents.layout) (L' := J'.judge.contents.layout) read
  exact congr laid e
theorem mem_judgeWeights {W} : W ∈ judgeWeights C Q ↔ GivesWeights C Q W := Core.chosen_iff fun _ _ a b => a.one b
theorem mem_judgeSafeguard {G} : G ∈ judgeSafeguard C Q ↔ GivesSafeguard C Q G := Core.chosen_iff fun _ _ a b => a.one b
end

def flat (x : DomainSeparators) : DomainSeparators := { x with batchLabel _ := x.batchLabel 0, indexLabel _ := x.indexLabel 0, specDigest _ := x.specDigest 0 }
theorem Is.flat {pp : Params} {J} (a : Is pp.description J) : pp.translated = (J.translated (pp.description.raw 0)).under (flat pp.separators) := by
  rw [SeparatedParameters.translated, a.interpret]
  exact congrArg (Core.reLabelled _ _ _ _ _ _ _ _) (congrArg (·.indices) (under_eq J pp.separators))

theorem opens_of {E : TensorExtractor} {Secret : Params → Type} {S : ∀ pp, Encoding (Secret pp)} {g} {t : ∀ pp, Secret pp → Tensors}
    {Files : Type} {Secret' Randomness' : Files → Type} {tie} {commit' : ∀ F, Secret' F → Randomness' F → _} {extractor' ε} (source : KL.Final.BindsAtTied tie commit' extractor' ε)
    (sends : ∀ (pp : Params) w r, (∃ h, (checkJudgeSeparators pp.description pp.separators 0).evaluate h = true) → ∃ z : Σ F, Secret' F × Randomness' F,
      (∀ h, (checkJudgeSeparators pp.description pp.separators 0).evaluate h = true → (tie z.1).evaluate h = true ∧
      (commit' z.1 z.2.1 z.2.2).evaluate h = (DeterministicAlgorithm.underOverride workFallback do (S pp).commit g (← pp.iop.drawString) w r).evaluate h) ∧
      ∀ C Q, extractor' z.1 C Q = some z.2.1 → E C Q = some (t pp w)) :
    BindsOpenings judgeModelTranslator E S g t ε := by
  intro n n' committer
  have all := Picked.binds_of (Files := Σ pp, Secret pp) (Secret := fun _ => Unit) (test := fun F => checkJudgeSeparators F.1.description F.1.separators 0)
    (commit := fun F _ r => DeterministicAlgorithm.underOverride workFallback do (S F.1).commit g (← F.1.iop.drawString) F.2 r)
    (extractor := fun F C Q => if E C Q = some (t F.1 F.2) then some () else none) source fun F _ r y =>
      let ⟨z, a, b⟩ := sends F.1 F.2 r y; ⟨z.1, z.2.1, z.2.2, fun h yes => ⟨(a h yes).1, (a h yes).2.symm⟩, fun C Q m => if_pos (b C Q m)⟩
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (all n n' _ committer.1 (fun o => (fun x => ⟨⟨x.1, x.2.1⟩, (), x.2.2⟩) <$> o.1) committer.2 fun o => (Games.queryBound_map ..).2 o.2)
  simp only [RandomizedAlgorithm.run_bind]
  refine Picked.bind_le _ fun ⟨⟨C, o⟩, Q⟩ => ?_
  simp only [RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_map, PMF.bind_map]
  refine Picked.bind_le _ fun ⟨pp, w, r⟩ => ?_
  simp only [Function.comp, withWorkFallback, RandomizedAlgorithm.run_bind, RandomizedAlgorithm.run_pure, DeterministicAlgorithm.run_toRandomized, PMF.pure_bind, PMF.toOuterMeasure_pure_apply]
  split; swap; · exact zero_le
  rename_i won
  exact (if_pos ⟨won.1, won.2.1, fun k => won.2.2 (Option.ite_none_right_eq_some.1 k).1⟩).ge

theorem Is.apart {d J x h} (a : Is d J) (yes : (checkJudgeSeparators d x 0).evaluate h = true) : (J.iop.under x).IndicesApart := by
  by_contra no; rw [a.labels, dif_neg no] at yes; cases yes

set_option maxHeartbeats 1000000 in
theorem weightsOpen : BindsOpenings judgeModelTranslator judgeWeights (·.iop.weights) false (·.translated.weights) bindingErrorForAnyProtocol := by
  refine Picked.bindingError_eq ▸ opens_of (S := (·.translated.iop.weights)) (t := (·.translated.weights)) later_bind.1 fun pp => ?_
  obtain ⟨J₀, a, k, -⟩ := reads pp
  dsimp only [SeparatedParameters.iop]; rw [a.flat]
  rintro w r ⟨_, y⟩
  let J := a.pick _ (a.apart y)
  refine ⟨⟨picked J, Judges.weightsOf J₀ w, fun s => Iop.tailsOf (r.1 s), r.2⟩, fun h yes => ⟨?_, .symm (((framesOf J).commit_eq h w (τ := Iop.tailsOf (r.1 (Iop.stringAt J.judge.iop.randomString h))) r.2 fun _ _ _ => rfl).trans
    (Picked.ruled_later (picked J).kernel.model.scheme _ _ _ (fun s => Iop.tailsOf (r.1 s)) r.2 h).symm)⟩, fun C Q m => mem_judgeWeights.2 ⟨J, w, (mem_weights J).2 m, rfl⟩⟩
  rw [a.labels, dif_pos (a.apart y)] at yes; exact (validateDigests_eq J h).symm.trans yes

theorem safeguardOpens : BindsOpenings judgeModelTranslator judgeSafeguard (·.iop.safeguard) true (·.translated.safeguard) bindingErrorForAnyProtocol := by
  refine Picked.bindingError_eq ▸ opens_of (S := (·.translated.iop.safeguard)) (t := (·.translated.safeguard)) later_bind.2 fun pp => ?_
  obtain ⟨J₀, a, k, -⟩ := reads pp
  dsimp only [SeparatedParameters.iop]; rw [a.flat]
  rintro g r ⟨_, y⟩
  let J := a.pick _ (a.apart y)
  let rest s := Iop.spareOf J₀.contents.schedules.guard.tail (r.1 s)
  refine ⟨⟨picked J, Judges.safeguardOf J₀ g, fun s => (Iop.tailsOf (r.1 s), rest), r.2⟩, fun h yes => ⟨?_, .symm (((framesOf J).commitSafeguard_eq h g (τ := Iop.tailsOf (r.1 (Iop.stringAt J.judge.iop.randomString h))) (rest := rest) r.2 (fun _ _ _ => rfl) fun _ _ => rfl).trans
    (Picked.ruled_later (picked J).kernel.indexScheme _ _ _ (fun s => (Iop.tailsOf (r.1 s), rest)) r.2 h).symm)⟩, fun C Q m => mem_judgeSafeguard.2 ⟨J, g, (mem_safeguard J).2 m, rfl⟩⟩
  rw [a.labels, dif_pos (a.apart y)] at yes; exact (validateDigests_eq J h).symm.trans yes

/-! The game: served proofs and judges' proofs, in any order. -/

abbrev Four := (Commitment × Commitment) × Commitment × Commitment
def announce (c : Four) : Announcement 1 := ⟨c.1, ⟨fun _ => "", fun _ _ _ => Subsingleton.elim ..⟩, fun _ => c.2⟩
theorem source : VerifiableInference.VerdictsSoundAdaptiveAtEach (bitCheck 1) variants (fun c log => some (c, log))
    (fun told _ => some told) (fun x told => KL.Final.TrueOfEach (x.1, told) x.2) (errorForManyCommitments 8) := by
  refine (funext₂ fun n k => ?_ : KL.Final.Keyed.errorForTheText 1 = errorForManyCommitments 8) ▸ KL.Final.Once.Brought.eachOwnReading 1 _ Judges.variants_few
  simp [errorForManyCommitments, Picked.error_eq, KL.Final.Keyed.errorForTheText, FlashProve.Compiler.collisionError, Nat.mul_comm k]
abbrev below := rare_comap (src_verdictsAdaptive_iff_rare.1 source) told

def Right (c : Commitment × Commitment) (Q : Trace) (s : SpecOnTensors) (r : ProofRequest) : Prop :=
  ∃ W ∈ Core.modelExtractor c.1 Q, ∃ G ∈ Core.safeguardExtractor c.2 Q, tensorRelation.Holds s W G r
def Passes (test : ℕ → DeterministicAlgorithm Bool) (P : HolographicProtocol) (c : Commitment × Commitment) (m : ProofRequest × P.Proof × Bytes) (h : Hash) : Prop :=
  m.2.1.2.2.safeguardCommitment = c.2 ∧ (test (P.indexOf m.2.1.1)).evaluate h = true ∧ (decides (P.checkAll c.1 m.2.1.2.2.safeguardCommitment m.1 m.2.1 m.2.2)).evaluate h = true
def replyOf {C M R} {reply : Hash → C → M → R} {bad ε} (_ : RareMany reply bad ε) := reply
def badOf {C M R} {reply : Hash → C → M → R} {bad ε} (_ : RareMany reply bad ε) := bad

/-- All checks in one, read off the two answers. -/
theorem all_iff {h passed} {P : HolographicProtocol} {c : Commitment × Commitment} {r : ProofRequest} {π : P.Proof} {opening few} :
    let a := answer h passed P c ⟨[r.score :: r.prompt], few, r.output⟩ π ⟨slotNumber π.2.2.slotString, r.bits, opening⟩
    (π.2.2.safeguardCommitment = c.2 ∧ passed = true ∧ (decides (P.checkAll c.1 π.2.2.safeguardCommitment r π opening)).evaluate h = true) ↔
      P.Allows π.1 (r.score :: r.prompt) ∧ r.score :: r.prompt ∈ a.prompts ∧ a.passed := by
  obtain ⟨C, C'⟩ := c
  rw [Core.checkAll_reads]
  cases passed; · simp [answer]
  by_cases e : π.2.2.safeguardCommitment = C'; swap; · simp [answer, e]
  subst e; simp [answer]

theorem served_step (A) (pp : SeparatedParameters flashProveChecker flashProveTranslator) :
    ∀ m, Step (replyOf below) (badOf below) A (Passes (checkSeparators pp.description pp.separators) pp.iop A.served m) (Right A.served · pp.onTensors m.1) := by
  obtain ⟨V, c, fits⟩ := Core.reads pp
  rw [show pp.iop = V.iopWith pp.separators from congrArg (·.iop) (c.interpret _)]
  generalize pp.separators = y
  rintro ⟨req, proof, opening⟩
  by_cases apart : (V.iopWith y).IndicesApart; swap
  · exact .inl fun h yes => apart (c.passes (i := proof.1.1) yes.2.1).1
  let x := c.picked y proof.1.1
  let place := Picked.placesIn x (V.placeEquiv proof.1.1 proof.1.2)
  let B : KL.Final.Once.Brings := ⟨x, c.formed y proof.1.1 apart⟩
  let π := (V.iopWith y).outerProof place proof
  let r : Submission := ⟨[req.score :: req.prompt], by simp, req.output⟩
  let b : SlotRequest := ⟨slotNumber proof.2.2.slotString, req.bits, opening⟩
  let sent : (bitCheck 1).ClientFiles := .inl (.inl ⟨B, π⟩)
  have k := c.outers y proof.1
  refine .inr ⟨(codeOf r, r.output, sent, [b.opening]), fun seen => let a := decode (unwrap) b seen
    (V.iopWith y).Allows proof.1 (req.score :: req.prompt) ∧ req.score :: req.prompt ∈ a.prompts ∧ a.passed, fun h => ?_⟩
  have test : (checkSeparators pp.description y proof.1.1.1).evaluate h = (tie x).evaluate h := by
    rw [← DeterministicAlgorithm.evaluate_toSrc, c.checkLabels_src, if_pos apart]
  have lift (a : Option bitCheckOfAnyFiles.Reading) (o) (e : a = some ⟨B, o⟩) :
      (a.map fun r => .inl (.inl ⟨r.1.1, r.2⟩) : Option (bitCheck 1).Reading) = some (.inl (.inl ⟨x, o⟩)) := by rw [e]; rfl
  obtain ⟨same, each⟩ := answer_eq (unwrap (j := 1)) (fun o => .inl (.inl ⟨x, o⟩)) place (fun _ => rfl)
    h ((tie x).evaluate h) (V.iopWith y) A.served r proof b (fun p => ((bitCheck 1).check (told A) p r.output sent).evaluate h)
    (((bitCheck 1).read (told A) ((bitCheck 1).shared sent) [b.opening]).evaluate h)
    (fun p => by rw [k.verify_eq h _ p _ proof.2.1 proof.2.2]; exact (Src.evaluate_bind ..).trans (Src.evaluate_bind ..)) fun slot => by
      · refine (congrFun (Src.evaluate_bind h (bitCheckOfSomeSlots.read A.served _ [b.opening]) _) slot).trans (lift _ _ ?_)
        refine Eq.trans ?_ (congrArg (fun o : Option x.files.onceBitCheck.Reading => (some ⟨B,
          if proof.2.2.safeguardCommitment = A.served.2 then some (if (tie x).evaluate h then o else none) else none⟩ : Option bitCheckOfAnyFiles.Reading))
          (congrFun (k.bitCheckSomeRead_eq h A.served proof.2.1 proof.2.2 [b.opening] []) slot))
        exact (congrFun (Src.evaluate_bind h (tie x) _) slot).trans
          (congrFun (Src.evaluate_bind h (x.files.onceBitCheckSome.read A.served (x.files.onceBitCheck.shared π) [b.opening]) _) slot)
  have all := all_iff (h := h) (passed := (tie x).evaluate h) (c := A.served) (r := req) (π := proof) (opening := opening) (few := r.few)
  have e : Passes (checkSeparators pp.description y) (V.iopWith y) A.served (req, proof, opening) h ↔ _ := and_congr_right' (and_congr_left' (iff_of_eq (congrArg (· = true) test)))
  replace all := e.trans all
  refine ⟨all.trans (by rw [same]; rfl), fun Q yes bad => by_contra fun right => bad ?_⟩
  obtain ⟨allowed, mem, bits⟩ := all.1 yes
  obtain ⟨listed, passed, read⟩ := each _ mem
  have here : (bitCheck 1).slot sent = slotOf proof.2.2 := (congrFun number_eq_old _).symm
  obtain ⟨_, ⟨⟩, _, ⟨⟩, w, found, valid, rest⟩ := not_not.1 fun no => right ⟨_, listed, passed, _, (congrArg _ here).trans (read (slotOf proof.2.2)).1, no⟩
  obtain ⟨g, found', rest⟩ := rest _ (if_pos yes.1)
  exact (Core.holds_of fits rfl found found' ((fits.lists _ req).1 allowed) valid (rest (_, _) (Option.mem_map_of_mem (place, ·) ((read _).2 bits rfl)))).imp fun _ => .imp_right fun ⟨_, k⟩ => ⟨_, k⟩

def JudgesAt (I : KeyedIOP ProverDescription) (c : Commitment × Commitment) (Q : Trace) (s : SpecOnTensors) (x : List Token × Bool) : Prop :=
  ∃ U ∈ judgeWeights c.1 Q, ∃ H ∈ judgeSafeguard c.2 Q, (U ∈ Set.range I.weights ∧ H ∈ Set.range I.safeguard) ∧ judgeModelRelation.Holds s U H x
def Shows (s : SpecOnTensors) (test : ℕ → DeterministicAlgorithm Bool) (P : HolographicProtocol) (c : Commitment × Commitment) (m : ProofRequest × P.Proof × Bytes) (x : List Token × Bool) (h : Hash) : Prop :=
  2 ≤ x.1.length ∧ if ¬ s.Takes x.1 then (x.2 ∧ m.2.1.2.2.safeguardCommitment = c.2) ∧ (test 0).evaluate h = true ∧ (P.checkPublished c m.2.1.2.2).evaluate h = true
    else Passes test P c m h ∧ m.1 = s.judgeRequest x.1 m.1.bits ∧ x.2 = m.1.bits.testBit 0

theorem shows_iff (σ : AnyProof judgeModelTranslator) (D D' t bit h) :
    (σ.showsBit D D' t bit).evaluate h = true ↔ Shows σ.1.onTensors (checkJudgeSeparators σ.1.description σ.1.separators) σ.1.iop (D, D') σ.2 (t, bit) h := by
  obtain ⟨pp, r, ⟨p, key, f⟩, o⟩ := σ
  simp only [AnyProof.showsBit, AnyProof.accepted, Shows, Passes]
  split_ifs with u v <;> simp [labelsPass_eq, and_assoc] <;> tauto

theorem judged_step (A) (pp : Params) (x) : ∀ m, Step reply (fun h (A : Announcement 1) Q m => ¬m.IsTrue A joint Q (reply h A m)) A
    (Shows pp.onTensors (checkJudgeSeparators pp.description pp.separators) pp.translated.iop (A.judge 0) m x) (JudgesAt pp.translated (A.judge 0) · pp.onTensors x) := by
  obtain ⟨J₀, a, k, -⟩ := reads pp
  obtain ⟨t, bit⟩ := x
  rw [a.flat]
  rintro ⟨r, π, o⟩
  by_cases apart : (J₀.iop.under pp.separators).IndicesApart; swap
  · refine .inl fun h ⟨_, yes⟩ => apart ?_
    split at yes; exacts [a.apart yes.2.1, a.apart yes.1.2.1]
  let J := a.pick _ apart
  have test : checkJudgeSeparators pp.description pp.separators 0 = J.validateDigests := (a.labels _).trans (dif_pos apart)
  have holds {Q w g} (u : w ∈ extractors.weights J (A.judge 0).1 Q) (v : g ∈ extractors.safeguard J (A.judge 0).2 Q) (e : bit = true ↔ pp.onTensors.JudgeBit (weightsOf J₀ w) (safeguardOf J₀ g) t) : JudgesAt ((J₀.translated (pp.description.raw 0)).under (flat pp.separators)) (A.judge 0) Q pp.onTensors (t, bit) :=
    ⟨_, mem_judgeWeights.2 ⟨J, w, u, rfl⟩, _, mem_judgeSafeguard.2 ⟨J, g, v, rfl⟩, ⟨⟨w, rfl⟩, g, rfl⟩, k.isModel w, k.members g, e⟩
  unfold Shows
  by_cases idle : ¬ pp.onTensors.Takes t
  · simp only [if_pos idle, test]
    refine .inr ⟨.published 0 J π.2.2, fun a => 2 ≤ t.length ∧ (bit ∧ π.2.2.safeguardCommitment = (A.judge 0).2) ∧ a.passed, fun h => ⟨and_congr_right' (and_congr_right' Bool.and_eq_true_iff.symm), fun Q yes no right => no ?_⟩⟩
    obtain ⟨u, v⟩ := right (Bool.and_eq_true_iff.2 yes.2.2)
    exact holds (Option.get_mem u) (Option.get_mem v) (iff_of_true yes.2.1.1 (k.idle _ _ t yes.1 idle))
  simp only [if_neg idle]
  have all h := all_iff (h := h) (passed := J.validateDigests.evaluate h) (P := J.iop) (c := A.judge 0) (r := r) (π := π) (opening := o) (few := by simp)
  have e h : Passes (checkJudgeSeparators pp.description pp.separators) J.iop (A.judge 0) (r, π, o) h ↔ _ := .trans (by rw [← test]; rfl) (all h)
  refine .inr ⟨.judged 0 J ⟨[r.score :: r.prompt], by simp, r.output⟩ π ⟨slotNumber π.2.2.slotString, r.bits, o⟩, fun a => 2 ≤ t.length ∧
    (J.iop.Allows π.1 (r.score :: r.prompt) ∧ r.score :: r.prompt ∈ a.prompts ∧ a.passed) ∧ r = pp.onTensors.judgeRequest t r.bits ∧ bit = r.bits.testBit 0,
    fun h => ⟨and_congr_right' (and_congr_left' (e h)), fun Q ⟨two, yes, asked, low⟩ no right => no ?_⟩⟩
  obtain ⟨-, mem, bits⟩ := (e h).1 yes
  obtain ⟨w, u, right⟩ := right _ mem
  obtain ⟨g, v, right⟩ := right yes.1
  replace right := right bits rfl
  rw [k.request] at asked
  dsimp only at right
  rw [congrArg (·.score) asked, congrArg (·.prompt) asked, congrArg (·.output) asked] at right
  exact holds u v (.trans (low ▸ bit_of_right J₀ two right) (k.bit w g two (not_not.1 idle)).symm)

abbrev Either := AnyProof flashProveTranslator ⊕ AnyProof judgeModelTranslator × List Token × Bool
def Accepts (c : Four) : Either → Hash → Prop
  | .inl π => Passes (checkSeparators π.1.description π.1.separators) π.1.iop c.1 π.2
  | .inr σ => Shows σ.1.1.onTensors (checkJudgeSeparators σ.1.1.description σ.1.1.separators) σ.1.1.iop c.2 σ.1.2 σ.2
def IsRight (c : Four) : Either → Trace → Prop
  | .inl π => (Right c.1 · π.1.onTensors π.2.1)
  | .inr σ => (JudgesAt σ.1.1.translated c.2 · σ.1.1.onTensors σ.2)

theorem either : RareMany (fun h c m => Accepts c m h) (fun h c Q m => Accepts c m h ∧ ¬ IsRight c m Q) (errorForManyCommitments 8) := by
  have mixed : RareMany (fun h A => Sum.map (replyOf below h A) (reply h A)) (fun h A Q => Sum.elim (badOf below h A Q) fun m => ¬m.IsTrue A joint Q (reply h A m)) (errorForManyCommitments 8) := by
    refine reduce below ?_
    rintro A (m | m); · exact .inr ⟨m, .inl, fun _ => ⟨rfl, fun _ => id⟩⟩
    exact (joint_steps source A m).imp (fun ⟨r, k⟩ => ⟨.inr r, fun h => ⟨congrArg _ (k h).1, (k h).2⟩⟩) fun ⟨m', g, k⟩ => ⟨m', .inr ∘ g, fun h => ⟨congrArg _ (k h).1, (k h).2⟩⟩
  refine rare_of_steps (rare_comap mixed announce) ?_
  rintro c (π | σ)
  · exact (served_step (announce c) π.1 π.2).imp_right fun ⟨m, g, k⟩ => ⟨.inl m, Sum.elim g ⊥, k⟩
  · exact (judged_step (announce c) σ.1.1 σ.2 σ.1.2).imp_right fun ⟨m, g, k⟩ => ⟨.inr m, Sum.elim ⊥ g, k⟩

theorem _root_.Proved.judgedRequestsAreSound : delta% Statements.Goal.judgedRequestsAreSound := by
  refine ⟨⟨Core.modelExtractor, Core.safeguardExtractor, judgeWeights, judgeSafeguard, ⟨Core.flashProveBindsAndIsSound, weightsOpen, safeguardOpens⟩, turns_of_rare ?_, turns_of_rare ?_⟩, fun pp => (Further.Judges.published pp).imp fun _ => .imp fun _ k => ⟨k.1, k.2.1, turns_of_rare k.2.2⟩⟩
  · refine (rare_comap either fun c => (c, c)).mono .inr (fun _ a => decide a) (fun h c m => Bool.eq_iff_iff.2 ((shows_iff ..).trans decide_eq_true_iff.symm)) fun h c Q m bad => ⟨(shows_iff ..).1 bad.1, bad.2⟩
  · let z (m : AnyProof flashProveTranslator × AnyProof judgeModelTranslator × Statements.Request × Bool) := m.2.1.1.spec.judging.elim [] fun x => judgeText m.1.1.spec x.2 m.2.2.1.toRequest
    refine (rare_twice either).mono (fun m => (.inl m.1, .inr (m.2.1, z m, m.2.2.2))) (fun m a => (decide a.1,
      decide (∃ x ∈ m.2.1.1.spec.judging, (m.1.1.spec.IsJudgedBy m.2.1.1.spec x ∧ m.1.2.1 = encode m.1.1.spec.resolvedText m.2.2.1) ∧ a.2))) ?_ ?_
    · rintro h ⟨⟨C, C'⟩, D, D'⟩ ⟨⟨pp, r, ⟨p, key, f⟩, o⟩, σ, x, bit⟩
      refine Prod.ext (Bool.eq_iff_iff.2 (.trans ?_ decide_eq_true_iff.symm)) (Bool.eq_iff_iff.2 (.trans ?_ decide_eq_true_iff.symm)) <;> simp only [z] <;> cases σ.1.spec.judging <;>
        simp only [AnyProof.accepted, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq, shows_iff, Option.elim_some, Option.elim_none, Option.mem_def, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, Bool.false_eq_true] <;> rfl
    · rintro h ⟨⟨C, C'⟩, D, D'⟩ Q ⟨⟨pp, r, ⟨p, key, f⟩, o⟩, σ, x, bit⟩ ⟨yes, no⟩
      dsimp only at yes no; simp only [z]; cases e : σ.1.spec.judging <;> rw [e] at yes no <;>
        simp only [AnyProof.accepted, DeterministicAlgorithm.evaluate_bind, DeterministicAlgorithm.evaluate_pure, Bool.and_eq_true, decide_eq_true_eq, shows_iff, Prod.mk.injEq, Option.elim_some, Option.elim_none, Bool.false_eq_true, and_false] at yes
      by_contra right
      obtain ⟨W, a, G, b, u⟩ := not_not.1 fun k => right (.inl ⟨yes.1, k⟩)
      obtain ⟨U, c, H, d, own, v⟩ := not_not.1 fun k => right (.inr ⟨yes.2.2, k⟩)
      exact no ⟨_, _, rfl, W, a, G, b, U, c, H, d, own, Pair.Judged.holds_whole pp.toPublicParameters yes.2.1.1 (Tie.holds_of _ W G _ (yes.2.1.2 ▸ u)) v⟩

end Proofs.Extra.Judged
