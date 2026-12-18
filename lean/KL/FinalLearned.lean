-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalLearned.lean: definitions and steps for the lists of what is learned. -/
import KL.FinalExit
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open StatementLanguage (Learned Statement Policy)
open scoped ENNReal
noncomputable section
inductive Told (Places : Type) | nothing | requests (_ : List ClientRequest) | scores (_ : List (Option ℕ)) | numbers (_ : List ℕ) | places (_ : Places) | bits (_ : List (List Bool))
/-- What a word tells of these verdicts. -/
def Told.ofVerdicts {Places} (further : Option (Says.Further × String)) (verdicts : List ℕ) (word : Learned) : Told Places := match word, further with
  | .bits, none => .numbers verdicts
  | .bits, some (settings, _) => .bits (verdicts.map fun verdict => settings.all.map (verdict.testBit <| settings.place ·.1))
  | .bitsOf names, some (settings, _) => .bits (verdicts.map fun verdict => names.map fun name => (Policy.named settings.flags name).holds (verdict.testBit <| settings.place ·))
  | .policyBit, some (settings, _) => .bits (verdicts.map fun verdict => settings.policy.toList.map (·.holds (verdict.testBit <| settings.place ·)))
  | _, _ => .nothing
variable {setup : Setup} (provider : Provider setup) (safeguard : setup.Safeguard) (weights : setup.Weights)
def Provider.wholeVerdicts (batch : VerifiableInference.Batch setup.Places) : List ℕ :=
  let texts := batch.members.map fun member => ((provider.score weights member.1).getD 0 :: member.1.prompt, member.1.output)
  (List.range setup.schedules.slots).map (setup.wholeVerdict batch.mode weights safeguard texts)
/-- **What a word tells of a batch.** The order in a batch is the requests' numbers, and the length classes are the places. The bound on batches is the run's. Own bits tell nothing here, where no report is handed to a client. -/
def Provider.told (batch : VerifiableInference.Batch setup.Places) (word : Learned) : Told setup.Places := let verdicts := provider.wholeVerdicts safeguard weights batch
  match word with
  | .ownRequests => .requests batch.corrupted | .ownScores => .scores (provider.scores weights batch) | .orderInBatch => .numbers (Provider.numbers batch)
  | .otherLengthClasses => .places batch.mode
  | word => .ofVerdicts setup.further verdicts word
/-- Runs with one adversary and one number of batches look alike if their batches tell the same. -/
def AlikeWhere {I : Interface} {Leaked : Type} (service service' : Service I) (told told' : VerifiableInference.Batch I.Mode → Leaked) (limits : Limits I.Mode) (error : ℝ≥0∞) : Prop :=
  ∀ run run' : Run I limits, run.adversary = run'.adversary → run.batchCount = run'.batchCount → (∀ view, (run.scheduler view).map told = (run'.scheduler view).map told') →
    statisticalDistance (Prob (service.world.experiment run.scheduler run.adversary run.batchCount)) (Prob (service'.world.experiment run'.scheduler run'.adversary run'.batchCount)) ≤ error
theorem Proof.alikeWhere {I : Interface} {A B : Type} {s s' : Service I} {f f' : _ → PMF A} {g g' : _ → B} {l e} (h : LookAlike s s' f f' l e)
    (k : ∀ b b', g b = g' b' → (b.mode, b.corrupted, f b) = (b'.mode, b'.corrupted, f' b')) : AlikeWhere s s' g g' l e := fun r r' a c d => h r r' a c fun v => by
  have := d v; revert this; cases r.scheduler v <;> cases r'.scheduler v <;> simp only [Option.map, Option.some.injEq, reduceCtorEq, imp_self]; exact k _ _
theorem Proof.lists {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) : ∃ S : Statement, (text = Says.printed S ∧ Says.Legible S) ∧ (Says.stated setup.schedules setup.layout "").clientLearns ⊆ S.clientLearns ∧
    match setup.further with | none => .bits ∈ S.bitsShown | some (X, _) => ∃ rest names, (names = X.shown ++ [X.last] ∧ ∀ x ∈ X.all.map (·.1), Policy.named X.flags x = .bit x) ∧ S.bitsShown = (if X.shown = X.names.map (·.1) then .bits else .bitsOf names) :: X.policy.toList.map (fun _ => .policyBit) ++ rest := by
  rw [Says.stated_learns]; have r := read.stated; split_ifs at r with y
  · rw [r]; exact (of_decide_eq_true y).2.elim (fun a => have a := (of_decide_eq_true a).1; ⟨_, ⟨a.1, a.2.1.1⟩, List.subset_append_left .., .head _⟩) fun a => have a := of_decide_eq_true (Bool.and_eq_true_iff.1 a).1; ⟨_, ⟨a.1, a.2.1.1⟩, List.subset_append_left .., .head _⟩
  obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨⟨⟩, -, -, b⟩ := Entry.further_some (r.2.symm.trans e); rw [e]
  have k := And.intro (rfl (a := X.shown ++ [X.last])) (Says.Further.takes_outer b).2.2
  unfold Says.Further.takes at b; split_ifs at b <;> replace b := of_decide_eq_true b <;> exact ⟨_, ⟨b.1.1, b.1.2.1.1⟩, List.subset_append_left .., _, _, k, rfl⟩
theorem Proof.sameBits {K : Says.Telling} {f : ℕ → String → Bool} {l l' : List ℕ} (p : let g v := K.shown.map (Policy.named K.flags · |>.holds (f v)) ++ [f v K.last]; l.map g = l'.map g)
    (q : ∀ P ∈ K.policy, l.map (fun v => K.policy.toList.map (·.holds (f v))) = l'.map fun v => K.policy.toList.map (·.holds (f v))) : l.map (fun v => Says.number (K.bits (f v))) = l'.map fun v => Says.number (K.bits (f v)) := by
  have n : l.length = l'.length := by simpa using congrArg List.length p
  refine List.ext_getElem (by simpa) fun i a b => ?_; rw [List.length_map] at a b
  have at' {f : ℕ → List Bool} (e : l.map f = l'.map f) : f l[i] = f l'[i] := by simpa [a, b] using congrArg (·[i]?) e
  have := List.append_inj' (at' p) rfl
  simp only [List.getElem_map, Says.Telling.bits, this.1, List.singleton_inj.1 this.2]
  rcases K.policy.eq_none_or_eq_some with y | ⟨_, y⟩; exacts [by simp only [y, Option.toList, List.map], by rw [at' (q _ y)]]
theorem Proof.sameShown {P} {l l' : List ℕ} {S : Statement} (u : match setup.further with | none => .bits ∈ S.bitsShown | some (X, _) => ∃ rest names, (names = X.shown ++ [X.last] ∧ ∀ x ∈ X.all.map (·.1), Policy.named X.flags x = .bit x) ∧ S.bitsShown = (if X.shown = X.names.map (·.1) then .bits else .bitsOf names) :: X.policy.toList.map (fun _ => .policyBit) ++ rest)
    (h : ∀ x ∈ S.bitsShown, x matches .bits | .bitsOf _ | .policyBit → Told.ofVerdicts (Places := P) setup.further l x = .ofVerdicts setup.further l' x) : l.map setup.shown = l'.map setup.shown := by
  unfold PublicFiles.shown; rcases e : setup.further with _ | ⟨X, _⟩ <;> rw [e] at u
  · have := h _ u rfl; simp only [Told.ofVerdicts, e, Told.numbers.injEq] at this; rw [this]
  obtain ⟨_, _, ⟨z, own⟩, u⟩ := u; rw [u] at h; have p := h _ (.head _) (by by_cases y : X.shown = X.names.map (·.1) <;> simp [y]); have q (P) (m : P ∈ X.policy) := h .policyBit (.tail _ (List.mem_append_left _ (by simp [Option.mem_def.1 m]))) rfl
  simp only [Told.ofVerdicts, e, Told.bits.injEq] at q
  replace p : let g (v : ℕ) := X.shown.map (Policy.named X.flags · |>.holds (v.testBit <| X.place ·)) ++ [v.testBit (X.place X.last)]; l.map g = l'.map g := by
    rw [Says.Further.all, List.map_append, List.forall_mem_append] at own
    by_cases y : X.shown = X.names.map (·.1) <;> simp only [y, if_true, if_false, Told.ofVerdicts, e, Told.bits.injEq, z] at p
    · simp only [y, fun f : String → Bool => List.map_congr_left (g := f) fun x m => congrArg (Policy.holds f) (own.1 x m)]; simpa only [Says.Further.all, Function.comp_def, List.map_append, List.map_map, List.map] using p
    · simpa only [List.map_append, List.map, own.2 _ (.head _), Policy.holds] using p
  exact Proof.sameBits (f := fun v x => v.testBit (X.place x)) p q
theorem Proof.shown_eq (b) : provider.shownVerdicts safeguard weights b.mode b.members = ((provider.wholeVerdicts safeguard weights b).map setup.shown).mapIdx fun slot v => if setup.classifier.isSome ∧ setup.schedules.slots / 2 ≤ slot then 0 else v :=
  List.ext_getElem (by simp [Provider.shownVerdicts, Provider.wholeVerdicts]) fun _ _ _ => by simp [Provider.shownVerdicts, Provider.wholeVerdicts, PublicFiles.shownAt]
theorem Proof.onePlace {files : PublicFiles} (h : files.shared → files.schedules.spans = 0) (a b : files.Places) : a = b := by
  obtain ⟨_, _, _ | _⟩ := files; · exact Subsingleton.elim (α := Unit) a b
  exact Subtype.ext ((ByteArray.size_eq_zero_iff.1 (a.2.1.trans (if_pos (h rfl)))).trans (ByteArray.size_eq_zero_iff.1 (b.2.1.trans (if_pos (h rfl)))).symm)
end
end KL.Final
