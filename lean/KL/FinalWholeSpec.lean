-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalWholeSpec.lean: the relation of a spec with judges, in the game where all files are brought. Digests inside texts are BLAKE2b's. -/
import KL.FinalRequestPolicy
import KL.FinalJudgeSpec
import KL.FinalSpecAlone
import KL.ReadTop
noncomputable section
namespace KL.Dsl
open KL.Spec (Tensors)
variable (spec : Spec) (named : String → Spec)
/-- Each Judge's model is the block with its digest, with files put in. -/
def Spec.Names : Prop := ∀ x ∈ spec.judges, ∃ y : Inputs, y.spec.modelDigest.toOption.map hexOf = some x.2.model ∧ y.spec.judging = some x ∧ y.spec.proves = none ∧ (y.given = none ∧ y.filed) ∧ named x.2.model = y.read
/-- The judges' models, prompts and questions are read from these secrets, which go by name. -/
def Spec.Reads (secret : String → Option (Tensors × Eval.JudgeModelValues)) (X : Eval.JudgeModels) : Prop :=
  List.Forall₂ (fun x y => ∃ z ∈ secret x.1, y.1 ∈ (named x.2.model).opened z.1 ∧ y.2 = z.2) spec.judges X
end KL.Dsl
open KL in
/-- The tie gives the model in the weights. -/
theorem KL.Final.Judge.opens (judge : KL.Final.Judge) (weights : judge.Weights) {x : KL.Dsl.Inputs} (tie : x.Judges judge.schedules judge.layout judge.statement) :
    ∃ model ∈ x.read.opened (judge.tensors weights), judge.Opens weights x.read model := by
  obtain ⟨Z, z, -, first, -, terms⟩ := Proof.ten judge weights; obtain ⟨-, su, ⟨-, -, -, rows⟩, -⟩ := of_decide_eq_true (Says.Judging.parts judge.accepted).2.1
  obtain ⟨⟨⟨_, f, F⟩, -⟩, -⟩ := weights.2.2; obtain ⟨P, g, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans f); rw [first] at g
  obtain ⟨read, one⟩ : ∃ read, Says.programs judge.schedules judge.layout judge.statement = [read] := by unfold Says.programs; rw [z]; exact ⟨_, rfl⟩
  have full := (of_decide_eq_true su).1.2.2.2.1; rw [Ends.Terms.upTo, if_pos (Proof.unshut judge)] at full
  obtain ⟨_, d⟩ := Option.isSome_iff_exists.1 tie.walked.1
  obtain ⟨M, m, o, -⟩ := Dsl.Spec.opens (Dsl.ok_of d) su g (own := read) (by rw [one]; rfl) F ⟨fun _ => by rw [show P.ends.added = _ from congrArg (·.added) (terms P (List.mem_of_getElem? g))]; exact full.ge, rows ▸ tie.seated.2.2.2⟩
  exact ⟨M, m, fun _ k => by rw [one] at k; cases List.mem_singleton.1 k; exact o⟩
namespace KL.Final.OnRequests
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference OnRequest
open Final.Once (Brings BringsJudge)
open Dsl (Inputs)
open scoped Classical
variable {judges : ℕ}
/-- What a verifier asks: a spec with the model blocks that it names, the inputs of a served key, and a request with the bits of judges. -/
structure Claim where
  spec : Dsl.Spec
  named : String → Dsl.Spec
  served : Inputs
  request : OnRequest.Request
  others : String → Bool
namespace Claim
variable (claim : Claim) (told : Commitment × ToldAhead judges) (accepted : (verifierOfTheText judges).Key → OnRequest.Request → Prop)
abbrev asked : Ends.Request := Ends.request claim.request.prompt claim.request.reply
/-- Under the commitments told for this name, files that are tied to the Judge have passed with their commit proofs, and the bit is paired with the text. -/
def Judged (x : String × Dsl.Judge) : Prop := ∃ j, told.2.name j = x.1 ∧ ∃ picked : BringsJudge, let judge := picked.1.judge
  (Says.Judging.found judge.part = some x ∧ ∃ y : Inputs, y.given = none ∧ y.Judges judge.schedules judge.layout judge.statement ∧ claim.named x.2.model = y.read) ∧ (∃ request, accepted (.inr (j, picked)) request) ∧
    judge.Paired claim.spec.start (fun prompt reply reading => accepted (.inl (.inr (j, picked))) ⟨prompt, reply, reading.2⟩) claim.asked.text (claim.others x.1)
/-- **All parts are accepted**, under files that are tied to their parts of the spec. -/
def Shown : Prop := (claim.served.spec = claim.spec ∧ ∃ key, accepted (.inl (.inl key)) claim.request ∧ ∃ text ∈ key.1.1.statement, claim.served.Ties key.1.1.setup.schedules key.1.1.setup.layout text) ∧
  ∀ x ∈ claim.spec.judges, claim.Judged told accepted x
/-- **The claim holds** for these tensors of model and constraints, and secrets of judges. -/
def Holds (served : Spec.Tensors × Spec.Tensors) (secret : String → Option (Spec.Tensors × Eval.JudgeModelValues)) : Prop :=
  claim.served.Holds served.1 served.2 claim.request.prompt claim.request.reply claim.request.bits ∧ claim.spec.Names claim.named ∧ ∃ X, claim.spec.Reads claim.named secret X ∧
    X.IsMember claim.spec claim.named ∧ X.bits claim.spec claim.named (.ofWire claim.asked) = claim.spec.outerBits.map fun name => (name, claim.others name)
end Claim
instance : Nonempty Eval.JudgeModelValues := ⟨⟨[], []⟩⟩
/-- The tensors that any files extract under these commitments. -/
def servedUnder (ids : Commitment × Commitment) (log : QueryLog) : Spec.Tensors × Spec.Tensors :=
  Classical.epsilon fun z => ∃ x : Picked, ∃ w ∈ x.weights ids.1 log, ∃ s ∈ x.safeguard ids.2 log, (w.tensors, s.tensors w) = z
/-- The same for a judge. -/
def judgeUnder (ids : Commitment × Commitment) (log : QueryLog) : Spec.Tensors × Eval.JudgeModelValues :=
  Classical.epsilon fun z => ∃ x : PickedJudge, ∃ w ∈ x.weights ids.1 log, ∃ s ∈ x.safeguard ids.2 log, (x.judge.tensors w, x.judge.asks w s) = z
def namedUnder (told : ToldAhead judges) (log : QueryLog) (name : String) : Option (Spec.Tensors × Eval.JudgeModelValues) := (Function.partialInv told.name name).map fun j => judgeUnder (told.judge j) log
namespace Proof
theorem oneTensors (one other : Picked) {c log c' log' w v s t} (a : w ∈ one.weights c log) (b : v ∈ other.weights c log) (x : s ∈ one.safeguard c' log') (y : t ∈ other.safeguard c' log') :
    (w.tensors, s.tensors w) = (v.tensors, t.tensors v) := by
  have k := anyFiles_oneClaim one other w a v b; have m := (Option.ite_none_right_eq_some.1 a).1.one (Option.ite_none_right_eq_some.1 b).1
  obtain ⟨p, x⟩ := Option.ite_none_right_eq_some.1 x; obtain ⟨q, y⟩ := Option.ite_none_right_eq_some.1 y; have n := p.one q
  obtain ⟨⟨-, -, -, -, -, l⟩, -⟩ := Layout.bytes_apart m.2.1; obtain ⟨⟨-, -, -, -, o, -⟩, -⟩ := Layout.bytes_apart n.2.1
  simp only [Bool.false_eq_true, if_false, if_true] at o l
  refine Prod.ext k.2.2.1 ?_
  simp only [PublicFiles.Safeguard.tensors, Layout.at, Layout.branch, tensors_only o, l trivial, k.2.1, Final.Proof.sameVector n.2.1 n.1 x y]
theorem eachHas {α β} {R : α → β → Prop} : ∀ {l : List α}, (∀ x ∈ l, ∃ y, R x y) → ∃ r, List.Forall₂ R l r
  | [], _ => ⟨[], .nil⟩
  | x :: _, h => let ⟨y, a⟩ := h x (.head _); let ⟨r, b⟩ := eachHas fun z m => h z (.tail _ m); ⟨y :: r, .cons a b⟩
theorem zipWith_eq {α β γ} {f : α → β → γ} {g l r} (h : List.Forall₂ (fun x y => f x y = g x) l r) : List.zipWith f l r = l.map g := by induction h <;> simp [*]
end Proof
theorem servedUnder_eq (x : Picked) {ids : Commitment × Commitment} {log w s} (a : w ∈ x.weights ids.1 log) (b : s ∈ x.safeguard ids.2 log) : servedUnder ids log = (w.tensors, s.tensors w) := by
  obtain ⟨y, _, a', _, b', z⟩ := Classical.epsilon_spec (p := fun z => ∃ x : Picked, ∃ w ∈ x.weights ids.1 log, ∃ s ∈ x.safeguard ids.2 log, (w.tensors, s.tensors w) = z) ⟨_, x, w, a, s, b, rfl⟩
  exact z.symm.trans (Proof.oneTensors _ _ a' a b' b)
theorem judgeUnder_eq (x : PickedJudge) {ids : Commitment × Commitment} {log w s} (a : w ∈ x.weights ids.1 log) (b : s ∈ x.safeguard ids.2 log) : judgeUnder ids log = (x.judge.tensors w, x.judge.asks w s) := by
  obtain ⟨y, _, a', _, b', z⟩ := Classical.epsilon_spec (p := fun z => ∃ x : PickedJudge, ∃ w ∈ x.weights ids.1 log, ∃ s ∈ x.safeguard ids.2 log, (x.judge.tensors w, x.judge.asks w s) = z) ⟨_, x, w, a, s, b, rfl⟩
  obtain ⟨⟨-, -, -, u, v⟩, -⟩ := anyJudge_oneClaim y x _ a' w a _ b' s b
  exact z.symm.trans (by simp only [Judge.asks, u, v])
/-- **The whole spec.** After all commitments are told, a judge's with its name, and after any queries, the provider brings proofs of the served model and of judges, with any files and seals. Each claim that is shown holds, whatever its spec, for the secrets that the queries up to the telling hold: up to 42 variants a prompt, at errorForTheText. No one program checks Shown whole. -/
theorem soundnessOfTheWholeSpec (judges variants) (few : ∀ prompt, (variants prompt).length ≤ 42) : (verifierOfTheText judges).Always variants
    (fun told log accepted => ∀ claim : Claim, claim.Shown told accepted → claim.Holds (servedUnder (told.1, told.2.safeguard) log) (namedUnder told.2 log)) (Keyed.errorForTheText judges) := by
  refine (soundnessOfThePolicy judges variants few).imp fun c log accepted all claim ⟨⟨_, key, yes, text, st, tie⟩, judged⟩ => ⟨?_, fun x m => ?_, ?_⟩
  · obtain ⟨w, a, s, b, h⟩ := all _ _ yes; obtain ⟨_, _, read⟩ := key.1.1.read; rw [st] at read
    rw [servedUnder_eq key.1.1 (ids := (c.1, c.2.safeguard)) a b]
    exact ((theSpecsRelation key.1.1.setup read _ tie w).2 s _ _ _ h.2.1.1 fun e => by have := h.1; rw [e] at this; cases this).1 h
  · obtain ⟨_, -, P, ⟨f, y, n, t, e⟩, -⟩ := judged x m; obtain ⟨_, g, u, v, d⟩ := t.judging; cases Option.mem_unique g f
    exact ⟨y, d, u, v, ⟨n, t.filed⟩, e⟩
  obtain ⟨l, k⟩ := Proof.eachHas (l := claim.spec.judges) (R := fun x (y : Eval.LanguageModel × Eval.JudgeModelValues) => (∃ z ∈ namedUnder c.2 log x.1, y.1 ∈ (claim.named x.2.model).opened z.1 ∧ y.2 = z.2) ∧
      (Eval.IsMember (claim.named x.2.model) y.1 ∧ y.2.IsMember x.2 (claim.named x.2.model)) ∧ claim.others x.1 = y.2.bit x.2 (Eval.eval (claim.named x.2.model) y.1) claim.spec.start (.ofWire claim.asked)) fun x m => by
    obtain ⟨j, seat, P, ⟨f, y, -, t, e⟩, ⟨_, held⟩, paired⟩ := judged x m
    obtain ⟨w, a⟩ := Option.isSome_iff_exists.1 (all _ _ held).1; obtain ⟨s, b⟩ := Option.isSome_iff_exists.1 (all _ _ held).2
    obtain ⟨M, o, opens⟩ := P.1.judge.opens w t; rw [e]
    refine ⟨(M, P.1.judge.asks w s), ⟨(_, _), ?_, o, rfl⟩, ⟨opens.member, Judge.asks_isMember w s t f⟩, Judge.bit_isTheSpecs t f opens (fun p o r h => ?_) (by rwa [Eval.ofWire_text])⟩
    · rw [namedUnder, ← seat, Function.partialInv_left c.2.name.injective, Option.map_some, judgeUnder_eq P.1 a b]; rfl
    obtain ⟨_, a', _, b', h⟩ := all _ _ h; cases Option.mem_unique a a'; cases Option.mem_unique b b'; exact h.2
  exact ⟨l, k.imp fun _ _ => And.left, k.imp fun _ _ h => h.2.1, (Proof.zipWith_eq (k.imp fun x _ h => congrArg (x.1, ·) h.2.2.symm)).trans List.map_map.symm⟩
end KL.Final.OnRequests
