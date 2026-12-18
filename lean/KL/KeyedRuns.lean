-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRuns.lean: from the compiler's honest service with links to the provider, Starts, FirstSlot and Serves of KL/KeyedFacts. -/
import KL.KeyedFacts
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
/-- Each served batch, also an empty one, lies on the files of the last link or of the start, and the files of each link begin with 1. -/
def Lies {Mode : Type} (view : ServiceView ((face Mode).withLinks (List ProofFiles))) : Prop :=
  (∀ turn mode file packages, view.batches[turn]? = some (some mode, some (.inl file), packages) → OnFiles ((view.linkBefore turn).getD view.published) file.1) ∧
  ∀ link ∈ view.links, ∀ one ∈ link.head?, one.weights.head? = some 1 ∧ one.safeguardWeights.head? = some 1
variable {T : ServiceTypes} {G X Weights Safeguard : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ}
section
variable (honest : Honest protocol X Tape ℕ) (later : LinkStrategies protocol X Tape) (x : X)
/-- Batches are proved on the first copy of the release, and the provers of links mark their files with 1. -/
structure OnCopies : Prop where
  on : ∀ h r mode tape texts names, OnFiles ((honest.release honest.first x r).evaluate h).2 ((honest.prove mode x r tape texts names).evaluate h 0).1 ∧ ∀ n fresh, let now := honest.afterLink later n fresh
    OnFiles ((now.release honest.first x r).evaluate h).2 ((now.prove mode x r tape texts names).evaluate h 0).1
  guarded : (protocol honest.first).safeguard.isSome
  marks : ∀ r n fresh, Marked (later.provers honest.first x r n fresh).1.attempts 1 ∧ Marked (later.provers honest.first x r n fresh).2.attempts 1
/-- What the honest side's verifiers accept, those of the modes accept. -/
structure ChecksAs (modes : Modes T.Mode Weights Safeguard ℕ) (hash : Hash) : Prop where
  slots : ∀ mode, (protocol mode).slots = (modes.at mode).slots
  bitCheck : ∀ mode cc files links evidence verdicts, Check.at hash ((protocol mode).bitCheckLinked (later.links mode) cc files links evidence (none, none) (none, none)) = some verdicts →
    Check.at hash ((modes.at mode).bitCheckLinked (modes.linked mode).links cc files links evidence (none, none) (none, none)) = some verdicts
  client : ∀ mode c prompt output files links, Check.at hash ((protocol mode).checkLinked (later.links mode) false c prompt output files links (none, none) (none, none)) = some () →
    Check.at hash ((modes.at mode).checkLinked (modes.linked mode).links false c prompt output files links (none, none) (none, none)) = some ()
variable {honest later x}
namespace Proof
theorem link_marks (k : OnCopies honest later x) (h r n fresh) : ∀ one ∈ (((honest.afterLink later n fresh).release honest.first x r).evaluate h).2.head?,
    one.weights.head? = some 1 ∧ one.safeguardWeights.head? = some 1 := by
  intro one m
  obtain ⟨part, mem⟩ := Option.isSome_iff_exists.1 k.guarded
  simp only [Strategies.release, evaluate_bind, evaluate_pure] at m
  obtain ⟨copy, -, rfl⟩ := List.mem_map.1 (List.mem_of_mem_head? m)
  obtain ⟨mem', e⟩ := proverVia_at (later.links honest.first).safeguard (some (later.provers honest.first x r n fresh).2) (honest.committers honest.first x r).safeguard part mem
  refine ⟨?_, ?_⟩
  · dsimp only; rw [release_model]; exact Committed.release_mark _ _ ((k.marks r n fresh).1 _)
  · dsimp only; rw [(release_safeguard _ _).1 _ mem']
    refine Committed.release_mark _ _ fun root point second => ?_
    exact (congrArg (fun p : Committed.Prover _ => (p.attempts _ root point second).1.head?) e).trans ((k.marks r n fresh).2 ..)
theorem lies_snoc {Mode : Type} {v : ServiceView ((face Mode).withLinks (List ProofFiles))} (k : Lies v) (s)
    (a : ∀ mode file packages, s = (some mode, some (.inl file), packages) → OnFiles (v.links.getLast?.getD v.published) file.1)
    (b : ∀ link ∈ Links.linkIn s, ∀ one ∈ link.head?, one.weights.head? = some 1 ∧ one.safeguardWeights.head? = some 1) : Lies { v with batches := v.batches ++ [s] } := by
  refine ⟨fun turn mode file packages e => ?_, fun link m => ?_⟩
  · rcases Nat.lt_or_ge turn v.batches.length with lt | ge
    · have := k.1 turn mode file packages (by rwa [List.getElem?_append_left lt] at e)
      simpa only [ServiceView.linkBefore, List.take_append_of_le_length lt.le] using this
    · obtain rfl : turn = v.batches.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
      rw [List.getElem?_concat_length] at e
      simpa only [ServiceView.linkBefore, List.take_left'] using a mode file packages (Option.some.inj e)
  · rw [Links.links_snoc] at m
    exact (List.mem_append.1 m).elim (k.2 link) fun m => b link (Option.mem_toList.1 m)
end Proof
/-- **In every run**, at any limits. -/
theorem lies (k : OnCopies honest later x) (budget : LinkBudget) (limits) : HoldsInEveryRun ((honest.linkingService later x).within budget) limits fun _ => Lies := fun run h view seen => by
  let J (v : ServiceView ((face T.Mode).withLinks (List ProofFiles))) (σ : ((honest.linkingService later x).within budget).State) : Prop :=
    Lies v ∧ v.published = ((honest.release honest.first x σ.2.2.1).evaluate h).2 ∧
      v.links.getLast? = σ.2.1.map fun now => (((honest.afterLink later now.1 now.2).release honest.first x σ.2.2.1).evaluate h).2
  obtain ⟨σ, j⟩ := Links.viewInvariant ((honest.linkingService later x).within budget) h J run
    (fun s m₁ => by
      obtain ⟨z, m₀, e⟩ := Proof.mem_bind m₁; obtain rfl := Proof.mem_done e; clear m₁
      obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
      obtain ⟨r, -, m⟩ := Proof.mem_bind m; (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m)
      exact ⟨⟨nofun, nofun⟩, rfl, rfl⟩)
    (fun _ _ _ _ j => j)
    (fun u ⟨turns, now, r, bitChecks⟩ ⟨move, members⟩ ⟨j, start, last⟩ _ s m₁ => by
      replace m₁ : s ∈ (RandomizedOracleAlgorithm.run h (if budget.Allows turns move then _ else _)).support := m₁
      split at m₁
      · cases move with
        | none =>
          obtain ⟨z, m₀, e⟩ := Proof.mem_bind m₁; obtain rfl := Proof.mem_done e; clear m₁
          obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
          obtain ⟨f, -, m⟩ := Proof.mem_bind m; (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m)
          refine ⟨Proof.lies_snoc j _ nofun ?_, start, (congrArg _ (Links.links_snoc ..)).trans List.getLast?_concat⟩
          rintro _ ⟨⟩; exact Proof.link_marks k h r _ f
        | some mode =>
          obtain ⟨z, m₀, e⟩ := Proof.mem_bind m₁; obtain rfl := Proof.mem_done e; clear m₁
          obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
          dsimp only at start last
          rcases now with _ | ⟨n, f⟩ <;> obtain ⟨tape, -, m⟩ := Proof.mem_bind m <;> (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m) <;>
            refine ⟨Proof.lies_snoc j _ ?_ nofun, start, (congrArg _ ((Links.links_snoc ..).trans (List.append_nil _))).trans last⟩ <;> rintro _ _ _ ⟨⟩ <;> rw [last]
          exacts [start ▸ (k.on h r ..).1, (k.on h r ..).2 n f]
      · obtain rfl := Proof.mem_done m₁
        exact ⟨Proof.lies_snoc j _ nofun nofun, start, (congrArg _ ((Links.links_snoc ..).trans (List.append_nil _))).trans last⟩)
    (fun u ⟨turns, now, r, bitChecks⟩ i ask j _ s m₁ => by
      replace m₁ : s ∈ (RandomizedOracleAlgorithm.run h ((batchAt turns i).elim _ _)).support := m₁
      cases e : batchAt turns i <;> rw [e] at m₁
      · obtain rfl := Proof.mem_done m₁; exact j
      obtain ⟨z, m₀, e⟩ := Proof.mem_bind m₁; obtain rfl := Proof.mem_done e; clear m₁
      obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀; obtain rfl := Proof.mem_done m
      exact j) view seen
  exact j.1
theorem lies_underRule (k : OnCopies honest later x) (budget : LinkBudget) (limits) :
    HoldsInEveryRun (((honest.linkingService later x).within budget).underRule endRule) limits fun _ => Lies :=
  HoldsInRunsAt.underRule (G := fun _ => True) (property := fun _ => Lies) (fun run h _ => lies k budget limits run h) (fun _ => trivial) fun _ _ _ => id
/-- The first request's slot is that of the honest side. -/
theorem first_slot (first : ∀ mode (tape : Tape mode), honest.slot tape 0 = 0) (state mode requests hash) :
    ∀ made ∈ (((honest.linkingService later x).batch state mode requests).run hash).support, (made.2.1 0).1 = 0 := fun made m₀ => by
  obtain ⟨now, r, bitChecks⟩ := state
  obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
  rcases now with _ | ⟨n, f⟩ <;> obtain ⟨tape, -, m⟩ := Proof.mem_bind m <;> (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m) <;> exact first _ tape
variable {modes : Modes T.Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Valid : T.Mode → Weights → List Token → List Token → Prop}
  {IsVerdict : T.Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {right : T.Mode → List Token → List Token → ℕ → Prop} {budget : LinkBudget} {weights : Weights} {safeguard : Safeguard}
/-- **One view.** -/
theorem serves_of {hash view} {Opens : Commitment → Commitment → Prop} (checks : ChecksAs later modes hash)
    (opens : ∀ c c', Opens c c' → (∃ r, c = (modes.model.commit modes.randomString weights r).evaluate hash) ∧ ∃ r, c' = (part.commit modes.randomString safeguard r).evaluate hash)
    (valid : ∀ mode prompt output, Valid mode weights prompt output → honest.relation x mode prompt output)
    (verdict : ∀ mode prompt output v, Valid mode weights prompt output → right mode prompt output v → IsVerdict mode weights safeguard prompt output v)
    (served : ServesLinked honest later x right hash budget Opens view) (on : Lies view) : Serves modes part Valid IsVerdict budget weights safeguard hash view := by
  obtain ⟨setup, m, a, b, -, d⟩ := served
  refine ⟨setup, m, opens _ _ a, b, on.1, on.2, fun i mode file packages e => ?_⟩
  obtain ⟨⟨_, evidence, reports⟩, ⟨rfl, empty, same, v, read, all⟩, parts⟩ := d i _ e
  refine ⟨evidence, reports, parts, empty, same, v, checks.slots mode ▸ checks.bitCheck _ _ _ _ _ _ read, fun request slot own mem ok => ?_⟩
  have g := all request slot own mem
  rw [if_pos (valid _ _ _ ok)] at g
  obtain ⟨⟨lt, -⟩, r, client, o, n, yes⟩ := g
  exact ⟨checks.slots mode ▸ lt, verdict _ _ _ _ ok r, client, o, n, checks.client _ _ _ _ _ _ yes⟩
/-- **Every run under the rule.** -/
theorem serves_inRuns {limits} {Opens : Hash → Commitment → Commitment → Prop} (k : OnCopies honest later x) (checks : ∀ hash, ChecksAs later modes (endRule.on hash))
    (opens : ∀ hash c c', let h := endRule.on hash; Opens h c c' → (∃ r, c = (modes.model.commit modes.randomString weights r).evaluate h) ∧ ∃ r, c' = (part.commit modes.randomString safeguard r).evaluate h)
    (valid : ∀ mode prompt output, Valid mode weights prompt output → honest.relation x mode prompt output)
    (verdict : ∀ mode prompt output v, Valid mode weights prompt output → right mode prompt output v → IsVerdict mode weights safeguard prompt output v)
    (served : HoldsInEveryRun (((honest.linkingService later x).within budget).underRule endRule) limits fun hash => ServesLinked honest later x right (endRule.on hash) budget (Opens (endRule.on hash))) :
    HoldsInEveryRun (((honest.linkingService later x).within budget).underRule endRule) limits fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash) :=
  fun run hash view seen => serves_of (checks hash) (opens hash) valid verdict (served run hash view seen) (lies_underRule k budget limits run hash view seen)
end
variable (honest : Weights → Safeguard → Honest protocol X Tape ℕ) (later : Weights → Safeguard → LinkStrategies protocol X Tape) (secrets : Weights → Safeguard → X)
  (sample : RandomizedOracleAlgorithm T.Randomness) (first : T.Mode) (model : Weights → T.Randomness → (protocol first).model.Prover)
  (part : Committed (protocol first).Name G) (has : (protocol first).safeguard = some part)
/-- **The provider** of a family of honest sides. The prover of the model's commitment does not read the safeguard. The coins are those of the two committers. -/
def Provider.ofHonest : Provider T.Mode Weights Safeguard (protocol first).model.Randomness part.Randomness where
  service w s := (honest w s).linkingService (later w s) (secrets w s)
  Randomness := T.Randomness
  sample := sample
  releaseModel w r := do
    let made ← (protocol first).model.release (← drawString (protocol first).randomString) (model w r)
    pure (made.commitment, made.weightsFile)
  releaseSafeguard w s r := do
    let made ← (protocol first).release ((honest w s).committers first (secrets w s) r)
    pure (made.2.commitment, made.2.weightsFile)
  begin _ _ r := (none, r, [])
  modelCoins w r := (model w r).randomness
  safeguardCoins w s r := (((honest w s).committers first (secrets w s) r).safeguard part has).randomness
variable {honest later secrets sample first model part has}
theorem starts_ofHonest (samples : ∀ w s, (honest w s).sample = sample) (firsts : ∀ w s, (honest w s).first = first) (copies : 0 < (protocol first).model.copies)
    (models : ∀ w s r, ((honest w s).committers first (secrets w s) r).model = model w r) : Starts (Provider.ofHonest honest later secrets sample first model part has) := fun w s h => by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero copies.ne'
  simp only [Provider.ofHonest, evaluate_bind, evaluate_pure]
  simp only [Honest.linkingService, Service.linking, Honest.service, bind, pure, ManyProofsKit.run_bind, ManyProofsKit.run_step, ManyProofsKit.run_done, PMF.pure_bind, PMF.bind_bind,
    PMF.map_bind, PMF.pure_map, samples, firsts]
  refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure ?_)
  simp only [Strategies.release, evaluate_bind, evaluate_pure, e, List.range'_succ, List.map_cons, List.headD_cons, release_model, models]
theorem firstSlot_ofHonest (slot : ∀ w s mode (tape : Tape mode), (honest w s).slot tape 0 = 0) : FirstSlot (Provider.ofHonest honest later secrets sample first model part has) :=
  fun w s => first_slot (slot w s)
/-- **The coins open the commitments** at any modes with the model and the random string of the first protocol, if the committers hold the secrets. -/
theorem opens_ofHonest {honest : T.Weights → G → Honest protocol X Tape ℕ} {later secrets} {model : T.Weights → T.Randomness → (protocol first).model.Prover} {Pf guard link link' batch}
    (holdsModel : ∀ w r, (model w r).secret = w) (holdsSafeguard : ∀ w s r, (((honest w s).committers first (secrets w s) r).safeguard part has).secret = s) :
    Opens (modes := ⟨(protocol first).Name, Pf, (protocol first).randomString, (protocol first).model, guard, link, link', batch⟩) (part := part)
      (Provider.ofHonest honest later secrets sample first model part has) := fun w s r h => by
  simp only [Provider.ofHonest, evaluate_bind, evaluate_pure]
  exact ⟨(Committed.release_commitment ..).trans (by rw [holdsModel]), (release_commitments.2 part has).trans (by rw [holdsSafeguard])⟩
end KL.Keyed
