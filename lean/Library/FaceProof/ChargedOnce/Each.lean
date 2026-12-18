-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Each.lean: from what an accepted batch shows and what any batch costs, at some family, to many proofs at modes of the prover's choice.
-/
import FaceProof.ChargedOnce.Game
import FaceProof.LinkedSound

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Mode Weights Safeguard Verdict : Type} {modes : Modes Mode Weights Safeguard Verdict}

/-- A batch at the mode, then the rest of the client's check at the prompt that each variant names. -/
def Modes.each (modes : Modes Mode Weights Safeguard Verdict) (naming : ModeNaming Mode) (mode : Mode) (check : Check (Bytes × (modes.batch mode).Outcome)) (variants : List (List Token))
    (output : List Token) (files : ProofFiles) : DeterministicOracleAlgorithm (List (List Token × List Token × Bool)) :=
  check.run >>= fun batch => match batch with
    | none => pure (variants.map fun v => (v, output, false))
    | some batch => variants.mapM fun v =>
      ((modes.at mode).clientRest false ((naming v).elim [] (·.2)) output files batch).run >>= fun r => pure (v, output, r.isSome)

variable {naming : ModeNaming Mode} {mode : Mode} {check : Check (Bytes × (modes.batch mode).Outcome)} {vs : List (List Token)} {o : List Token} {files : ProofFiles}

theorem Modes.each_evaluate (h : Hash) : (modes.each naming mode check vs o files).evaluate h =
    vs.map fun v => (v, o, ((Check.at h check).bind fun b => Check.at h ((modes.at mode).clientRest false ((naming v).elim [] (·.2)) o files b)).isSome) := by
  unfold Modes.each
  rw [evaluate_bind]
  show DeterministicOracleAlgorithm.evaluate h (match Check.at h check with | none => _ | some batch => _) = _
  cases Check.at h check with
  | none => simp
  | some b =>
    simp only [evaluate_mapM, evaluate_bind, evaluate_pure, Option.bind_some]
    rfl

theorem Modes.each_asks (h : Hash) : asks h (modes.each naming mode check vs o files) = Check.asked h check ++
    (Check.at h check).elim [] fun b => vs.flatMap fun v => asks h ((modes.at mode).clientRest false ((naming v).elim [] (·.2)) o files b).run := by
  unfold Modes.each Check.at Check.asked
  rw [asks_bind]
  congr 1
  rcases DeterministicOracleAlgorithm.evaluate h check.run with _ | batch
  · rfl
  · simp only [asks_mapM, asks_bind, asks_pure, List.append_nil, Option.elim_some]

open Counted in
theorem Modes.each_bound {rest : Bytes × (modes.batch mode).Outcome → Check Unit} {A n : ℕ} (few : (check >>= rest).run.asExperimentStep.QueryBound A)
    (small : (modes.batch mode).slots ≤ 2 ^ 32) (wide : vs.length ≤ n) : (modes.each naming mode check vs o files).asExperimentStep.QueryBound (A + n * 35) := by
  have : Nat.clog 2 (modes.at mode).slots ≤ 32 := Nat.clog_le_of_le_pow small
  have := Nat.mul_le_mul_right 35 wide
  rw [OptionT.run_bind, Option.elimM] at few
  refine bound_swap (fun batch m _ => ?_) _ _ few
  cases batch with
  | none => trivial
  | some batch =>
    exact FewAlg.queryBound (few_le (few_mapM (m := DeterministicOracleAlgorithm) (c := 35) fun v _ =>
      step (show FewAlg _ _ _ from few_le (few_rest (modes.at mode) false _ o files batch) (by omega)) (fun _ _ => done trivial) le_rfl) (by omega))

/-- The check, unless no result exists: then it can't accept, and nothing is asked. -/
def Check.ifAny {α β : Type} (check : Check (α × β)) : Check (α × β) := if Nonempty β then check else failure

theorem Check.ifAny_at {α β : Type} (h : Hash) (check : Check (α × β)) : Check.at h check.ifAny = Check.at h check := by
  unfold Check.ifAny
  split
  · rfl
  · next no =>
    cases Check.at h check with
    | none => rfl
    | some b => exact absurd ⟨b.2⟩ no

theorem Check.ifAny_bound {α β : Type} {check : Check (α × β)} {rest : α × β → Check Unit} {A : ℕ} (few : (check >>= rest).run.asExperimentStep.QueryBound A) :
    (check.ifAny >>= rest).run.asExperimentStep.QueryBound A := by
  unfold Check.ifAny
  split
  · exact few
  · cases A <;> trivial

theorem Check.ifAny_asked {α β : Type} {h : Hash} {check : Check (α × β)} {P : List Bytes → Prop} (none : P []) (some : β → P (Check.asked h check)) : P (Check.asked h check.ifAny) := by
  unfold Check.ifAny
  split
  · next y => exact y.elim some
  · exact none

theorem Check.ifAny_eq {α β : Type} (check : Check (α × β)) (b : β) : check.ifAny = check := if_pos ⟨b⟩

theorem PaidBy.silent {Kind File : Type} {W base B charge} {key : Kind → Option File} {part qs more} (paid : PaidBy W base B charge key part qs) (quiet : (more.map W).sum = 0) :
    PaidBy W base B charge key part (qs ++ more) := fun y m =>
  (List.mem_append.1 m).elim (paid y) fun m => .inl (List.sum_eq_zero_iff.1 quiet _ (List.mem_map_of_mem m))

theorem Modes.each_paid {Kind File : Type} {h : Hash} {H : Log} (Z : Family modes.Name) {base B charge} {key : Kind → Option File} {part}
    (paid : PaidBy (Z.weight (short (fn h)) H) base B charge key part (Check.asked h check)) :
    PaidBy (Z.weight (short (fn h)) H) base B charge key part (asks h (modes.each naming mode check vs o files)) := by
  rw [Modes.each_asks]
  refine paid.silent (Z.weight_silent _ H ?_)
  cases Check.at h check with
  | none => exact silent_nil
  | some b => exact fun y hy => let ⟨_, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent (modes.at mode) false _ _ _ b h y hy

variable {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {claim : Mode → Weights → List Token → List Token → Prop} {round string : ℝ≥0∞}
  {charge : FileKind → ℝ≥0∞} {fields queries n : ℕ}

/-- What an accepted batch gives for replies. -/
def Modes.Gives (modes : Modes Mode Weights Safeguard Verdict) (extract : Oracle → Option Weights) (claim : Mode → Weights → List Token → List Token → Prop) (mode : Mode) (H : Log) (c : Commitment)
    (batch : Bytes × (modes.batch mode).Outcome) : Prop :=
  ∃ weights found, modes.model.Under H c extract (some weights) ∧ ∀ slot < (modes.batch mode).slots, ∀ e,
    SealedAt (modes.batch mode).prompts (modes.Passes mode) (modes.batch mode).slots ((modes.batch mode).maskLength batch.2) H (Dig.ofBytes batch.1) slot e →
      (modes.at mode).replyGoal (claim mode) weights found batch.2 slot e

variable {S : modes.RoundByRound extract extract' (fun mode => (modes.at mode).replyGoal (claim mode)) round string charge} (K : S.Regular fields)
include K

/-- A yes at a variant, behind a batch that gives its goal, has the claim. -/
theorem Modes.each_claim {X} {h : Hash} {H : Log} (good : Good X H) (logged : Logged h H (asks h (modes.each naming mode check vs o files))) {c p o'}
    (named : ∀ v ∈ vs, (naming v).map (·.1) = some mode) (yes : (p, o', true) ∈ (modes.each naming mode check vs o files).evaluate h) :
    ∃ batch, Check.at h check = some batch ∧ Logged h H (Check.asked h check) ∧
      (modes.Gives extract claim mode H c batch → ∃ w, modes.model.Under H c extract (some w) ∧ naming.claim claim w p o') := by
  simp only [Modes.each_evaluate, List.mem_map, Prod.mk.injEq] at yes
  obtain ⟨v, vm, rfl, rfl, yes⟩ := yes
  obtain ⟨⟨⟩, yes⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨⟨root, outcome⟩, e1, e2⟩ := Option.bind_eq_some_iff.1 yes
  rw [Modes.each_asks, e1, Option.elim_some, logged_append] at logged
  refine ⟨_, e1, logged.1, fun ⟨w, found, under, all⟩ => ⟨w, under, ?_⟩⟩
  obtain ⟨-, lt, masks, mask, reply, verdict, holds, full, sealed⟩ := rest_sealed (protocol := modes.at mode) good (Check.does_of_at e2)
    fun y m => logged.2 y (List.mem_flatMap.2 ⟨v, vm, m⟩)
  obtain ⟨⟨m, rest⟩, e, rfl⟩ := Option.map_eq_some_iff.1 (named v vm)
  rw [e, Option.elim_some] at holds sealed
  obtain rfl := full rfl
  have words : Words (modes.batch m).prompts (modes.Passes m) rest o := ⟨(K.words m).1, ⟨_, _, _, _, _, _, holds⟩, (K.words m).2 _ _ _ _ _ _ _ holds⟩
  exact ⟨_, e, all _ lt _ (sealed words) rest rfl holds⟩

end FlashProve.Compiler

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

/-- **Many proofs**, for any system whose check is a batch at the named mode and then the client's rest. -/
theorem Modes.byKinds {A : ArgumentSystem} {Mode Safeguard Verdict File : Type} {modes : Modes Mode A.Weights Safeguard Verdict} {extract extract' claim round string charge} {fields queries n : ℕ}
    {S : modes.RoundByRound extract extract' (fun mode => (modes.at mode).replyGoal (claim mode)) round string charge} (K : S.Regular fields)
    (small : ∀ mode, (modes.batch mode).slots ≤ 2 ^ 32) {naming : ModeNaming Mode} {variants} (keeps : naming.Keeps variants n)
    (files : Mode → A.Proof → ProofFiles) (batch : ∀ mode, Commitment → A.Proof → Check (Bytes × (modes.batch mode).Outcome)) (key : Mode → A.Proof → FileKind → Option File)
    (verify : ∀ h c p o π, (A.verify c p o π).evaluate h = (naming p).elim false fun named =>
      ((Check.at h (batch named.1 c π)).bind fun b => Check.at h ((modes.at named.1).clientRest false named.2 o (files named.1 π) b)).isSome)
    (few : ∀ mode c π, ∃ rest : _ → Check Unit, (batch mode c π >>= rest).run.asExperimentStep.QueryBound queries)
    (Z : Family modes.Name) (places : ∀ x, (Z.X x).length ≤ max 5 fields) (bound : Z.bound = round) (seven : ∀ y, use y = 7 → digAt y modes.model.rootAt ∈ Z.X y)
    (shows : ∀ h H c mode π b, Good Z.X H → Of (fn h) H → S.Good (stringAt (short (fn h)) modes.randomString) → Check.at h (batch mode c π) = some b →
      Logged h H (Check.asked h (batch mode c π)) → Z.Clean (short (fn h)) H → modes.Gives extract claim mode H c b)
    (paid : ∀ h H c, Good Z.X H → Of (fn h) H → ¬ Z.Clean (short (fn h)) H → ∃ base, ∃ part : Mode → A.Proof → FileKind → List Bytes,
      (∀ kind m π m' π', (key m π kind).isSome → key m π kind = key m' π' kind → part m π kind = part m' π' kind) ∧
      ∀ m π, (modes.batch m).Outcome → Logged h H (Check.asked h (batch m c π)) → PaidBy (Z.weight (short (fn h)) H) base (charge .sample) charge (key m π) (part m π) (Check.asked h (batch m c π))) :
    SoundAdaptiveByKinds A (modes.model.extractor extract) (naming.claim claim) variants (fun kind p π => (naming p).bind fun named => key named.1 π kind)
      (chargedOnceError round string charge fields (queries + n * 35)) := by
  intro cq pq N most State committer hc prover hp hands
  let answer (c : Commitment) (v : List Token × List Token × A.Proof) : DeterministicOracleAlgorithm (List (List Token × List Token × Bool)) :=
    (naming v.1).elim (pure ((variants v.1).map fun w => (w, v.2.1, false))) fun named => modes.each naming named.1 (batch named.1 c v.2.2).ifAny (variants v.1) v.2.1 (files named.1 v.2.2)
  have same : ∀ h c p o π, (answer c (p, o, π)).evaluate h = (variants p).map fun v => (v, o, (A.verify c v o π).evaluate h) := fun h c p o π => by
    have named := (keeps p).2
    dsimp only [answer]
    cases e : naming p with
    | none =>
      rw [e] at named
      exact List.map_congr_left fun v m => by rw [verify, Option.map_eq_none_iff.1 (named v m)]; rfl
    | some x =>
      rw [e] at named
      rw [Option.elim_some, Modes.each_evaluate, Check.ifAny_at]
      refine List.map_congr_left fun v m => ?_
      obtain ⟨m', r'⟩ := x
      obtain ⟨⟨_, rest⟩, e', rfl⟩ := Option.map_eq_some_iff.1 (named v m)
      rw [verify, e']; rfl
  rw [chargedOnceError, ← bound]
  refine le_trans (le_of_eq (MeasureTheory.lintegral_congr fun h => ?_)) (Z.gameOnce places K.pieces S.string id id (party := fun _ s => (prover s).toParty) (answer := answer)
    (res := fun c log r => (modes.model.extractor extract c log, r.flatMap (·.2)))
    (E := {(extracted, checked) | ∃ prompt output, (prompt, output, true) ∈ checked ∧ ¬ ∃ weights, extracted = some weights ∧ naming.claim claim weights prompt output})
    hc (fun _ s => (hp s).toParty) (fun c v => ?_) fun h c s log sent H sends both fine ⟨p, o, mem, no⟩ => ?_)
  · show eventProbability ((committer.withQueryLog.bind fun x => (A.interactEach variants x.1.1 (prover x.1.2)).bind
      fun r => .done (modes.model.extractor extract x.1.1 x.2, r)).run h) _ = _
    congr 1
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [ManyProofsKit.run_bind, AdaptiveProverEach.run_toParty A variants x.1.1 h (answer x.1.1) (same h x.1.1)]
    simp only [ManyProofsKit.run_bind, ManyProofsKit.run_done, PMF.bind_bind, PMF.pure_bind]
  · dsimp only [answer]
    cases naming v.1 with
    | none => cases queries + n * 35 <;> trivial
    | some x => exact let ⟨_, f⟩ := few x.1 c v.2.2; Modes.each_bound (Check.ifAny_bound f) (small _) (keeps _).1
  · have ended := both c List.mem_cons_self
    have logged : ∀ x ∈ sent, Logged h H (asks h (answer c x)) := fun x mx y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
    obtain ⟨e, me, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨v, mv, rfl⟩ := List.mem_map.1 me
    have shown : ¬ Z.Clean (short (fn h)) H := fun nb => by
      have l := logged v mv
      have named := (keeps v.1).2
      dsimp only [answer] at l mem
      cases e : naming v.1 with
      | none =>
        rw [e] at mem
        obtain ⟨_, -, q⟩ := List.mem_map.1 mem
        cases q
      | some x =>
        rw [e] at l mem named
        obtain ⟨b, eb, lb, gives⟩ := Modes.each_claim K (c := c) ended.good l named mem
        rw [Check.ifAny_eq _ b.2] at eb lb
        obtain ⟨w, ⟨y, my, uy, ew⟩, holds⟩ := gives (shows h H c _ _ b ended.good ended.of fine eb lb nb)
        exact no ⟨w, (ended.extractor _ extract K.model.1 my (seven y uy)).trans ew, holds⟩
    obtain ⟨base, part, alike, paid⟩ := paid h H c ended.good ended.of shown
    refine ⟨shown, paid_once (base := base) (key := fun x kind => (naming x.1).bind fun named => key named.1 x.2.2 kind)
      (part := fun x kind => (naming x.1).elim [] fun named => part named.1 x.2.2 kind) (fun kind x _ x' _ k e => ?_) (fun kind => (hands s kind).sends sends) fun x mx => ?_⟩
    · revert k e
      cases naming x.1 with
      | none => exact fun k => nomatch k
      | some a =>
        cases naming x'.1 with
        | none => exact fun k e => by rw [e] at k; cases k
        | some a' => exact alike kind _ _ _ _
    · have l := logged x mx
      dsimp only [answer] at l ⊢
      revert l
      cases naming x.1 with
      | none => exact fun _ y m => nomatch m
      | some a =>
        intro l
        rw [Option.elim_some] at l ⊢
        exact Modes.each_paid Z (Check.ifAny_asked (P := fun qs => Logged h H qs → PaidBy _ _ _ _ _ _ qs) (fun _ _ m => nomatch m) (paid _ _) (logged_append.1 (Modes.each_asks h ▸ l)).1)

end FlashProve.Compiler
