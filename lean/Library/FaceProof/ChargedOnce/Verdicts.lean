-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/ChargedOnce/Verdicts.lean: verdicts of many answers at modes of the provider's choice, with links or without, each unlike file charged once.
-/
import Face.ChargedOnceVerdicts
import FaceProof.ChargedOnce.Top
import FaceProof.RoundManyVerdicts

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace VerifiableInference

theorem AdaptiveParty.HandsAtMost.sends {X R R' File : Type} {file : X → Option File} {most : ℕ} {g : X → R' → R} {f} :
    ∀ {a : AdaptiveParty X R} {handed : Finset File} {sent}, a.HandsAtMost file most handed → handed.card ≤ most → (a.map id g).Sends f sent → (handed ∪ keysIn file sent).card ≤ most
  | .stop, _, _, _, l, s => by cases (show _ = [] from s); simpa [keysIn] using l
  | .query _ _, _, _, b, l, ⟨d, s⟩ => HandsAtMost.sends (b d) l s
  | .sample _ _, _, _, b, l, ⟨d, s⟩ => HandsAtMost.sends (b d) l s
  | .send _ _, _, _, b, _, ⟨t, e, s⟩ => by
    rw [e, keysIn_cons, ← Finset.union_assoc]
    exact HandsAtMost.sends (b.2 _) b.1 s

theorem AdaptiveParty.handsFew {X R File : Type} (file : X → Option File) : ∀ (a : AdaptiveParty X R) (q n most : ℕ) (s : Finset File), a.Bound q n → s.card + n ≤ most → a.HandsAtMost file most s
  | .stop, _, _, _, _, _, _ => trivial
  | .query _ next, _, n, most, s, b, l => let ⟨q, _, b⟩ := bound_query.1 b; fun d => handsFew file (next d) q n most s (b d) l
  | .sample _ next, q, n, most, s, b, l => fun d => handsFew file (next d) q n most s (bound_sample.1 b d) l
  | .send x next, q, _, most, s, b, l => by
    obtain ⟨n, rfl, b⟩ := bound_send.1 b
    have one : (s ∪ (file x).toFinset).card ≤ s.card + 1 := (Finset.card_union_le _ _).trans (by cases file x <;> simp)
    exact ⟨by omega, fun d => handsFew file (next d) q n most _ (b d) (by omega)⟩

theorem AdaptiveParty.handsOne {X R File : Type} {file : X → Option File} (same : ∀ x y, file x = file y) : ∀ (a : AdaptiveParty X R) {s : Finset File}, (∀ x, s ⊆ (file x).toFinset) → a.HandsAtMost file 1 s
  | .stop, _, _ => trivial
  | .query _ next, _, h => fun d => handsOne same (next d) h
  | .sample _ next, _, h => fun d => handsOne same (next d) h
  | .send x next, s, h =>
    have sub : ∀ y, s ∪ (file x).toFinset ⊆ (file y).toFinset := fun y => Finset.union_subset (h y) (same x y ▸ Finset.Subset.refl _)
    ⟨(Finset.card_le_card (sub x)).trans (by cases file x <;> simp), fun d => handsOne same (next d) sub⟩

theorem VerdictsSoundByKinds.any {Kind File An W G : Type} {bitCheck : BitCheck An} {variants} {e : Commitment → QueryLog → Option W} {e' : An → QueryLog → Option G} {IsRight}
    {file : Kind → bitCheck.ClientFiles → Option File} {ε} (sound : VerdictsSoundByKinds bitCheck variants e e' IsRight file ε) (one : Kind) (same : ∀ x y, file one x = file one y) :
    VerdictsSoundAdaptiveAtEach bitCheck variants e e' IsRight fun q n => ε q n fun kind => if kind = one then 1 else n :=
  fun cq pq n St com hc provider hp => sound cq pq n _ St com hc provider hp fun s kind => by
    split
    · next z => exact AdaptiveParty.handsOne (fun _ _ => z ▸ same _ _) _ fun _ => Finset.empty_subset _
    · exact AdaptiveParty.handsFew _ _ pq n n ∅ (hp s) (by simp)

end VerifiableInference

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {Mode Weights Safeguard Verdict : Type}

section
variable {protocol : Protocol Weights Safeguard Verdict}

/-- The bit check behind the batch. -/
def Protocol.bitCheckRest (protocol : Protocol Weights Safeguard Verdict) (evidence : List Bytes) (batch : Bytes × protocol.Outcome) : Check (List (ℕ × Verdict)) :=
  evidence.mapM (protocol.slotRead batch) >>= fun verdicts => guard ((verdicts.map (·.1)).Perm (List.range protocol.slots)) >>= fun _ => pure verdicts

/-- eachThenAll behind any check of the batch. -/
def Protocol.thenAll (protocol : Protocol Weights Safeguard Verdict) (check : Check (Bytes × protocol.Outcome)) (textOnly : Bool) (prompts : List (List Token)) (output : List Token)
    (files : ProofFiles) (evidence : List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × Verdict))) :=
  check.run >>= fun
    | none => pure ([], [])
    | some batch => (prompts.mapM fun prompt =>
        (protocol.clientRest textOnly prompt output files batch).run >>= fun r => pure (prompt, r.isSome)) >>= fun checked =>
          (if evidence.length = protocol.slots then evidence.mapM fun file => (protocol.slotRead batch file).run else pure []) >>= fun reads => pure (checked, reads)

variable {check : Check (Bytes × protocol.Outcome)} {textOnly : Bool} {ps : List (List Token)} {o : List Token} {files : ProofFiles} {evidence : List Bytes}

theorem thenAll_evaluate (h : Hash) : (protocol.thenAll check textOnly ps o files evidence).evaluate h = (Check.at h check).elim ([], []) fun batch =>
    (ps.map fun prompt => (prompt, (Check.at h (protocol.clientRest textOnly prompt o files batch)).isSome),
      if evidence.length = protocol.slots then evidence.map fun file => Check.at h (protocol.slotRead batch file) else []) := by
  unfold Protocol.thenAll Check.at
  rw [evaluate_bind]
  rcases DeterministicOracleAlgorithm.evaluate h check.run with _ | batch
  · rfl
  · by_cases z : evidence.length = protocol.slots
    · simp only [if_pos z, evaluate_mapM, evaluate_bind, evaluate_pure, Option.elim_some]
    · simp only [if_neg z, evaluate_mapM, evaluate_bind, evaluate_pure, Option.elim_some]

theorem thenAll_asks (h : Hash) : asks h (protocol.thenAll check textOnly ps o files evidence) = Check.asked h check ++ (Check.at h check).elim [] fun batch =>
    (ps.flatMap fun prompt => asks h (protocol.clientRest textOnly prompt o files batch).run) ++
      if evidence.length = protocol.slots then evidence.flatMap fun file => asks h (protocol.slotRead batch file).run else [] := by
  unfold Protocol.thenAll Check.at Check.asked
  rw [asks_bind]
  congr 1
  rcases DeterministicOracleAlgorithm.evaluate h check.run with _ | batch
  · rfl
  · by_cases z : evidence.length = protocol.slots
    · simp only [if_pos z, asks_mapM, asks_bind, asks_pure, List.append_nil, Option.elim_some]
    · simp only [if_neg z, asks_mapM, asks_bind, asks_pure, List.append_nil, Option.elim_some]

open Counted in
theorem thenAll_bound {rest : Bytes × protocol.Outcome → Check Unit} {A n slots : ℕ} (few : (check >>= rest).run.asExperimentStep.QueryBound A) (small : protocol.slots ≤ slots ∧ slots ≤ 2 ^ 32)
    (wide : ps.length ≤ n) : (protocol.thenAll check textOnly ps o files evidence).asExperimentStep.QueryBound (A + n * 35 + slots * 34) := by
  have := Nat.clog_le_of_le_pow (small.1.trans small.2)
  have := small.1
  rw [OptionT.run_bind, Option.elimM] at few
  rw [add_assoc]
  refine bound_swap (fun batch m _ => ?_) _ _ few
  cases batch with
  | none => trivial
  | some batch =>
    have := Nat.mul_le_mul_right 35 wide
    have reads : ∀ file, FewAlg (protocol.slotRead batch file).run 34 Any := fun file =>
      FewAlg.mono (a := 2 + Nat.clog 2 protocol.slots) (fun _ _ => trivial) (show FewAlg _ _ _ from few_slotRead (protocol := protocol) batch file) (by omega)
    refine FewAlg.queryBound (Q := Any) (few_le (step (m := DeterministicOracleAlgorithm) (a := ps.length * 35) (n := ps.length * 35 + protocol.slots * 34)
      (few_mapM (m := DeterministicOracleAlgorithm) (c := 35) fun p _ =>
        step (show FewAlg _ _ _ from few_le (few_rest protocol textOnly p o files batch) (by omega)) (fun _ _ => done trivial) le_rfl) (fun _ _ => ?_) (by omega)) (by omega))
    by_cases z : evidence.length = protocol.slots
    · simp only [if_pos z]
      exact step (m := DeterministicOracleAlgorithm) (a := evidence.length * 34) (few_mapM (m := DeterministicOracleAlgorithm) (c := 34) fun file _ => reads file)
        (fun _ _ => done trivial) (by rw [z]; omega)
    · simp only [if_neg z]
      exact few_le (done trivial) (Nat.zero_le _)

theorem thenAll_read (h : Hash) (slot : ℕ) : ((Check.at h check).bind fun batch => Check.at h (protocol.bitCheckRest evidence batch)).bind (·.lookup slot) =
    (protocol.together ((protocol.thenAll check textOnly ps o files evidence).evaluate h).2).bind (·.lookup slot) := by
  have nil : (protocol.together []).bind (·.lookup slot) = none := by
    unfold Protocol.together
    rw [List.mapM_nil]
    show (if _ then some [] else none : Option (List (ℕ × Verdict))).bind _ = none
    split <;> rfl
  rw [thenAll_evaluate]
  rcases Check.at h check with _ | batch
  · exact nil.symm
  · rw [Option.bind_some, Protocol.bitCheckRest, Check.at_bind, at_mapM, Option.elim_some]
    dsimp only
    by_cases z : evidence.length = protocol.slots
    · rw [if_pos z]
      unfold Protocol.together
      rw [option_mapM_id]
      rcases evidence.mapM fun file => Check.at h (protocol.slotRead batch file) with _ | verdicts
      · rfl
      · rw [Option.bind_some, Option.bind_some, Check.at_bind, Check.at_guard]
        split
        · rw [Option.bind_some, Check.at_pure]
        · rfl
    · rw [if_neg z, nil]
      rcases e : evidence.mapM fun file => Check.at h (protocol.slotRead batch file) with _ | verdicts
      · rfl
      · rw [Option.bind_some, Check.at_bind, Check.at_guard, if_neg fun p => z ?_]
        · rfl
        · have := p.length_eq
          rwa [List.length_map, List.length_range, (mem_of_mapM e).1] at this

theorem thenAll_yes (h : Hash) {v} (m : v ∈ ps) : (v, true) ∈ ((protocol.thenAll check textOnly ps o files evidence).evaluate h).1 ↔
    ((Check.at h check).bind fun batch => Check.at h (protocol.clientRest textOnly v o files batch)).isSome := by
  rw [thenAll_evaluate]
  cases Check.at h check with
  | none => simp
  | some batch => simp [m]

end

variable {modes : Modes Mode Weights Safeguard Verdict} {extract : Oracle → Option Weights} {extract' : Oracle → Option Safeguard} {textOnly : Bool}
  {IsRight : Mode → Weights → Safeguard → List Token → List Token → Verdict → Prop} {round string : ℝ≥0∞} {charge : FileKind → ℝ≥0∞} {fields queries n slots : ℕ}

theorem Modes.file_under {m m' : Mode} {files files' : ProofFiles} {links links' : LinkFiles} (a c : Commitment) (kind : FileKind) :
    ((modes.file m (files.under c) links (none, none) (none, none) kind).isSome ↔ (modes.file m (files.under a) links (none, none) (none, none) kind).isSome) ∧
    (modes.file m (files.under a) links (none, none) (none, none) kind = modes.file m' (files'.under a) links' (none, none) (none, none) kind →
      modes.file m (files.under c) links (none, none) (none, none) kind = modes.file m' (files'.under c) links' (none, none) (none, none) kind) := by
  cases kind <;> cases es : modes.safeguard <;> simp [Modes.file, es]

variable {S : modes.RoundByRound extract extract' (fun mode => (modes.at mode).verdictGoal textOnly (IsRight mode)) round string charge} (K : S.Regular fields)
  (small : (∀ mode, (modes.batch mode).slots ≤ slots) ∧ slots ≤ 2 ^ 32) {variants : List Token → List (List Token)} (wide : ∀ prompt, (variants prompt).length ≤ n)
  {part} (m : part ∈ modes.safeguard)
include K small wide m

theorem Modes.verdictsByKinds {F Shared : Type} (mode : F → Mode) (files : F → ProofFiles) (links : F → LinkFiles) {shared : F → Shared}
    {check : Commitment × Commitment → List Token → List Token → F → DeterministicOracleAlgorithm Bool}
    {read : Commitment × Commitment → Shared → List Bytes → DeterministicOracleAlgorithm (ℕ → Option (Mode × Verdict))}
    (batch : Commitment × Commitment → ∀ π, Check (Bytes × (modes.batch (mode π)).Outcome))
    (checks : ∀ h c p o π, DeterministicOracleAlgorithm.evaluate h (check c p o π) = true ↔
      ((Check.at h (batch c π)).bind fun b => Check.at h ((modes.at (mode π)).clientRest textOnly p o (files π) b)).isSome ∧ (files π).safeguardCommitment = c.2)
    (reads : ∀ h c π evidence slot, DeterministicOracleAlgorithm.evaluate h (read c (shared π) evidence) slot =
      (((Check.at h (batch c π)).bind fun b => Check.at h ((modes.at (mode π)).bitCheckRest evidence b)).bind (·.lookup slot)).map (mode π, ·))
    (few : ∀ c π, (batch c π).run.asExperimentStep.QueryBound queries)
    (shows : ∀ h H c π b, Good K.places H → Of (fn h) H → S.Good (stringAt (short (fn h)) modes.randomString) → Check.at h (batch c π) = some b →
      Logged h H (Check.asked h (batch c π)) → K.family.Clean (short (fn h)) H → K.Shows (mode π) H c.1 c.2 b.1 b.2)
    (paid : ∀ h H c π, Good K.places H → ¬ K.family.Clean (short (fn h)) H → (modes.batch (mode π)).Outcome → Logged h H (Check.asked h (batch c π)) →
      PaidBy (K.family.weight (short (fn h)) H) (modes.model.pointAsks h H c.1) (charge .sample) charge (modes.file (mode π) ((files π).under c.2) (links π) (none, none) (none, none))
        (modes.part h H c.1 (mode π) ((files π).under c.2) (links π)) (Check.asked h (batch c π))) :
    VerdictsSoundByKinds (⟨F, Shared, List Bytes, Mode × Verdict, shared, fun π => number (((files π).client.drop 1).take 4), check, read⟩ : BitCheck) variants
      (modes.model.extractor extract) (part.extractor extract') (fun w g p o r => IsRight r.1 w g p o r.2)
      (fun kind π => modes.file (mode π) ((files π).under fun _ => false) (links π) (none, none) (none, none) kind)
      (chargedOnceError round string charge fields (queries + n * 35 + slots * 34)) := by
  intro cq pq N most State committer hc provider hp hands
  let bitCheck : BitCheck := ⟨F, Shared, List Bytes, Mode × Verdict, shared, fun π => number (((files π).client.drop 1).take 4), check, read⟩
  let once (c : Commitment × Commitment) (v : List Token × List Token × F × List Bytes) : DeterministicOracleAlgorithm (List (List Token × Bool) × List (Option (ℕ × Verdict))) :=
    (modes.at (mode v.2.2.1)).thenAll (batch c v.2.2.1).ifAny textOnly (variants v.1) v.2.1 (files v.2.2.1) v.2.2.2
  let told (c : Commitment × Commitment) (v : List Token × List Token × F × List Bytes) (r : List (List Token × Bool) × List (Option (ℕ × Verdict))) :
      List (List Token × Bool) × (ℕ → Option (Mode × Verdict)) :=
    ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1 ∧ (files v.2.2.1).safeguardCommitment = c.2)),
      fun slot => (((modes.at (mode v.2.2.1)).together r.2).bind (·.lookup slot)).map (mode v.2.2.1, ·))
  have same : ∀ h (c : Commitment × Commitment) v, (bitCheck.answer variants c v).evaluate h = told c v ((once c v).evaluate h) := by
    rintro h c ⟨p, o, π, evidence⟩
    rw [evaluate_answer]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) (Bool.eq_iff_iff.2 ((checks h c v o π).trans ?_))) (funext fun slot => (reads h c π evidence slot).trans ?_)
    · rw [decide_eq_true_iff, thenAll_yes h vm, Check.ifAny_at]
    · rw [← Check.ifAny_at]
      exact congrArg (Option.map _) (thenAll_read (protocol := modes.at (mode π)) h slot)
  rw [chargedOnceError]
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (K.family.gameOnce K.few K.pieces S.string Prod.fst Prod.snd (n := N) (party := fun c s => (provider s).map id (told c)) (answer := once)
    (res := fun c log r => ∃ e ∈ r, ∃ q u, (q, true) ∈ e.2.1 ∧ ((modes.at (mode e.1.2.2.1)).together e.2.2).bind (·.lookup (bitCheck.slot e.1.2.2.1)) = some u ∧
      ¬ ∃ w ∈ modes.model.extractor extract c.1 log, ∃ g ∈ part.extractor extract' c.2 log, IsRight (mode e.1.2.2.1) w g q e.1.2.1 u)
    (E := {p | p}) hc (fun c s => (hp s).map _ _) (fun c v => ?_) fun h c s log sent H sends both fine yes => ?_)
  · show eventProbability ((committer.withQueryLog.bind fun a => ((provider a.1.2).interact (bitCheck.answer variants a.1.1)).bind fun r =>
      .done (modes.model.extractor extract a.1.1.1 a.2, part.extractor extract' a.1.1.2 a.2, r)).run h) _ ≤ _
    rw [ManyProofsKit.run_bind, ManyProofsKit.run_bind]
    refine ManyProofsKit.ep_bind_le fun a => ?_
    rw [ep_map, ep_map]
    refine AdaptiveParty.interact_move id (told a.1.1) h _ _ (same h _) _ _ _ ?_
    rintro r ⟨p, o, proof, evidence, decisions, readings, variant, mem, yes, u, mu, no⟩
    obtain ⟨x, hx, e⟩ := List.mem_map.1 mem
    obtain ⟨rfl, e'⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((same h _ _).symm.trans e')
    obtain ⟨v, vm, e⟩ := List.mem_map.1 yes
    have e1 : v = variant := (Prod.mk.inj e).1
    have e2 := of_decide_eq_true (Prod.mk.inj e).2
    subst e1
    obtain ⟨u', mu', eu⟩ := Option.map_eq_some_iff.1 (Option.mem_def.1 mu)
    subst eu
    exact ⟨_, List.mem_map.2 ⟨_, hx, rfl⟩, v, u', e2.1, mu', no⟩
  · refine thenAll_bound (rest := fun _ => failure) (Check.ifAny_bound ?_) ⟨small.1 _, small.2⟩ (wide _)
    rw [OptionT.run_bind, Option.elimM]
    have := few c v.2.2.1
    rw [← bind_pure (OptionT.run _)] at this
    exact bound_swap (k := 0) (fun b m _ => by cases b <;> cases m <;> trivial) _ _ this
  · have ended := both _ List.mem_cons_self
    have good : Good K.places H := ended.good
    have logged : ∀ x ∈ sent, Logged h H (asks h (once c x)) := fun x mx y hy => ended.logged y (List.mem_flatMap.2 ⟨x, mx, hy⟩)
    obtain ⟨e, me, q, u, mem, hu, no⟩ := yes
    obtain ⟨⟨p, o, π, evidence⟩, mv₀, rfl⟩ := List.mem_map.1 me
    have shown : ¬ K.family.Clean (short (fn h)) H := fun nb => by
      have l₀ := logged _ mv₀
      dsimp only [once] at mem hu no l₀
      rw [thenAll_evaluate] at mem hu
      rw [thenAll_asks] at l₀
      rcases eb : Check.at h (batch c π).ifAny with _ | ⟨root, outcome⟩
      · rw [eb] at mem
        cases mem
      rw [eb, Option.elim_some] at mem hu l₀
      rw [Check.ifAny_eq _ outcome] at eb l₀
      obtain ⟨verdicts, ht, hl⟩ := Option.bind_eq_some_iff.1 hu
      obtain ⟨vs, hm, hp'⟩ := Option.bind_eq_some_iff.1 ht
      split at hp'
      swap
      · cases hp'
      obtain rfl := Option.some.inj hp'
      have inside := mem_of_lookup_nat hl
      dsimp only at hm
      by_cases z : evidence.length = (modes.at (mode π)).slots
      swap
      · rw [if_neg z, List.mapM_nil] at hm
        obtain rfl : [] = vs := Option.some.inj hm
        cases inside
      rw [if_pos z, option_mapM_id] at hm
      rw [if_pos z, logged_append, logged_append] at l₀
      obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ inside
      obtain ⟨q', hq, e⟩ := List.mem_map.1 mem
      obtain ⟨rfl, pass⟩ := Prod.mk.inj e
      obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
      obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := modes.at (mode π)) good (Check.does_of_at pass)
        fun y hy => l₀.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
      obtain ⟨-, read⟩ := (slot_read (protocol := modes.at (mode π)) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, mf, hy⟩)
      obtain ⟨w, found, options, ⟨y, my, uy, ew⟩, under', m', all⟩ := shows h H c π _ good ended.of fine eb l₀.1 nb
      have s := sealed (K.words_sealed holds)
      obtain ⟨g, rfl, right⟩ := all _ lt _ (m' ▸ s) q' mask rfl holds _ (read _ _ s)
      obtain ⟨y', my', uy', eg⟩ := under' part m
      exact no ⟨w, (ended.extractor _ extract K.model.1 my (K.seven y uy)).trans ew, g,
        ((both c.2 (by simp)).extractor _ extract' (K.safeguard part m).1 my' (K.seven' m y' uy')).trans eg, right⟩
    refine ⟨shown, paid_once (base := modes.model.pointAsks h H c.1)
      (key := fun x kind => modes.file (mode x.2.2.1) ((files x.2.2.1).under fun _ => false) (links x.2.2.1) (none, none) (none, none) kind)
      (part := fun x => modes.part h H c.1 (mode x.2.2.1) ((files x.2.2.1).under c.2) (links x.2.2.1))
      (fun kind x _ x' _ k e => let both := Modes.file_under (fun _ => false) c.2 kind; Modes.part_same kind (both.1.2 k) (both.2 e))
      (fun kind => by simpa using (hands s kind).sends (by simp) sends) fun x mx => ?_⟩
    have l := logged x mx
    dsimp only [once] at l ⊢
    rw [thenAll_asks] at l ⊢
    refine PaidBy.silent ?_ (K.family.weight_silent _ H ?_)
    · have l := (logged_append.1 l).1
      revert l
      refine Check.ifAny_asked (P := fun qs => Logged h H qs → PaidBy _ _ _ _ _ _ qs) (fun _ _ m => nomatch m) fun a l y my => ?_
      rcases paid h H c x.2.2.1 good shown a l y my with z | b | ⟨kind, k, rest⟩
      · exact .inl z
      · exact .inr (.inl b)
      · exact .inr (.inr ⟨kind, (Modes.file_under (m' := mode x.2.2.1) (files' := files x.2.2.1) (links' := links x.2.2.1) (fun _ => false) c.2 kind).1.1 k, rest⟩)
    · cases Check.at h (batch c x.2.2.1).ifAny with
      | none => exact silent_nil
      | some b =>
        refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent (modes.at (mode x.2.2.1)) textOnly p _ _ b h y hy, ?_⟩
        split
        · exact fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent (modes.at (mode x.2.2.1)) b file h y hy
        · exact silent_nil

theorem Proof.Once.verdictsPlain (few : ∀ mode commitments shared, ((compileBitCheck (modes.at mode) textOnly).read commitments shared []).asExperimentStep.QueryBound queries) :
    VerdictsSoundByKinds (modes.bitCheck textOnly) variants (modes.model.extractor extract) (part.extractor extract') (fun w g p o r => IsRight r.1 w g p o r.2)
      (fun kind files => modes.bitChecked kind (files.1, files.2, none, none)) (chargedOnceError round string charge fields (queries + n * 35 + slots * 34)) := by
  have all := Modes.verdictsByKinds K small wide m (queries := queries) (F := Mode × modes.Proof) (Shared := Mode × ProofFiles) (·.1) (fun π => (modes.batch π.1).files π.2) (fun _ => (none, none))
    (shared := (modes.bitCheck textOnly).shared) (check := (modes.bitCheck textOnly).check) (read := (modes.bitCheck textOnly).read)
    (fun c π => (modes.at π.1).checkBatch c ((modes.batch π.1).files π.2) (none, none)) ?_ ?_ ?_ ?_ ?_
  · exact all
  · intro h c p o π
    simp only [Modes.bitCheck, compileBitCheck, evaluate_bind, evaluate_pure, decide_eq_true_eq]
    refine and_congr_left fun e => ?_
    rw [checkClient_split, ← Check.at_bind, e]
    rfl
  · intro h c π evidence slot
    simp only [Modes.bitCheck, compileBitCheck, evaluate_bind, evaluate_pure]
    rw [← Check.at_bind]
    rfl
  · intro c π
    have := bound_left (few π.1 c ((modes.batch π.1).files π.2))
    rw [bitCheck_split, OptionT.run_bind, Option.elimM] at this
    exact bound_left this
  · exact fun h H c π b good of fine e l nb => K.plain_shows good π.1 of fine nb (Check.does_of_at e) l
  · exact fun h H c π good bad a l => K.plain_paid good bad c.1 π.1 (((modes.batch π.1).files π.2).under c.2) a _ _ l

theorem Proof.Once.verdictsLinked (few : ∀ mode commitments shared, ((compileBitCheckLinked (modes.linked mode) textOnly).read commitments shared []).asExperimentStep.QueryBound queries) :
    VerdictsSoundByKinds (modes.bitCheckLinked textOnly) variants (modes.model.extractor extract) (part.extractor extract') (fun w g p o r => IsRight r.1 w g p o r.2)
      modes.bitChecked (chargedOnceError round string charge fields (queries + n * 35 + slots * 34)) := by
  have cut : ∀ mode c files links evidence, (modes.at mode).bitCheckLinked (modes.linked mode).links c files links evidence (none, none) (none, none) =
      (modes.at mode).linkedBatch (modes.linked mode).links c files links >>= (modes.at mode).bitCheckRest evidence := fun _ _ _ _ _ => by
    simp only [Protocol.bitCheckLinked, Protocol.linkedBatch, bitCheck_split, bind_assoc]
    rfl
  have under : ∀ mode (c : Commitment × Commitment) files links,
      (modes.at mode).linkedBatch (modes.linked mode).links c files links = modes.keptBatch mode c.1 (files.under c.2) links (none, none) (none, none) := fun _ _ _ _ => by
    simp only [Modes.keptBatch, Protocol.linkedBatch, Protocol.resolve, bind_assoc, pure_bind]
    rfl
  have all := Modes.verdictsByKinds K small wide m (queries := queries) (F := Mode × modes.Proof × LinkFiles) (Shared := Mode × ProofFiles × LinkFiles) (·.1)
    (fun π => (modes.batch π.1).files π.2.1) (·.2.2)
    (shared := (modes.bitCheckLinked textOnly).shared) (check := (modes.bitCheckLinked textOnly).check) (read := (modes.bitCheckLinked textOnly).read)
    (fun c π => (modes.at π.1).linkedBatch (modes.linked π.1).links c ((modes.batch π.1).files π.2.1) π.2.2) ?_ ?_ ?_ ?_ ?_
  · exact all
  · intro h c p o π
    simp only [Modes.bitCheckLinked, compileBitCheckLinked, evaluate_bind, evaluate_pure, decide_eq_true_eq]
    refine and_congr_left fun e => ?_
    rw [Proof.check_split', ← Check.at_bind, e]
    rfl
  · intro h c π evidence slot
    simp only [Modes.bitCheckLinked, compileBitCheckLinked, compileBitCheck, evaluate_bind, evaluate_pure]
    rw [cut, linkedBatch_shared, ← Check.at_bind]
    rfl
  · intro c π
    have := bound_left (few π.1 c ((modes.batch π.1).files π.2.1, π.2.2))
    rw [cut, OptionT.run_bind, Option.elimM] at this
    exact bound_left this
  · exact fun h H c π b good of fine e l nb => K.linked_shows good π.1 of fine nb (Check.does_of_at e) l
  · intro h H c π good bad a
    rw [under]
    exact K.kept_paid good bad c.1 π.1 _ _ a _ _

end FlashProve.Compiler
