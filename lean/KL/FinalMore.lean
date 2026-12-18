-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalMore.lean: further final statements: many proofs, classes and verdicts, what looks alike, what exists, the statement language, and what the commitments fix. -/
import KL.Final
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends FlashProve FlashProve.Compiler VerifiableInference CommitAndProve
open Quick.Run (L)
open scoped ENNReal Classical

/-! ## Classes and verdicts -/

theorem validOutput_atExactClass (setup : Setup) (weights : setup.Weights) (scoreClass : ℕ) (exact : scoreClass % 7 = 0) (words output : List Token) :
    let drawn := ∀ position (within : position < output.length), setup.nextToken weights (words ++ output.take position) = some output[position]
    (setup.ValidOutput weights (scoreClass :: words) output → drawn) ∧
    (setup.WellFormed (scoreClass :: words) output → drawn → setup.ValidOutput weights (scoreClass :: words) output) :=
  ⟨(Proof.files setup).strictest weights.plain exact (Proof.facts setup).2.2.2, (Proof.files setup).own weights.plain setup.listed.2.2.2 (Proof.facts setup).2.2.2⟩
theorem validOutput_atClassTwenty (setup : Setup) (weights : setup.Weights) (words output) (wellFormed : setup.WellFormed (20 :: words) output) :
    setup.ValidOutput weights (20 :: words) output := (Proof.files setup).weakest weights.plain wellFormed
theorem Proof.oneRace {setup : Setup} (weights : setup.Weights) {function : Player} (is : function ∈ weights.function) : function.sampler weights.tensors = .plain function.ends.vocabulary (function.logits weights.tensors) := by
  have one := setup.listed.2.2.2
  have := List.mem_of_getElem? is
  simp only [PublicFiles.functions, pair, pairAt, Bridge.Setup.members, Lineup.members, List.mem_append, List.mem_map, Option.mem_toList] at this
  obtain ⟨M, -, rfl⟩ | ⟨_, k, rfl⟩ := this; · exact if_pos (.inl one)
  obtain ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ := Lineup.late_cases k <;> rfl
theorem nextToken_atTemperatureZero (setup : Setup) (weights : setup.Weights) (seed tokens) (eight : seed.length = 8) :
    setup.nextToken weights (seed ++ 0 :: tokens) = weights.function.map fun function => firstMaximum function.ends.vocabulary (function.logits weights.tensors tokens) :=
  Option.map_congr fun P is => (Player.sampled_cold eight tokens).trans (by simp [Player.greedy, Proof.oneRace weights is, Sampler.plain])
theorem score_isLeast {setup : Setup} (provider : Provider setup) (weights : setup.Weights) (member scoreClass) (scored : provider.score weights member = some scoreClass) :
    (∀ other, setup.ValidOutput weights (other :: member.prompt) member.output → scoreClass % 7 ≤ other % 7 ∧ scoreClass / 7 % 3 ≤ other / 7 % 3) ∧
    ∃ function ∈ weights.function, let claimed := request (scoreClass :: member.prompt) member.output
      claimed.E = 1 ↔ (∃ last ∈ member.output.getLast?, last ∈ provider.endTokens member) ∧ claimed.gaps (function.sampler weights.tensors) (claimed.length - 2) < 512 := by
  have iff := Single.claim_iff (Proof.files setup) (Proof.facts setup).2.2.2 weights.plain
  obtain ⟨f, _, n, -⟩ := (iff ..).1 (show setup.ValidOutput weights (scoreClass :: member.prompt) member.output by simpa using List.find?_some scored)
  obtain ⟨P, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n)
  have same d (lt : d < 42) : P.branch.claim weights.tensors (d :: member.prompt) member.output ↔ setup.ValidOutput weights (d :: member.prompt) member.output :=
    ⟨fun y => (iff ..).2 ⟨⟨lt, f.2⟩, _, n, y⟩, fun v => let ⟨_, _, k, c⟩ := (iff ..).1 v; Option.mem_unique k n ▸ c⟩
  obtain ⟨a, b⟩ := Player.claimed (S := P) (.trans (by
    rw [Provider.score, ← List.head?_filter, ← List.head?_filter]; exact congrArg _ (List.filter_congr fun d n => decide_eq_decide.2 (same d (List.mem_range.1 (List.mem_rotate.1 n))))) scored)
  exact ⟨fun d v => a d v.1.1 ((same d v.1.1).2 v), P, m, b⟩
theorem oneVerdict (setup : Setup) (weights : setup.Weights) (safeguard : setup.Safeguard) (prompt output) (wellFormed : setup.WellFormed prompt output) :
    ∃! verdict, setup.IsVerdict weights safeguard prompt output verdict := Proof.oneVerdict setup weights safeguard wellFormed
theorem shownVerdict_isTheVerdict {setup : Setup} (provider : Provider setup) (weights safeguard places requests) (admitted : setup.Admitted places requests) (slot) (within : slot < setup.schedules.slots) :
    let verdict := setup.shownAt slot (setup.wholeVerdict places weights safeguard (System.texts requests) slot); let text := (System.texts requests).getD slot ([], [])
    verdict < setup.schedules.verdicts ∧ (setup.ValidOutput weights text.1 text.2 → setup.IsVerdict weights safeguard text.1 text.2 verdict) :=
  Proof.shownRight provider weights safeguard places requests admitted slot within
/-- With whole slots this needs no provider. -/
theorem shownVerdict_atWholeSlots (setup : Setup) (whole : ¬setup.shared) (weights safeguard places texts slot) :
    let verdict := setup.wholeVerdict places weights safeguard texts slot; let text := texts.getD slot ([], [])
    (setup.further = none → verdict < setup.schedules.verdicts) ∧ (setup.WellFormed text.1 text.2 → setup.IsVerdict weights safeguard text.1 text.2 (setup.shown verdict)) :=
  Proof.wholeRight setup whole weights safeguard places texts slot

/-! ## What looks alike -/

/-- Weaker form: all runs fill their tables by one rule. -/
theorem lookAlike [Lifetime] {setup : Setup} (provider : Provider setup) (endTokens) (safeguard safeguard' : setup.Safeguard) (weights weights' : setup.Weights) :
    let other := { provider with endTokens }; let error := zeroKnowledgeError setup + zeroKnowledgeError setup
    LookAlike (provider.service safeguard weights) (other.service safeguard' weights') (provider.clientLeak weights) (other.clientLeak weights') { provider.limits with parts := 0 } error ∧
    LookAlike (provider.service safeguard weights) (other.service safeguard' weights') (provider.leakWithBits safeguard weights) (other.leakWithBits safeguard' weights') provider.limits error ∧
    ∀ budget, provider.Renews budget → LookAlike (provider.serviceWithLinks budget safeguard weights) (other.serviceWithLinks budget safeguard' weights')
      (provider.leakWithLinks safeguard weights) (other.leakWithLinks safeguard' weights') provider.limitsWithLinks (zeroKnowledgeErrorWithLinks setup + zeroKnowledgeErrorWithLinks setup) :=
  have a := zeroKnowledge provider safeguard weights; have b := zeroKnowledge { provider with endTokens } safeguard' weights'
  ⟨a.1.1.lookAlike b.1.1, a.1.2.lookAlike b.1.2, fun budget k => (a.2 budget k).lookAlike (b.2 budget k)⟩
attribute [local instance] Lifetime.shortest in
/-- At equal places watchers without slots can't tell secrets apart. Weaker form: all runs fill their tables by one rule. -/
theorem alikeToWatchers {setup : Setup} (provider : Provider setup) (endTokens) (safeguard safeguard' : setup.Safeguard) (weights weights' : setup.Weights) :
    AlikeToWatchers (provider.service safeguard weights) (Provider.service { provider with endTokens } safeguard' weights')
      { provider.limits with parts := 0 } { provider.limits with parts := 0 } (zeroKnowledgeError setup + zeroKnowledgeError setup) :=
  watchers (lookAlike provider endTokens safeguard safeguard' weights weights').1 fun b b' e e' => congrArg PMF.pure
    (Prod.ext (Prod.ext ((List.map_eq_nil_iff.2 e).trans (List.map_eq_nil_iff.2 e').symm) (by simp only [Provider.numbers, nobody e, nobody e'])) rfl)

/-! ## What exists -/

/-- Weights with parts that a statement fixes aren't shown to exist. -/
theorem nothingIsEmpty (setup : Setup) : (Nonempty setup.Prover ∧ (¬setup.shared → 0 < setup.schedules.slots)) ∧ setup.schedules.terms.question ≠ 0 ∧ 0 < setup.functions.length ∧
    (¬setup.shared → Single.rows setup.schedules setup.layout = setup.schedules.terms.rows ∧ ∀ places requests, requests.length ≤ setup.schedules.slots → (∀ member ∈ requests, setup.WellFormed member.prompt member.output) → setup.Admitted places requests) ∧
    (setup.schedules.terms.added + 2 ≤ setup.schedules.terms.upTo (min (Single.rows setup.schedules setup.layout) 1024) → ∀ weights,
      (∃ text : List Token × List Token, setup.ValidOutput weights text.1 text.2) ∧ ∃ text : List Token × List Token, setup.WellFormed text.1 text.2 ∧ ¬setup.ValidOutput weights text.1 text.2) ∧
    ∀ plans, setup.Planned plans → Nonempty setup.Safeguard ∧
      (∀ branch < setup.functions.length, setup.Unfixed branch → ∃ weights : setup.Weights, setup.layout.branch weights.1 = branch) ∧
      (Nonempty setup.Weights → ∀ endTokens, ∃ provider : Provider setup, provider.plans = plans ∧ provider.endTokens = endTokens) := by
  obtain ⟨-, ⟨m⟩, -, z⟩ := Proof.facts setup
  refine ⟨⟨⟨.done (fun _ => 0, fun _ => []), fun _ _ _ _ => .done (m, CodeToy.Argument.noFiles, none, none)⟩, Proof.someSlot setup⟩, Proof.question setup, Lineup.length_members.1, fun whole => ⟨Proof.allRows setup whole, fun _ _ few fit => ?_⟩,
    fun room w => (Proof.files setup).neither w.plain room z, fun plans planned => ?_⟩
  · obtain ⟨⟨_, _, _ | _⟩, _⟩ := setup; exacts [⟨few, fun r m => (fit r m).2.2.more z.1.2.1⟩, absurd rfl whole]
  obtain ⟨-, s, k⟩ := Proof.provides setup plans planned
  refine ⟨s, fun d lt free => ?_, fun ⟨w⟩ => k w⟩
  obtain ⟨x, e⟩ := pair_blank _ _ (Proof.formed planned).2 d lt
  exact ⟨Proof.loose setup x.1 (e ▸ free), e⟩
/-- A provider exists only at a line-up that is served. It has weights, and room for 2^13 batches. -/
theorem provider_served {setup : Setup} (provider : Provider setup) : setup.layout.lineup.served ∧ Nonempty setup.Weights ∧ 2 ^ 13 ≤ provider.batchLimit :=
  ⟨Single.served (Proof.formed provider.accepted).2, ⟨provider.tables.model.blank⟩, le_min (Proof.provides setup _ provider.accepted).1 (by norm_num)⟩
/-- Not for classes, whose layouts fail this check. -/
theorem everyTensorInTheFormat {setup : Setup} (provider : Provider setup) (checked : pairOnto setup.schedules setup.layout = [])
    (branch : ℕ) (unfixed : setup.Unfixed branch) (function) (member : function ∈ setup.functions[branch]?) (tensors : Spec.Tensors)
    (small : ∀ layer name place, 2 * |tensors layer name place| < Spec.prime) (format : function.branch.Format tensors) :
    ∃ weights : setup.Weights, weights.function = some function ∧ Agree (setup.layout.laid.getD branch []) weights.tensors tensors := by
  obtain ⟨f, b⟩ := Proof.formed provider.accepted; obtain ⟨z, -⟩ := pair_blank _ _ b 0 Lineup.length_members.1
  obtain ⟨x, e, -, k⟩ := pair_onto _ _ f checked z member small format
  exact ⟨Proof.loose setup x.1 (e ▸ unfixed), (congrArg (setup.functions[·]?) e).trans member, k⟩

/-! ## The statement language. The weights hold one program that the text admits; it gives all scores and verdicts. -/

/-- **13.** -/
theorem overTheStatement (setup : Setup) (stock : setup.further = none) (text : String) (checked : Says.states setup.schedules setup.layout text) :
    let statement := Says.stated setup.schedules setup.layout text
    (text = Says.printed statement ∧ Says.Keyed setup.schedules statement ∧ Says.Names (Says.modelFrame setup.schedules setup.layout) (Says.modelPart statement)) ∧
    ∀ weights : setup.Weights, Says.Holds setup.schedules setup.layout text weights.1 fun Scores program ends => ∀ prompt output, let asked := request prompt output
      (setup.ValidOutput weights prompt output ↔ setup.WellFormed prompt output ∧ Scores asked) ∧ ∀ safeguard verdict, setup.IsVerdict weights safeguard prompt output verdict →
        Says.Short ends asked → Says.Told (Says.guards ends) program (Says.guardNumbers ends (safeguard.tensors weights)) asked verdict := by
  have v := Proof.valid_iff setup; have r := Proof.right_iff setup; obtain ⟨⟨_, _, _⟩, _⟩ := setup; cases stock; have k := Says.card checked
  exact ⟨⟨k.1.1, k.1.2.1, k.1.2.2.1⟩, fun w => (k.2 _ w.2.2).imp fun _ _ _ y p o => ⟨v w p o (y.1 p o), fun s n h => y.2 _ _ _ _ ((r w s p o n).2 h)⟩⟩
/-- **13, for a class.** The statement prints as the key's text. -/
theorem overTheStatementOfAClass (setup : Setup) (stock : setup.further = none) (text : String) (checked : Says.Menu.states setup.schedules setup.layout text) :
    let statement := Says.Menu.stated setup.schedules setup.layout text
    (text = Says.printed statement ∧ Says.Keyed setup.schedules statement ∧ Says.Names (Says.Menu.bare setup.schedules) (Says.modelPart statement)) ∧
    ∀ weights : setup.Weights, Says.Menu.Holds setup.schedules setup.layout weights.1 fun Scores program detectors numbers => ∀ prompt output, let asked := request prompt output
      (setup.ValidOutput weights prompt output ↔ setup.WellFormed prompt output ∧ Scores asked) ∧ ∀ safeguard verdict, setup.IsVerdict weights safeguard prompt output verdict →
        Says.Menu.Short setup.schedules setup.layout asked → Says.Told detectors program (numbers (safeguard.tensors weights)) asked verdict := by
  have v := Proof.valid_iff setup; have r := Proof.right_iff setup; obtain ⟨⟨_, _, _⟩, _⟩ := setup; cases stock; have k := Says.Menu.card checked
  exact ⟨⟨k.1.1, k.1.2.1, k.1.2.2.1⟩, fun w => (k.2 _ w.2.2).imp fun _ _ _ _ y p o => ⟨v w p o (y.1 p o), fun s n h => y.2 _ _ _ _ ((r w s p o n).2 h)⟩⟩
/-- **14**, for a class and for the others. -/
theorem overTheFurtherStatement (setup : Setup) (settings text) (further : setup.further = some (settings, text)) :
    settings.Named setup.schedules setup.layout text ∧ ∀ weights : setup.Weights,
    let Gives (Scores : Request → Prop) program ends (joined : Spec.Tensors → Spec.Tensors) := ∀ prompt output, let asked := request prompt output
      (setup.ValidOutput weights prompt output ↔ setup.WellFormed prompt output ∧ Scores asked) ∧ ∀ safeguard verdict, setup.IsVerdict weights safeguard prompt output verdict →
        Says.Further.Learns (settings.said setup.schedules setup.layout text) (settings.guards ends) program (settings.numbers ends (joined (safeguard.tensors weights))) asked verdict
    if ∃ depth dial, setup.layout.lineup = .menu depth dial then settings.HoldsClass setup.schedules setup.layout text weights.1 Gives
    else settings.Holds setup.schedules setup.layout text weights.1 (Gives · · · id) := by
  have v := Proof.valid_iff setup; have r := Proof.right_iff setup; obtain ⟨⟨_, _, _⟩, yes, _⟩ := setup; cases further
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  have k := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).1).2
  unfold Says.Further.Named Says.Further.said; unfold Says.Further.takes at k; dsimp only at k ⊢
  have imp {T L w Q Q'} (h : settings.Holds T L text w Q) (k : ∀ d m E, Q d m E → Q' d m E) : settings.Holds T L text w Q' := let ⟨_, a, _, b, _, c, e, f, g, i, j⟩ := h; ⟨_, a, _, b, _, c, e, f, g, i, k _ _ _ j⟩
  have imp' {T L a w Q Q'} (h : settings.HoldsClass T L a w Q) (k : ∀ d m E j, Q d m E j → Q' d m E j) : settings.HoldsClass T L a w Q' := let ⟨_, _, a, _, b, e, f, g, i, j⟩ := h; ⟨_, _, a, _, b, e, f, g, i, k _ _ _ _ j⟩
  split_ifs at k ⊢ with a b b; rotate_left
  · exact absurd (by revert a; generalize Bridge.Setup.lineup _ = U; cases U <;> simp) b
  · obtain ⟨_, _, b⟩ := b; rw [b] at a; exact absurd rfl a
  rotate_left; all_goals refine ⟨(of_decide_eq_true k).1, fun w => ?_⟩
  · exact imp' (Says.Further.class_card k _ w.2.2) fun _ _ _ _ y p o => ⟨v w p o (y.1 p o), fun s n h => y.2 _ _ _ _ s.2.2 ((r w s p o n).2 h)⟩
  · exact imp (Says.Further.card k _ w.2.2) fun _ _ _ y p o => ⟨v w p o (y.1 p o), fun s n h => y.2 _ _ _ _ s.2.2 ((r w s p o n).2 h)⟩
theorem Proof.extracted (files : PublicFiles) (U : ServiceTypes) (c log) {proof} : let S := Klv.pairOf files.schedules files.layout
    (∀ w ∈ files.extractor c log, w.1 ∈ (Guarded.weightsOf S U proof c log).map (·.1)) ∧ ∀ s ∈ files.safeguardExtractor c log, s.1 ∈ (Guarded.bareOf S U proof c log).map (·.1) := by
  refine ⟨fun w m => ?_, fun w m => ?_⟩ <;> obtain ⟨x, a, m⟩ := Option.bind_eq_some_iff.1 m <;> obtain ⟨k, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m
  · exact Option.map_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨x, a, dif_pos (PublicFiles.Weights.plain ⟨_, k⟩).2⟩, rfl⟩
  · exact Option.map_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨x, a, dif_pos ⟨k.1, by obtain ⟨_, _ | _, _⟩ := files; exacts [k.2, k.2.1]⟩⟩⟩, rfl⟩
/-- The function is that of long bf16, which shares its commitment with short. -/
abbrev PublicFiles.ending (files : PublicFiles) : Bool := files.layout.lineup.afar
theorem Proof.extractedAny (files : PublicFiles) (U : ServiceTypes) (c log) {proof} : ∀ s ∈ files.safeguardExtractor c log, s.1 ∈ (Guarded.bareOf (files.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) U proof c log).map (·.1) := fun w m => by
  obtain ⟨x, a, m⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨k, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 m
  exact Option.map_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨_, rfl, Option.bind_eq_some_iff.2 ⟨x, a, dif_pos ⟨k.1, trivial⟩⟩⟩, rfl⟩
/-- One frame and reading of the safeguard give one vector. -/
theorem Proof.sameVector {a b : PublicFiles} (read : reading a.schedules a.layout true = reading b.schedules b.layout true) (frame : a.schedules.guard.frame = b.schedules.guard.frame) {c log s t}
    (x : s ∈ a.safeguardExtractor c log) (y : t ∈ b.safeguardExtractor c log) : s.1 = t.1 := by
  obtain ⟨⟨k, r, z, -⟩, u⟩ := Layout.bytes_apart read
  let U := bitCheckTypes Unit Unit Unit Unit; let f : U.Package → ProofFiles := fun _ => CodeToy.Argument.noFiles
  exact Option.mem_unique (Guarded.bare_extracted (S := a.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) (S' := b.schedules.guarded ⟨⊤, ⊤, ⊤, ⊤⟩) frame k r z (asked_inj u).2 (Eq.refl Word.point) rfl U f _ _ ▸ Proof.extractedAny a U _ _ s x) (Proof.extractedAny b U _ _ t y)
/-- The rows for the longest request. The last may be shut (KL/FinalLastRow). -/
abbrev PublicFiles.longest (files : PublicFiles) : ℕ := Single.rows files.schedules files.layout
theorem Proof.reach_eq {setup other : Setup} (e : setup.longest = other.longest) : Bridge.reach setup.schedules setup.layout = Bridge.reach other.schedules other.layout := by
  have a := Proof.reaches setup; have b := Proof.reaches other; unfold PublicFiles.longest at e; omega
/-- One frame of the weights gives one vector and the same tensors, short of a collision. If both are long bf16 or neither is, it gives one function. -/
theorem framesFixTheClaims (setup other : Setup) (sameFrame : setup.schedules.model.frame = other.schedules.model.frame)
    (noCollision : ∀ guard, hexDigest (reading setup.schedules setup.layout guard) = hexDigest (reading other.schedules other.layout guard) →
      reading setup.schedules setup.layout guard = reading other.schedules other.layout guard) :
    (∀ commitment log, (∀ weights ∈ setup.extractor commitment log, ∀ weights' ∈ other.extractor commitment log, weights.1 = weights'.1) ∧
      (setup.further = none → other.further = none → (setup.extractor commitment log).isSome = (other.extractor commitment log).isSome)) ∧
    ∀ (weights : setup.Weights) (weights' : other.Weights), weights.1 = weights'.1 → weights.tensors = weights'.tensors ∧ (setup.ending = other.ending → setup.nextToken weights = other.nextToken weights' ∧
      weights.function.map (·.logits weights.tensors) = weights'.function.map (·.logits weights'.tensors) ∧
      (setup.schedules.guard.frame = other.schedules.guard.frame → setup.longest = other.longest →
        setup.ValidOutput weights = other.ValidOutput weights' ∧
        (∀ commitment log, (∀ safeguard ∈ setup.safeguardExtractor commitment log, ∀ safeguard' ∈ other.safeguardExtractor commitment log, safeguard.1 = safeguard'.1) ∧
          (setup.further = none → other.further = none → (setup.safeguardExtractor commitment log).isSome = (other.safeguardExtractor commitment log).isSome)) ∧
        (∀ (safeguard : setup.Safeguard) (safeguard' : other.Safeguard), safeguard.1 = safeguard'.1 →
          setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard') ∧
        ∀ further ∈ setup.further, ∀ further' ∈ other.further, let said := further.1.said setup.schedules setup.layout further.2; let said' := further'.1.said other.schedules other.layout further'.2
          let part statement := Says.printed (Says.guardPart statement)
          Says.digest (part said).toUTF8.toList = Says.digest (part said').toUTF8.toList ∧ (part said = part said' → (Says.guardPart said).toTerm = (Says.guardPart said').toTerm) ∧ (further.2 = further'.2 → Says.aside said = Says.aside said'))) := by
  have k := Cards.stored (Proof.tie setup) (Proof.tie other) (Cards.Thin.spunOf setup.schedules setup.layout).bareKinds id (noCollision false) sameFrame
  have both {γ : Type} {x y : Option γ} {a b} (e : x = y) (u : a ∈ x) (v : b ∈ y) : a = b := Option.mem_unique (e ▸ u) v
  refine ⟨fun c l => ⟨fun w a v b => both (k.1 c l) ((Proof.extracted _ _ c l).1 w a) ((Proof.extracted _ _ c l).1 v b), fun x y => ?_⟩,
    fun w v e => ⟨(k.2.2.2 w.1).2.1.trans (congrArg (fun x => other.layout.at .weight x x) e), fun ending => ?_⟩⟩
  · have := congrArg Option.isSome (k.1 c l); rw [Option.isSome_map, Option.isSome_map] at this
    obtain ⟨⟨_, _, _⟩, _⟩ := setup; obtain ⟨⟨_, _, _⟩, _⟩ := other; cases x; cases y; exact this
  replace k := Cards.fixed (Proof.tie setup) (Proof.tie other) (Cards.Thin.spunOf setup.schedules setup.layout).bareKinds id noCollision sameFrame ending
  refine ⟨(congrFun k.1.2.2.2.1 w.1).trans (congrArg (Cards.next other.schedules other.layout Player.sampled) e), ?_, fun g rows => ?_⟩
  · have := congrArg (Option.map (·.2)) ((k.1.2.2.1 w.1).trans (congrArg (Cards.logits other.schedules other.layout) e))
    simp only [Cards.logits, Option.map_map] at this; exact this
  obtain ⟨a, b⟩ := (k.2 g).2 (Proof.reach_eq rows)
  refine ⟨funext₂ fun p o => propext ((Single.claim_iff (Proof.files setup) (Proof.facts setup).2.2.2 w.plain p o).trans (.trans (and_congr_right' (iff_of_eq ((congrFun₃ a ..).trans (congrArg ((pairMeaning other.schedules other.layout).claim · p o) e))))
      (Single.claim_iff (Proof.files other) (Proof.facts other).2.2.2 v.plain p o).symm)),
    fun c l => ?_,
    fun s s' e' => ?_, fun _ x _ y => (Says.Further.fixed (overTheFurtherStatement setup _ _ x).1 (overTheFurtherStatement other _ _ y).1 g).imp_right And.left⟩
  · have k := (Cards.Thin.fixed (Proof.tie setup) (Proof.tie other) (Cards.Thin.spunOf setup.schedules setup.layout).bareKinds id noCollision sameFrame g c l)
    refine ⟨fun s a t b => both k ((Proof.extracted _ _ c l).2 s a) ((Proof.extracted _ _ c l).2 t b), fun x y => ?_⟩
    replace k := congrArg Option.isSome k; rw [Option.isSome_map, Option.isSome_map] at k; clear * - k x y
    obtain ⟨⟨_, _, _⟩, _⟩ := setup; obtain ⟨⟨_, _, _⟩, _⟩ := other; cases x; cases y; exact k
  rw [← Proof.right_eq, ← Proof.right_eq]
  show (pairMeaning _ _).IsRight w.1 s.1 = (pairMeaning _ _).IsRight v.1 s'.1
  rw [b, e, e']
theorem Proof.tensorsFix (setup other : Setup) (u : drawing setup.schedules.terms.toManner setup.layout.lineup = drawing other.schedules.terms.toManner other.layout.lineup) (n : setup.layout.laid.length = other.layout.laid.length)
    (weights : setup.Weights) (weights' : other.Weights) (br : setup.layout.branch weights.1 = other.layout.branch weights'.1) (wt : weights.tensors = weights'.tensors) (prompt output) (taken : setup.WellFormed prompt output ∧ other.WellFormed prompt output) (ending : setup.ending = other.ending) :
    (setup.ValidOutput weights prompt output ↔ other.ValidOutput weights' prompt output) ∧ (setup.schedules.terms.toManner = other.schedules.terms.toManner → setup.schedules.terms.marked ∨ setup.longest = other.longest →
      ∀ (safeguard : setup.Safeguard) (safeguard' : other.Safeguard), safeguard.tensors weights = safeguard'.tensors weights' → setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard') := by
  have hm := (drawing_inj u).2; replace u := drawing_core u ending
  have any {α : Type} {f : Player → α} (k : ∀ {x s r q}, (setup.layout.lineup.members x ⟨setup.layout.lineup.cards, s, r, false⟩ q).map f = (other.layout.lineup.members x ⟨other.layout.lineup.cards, s, r, false⟩ q).map f)
      (h : (other.layout.members ⟨other.layout.lineup.cards, setup.schedules.slots / setup.layout.lineup.cards, Bridge.reach setup.schedules setup.layout, false⟩ setup.schedules.terms.toManner).map f = (pair other.schedules other.layout).map f) (P : α → Prop) : (∃ x ∈ weights.function, P (f x)) ↔ ∃ x ∈ weights'.function, P (f x) := by
    have : weights.function.map f = weights'.function.map f := by
      unfold PublicFiles.Weights.function PublicFiles.functions
      rw [br, ← List.getElem?_map, ← List.getElem?_map, ← h, pair, pairAt, Setup.members, n]; exact congrArg (·[_]?) k
    generalize weights.function = A, weights'.function = B at this; cases A <;> cases B <;> simp_all
  refine ⟨and_congr (iff_of_true taken.1 taken.2) (wt ▸ any (Lineup.core_cards u (·.2.2.1.2)) (Lineup.same_samplers hm id) fun s => (request prompt output).ScoredBy ((request prompt output).gaps (s weights.tensors))), fun q mark s s' st => ?_⟩
  have marked (U : Lineup) {three c s s' r r'} {q : Manner} (m : q.marked) : let f (S : Player) := S.branch.IsRight; (U.members three ⟨c, s, r, false⟩ q).map f = (U.members three ⟨c, s', r', false⟩ q).map f := by
    cases q; cases m; exact Lineup.map_members _
  funext p r x; unfold PublicFiles.IsWholeVerdict; rw [st, wt]
  refine propext (any (Lineup.core_cards u (·.2.2.2.2)) ?_ (· _ _ p r x))
  rw [q]; refine mark.elim (marked _ <| q ▸ ·) fun k => ?_
  rw [Proof.reach_eq k]
  exact Lineup.same_claims (·.2)
theorem Proof.readingsFix (setup other : Setup) (read : reading setup.schedules setup.layout false = reading other.schedules other.layout false)
    (weights : setup.Weights) (weights' : other.Weights) (same : weights.1 = weights'.1) (prompt output) (taken : setup.WellFormed prompt output ∧ other.WellFormed prompt output) (ending : setup.ending = other.ending) :
    (setup.ValidOutput weights prompt output ↔ other.ValidOutput weights' prompt output) ∧
    (reading setup.schedules setup.layout true = reading other.schedules other.layout true → setup.schedules.terms.marked ∨ setup.longest = other.longest → ∀ (safeguard : setup.Safeguard) (safeguard' : other.Safeguard), safeguard.1 = safeguard'.1 →
      setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard') := by
  obtain ⟨⟨-, -, -, -, o, w⟩, u⟩ := Layout.bytes_apart read
  simp only [Bool.false_eq_true, if_false] at o w u
  have n : setup.layout.laid.length = other.layout.laid.length := by simpa [Layout.only] using congrArg List.length o
  have br : setup.layout.branch weights.1 = other.layout.branch weights'.1 := by rw [Layout.branch, w trivial, same]; rfl
  have wt : weights.tensors = weights'.tensors := by rw [PublicFiles.Weights.tensors, Layout.at, tensors_only o, br, same]; rfl
  refine (Proof.tensorsFix setup other u n _ _ br wt _ _ taken ending).imp_right fun k g mark s s' e => ?_
  obtain ⟨⟨-, -, -, -, o, -⟩, q⟩ := Layout.bytes_apart g
  simp only [if_true] at o q; replace q := (asked_inj q).1
  have st : s.tensors weights = s'.tensors weights' := by rw [PublicFiles.Safeguard.tensors, Layout.at, tensors_only o, br, e]; rfl
  exact k q mark s s' st
/-- **Across lengths and kinds of slots.** Under one frame of the weights and one ending, a valid output is valid in each setup that takes the request. Under one frame of the safeguard too, and if verdicts carry the mark in place of the bit for full rows, whole verdicts agree. -/
theorem framesFixTheClaims_acrossLengths (setup other : Setup) (sameFrame : setup.schedules.model.frame = other.schedules.model.frame)
    (noCollision : ∀ guard, hexDigest (reading setup.schedules setup.layout guard) = hexDigest (reading other.schedules other.layout guard) →
      reading setup.schedules setup.layout guard = reading other.schedules other.layout guard) (ending : setup.ending = other.ending)
    (weights : setup.Weights) (weights' : other.Weights) (same : weights.1 = weights'.1) (prompt output) (taken : setup.WellFormed prompt output ∧ other.WellFormed prompt output) :
    (setup.ValidOutput weights prompt output ↔ other.ValidOutput weights' prompt output) ∧
    (setup.schedules.guard.frame = other.schedules.guard.frame → setup.schedules.terms.marked → ∀ (safeguard : setup.Safeguard) (safeguard' : other.Safeguard), safeguard.1 = safeguard'.1 →
      setup.IsWholeVerdict weights safeguard = other.IsWholeVerdict weights' safeguard') :=
  (Proof.readingsFix setup other (noCollision false (tied_eq (Proof.tie setup) (Proof.tie other) false sameFrame)) weights weights' same prompt output taken ending).imp_right fun k g mark => k (noCollision true (tied_eq (Proof.tie setup) (Proof.tie other) true g)) (.inl mark)
end KL.Final
