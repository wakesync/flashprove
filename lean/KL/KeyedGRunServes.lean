-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunServes.lean: completeness with links for the provider as it runs, from services that serve in every run. After KL/KeyedServes. -/
import KL.KeyedGRun
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {key : Key → Mode × ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
/-- Each request of a batch lies in the slot of its number. -/
def InOrder {A B : Type} (provider : Provider Mode Weights Safeguard A B) : Prop := ∀ weights safeguard state mode requests hash,
  ∀ made ∈ (((provider.service weights safeguard).batch state mode requests).run hash).support, ∀ j, (made.2.1 j).1 = j
theorem inOrder_ofHonest {T : ServiceTypes} {G X : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G ℕ} {honest : Weights → Safeguard → Honest protocol X Tape ℕ} {later secrets sample first model part has}
    (slot : ∀ w s mode (tape : Tape mode) j, (honest w s).slot tape j = j) : InOrder (Provider.ofHonest honest later secrets sample first model part has) := fun w s state mode requests hash made m₀ j => by
  obtain ⟨now, r, bitChecks⟩ := state
  obtain ⟨y, m, e⟩ := Proof.mem_bind m₀; obtain rfl := Proof.mem_done e; clear m₀
  rcases now with _ | ⟨n, f⟩ <;> obtain ⟨tape, -, m⟩ := Proof.mem_bind m <;> (replace m := Proof.mem_step m; obtain rfl := Proof.mem_done m) <;> exact slot w s _ tape j
namespace AsRun
open Proof.Serving
namespace Proof
/-- Hashed draws give no result that fresh draws can't give. -/
theorem derive_support {C α : Type} (D : Derivation C) (h : Hash) : ∀ (a : RandomizedOracleAlgorithm α) k n, ∀ y ∈ ((D.derive a k n).run h).support, y.1 ∈ (a.run h).support
  | .done _, _, _, y, m => by obtain rfl := mem_pure.1 m; exact mem_pure.2 rfl
  | .query x next, _, _, y, m => derive_support D h (next (h x)) _ _ y m
  | .sample b next, _, _, y, m => by
    obtain ⟨z, -, m⟩ := mem_bind.1 m
    exact (PMF.mem_support_bind_iff ..).2 ⟨z.1, PMF.mem_support_uniformOfFintype _, derive_support D h (next z.1) _ _ y m⟩
theorem mem_sample {α : Type} {h : Hash} {b} {f : Fin (b + 1) → RandomizedOracleAlgorithm α} {y} (m : y ∈ ((RandomizedOracleAlgorithm.sample b f).run h).support) : ∃ r, y ∈ ((f r).run h).support :=
  let ⟨r, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ⟨r, m⟩
open HashCore HashCore.Game in
theorem evidence_length {W G V : Type} {protocol : Protocol W G V} {h : Hash} {links c files linkFiles evidence kept keptLinks verdicts}
    (e : Check.at h (protocol.bitCheckLinked links c files linkFiles evidence kept keptLinks) = some verdicts) : verdicts.length = evidence.length := by
  simp only [Protocol.bitCheckLinked, bitCheck_split, Check.at_bind, Check.at_pure, Check.at_guard, Option.bind_eq_some_iff, at_mapM] at e
  obtain ⟨_, -, batch, e1, vs, e2, _, e3, e4⟩ := e
  cases e4
  exact (mem_of_mapM e2).1
variable {g : Hash} {budget weights safeguard} {view : ServiceView ((face Mode).withLinks (List ProofFiles))}
/-- **One served batch**: a right request passes at its slot, with this slot's report alone. -/
theorem servedAt (has : modes.safeguard = some part) (serves : Serves modes part Valid IsVerdict budget weights safeguard g view) {turn i : ℕ} {mode file own packages}
    (here : view.batches[turn]? = some (some mode, some (.inl file), own)) (last : view.linkBefore turn = view.links.getLast?) (here' : view.withoutLinks.batches[i]? = some (mode, file, packages)) :
    let setup := view.published.headD CodeToy.Argument.noFiles; let link := view.links.getLast?.map (linkOf modes part)
    let model := cut (headLength modes.model) (view.commitment, setup.weights); let guard := cut (headLength part) (setup.safeguardCommitment, setup.safeguardWeights)
    Proof.Serving.Once modes part g model guard ∧ Linked modes part g model.1.1 guard.1.1 link ∧
      ∀ scoreClass (request : Request) slot mine bitCheck, let prompt := scoreClass :: request.words
        (alone scoreClass request, slot, mine) ∈ packages → (request.bits.isSome → (i, (), bitCheck) ∈ view.withoutLinks.parts) → Valid mode weights prompt request.reply → Fits mode prompt request.reply →
        (∀ bits ∈ request.bits, ∀ b, IsVerdict mode weights safeguard prompt request.reply b → b = bits) →
        Check.at g (checkRequest modes part Fits mode scoreClass (model.1.1, link.elim model.1.2 (·.1.1)) (guard.1.1, link.elim guard.1.2 (·.1.2)) request (proofOf file.1 mine (bitCheck.map (slotPart (some slot))))) = some () := by
  obtain ⟨setup, first, -, -, on, marks, each⟩ := serves
  obtain ⟨evidence, reports, asks, empty, same, verdicts, bitCheck, each⟩ := each i mode file packages here'
  obtain ⟨one, isOne, onOne⟩ := on turn mode file own here
  have first' : view.published.headD CodeToy.Argument.noFiles = setup := by rw [List.headD_eq_head?_getD, first]; rfl
  intro s; have hs : s = setup := first'; clear_value s; subst s; intro link model guard
  have w : file.1.weights = one.weights := by rw [← onOne]
  have w' : file.1.safeguardWeights = one.safeguardWeights := by rw [← onOne]
  have kept : (besideSetup (setup.weights, setup.safeguardWeights) file.1).1 = { file.1 with weights := setup.weights, safeguardWeights := setup.safeguardWeights } := by
    unfold besideSetup; split; · rfl
    rename_i no
    cases e : view.links.getLast? with
    | some l => rw [last, e] at isOne; exact absurd (w ▸ (marks l (List.mem_of_getLast? e) one isOne).1) no
    | none =>
      rw [last, e] at isOne; obtain rfl : one = setup := Option.some.inj (isOne.symm.trans first)
      rw [← w, ← w']
  have cutUp := once_of_bitCheck (mode := mode) (c := view.commitment) (files := (besideSetup (setup.weights, setup.safeguardWeights) file.1).1) has g
    (by rw [show (besideSetup (setup.weights, setup.safeguardWeights) file.1).1.safeguardCommitment = setup.safeguardCommitment by rw [kept]; exact same]; exact bitCheck)
  simp only [kept, same] at cutUp
  obtain ⟨once, l, l'⟩ := cutUp
  have held : ∀ client, besideSetup (setup.weights, setup.safeguardWeights) { file.1 with client } = ({ file.1 with weights := setup.weights, safeguardWeights := setup.safeguardWeights, client }, linkFiles link) := by
    intro client
    cases e : view.links.getLast? with
    | some l =>
      rw [last, e] at isOne
      have h1 : l.headD CodeToy.Argument.noFiles = one := by rw [List.headD_eq_head?_getD, show l.head? = some one from isOne]; rfl
      simp only [besideSetup, w, w', (marks l (List.mem_of_getLast? e) one isOne).1, if_true, link, e, linkFiles, linkOf, h1, Option.map_some, List.take_append_drop]
    | none =>
      rw [last, e] at isOne; obtain rfl : one = setup := Option.some.inj (isOne.symm.trans first)
      simp [besideSetup, w, w', once_mark once.1, link, e, linkFiles]
  have held' := held []
  rw [← empty] at held'
  have linked : Linked modes part g model.1.1 guard.1.1 link := by
    intro x hx
    obtain ⟨files, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    have a := l _ (by rw [held', linkFiles, hx]; rfl)
    have b := l' _ (by rw [held', linkFiles, hx]; rfl)
    simp only [linkOf, List.take_append_drop] at a b
    exact ⟨a, b⟩
  refine ⟨once, linked, fun scoreClass request slot mine answer => ?_⟩
  intro prompt mem asked valid fits one
  obtain ⟨lt, verdict, client, rfl, slotIs, check⟩ := each _ _ _ mem valid
  have files : whole model guard (proofOf file.1 (some client) (answer.map (slotPart (some slot)))) = { file.1 with weights := setup.weights, safeguardWeights := setup.safeguardWeights, client } := by
    simp only [whole, proofOf, model, guard, cut, List.take_append_drop, Option.getD_some, same]
  refine (request_iff has g once linked mode scoreClass request _).2 ⟨fits, ?_, fun bits hb => ⟨[(slot, verdicts slot)], ?_, ?_⟩⟩
  · rw [files]; simp only [held] at check; exact check
  · rw [asks _ (asked (by rw [show request.bits = some bits from hb]; rfl))] at files ⊢
    rw [files]; rw [held', empty] at bitCheck
    have long : slot < evidence.length := by rw [← evidence_length bitCheck]; simpa using lt
    obtain ⟨v, m, k⟩ := OwnSlot.bitCheckLinked_one bitCheck (List.getElem?_eq_getElem long)
    obtain rfl : (slot, verdicts slot) = v := by simpa [show slot < (modes.at mode).slots from lt] using m
    simpa [proofOf, slotPart, cutTo, cut, model, guard, List.getElem?_eq_getElem long] using k
  · rw [← one bits hb _ verdict]; simp only [proofOf, Option.getD_some, slotIs]; simp [List.lookup]
variable {n : ℕ} {p : Fin (n + 1) → Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {K : KeyPlan (Turn Mode Weights Safeguard)} {seating : Seating Mode} {company : Weights → Safeguard → Mode → ClientRequest → ℕ → List ClientRequest}
variable (modes part Fits p K seating company key budget weights safeguard) in
/-- The provider's state holds a reachable point of the drawn service, and every proof so far passes. -/
def Kept (f : Hash) (i : Fin (n + 1)) (admits : Option Mode → List ClientRequest → Prop) (r : (Provider.asRun p K seating company).Randomness) (c : Commitment) (files : List ProofFiles)
    (sessions : List ((Key × Option Request) × (linking modes part Fits (Provider.asRun p K seating company) key).argument.Proof)) (st : (linking modes part Fits (Provider.asRun p K seating company) key).argument.State) : Prop :=
  ∃ view s held slot, let t := turnsOf (sessions.map (·.1)); let setup := files.headD CodeToy.Argument.noFiles
    At ((p i).service weights safeguard) budget endRule f admits view t s ∧ c = view.commitment ∧ files = view.published ∧
      st = (view.links.getLast?.map (linkOf modes part), ⟨weights, safeguard, r, ((⟨i, s⟩, held), slot), t.count .batch, t.count .link⟩) ∧
      ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linking modes part Fits (Provider.asRun p K seating company) key).argument.verify (((), ()), key x.1.1)
        (cut (headLength modes.model) (c, setup.weights)).1 (cut (headLength part) (setup.safeguardCommitment, setup.safeguardWeights)).1 x.1.2 x.2)
section
variable {h : Hash} {i : Fin (n + 1)} {s : ((p i).service weights safeguard).State} {held : List BitString × K.derivation.Notes} {slot : ℕ}
theorem link_step {number y} (m : y ∈ ((((Provider.asRun p K seating company).service weights safeguard).link ((⟨i, s⟩, held), slot) number).run h).support) :
    ∃ z ∈ ((((p i).service weights safeguard).link s number).run h).support, ∃ held', y = (z.1, ((⟨i, z.2⟩, held'), slot)) := by
  obtain ⟨a₁, m₁, e⟩ := mem_bind.1 m; obtain rfl := mem_pure.1 e
  obtain ⟨a, m₂, e⟩ := mem_bind.1 m₁; obtain rfl := mem_pure.1 e
  obtain ⟨⟨_, _⟩, held'⟩ := a
  obtain ⟨z, mz, e⟩ := mem_bind.1 (derive_support _ _ _ _ _ _ m₂)
  cases mem_pure.1 e
  exact ⟨z, mz, held', rfl⟩
theorem batch_step {mode x y} (m : y ∈ ((((Provider.asRun p K seating company).service weights safeguard).batch ((⟨i, s⟩, held), slot) mode [x]).run h).support) :
    ∃ r ≤ seating.bound mode x, ∃ z ∈ ((((p i).service weights safeguard).batch s mode (company weights safeguard mode x r)).run h).support, ∃ held',
      y = (z.1, fun _ => z.2.1 (seating.slot mode x r), ((⟨i, z.2.2⟩, held'), seating.slot mode x r)) := by
  obtain ⟨r, m₀⟩ := mem_sample m
  obtain ⟨a₁, m₁, e⟩ := mem_bind.1 m₀; obtain rfl := mem_pure.1 e
  obtain ⟨a, m₂, e⟩ := mem_bind.1 m₁; obtain rfl := mem_pure.1 e
  obtain ⟨⟨_, _⟩, held'⟩ := a
  obtain ⟨z, mz, e⟩ := mem_bind.1 (derive_support _ _ _ _ _ _ m₂)
  cases mem_pure.1 e
  exact ⟨r, r.is_le, z, mz, held', rfl⟩
theorem part_step {b y} (m : y ∈ ((((Provider.asRun p K seating company).service weights safeguard).part ((⟨i, s⟩, held), slot) b ()).run h).support) :
    ∃ z ∈ ((((p i).service weights safeguard).part s b ()).run h).support, y = (z.1.map (slotPart (some slot)), ((⟨i, z.2⟩, held), slot)) := by
  obtain ⟨a₁, m₁, e⟩ := mem_bind.1 m; obtain rfl := mem_pure.1 e
  obtain ⟨a, m₂, e⟩ := mem_bind.1 m₁; obtain rfl := mem_pure.1 e
  obtain ⟨z, mz, e⟩ := mem_bind.1 m₂; obtain rfl := mem_pure.1 e
  exact ⟨z, mz, rfl⟩
end
theorem verify_linked {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {f : Hash} {name} {model guard : Sealed} {l : (Bytes × Bytes) × Bytes × Bytes} (k : Linked modes part (endRule.on f) model.1 guard.1 (some l)) :
    ((linking modes part Fits provider key).argument.verify (((), ()), key name) model guard none (.inl l)).run f = PMF.pure true := verify_link (provider := provider) (key := key) (Fits := Fits) (ck := ((), ())) k
theorem Kept.step {turns : ℕ} {admits : Mode → List ClientRequest → Prop} {f : Hash} {i} (has : modes.safeguard = some part)
    (serves : HoldsInEveryRun (running (p i) budget weights safeguard) (limits admits (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash))
    (few : turns < 2 ^ 64) (any : 1 ≤ budget.batches) (ordered : InOrder (p i))
    (seats : ∀ name (request : Request), let mode := (key name).1; let x := alone (key name).2 request
      Valid mode weights x.prompt x.output → Admits mode [x] → ∀ r ≤ seating.bound mode x, admits mode (company weights safeguard mode x r) ∧ (company weights safeguard mode x r)[seating.slot mode x r]? = some x)
    {mode} (none' : admits mode []) (fits : ∀ mode prompt output, Valid mode weights prompt output → Fits mode prompt output)
    (one : ∀ mode prompt output a b, Valid mode weights prompt output → IsVerdict mode weights safeguard prompt output a → IsVerdict mode weights safeguard prompt output b → a = b)
    {r c files sessions st x out} (inv : Kept modes part Fits key budget weights safeguard p K seating company f i (limits admits (turns + 1)).admits r c files sessions st)
    (holds : (relation key Valid IsVerdict Admits).withLinks.holds x.1 weights safeguard x.2) (taken : (relation key Valid IsVerdict Admits).withLinks.takes x.1 x.2)
    (allowed : CommitAndProve.Preprocessing.renewing budget.links budget.batches turns (sessions.map (·.1)) x)
    (made : out ∈ (((linking modes part Fits (Provider.asRun p K seating company) key).argument.prove (((), ()), key x.1) st x.2).run f).support) :
    Kept modes part Fits key budget weights safeguard p K seating company f i (limits admits (turns + 1)).admits r c files (sessions ++ [(x, out.1)]) out.2 := by
  obtain ⟨view, s, held, slot, a, rfl, rfl, rfl, all⟩ := inv
  obtain ⟨short, within⟩ := allowed
  have short' : (turnsOf (sessions.map (·.1))).length + 1 ≤ turns := by rw [turnsOf, List.length_map]; exact short
  obtain ⟨name, _ | request⟩ := x
  · obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨y, m₅, e'⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    obtain ⟨⟨file, s'⟩, m₂, held', rfl⟩ := link_step m₅
    have e : out = (.inl (linkOf modes part file), some (linkOf modes part file), ⟨weights, safeguard, r, ((⟨i, s'⟩, held'), slot), (turnsOf (sessions.map (·.1))).count .batch, (turnsOf (sessions.map (·.1))).count .link + 1⟩) := by
      rw [mem_done.1 e, mem_pure.1 e']; rfl
    clear made; subst e
    obtain ⟨view', a', hc', hp', hl⟩ := a.link (by rw [turnsOf_links]; exact within) rfl m₂
    have k := (a'.probe has serves few (by simpa using short') (mode := mode) (by simpa [LinkBudget.Allows] using Nat.lt_of_succ_le any) none').2
    rw [hl, List.getLast?_concat, hc', hp'] at k
    refine ⟨view', s', held', slot, ?_⟩
    rw [List.map_append, turnsOf_append]
    refine ⟨a', hc'.symm, hp'.symm, by simp [hl, turnsOf], fun y hy => (List.mem_append.1 hy).elim (all y) fun hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact Keyed.Proof.Serving.passes (verify_linked (l := linkOf modes part file) (model := (cut _ (view.commitment, _)).1) (guard := (cut _ (_, _)).1) k)
  · obtain ⟨valid, bits⟩ := holds request rfl
    obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨y, m₅, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    obtain ⟨d, le, ⟨file, package, s'⟩, m₂, held', rfl⟩ := batch_step m₅
    clear m₅
    obtain ⟨admitted, sits⟩ := seats name request valid (taken request rfl) d le
    generalize seating.slot (key name).1 (alone (key name).2 request) d = at' at *
    obtain ⟨⟨bitCheck, s''⟩, m₄, e'⟩ : ∃ x ∈ ((if request.bits.isSome then ((p i).service weights safeguard).part s' ((turnsOf (sessions.map (·.1))).count .batch) () else pure (none, s')).run (endRule.on f)).support,
        mid = (proofOf file.1 (package at').2 (x.1.map (slotPart (some at'))), ⟨weights, safeguard, r, ((⟨i, x.2⟩, held'), at'), (turnsOf (sessions.map (·.1))).count .batch + 1, (turnsOf (sessions.map (·.1))).count .link⟩) := by
      dsimp only at m₃
      split at m₃ <;> rename_i b <;> simp only [b, if_true, if_false, Bool.false_eq_true] <;> obtain ⟨x, hx, e'⟩ := mem_bind.1 m₃
      · obtain ⟨z, hz, rfl⟩ := part_step hx; exact ⟨z, hz, mem_pure.1 e'⟩
      · obtain rfl := mem_pure.1 hx; exact ⟨_, mem_pure.2 rfl, mem_pure.1 e'⟩
    have e : out = (.inr (view.links.getLast?.map (linkOf modes part), mid.1), view.links.getLast?.map (linkOf modes part), mid.2) := mem_done.1 e
    clear made m₁ m₃; subst e e'
    obtain ⟨view', a', hc', hp', hl, ⟨own, here⟩, before, here', ask⟩ := a.serve (mode := (key name).1) (by rw [LinkBudget.Allows, turnsOf_batches]; exact within) admitted m₂ m₄
    obtain ⟨-, linked, k⟩ := servedAt (Fits := Fits) has (a'.shows serves few (by simpa using short'.trans (Nat.le_succ _))) here (before.trans (hl ▸ rfl)) here'
    have k := k (key name).2 request at' (package at').2 bitCheck (List.mem_map.2 ⟨(_, at'), List.mem_zipIdx_iff_getElem?.2 sits, congrArg (_, ·, _) (ordered _ _ _ _ _ _ _ m₂ at')⟩) ask valid (fits _ _ _ valid) fun b hb b' hb' => one _ _ _ _ _ valid hb' (bits b hb)
    rw [hl, hc', hp'] at k linked
    refine ⟨view', s'', held', at', ?_⟩
    rw [List.map_append, turnsOf_append]
    refine ⟨a', hc'.symm, hp'.symm, by simp [hl, turnsOf], fun y hy => (List.mem_append.1 hy).elim (all y) fun hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact Keyed.Proof.Serving.passes (verify_request linked k)
end Proof
variable {n : ℕ} {p : Fin (n + 1) → Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {K : KeyPlan (Turn Mode Weights Safeguard)} {seating : Seating Mode} {company : Weights → Safeguard → Mode → ClientRequest → ℕ → List ClientRequest}
theorem opens (each : ∀ i, Opens (p i)) : Opens (Provider.asRun p K seating company) := fun w s r h => each r.1.1 w s r.1.2 h
open AsRun.Proof in
/-- **Completeness with links**, with error 0, for the provider as it runs. -/
theorem completeness (has : modes.safeguard = some part) (starts : ∀ i, Starts (p i)) (opened : ∀ i, Opens (p i)) (ordered : ∀ i, InOrder (p i)) {budget : LinkBudget} {turns}
    {admits : Fin (n + 1) → Weights → Safeguard → Mode → List ClientRequest → Prop} (some : 1 ≤ budget.batches ∧ turns < 2 ^ 64)
    (seats : ∀ i weights safeguard name (request : Request), let mode := (key name).1; let x := alone (key name).2 request
      Valid mode weights x.prompt x.output → Admits mode [x] → ∀ r ≤ seating.bound mode x, admits i weights safeguard mode (company weights safeguard mode x r) ∧ (company weights safeguard mode x r)[seating.slot mode x r]? = Option.some x)
    (empty : ∀ i weights safeguard, ∃ mode, admits i weights safeguard mode [])
    (fits : ∀ mode weights prompt output, Valid mode weights prompt output → Fits mode prompt output)
    (one : ∀ mode weights safeguard prompt output a b, Valid mode weights prompt output → IsVerdict mode weights safeguard prompt output a → IsVerdict mode weights safeguard prompt output b → a = b)
    (serves : ∀ i weights safeguard, HoldsInEveryRun (running (p i) budget weights safeguard) (limits (admits i weights safeguard) (turns + 1))
      fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash)) :
    CommitAndProve.Preprocessing.Completeness (relation key Valid IsVerdict Admits).withLinks (linking modes part Fits (Provider.asRun p K seating company) key).argument
      (CommitAndProve.Preprocessing.renewing budget.links budget.batches turns) 0 := by
  refine ⟨opening (opens opened), fun weights safeguard V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  obtain ⟨any, few⟩ := some
  obtain ⟨w', m, e⟩ := keys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨⟨⟨i, r⟩, held⟩, hr, e₁, -, e₂, rfl⟩ := committed m₁ m₂
  replace hr : r ∈ ((p i).sample.run (endRule.on f)).support := by
    have k := derive_support K.derivation _ (Provider.drawn p).sample [] [] _ hr
    obtain ⟨j, k⟩ := mem_sample (f := fun i => (p i).sample.bind fun drawn => .done (⟨i, drawn⟩ : Σ i, (p i).Randomness)) k
    obtain ⟨r', k, e⟩ := mem_bind.1 k
    cases mem_pure.1 e; exact k
  obtain ⟨⟨c, files, s⟩, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts i weights safeguard (endRule.on f)).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩ :)
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₅, rfl⟩ := e₃
  replace e₁ : (cm, π) = cut (headLength modes.model) (((p i).releaseModel weights r).evaluate (endRule.on f)) := e₁
  replace e₂ : (cm', π') = cut (headLength part) (((p i).releaseSafeguard weights safeguard r).evaluate (endRule.on f)) := e₂
  rw [← e₄] at e₁; rw [← e₅] at e₂
  have begun : At ((p i).service weights safeguard) budget endRule f (limits (admits i weights safeguard) (turns + 1)).admits _ [] _ := .start started
  obtain ⟨mode, none'⟩ := empty i weights safeguard
  have once := (begun.probe has (serves i weights safeguard) few (Nat.zero_le _) (mode := mode) any none').1
  obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
  obtain ⟨ivk, _, _, _, _, _, -, -, -, -, all⟩ := loop (A := (linking modes part Fits (Provider.asRun p K seating company) key).argument) (Z := Z) (f := f)
    (start := ((((), ()), fun name => ((((), ()), key name), ((), ()), key name)), cut _ (c, (files.headD CodeToy.Argument.noFiles).weights),
      cut _ ((files.headD CodeToy.Argument.noFiles).safeguardCommitment, (files.headD CodeToy.Argument.noFiles).safeguardWeights)))
    (Kept modes part Fits key budget weights safeguard p K seating company f i (limits (admits i weights safeguard) (turns + 1)).admits (⟨i, r⟩, held) c files)
    (fun v st x out _ inv asked made => Kept.step has (serves i weights safeguard) few any (ordered i) (seats i weights safeguard) none' (fits · weights) (one · weights safeguard) inv (fair v x asked).1 (fair v x asked).2.1 (fair v x asked).2.2 made)
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨_, _, held, 0, begun, rfl, rfl, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  exact ⟨⟨Keyed.Proof.Serving.passes (run_decides once.1), Keyed.Proof.Serving.passes (run_decides once.2)⟩, all⟩
end AsRun
end KL.Keyed
