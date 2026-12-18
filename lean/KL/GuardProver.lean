-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardProver.lean: the honest side with a safeguard: plans, the third debt, provers, and what clients are told and bit checks show. -/
import KL.Guard
import KL.Prover
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat

/-- The one-time plans alone, beside those of the idle batch. -/
def Plans.alone (H : Plans) (branches : ℕ) : Plans :=
  { H with online := fun _ => .replicate branches ⟨[.next false 0, .next false 0, .next false 0, .know true .seal], [], []⟩
           view := ⟨[], [], [], ([], []), [.use (zero (leaf mask [])) [] 0 ⟨-1, [], []⟩, .collect 0 0], [], []⟩ }
/-- A factor that is not 0 at these indices: a coin, or a tie that holds. -/
def unit (e : Env) : Factor → Bool | (.pow .., _) | (.vec _, _) => true | (.tie _, [a, b]) => a.val e = b.val e | _ => false
/-- The leaf stands in one term, beside factors that aren't 0 somewhere. -/
def Claim.pins (c : Claim) (id : ℕ) : Bool := match c.terms.filter (id ∈ ids [·]) with
  | [⟨a, [], (.leaf i, _) :: fs⟩] => i = id ∧ (a = 1 ∨ a = -1) ∧ ∃ l ∈ box (tops (varsOf fs).dedup), fs.all (unit (envAt (varsOf fs).dedup l))
  | _ => false

structure PairPlans extends Plans where
  guard : Plans
  /-- By attempt, a claim that pins the verdict, and why the checks give it. -/
  pin : Bool → Claim × List Step

namespace PairPlans
variable (S : Pair) (H : PairPlans)
def side (guard : Bool) : Plans :=
  (if guard then { H.guard with opens := H.opens, serves := H.serves, spare := H.spare } else H.toPlans).alone (S.side guard).once.rules.length
def begin (second : Bool) : Mind :=
  let h := Plans.start S.toPrograms true second; let col : Var := ⟨S.guard.code.len - 1, 0⟩; let r : Var := ⟨S.guard.rows - 1, 1⟩
  { h with
    z := S.begin, facts := S.index.sure, made := [(guardWts, .witness guardWts)], dep := [guardWord, guardAns, guardZ, guardVal, guardWts].map (·, 0) ++ h.dep
    all := h.all.add ⟨[(S.guard.past guardVal).reid (reidBy [(wts, guardWts)]), evaluated guardWord dom guardVal ⟨(S.guard.codeAt true).n - 1, 2⟩ r col, answered S.guard.code.skip guardAns guardZ guardVal ⟨1, 2⟩ r col], []⟩ }
noncomputable def final (second : Bool) (d : ℕ) : Option Mind := let plan := H.plan true second d
  plan.acts.foldlM (fun h a => h.step S.config (H.owed S.toPrograms true d) plan H.slots H.size a) (begin S second)
/-- What is shown follows from coins, items, both indices and the copies' columns; no tail shows at more points than it has room for. -/
noncomputable def follows : Bool := let ms := S.online false; let z := S.final false
  let first : Known := ⟨S.begin.shown ++ drawn ms ++ ((queried ms).filter (·.2.1 ∈ S.begin.oracles)).map (·.1) ++ H.view.items.filterMap fun | .value id => some id | _ => none,
    H.view.items.flatMap (Item.parts (H.view.answers ++ queried ms))⟩
  ((H.view.solve.foldlM (Known.step S.config ms z) first).any (z.shown ⊆ ·.whole) ∨ first.Fixes S.config ms z H.view) ∧ (∀ q ∈ H.view.answers, q.2.2 ∈ S.begin.shown ++ drawn ms) ∧
  H.view.items.all fun | .rows f _ _ T => H.view.weight f * (H.view.answers.filter (·.2.1 = f)).length + asked ms f ≤ H.view.reach f T | .residue _ _ q _ => q ∈ S.begin.shown ++ drawn ms | _ => true
/-- **The kernel's yes to the honest side.** A check pins the verdict; no mask reads it, nor the string. -/
noncomputable def passes : Bool := (∀ b, (H.side S b).accepts (S.side b)) ∧ S.once.rules.length = S.batch.rules.length ∧ (∀ f ∈ S.begin.oracles, asked (S.online false) f ≤ H.opens) ∧
  H.view.masked S.config (S.final false) S.maskShape ∧
  (S.verdicts ≤ 2 ^ 127 ∧ S.told ∈ S.batch.own.map (·.1) ∧ ∀ second, let z := S.final second; let c := H.pin second
    c.1.pins S.told ∧ c.1.pending = [] ∧ (∀ k ∈ names c.1.terms, k.1 < z.now) ∧ entails z.now (z.checks.filter (!·.shared S.config)) c.1 c.2) ∧ follows S H ∧
  ∀ d < S.batch.rules.length, (∀ i ∈ S.told :: S.index.made.map (·.1), i ∉ ids (H.plan true false d).maskBody) ∧ ∀ second : Bool, (second → (H.plan true second d).hopes = []) ∧
    (H.plan true false d).sameMask (H.plan true second d) ∧
    (H.final S second d).any fun h => h.complete S.config ∧ (¬second → h.look.hides S.toPrograms true H.view ∨ h.Veils (begin S false) S.toPrograms true S.config H.view H.slots H.size [(S.word, givenVal), (S.other, guardVal)])
end PairPlans

noncomputable section
open scoped Classical
namespace Guarded
variable {p : ℕ} [Big p] (S : Guarded p)
/-- The part of the second debt that speaks of verdicts. -/
def Rights : Prop := ∀ mode slot prompt output mine verdict (σ σ' : Leaves (ZMod p)), slot < S.slots → verdict < S.verdicts → S.input mode slot prompt output = some mine →
    (∀ i ∈ S.batch.book.base, σ i = S.batchData mode i) → (∀ i ∉ S.config.own, σ' i = σ i) →
    (∀ q ∈ S.batch.own, σ q.1 = mine q.1 ∧ σ' q.1 = S.reading mode slot verdict q.1) → S.Format (σ wts) → S.Shaped (σ guardWts) →
    (∃ R ∈ S.batch.rules, R.Holds S.toGround σ 0 0) → (∃ R ∈ S.batch.rules, R.Holds S.toGround σ' 0 0) → S.IsRight mode (σ wts) (σ guardWts) prompt output verdict
/-- The facts with which plans begin are true. -/
class Fed : Prop where
  holds : ∀ mode, ∀ f ∈ S.index.sure, f.Says S.toGround (S.batchData mode) 0
abbrev Secrets : Type := S.model.Weights × S.safe.Weights
/-- The honest side of both commitments, the batch's tables, the batches that are taken, and the verdict on a text (an empty slot has the empty text). -/
structure Witnesses where
  model : Witness S.model
  safe : Witness S.safe
  batch : S.Mode → S.Secrets → Texts → Leaves (ZMod p)
  admits : S.Mode → List ClientRequest → Prop
  verdict : S.Mode → S.Secrets → Texts → ℕ → ℕ
variable (H : PairPlans) (W : S.Witnesses)
abbrev plansOf (guard : Bool) : Plans := H.side S.toPair guard
def tables (mode : S.Mode) (x : S.Secrets) (texts : Texts) : Leaves (ZMod p) := update (W.batch mode x texts) guardWts x.2.1
def verdictAt (mode : S.Mode) (x : S.Secrets) (texts : Texts) (slot : ℕ) : ℕ := W.verdict mode x texts slot
/-- **The third debt**: as without a safeguard, and at every slot the rules and promises are met at the bit check's leaves. -/
def Meets : Prop := S.model.Total (S.plansOf H false) W.model ∧ S.safe.Total (S.plansOf H true) W.safe ∧
  ∀ (x : S.Secrets) mode requests, W.admits mode requests ∨ requests = [] → requests.length ≤ S.slots ∧ let texts := System.texts requests
    let ω := S.beside true (S.batchData mode) x.1 (S.tables W mode x texts); let owed := H.owed S.toPrograms true (W.model.branch x.1)
    (∀ P : Props, P.sub owed → (∀ i ∈ P.ids, i ∉ S.config.own) → P.Holds S.toGround ω 0 0) ∧
    (∀ slot, ∀ text ∈ texts[slot]?, S.relation x.1 mode text.1 text.2 → ∀ mine ∈ S.input mode slot text.1 text.2, owed.Holds S.toGround (withOwn S.config ω mine) 0 0) ∧
    ∀ slot < S.slots, S.verdictAt W mode x texts slot < S.verdicts ∧ owed.Holds S.toGround (withOwn S.config ω (S.reading mode slot (S.verdictAt W mode x texts slot))) 0 0

/-- The same for one batch at given secrets. -/
def Met (x : S.Secrets) (mode : S.Mode) (requests : List ClientRequest) : Prop := requests.length ≤ S.slots ∧ let texts := System.texts requests
    let ω := S.beside true (S.batchData mode) x.1 (S.tables W mode x texts); let owed := H.owed S.toPrograms true (W.model.branch x.1)
    (∀ P : Props, P.sub owed → (∀ i ∈ P.ids, i ∉ S.config.own) → P.Holds S.toGround ω 0 0) ∧
    (∀ slot, ∀ text ∈ texts[slot]?, S.relation x.1 mode text.1 text.2 → ∀ mine ∈ S.input mode slot text.1 text.2, owed.Holds S.toGround (withOwn S.config ω mine) 0 0) ∧
    ∀ slot < S.slots, S.verdictAt W mode x texts slot < S.verdicts ∧ owed.Holds S.toGround (withOwn S.config ω (S.reading mode slot (S.verdictAt W mode x texts slot))) 0 0
abbrev Both : Type := S.model.Drawn (S.plansOf H false) × S.safe.Drawn (S.plansOf H true)
abbrev Reel (_ : Guarded p) (H : PairPlans) : Type := Tape p H.slots H.size
def startBoth (mode : S.Mode) (x : S.Secrets) (drawn : S.Both H) (index index' : Bytes) : Leaves (ZMod p) :=
  let τ := S.model.tailOf _ drawn.1 1; let τ' := S.safe.tailOf _ drawn.2 1; fun i =>
  if i = given then S.model.wordOf τ x.1.1 else if i = givenVal then S.model.rowsOf τ x.1.1 else if i = wts then x.1.1
  else if i = guardWord then S.safe.wordOf τ' x.2.1 else if i = guardVal then S.safe.rowsOf τ' x.2.1 else if i = guardWts then x.2.1 else S.seenBoth mode index index' i
/-- A mask, from the tape and its holder's leaves. -/
def sealed (mode : S.Mode) (x : S.Secrets) (tape : S.Reel H) (mine : Leaves (ZMod p)) : Bytes := let plan := H.plan true false (W.model.branch x.1)
  writeLeaf S.maskShape (bodyVal (withOwn S.config (fun i => (plan.randoms.lookup i).elim (S.batchData mode i) fun q => tapeLeaf tape q.1 q.2) mine) 0 plan.maskParams [] plan.maskBody)
def entry (mode : S.Mode) (x : S.Secrets) (tape : S.Reel H) (texts : Texts) (slot : ℕ) : Sealed := let text := texts.getD slot ([], [])
  ⟨S.sealed H W mode x tape ((S.input mode slot text.1 text.2).getD 0), List.replicate 20 0, S.sealed H W mode x tape (S.unveil mode slot), text.1, text.2⟩
/-- Clients in the relation accept, and each slot's verdict is read. -/
def Served (mode : S.Mode) (x : S.Secrets) (tape : S.Reel H) (texts : Texts) (outcome : System.Outcome p) : Prop := ∀ slot < S.slots, let e := S.entry H W mode x tape texts slot
  (S.relation x.1 mode e.prompt e.output → S.client mode outcome slot e.masks e.prompt e.output) ∧ S.read mode outcome slot e.verdictMasks = some (S.verdictAt W mode x texts slot)
def attemptBoth (hoping : Bool) (mode : S.Mode) (x : S.Secrets) (drawn : S.Both H) (tape : S.Reel H) (texts : Texts) (index index' : Bytes) (second : Bool) :
    Iop.Prover ℕ (System.Outcome p) := let plan := H.plan true second (W.model.branch x.1)
  prover S.config S.toGround (S.tables W mode x texts) (tapeLeaf tape) (fun σ ρ => (second, σ, ρ))
    (fun z σ ρ => if hoping then S.hoped plan σ else allPass S.config z σ ρ ∧ S.Served H W mode x tape texts (second, visible z σ, ρ))
    plan.acts (S.online second) S.begin (S.startBoth H mode x drawn index index') 0

variable (T : ServiceTypes) (proof : T.Package → ProofFiles) (safeguard : T.Provider → S.safe.Weights)
abbrev honestKinds : ServiceTypes := S.kinds { T with Randomness := S.Both H } proof
def guardProver (hoping : Bool) (s : S.safe.Weights) (drawn : S.safe.Drawn (S.plansOf H true)) : S.guardScheme.Prover :=
  ⟨s, S.safe.tailOf _ drawn 0, fun _ _ => column S.safe.rows (S.safe.wordOf (S.safe.tailOf _ drawn 1) s.1), fun _ => S.safe.attemptOnce _ W.safe hoping s drawn⟩
def workers (hoping : Bool) : Iop.Provers (T := S.honestKinds H T proof) S.bitChecked S.Secrets fun _ => S.Reel H where
  secrets provider w := (w, safeguard provider)
  randomness drawn := S.model.tailOf _ drawn.1 0
  committers x drawn := ⟨⟨x.1, S.model.tailOf _ drawn.1 0, fun _ _ => column S.model.rows (S.model.wordOf (S.model.tailOf _ drawn.1 1) x.1.1),
    fun _ => S.model.attemptOnce _ W.model hoping x.1 drawn.1⟩, fun _ h => Option.some.inj h ▸ S.guardProver H W hoping x.2 drawn.2⟩
  holds _ _ _ := ⟨rfl, rfl⟩
  prover mode x drawn tape texts := ⟨1, S.entry H W mode x tape texts,
    fun _ data data' second => ([0, second.toUInt8], S.attemptBoth H W hoping mode x drawn tape texts data.1 data'.1 second)⟩
  slot _ i := i
/-- The mask that the check gives. -/
def unsealed (outcome : System.Outcome p) (mine : Leaves (ZMod p)) : Bytes :=
  writeLeaf S.maskShape (bodyVal (withOwn S.config outcome.2.1 mine) outcome.2.2 H.view.maskCheck.1 [] (H.view.maskCheck.2.map Term.neg))
def reports (x : S.Secrets) (mode : S.Mode) (requests : List ClientRequest) : List ℕ := (List.range S.slots).map (S.verdictAt W mode x (System.texts requests))
def customs (first : S.Mode) (hoping : Bool) : Iop.Hiding (S.workers H W T proof safeguard hoping) ℕ where
  sample := PMF.uniformOfFintype (S.Both H)
  tape _ := PMF.uniformOfFintype (S.Reel H)
  first := first
  relation x := S.relation x.1
  reports x mode requests _ := S.reports W x mode requests
  verdictOf := some
  Valid _ := True
  blank := (W.model.blank, W.safe.blank)
  masks mode outcome slot prompt output := (S.input mode slot prompt output).map fun mine => (S.unsealed H outcome mine, List.replicate 20 0)
  verdictMasks mode outcome slot verdict := S.unsealed H outcome (S.reading mode slot (verdict.getD 0))
/-- Colluding clients are told as without a safeguard, the bit check the verdicts. -/
def tells (x : S.Secrets) (batch : Batch S.Mode) : PMF (BatchLeak ℕ) := let corrupted := batch.members.zipIdx.filter (·.1.2)
  PMF.pure ((corrupted.map fun member => decide (S.relation x.1 batch.mode member.1.1.prompt member.1.1.output), corrupted.map (·.2)),
    S.reports W x batch.mode (batch.members.map (·.1)))
/-- First attempts are dropped, or with "hoping" their hopes fail, with chance at most ε. -/
def Seldom (first : S.Mode) (hoping : Bool) (ε : ℝ≥0∞) : Prop := let honest := (S.customs H W T proof safeguard first hoping).honest
  (∀ x coins, ∑' drawn, honest.sample drawn * ((honest.held first x [] coins drawn).map (·.attempt.dropped)).sum ≤ ε) ∧
  ∀ before : Iop.Before _ _, W.admits before.batch.mode (before.batch.members.map (·.1)) ∨ before.batch.members = [] →
    (S.customs H W T proof safeguard first false).honest.KeptOffline before.batch.mode before.secrets before.string before.coins before.randomness →
    ∑' tape, honest.tape before.batch.mode tape * (honest.attempt before tape).2.dropped ≤ ε
end Guarded
end
end KL
