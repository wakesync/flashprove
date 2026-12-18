-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedServes.lean: completeness with links, from a service that serves in every run. -/
import KL.KeyedCut
import KL.KeyedSlotSound
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open scoped ENNReal Classical
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode × ℕ}
  {Valid : Mode → Weights → List Token → List Token → Prop} {IsVerdict : Mode → Weights → Safeguard → List Token → List Token → ℕ → Prop} {Admits : Mode → List ClientRequest → Prop}
namespace Proof.Serving
theorem mem_bind {α β : Type} {h : Hash} {x : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {b} :
    b ∈ ((x >>= f).run h).support ↔ ∃ a ∈ (x.run h).support, b ∈ ((f a).run h).support := by
  rw [show x >>= f = x.bind f from rfl, through_run_bind, PMF.mem_support_bind_iff]
theorem mem_pure {α : Type} {h : Hash} {a b : α} : b ∈ ((pure a : RandomizedOracleAlgorithm α).run h).support ↔ b = a := PMF.mem_support_pure_iff ..
/-- Views and states that batches and asks can reach at one hash function. -/
inductive Reach {I : Interface} (S : Service I) (h : Hash) (admits : I.Mode → List ClientRequest → Prop) : ServiceView I → S.State → Prop
  | start {c p st} : (c, p, st) ∈ (S.start.run h).support → Reach S h admits { commitment := c, published := p } st
  | batch {view st b shown st'} : Reach S h admits view st → admits b.mode (b.members.map (·.1)) → (shown, st') ∈ ((S.world.batch st b).run h).support →
      Reach S h admits { view with batches := view.batches ++ [shown] } st'
  | part {view st n ask a st'} : Reach S h admits view st → n < view.batches.length → (a, st') ∈ ((S.part st n ask).run h).support →
      Reach S h admits { view with parts := view.parts ++ [(n, ask, a)] } st'
/-- A path is the start of a run whose adversary asks no query. -/
theorem Reach.script {I : Interface} {S : Service I} {h admits view st} (r : Reach S h admits view st) :
    ∃ (bs : List (VerifiableInference.Batch I.Mode)) (wrap : Adversary I → Adversary I), bs.length = view.batches.length ∧ (∀ b ∈ bs, admits b.mode (b.members.map (·.1))) ∧
      (∀ A q p, A.Bounded q p view.batches.length → (wrap A).Bounded q (p + view.parts.length) 0) ∧
      ∀ sched A n, (∀ v : ServiceView I, v.batches.length < bs.length → sched v = bs[v.batches.length]?) →
        ((S.world.steps sched A n view st).run h).support ⊆ ((S.world.experiment sched (fun _ _ => wrap A) (n + bs.length)).run h).support := by
  induction r with
  | start m => exact ⟨[], id, rfl, nofun, fun _ _ _ b => b, fun sched A n _ x hx => mem_bind.2 ⟨_, m, hx⟩⟩
  | @batch view st b shown st' _ fits m ih =>
    obtain ⟨bs, wrap, len, all, bound, sub⟩ := ih
    refine ⟨bs ++ [b], fun A => wrap (.nextBatch fun _ => A), by simp [len], ?_, fun A q p k => bound _ _ _ fun _ => by simpa using k, fun sched A n same x hx => ?_⟩
    · intro b' mem; rcases List.mem_append.1 mem with k | k
      · exact all _ k
      · rw [List.mem_singleton.1 k]; exact fits
    · rw [List.length_append, List.length_singleton, ← Nat.add_assoc, Nat.add_right_comm]
      refine sub sched _ (n + 1) (fun v lt => ?_) ?_
      · rw [same v (by simp; omega), List.getElem?_append_left lt]
      · have : sched view = some b := by rw [same view (by simp [len]), ← len]; simp
        rw [World.steps, this]; exact mem_bind.2 ⟨_, m, hx⟩
  | @part view st i ask a st' _ seen m ih =>
    obtain ⟨bs, wrap, len, all, bound, sub⟩ := ih
    refine ⟨bs, fun A => wrap (.askPart i ask fun _ => A), len, all, fun A q p k => ?_, fun sched A n same x hx => sub sched _ n same ?_⟩
    · rw [List.length_append, List.length_singleton, ← Nat.add_assoc, Nat.add_right_comm]
      exact bound _ _ _ ⟨Nat.succ_pos _, seen, fun _ => k⟩
    · rw [World.steps]; exact mem_bind.2 ⟨_, m, hx⟩
theorem Reach.holds {I : Interface} {S : Service I} {limits : Limits I.Mode} {property h view st} (every : HoldsInEveryRun S limits property) (r : Reach S h limits.admits view st)
    (few : view.batches.length ≤ limits.batches) (few' : view.parts.length ≤ limits.parts) : property h view := by
  obtain ⟨bs, wrap, len, all, bound, sub⟩ := r.script
  have b := bound .stop limits.queries (limits.parts - view.parts.length) trivial
  rw [Nat.sub_add_cancel few'] at b
  exact every ⟨fun v => bs[v.batches.length]?, fun _ _ => wrap .stop, 0 + bs.length, fun v b m => all b (List.mem_of_getElem? m), fun _ _ => b, by omega⟩ h view
    (sub _ .stop 0 (fun _ _ => rfl) (mem_pure.2 rfl))
section
variable {I : Interface} {L : Type} (S : LinkingService I L) (budget : LinkBudget) (rule : HashRule) (h : Hash) (admits : Option I.Mode → List ClientRequest → Prop)
/-- A reachable point of the service with links, with at most one ask a turn. -/
structure At (view : ServiceView (I.withLinks L)) (t : List Served) (st : S.State) : Prop where
  reach : Reach ((S.within budget).underRule rule) h admits view (t, st)
  turns : view.turns = t
  count : view.withoutLinks.batches.length = t.count .batch
  parts : view.parts.length ≤ t.length
variable {S budget rule h admits} {view : ServiceView (I.withLinks L)} {t : List Served} {st : S.State}
theorem At.length (a : At S budget rule h admits view t st) : view.batches.length = t.length := by rw [← a.turns, ServiceView.turns, List.length_map]
theorem At.start {c p} (m : (c, p, st) ∈ (S.start.run (rule.on h)).support) : At S budget rule h admits { commitment := c, published := p } [] st :=
  ⟨.start (by simp only [Service.underRule, run_underRule]; exact mem_bind.2 ⟨_, m, mem_pure.2 rfl⟩), rfl, rfl, le_rfl⟩
theorem At.link (a : At S budget rule h admits view t st) (allows : t.count .link < budget.links) (fits : admits none []) {file st'}
    (m : (file, st') ∈ ((S.link st (t.count .link + 1)).run (rule.on h)).support) :
    ∃ view', At S budget rule h admits view' (t ++ [.link]) st' ∧ view'.commitment = view.commitment ∧ view'.published = view.published ∧ view'.links = view.links ++ [file] := by
  refine ⟨{ view with batches := view.batches ++ [(none, some (.inr file), [])] }, ⟨.batch (b := ⟨none, []⟩) a.reach fits (mem_bind.2 ⟨(some (.inr file), fun _ => none, t ++ [.link], st'), ?_, mem_pure.2 rfl⟩), ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · simp only [Service.underRule, run_underRule, LinkingService.within]
    rw [if_pos (show budget.Allows t (none : Option I.Mode) from allows)]; exact mem_bind.2 ⟨_, m, mem_pure.2 rfl⟩
  · rw [← a.turns]; simp [ServiceView.turns]
  · simpa [ServiceView.withoutLinks] using a.count
  · simpa using a.parts.trans (Nat.le_succ _)
  · simp [ServiceView.links]
theorem At.serve (a : At S budget rule h admits view t st) {mode : I.Mode} (allows : budget.Allows t (some mode)) {requests} (fits : admits (some mode) requests) {file package st'}
    (m : (file, package, st') ∈ ((S.batch st mode requests).run (rule.on h)).support) {asked : Bool} {ask answer st''}
    (m' : (answer, st'') ∈ ((if asked then S.part st' (t.count .batch) ask else pure (none, st')).run (rule.on h)).support) :
    ∃ view', At S budget rule h admits view' (t ++ [.batch]) st'' ∧ view'.commitment = view.commitment ∧ view'.published = view.published ∧ view'.links = view.links ∧
      (∃ own, view'.batches[t.length]? = some (some mode, some (.inl file), own)) ∧ view'.linkBefore t.length = view.links.getLast? ∧
      view'.withoutLinks.batches[t.count .batch]? = some (mode, file, requests.zipIdx.map fun x => (x.1, package x.2)) ∧ (asked → (t.count .batch, ask, answer) ∈ view'.withoutLinks.parts) := by
  let own : List (ClientRequest × Option I.Package) := requests.zipIdx.map fun x => (x.1, some (package x.2))
  let v : ServiceView (I.withLinks L) := { view with batches := view.batches ++ [(some mode, some (.inl file), own)] }
  have back : (requests.map (·, true)).map (·.1) = requests := by simp [Function.comp_def]
  have r : Reach ((S.within budget).underRule rule) h admits v (t ++ [.batch], st') := by
    refine .batch (b := ⟨some mode, requests.map (·, true)⟩) a.reach (back.symm ▸ fits) (mem_bind.2 ⟨(some (.inl file), fun i => some (package i), t ++ [.batch], st'), ?_, mem_pure.2 ?_⟩)
    · simp only [Service.underRule, run_underRule, LinkingService.within, back]
      rw [if_pos allows]; exact mem_bind.2 ⟨_, m, mem_pure.2 rfl⟩
    · simp [own, List.zipIdx_map, List.filter_map, Function.comp_def]; rfl
  have turns : v.turns = t ++ [.batch] := by rw [← a.turns]; simp [v, ServiceView.turns]
  have wl : v.withoutLinks.batches = view.withoutLinks.batches ++ [(mode, file, requests.zipIdx.map fun x => (x.1, package x.2))] := by
    simp [v, own, ServiceView.withoutLinks, List.filterMap_map, Function.comp_def]
  have count : v.withoutLinks.batches.length = (t ++ [Served.batch]).count .batch := by simp [wl, a.count]
  have links : v.links = view.links := by simp [v, ServiceView.links]
  have here : v.batches[t.length]? = some (some mode, some (.inl file), own) := by simp [v, ← a.length]
  have before : v.linkBefore t.length = view.links.getLast? := by simp [v, ServiceView.linkBefore, ← a.length, ServiceView.links]
  have here' : v.withoutLinks.batches[t.count .batch]? = some (mode, file, requests.zipIdx.map fun x => (x.1, package x.2)) := by simp [wl, ← a.count]
  have number : batchAt (t ++ [.batch]) t.length = some (t.count .batch) := by simp [batchAt]
  cases asked with
  | false =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (mem_pure.1 m')
    exact ⟨v, ⟨r, turns, count, by simpa using a.parts.trans (Nat.le_succ _)⟩, rfl, rfl, links, ⟨_, here⟩, before, here', nofun⟩
  | true =>
    refine ⟨{ v with parts := v.parts ++ [(t.length, ask, answer)] }, ⟨.part r (by simp [v, a.length]) ?_, turns, count, by simpa using a.parts⟩, rfl, rfl, links, ⟨_, here⟩, before, here', fun _ => ?_⟩
    · simp only [Service.underRule, run_underRule, LinkingService.within, number, Option.elim]
      exact mem_bind.2 ⟨_, m', mem_pure.2 rfl⟩
    · exact List.mem_filterMap.2 ⟨(t.length, ask, answer), by simp, by rw [show ServiceView.turns { v with parts := v.parts ++ [(t.length, ask, answer)] } = _ from turns]; simp only [number, Option.map_some]⟩
end
variable (modes part) in
/-- Both one-time files pass. -/
def Once (g : Hash) (model safeguard : Sealed × Bytes) : Prop :=
  Check.at g (checkOnce modes.model modes.randomString 0 model.1 model.2) = some () ∧ Check.at g (checkOnce part modes.randomString 0 safeguard.1 safeguard.2) = some ()
variable (modes part) in
/-- The link passes, if there is one. -/
def Linked (g : Hash) (c c' : Commitment) (link : Option ((Bytes × Bytes) × Bytes × Bytes)) : Prop :=
  ∀ l ∈ link, Check.at g (checkOnce (modes.model.via modes.modelLink) modes.randomString 1 (c, l.1.1) l.2.1) = some () ∧
    Check.at g (checkOnce (part.via modes.safeguardLink) modes.randomString 1 (c', l.1.2) l.2.2) = some ()
theorem once_mark {Name Secret : Type} [DecidableEq Name] {part : Committed Name Secret} {g pieces mark n c file}
    (yes : Check.at g (checkOnce part pieces mark (cut n (c, file)).1 (cut n (c, file)).2) = some ()) : file.head? = some mark := by
  simp only [checkOnce, Check.at_bind, Check.at_guard] at yes
  split at yes
  · rename_i k; cases file <;> cases n <;> simp_all [cut]
  · simp at yes
variable {g : Hash} {budget weights safeguard} {view : ServiceView ((face Mode).withLinks (List ProofFiles))}
/-- **One served batch**: the one-time files and the last link pass, and so does a right request in the first slot. -/
theorem served (has : modes.safeguard = some part) (serves : Serves modes part Valid IsVerdict budget weights safeguard g view) {turn i : ℕ} {mode file own packages}
    (here : view.batches[turn]? = some (some mode, some (.inl file), own)) (last : view.linkBefore turn = view.links.getLast?) (here' : view.withoutLinks.batches[i]? = some (mode, file, packages)) :
    let setup := view.published.headD CodeToy.Argument.noFiles; let link := view.links.getLast?.map (linkOf modes part)
    let model := cut (headLength modes.model) (view.commitment, setup.weights); let guard := cut (headLength part) (setup.safeguardCommitment, setup.safeguardWeights)
    Once modes part g model guard ∧ Linked modes part g model.1.1 guard.1.1 link ∧
      ∀ scoreClass (request : Request) mine bitCheck, let prompt := scoreClass :: request.words
        (alone scoreClass request, 0, mine) ∈ packages → (request.bits.isSome → (i, (), bitCheck) ∈ view.withoutLinks.parts) → Valid mode weights prompt request.reply → Fits mode prompt request.reply →
        (∀ bits ∈ request.bits, ∀ b, IsVerdict mode weights safeguard prompt request.reply b → b = bits) →
        Check.at g (checkRequest modes part Fits mode scoreClass (model.1.1, link.elim model.1.2 (·.1.1)) (guard.1.1, link.elim guard.1.2 (·.1.2)) request (proofOf file.1 mine bitCheck)) = some () := by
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
  refine ⟨once, linked, fun scoreClass request mine answer => ?_⟩
  intro prompt mem asked valid fits one
  obtain ⟨lt, verdict, client, rfl, slotIs, check⟩ := each _ _ _ mem valid
  have files : whole model guard (proofOf file.1 (some client) answer) = { file.1 with weights := setup.weights, safeguardWeights := setup.safeguardWeights, client } := by
    simp only [whole, proofOf, model, guard, cut, List.take_append_drop, Option.getD_some, same]
  refine (request_iff has g once linked mode scoreClass request _).2 ⟨fits, ?_, fun bits hb => ⟨((List.range (modes.at mode).slots).map fun i => (i, verdicts i)).take 1, ?_, ?_⟩⟩
  · rw [files]; simp only [held] at check; exact check
  · rw [asks _ (asked (by rw [show request.bits = some bits from hb]; rfl))] at files ⊢
    rw [files]; rw [held', empty] at bitCheck; exact OwnSlot.bitCheckLinked_first bitCheck 1
  · rw [← one bits hb _ verdict]; simp only [proofOf, Option.getD_some, slotIs]
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero lt.ne'
    rw [show (modes.batch mode).slots = n + 1 from e, List.range_succ_eq_map]; rfl
theorem run_ruled {α : Type} (f : Hash) (x : RandomizedOracleAlgorithm α) : (ruled x).run f = x.run (endRule.on f) := by
  rw [ruled, RandomizedOracleAlgorithm.run_toCommitAndProve, run_underRule]
theorem run_decides {f : Hash} {check : Check Unit} (yes : Check.at (endRule.on f) check = some ()) : (decides check).run f = PMF.pure true := by
  rw [decides, run_ruled, through_run_step, evaluate_bind, evaluate_pure]; exact congrArg (fun x => PMF.pure x.isSome) yes
theorem passes {f : Hash} {check : CommitAndProve.OracleAlgorithm 256 Bool} (yes : check.run f = PMF.pure true) : CommitAndProve.Preprocessing.Passes f check := by
  simp [CommitAndProve.Preprocessing.Passes, CommitAndProve.PrCoins, yes, CommitAndProve.prob_pure]
theorem mem_then {α β : Type} {f : Hash} {x : CommitAndProve.OracleAlgorithm 256 α} {k : α → CommitAndProve.OracleAlgorithm 256 β} {b} :
    b ∈ ((x.bind k).run f).support ↔ ∃ a ∈ (x.run f).support, b ∈ ((k a).run f).support := by rw [CommitAndProve.run_bind, PMF.mem_support_bind_iff]
theorem mem_done {α : Type} {f : Hash} {a b : α} : b ∈ ((CommitAndProve.OracleAlgorithm.pure a : CommitAndProve.OracleAlgorithm 256 α).run f).support ↔ b = a := PMF.mem_support_pure_iff ..
/-- What each proof keeps, the loop keeps. -/
theorem loop {K M G R : Type} {A : Argument 256 K M G R} {Z : A.Environment} {f : Hash} {start} (Inv : List ((K × R) × A.Proof) → A.State → Prop)
    (step : ∀ (v : A.View) st x out, v.ivk = start → Inv v.sessions st → Z v = some x → out ∈ ((A.prove (start.1.2 x.1).1 st x.2).run f).support → Inv (v.sessions ++ [(x, out.1)]) out.2) :
    ∀ V (v : A.View) st, v.ivk = start → Inv v.sessions st → ∀ w ∈ ((CommitAndProve.Preprocessing.realLoop A Z V v st).run f).support, w.ivk = start ∧ ∃ st, Inv w.sessions st := by
  intro V
  induction V with
  | halt => intro v st e k w m; obtain rfl := mem_done.1 m; exact ⟨e, st, k⟩
  | query q next ih => exact fun v st e k w m => ih _ _ st (by exact e) (by exact k) w m
  | sample n next ih => intro v st e k w m; obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih _ _ st (by exact e) (by exact k) w m
  | request next ih =>
    intro v st e k w m
    rw [CommitAndProve.Preprocessing.realLoop] at m
    split at m
    · obtain rfl := mem_done.1 m; exact ⟨e, st, k⟩
    · rename_i x hx
      obtain ⟨out, made, m⟩ := mem_then.1 m
      exact ih _ _ _ _ (by exact e) (step v st x out e k hx (e ▸ made)) w m
/-- The turns of the service that these requests take. -/
def turnsOf {K R : Type} (served : List (K × Option R)) : List Served := served.map fun x => if x.2.isSome then .batch else .link
theorem turnsOf_links {K R : Type} (served : List (K × Option R)) : (turnsOf served).count .link = served.countP (·.2.isNone) := by
  induction served with
  | nil => rfl
  | cons x rest ih => obtain ⟨k, _ | r⟩ := x <;> simp_all [turnsOf]
theorem turnsOf_batches {K R : Type} (served : List (K × Option R)) : ((turnsOf served).reverse.takeWhile (· ≠ .link)).count .batch = (served.reverse.takeWhile (·.2.isSome)).length := by
  rw [turnsOf, ← List.map_reverse]
  induction served.reverse with
  | nil => rfl
  | cons x rest ih => obtain ⟨k, _ | r⟩ := x <;> simp_all
theorem turnsOf_append {K R : Type} (a b : List (K × Option R)) : turnsOf (a ++ b) = turnsOf a ++ turnsOf b := List.map_append
section
variable {turns : ℕ} {admits : Mode → List ClientRequest → Prop} {f : Hash} (has : modes.safeguard = some part)
  (serves : HoldsInEveryRun (running provider budget weights safeguard) (limits admits (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash))
  (few : turns < 2 ^ 64) {t st}
include serves few in
theorem At.shows (a : At (provider.service weights safeguard) budget endRule f (limits admits (turns + 1)).admits view t st) (le : t.length ≤ turns + 1) :
    Serves modes part Valid IsVerdict budget weights safeguard (endRule.on f) view :=
  Reach.holds (h := f) serves a.reach (a.length.le.trans le) (a.parts.trans (le.trans (show turns + 1 ≤ 2 ^ 64 from few)))
include has serves few in
/-- **The probe**: one more batch, an empty one, shows that the one-time files and the last link pass. -/
theorem At.probe (a : At (provider.service weights safeguard) budget endRule f (limits admits (turns + 1)).admits view t st) (le : t.length ≤ turns) {mode : Mode}
    (allows : budget.Allows t (some mode)) (empty : admits mode []) : let setup := view.published.headD CodeToy.Argument.noFiles
    Once modes part (endRule.on f) (cut (headLength modes.model) (view.commitment, setup.weights)) (cut (headLength part) (setup.safeguardCommitment, setup.safeguardWeights)) ∧
      Linked modes part (endRule.on f) view.commitment setup.safeguardCommitment (view.links.getLast?.map (linkOf modes part)) := by
  obtain ⟨⟨file, package, st'⟩, m⟩ := (((provider.service weights safeguard).batch st mode []).run (endRule.on f)).support_nonempty
  obtain ⟨v, a', c, p, l, ⟨own, here⟩, before, here', -⟩ := a.serve allows (requests := []) empty m (asked := false) (ask := ()) (mem_pure.2 rfl)
  have k := served (Fits := fun _ _ _ => True) has (a'.shows serves few (by simpa using le)) here (before.trans (l ▸ rfl)) here'
  rw [c, p, l] at k
  exact ⟨k.1, k.2.1⟩
end
/-- What the two commit steps return. -/
theorem committed {f : Hash} {cm π mst cm' π' st} (m : (cm, π, mst) ∈ (((linking modes part Fits provider key).argument.commitModel () weights).run f).support)
    (m' : (cm', π', st) ∈ (((linking modes part Fits provider key).argument.commitSafeguards () mst safeguard).run f).support) :
    ∃ r ∈ (provider.sample.run (endRule.on f)).support, (cm, π) = cut (headLength modes.model) ((provider.releaseModel weights r).evaluate (endRule.on f)) ∧ mst = (weights, r) ∧
      (cm', π') = cut (headLength part) ((provider.releaseSafeguard weights safeguard r).evaluate (endRule.on f)) ∧ st = (none, ⟨weights, safeguard, r, provider.begin weights safeguard r, 0, 0⟩) := by
  obtain ⟨r, hr, m⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain ⟨x, hx, m⟩ := mem_bind.1 m
  rw [through_run_step, PMF.mem_support_pure_iff] at hx
  obtain ⟨rfl, rfl, rfl⟩ := mem_pure.1 m
  obtain ⟨out, m', e⟩ := mem_then.1 m'
  obtain ⟨y, hy, m'⟩ := mem_bind.1 ((run_ruled f _) ▸ m' :)
  rw [through_run_step, PMF.mem_support_pure_iff] at hy
  obtain rfl := mem_pure.1 m'
  obtain ⟨rfl, rfl, rfl⟩ := mem_done.1 e
  exact ⟨r, hr, hx ▸ rfl, rfl, hy ▸ rfl, rfl⟩
theorem never {α : Type} {x : CommitAndProve.OracleAlgorithm 256 α} {E : Hash → Set α} (k : ∀ f, ∀ a ∈ (x.run f).support, a ∉ E f) : CommitAndProve.Pr x E ≤ 0 :=
  le_of_eq ((MeasureTheory.lintegral_congr fun f => (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 (k f))).trans MeasureTheory.lintegral_zero)
theorem keys {α : Type} {rest : (linking modes part Fits provider key).argument.Keys → CommitAndProve.OracleAlgorithm 256 α} {f : Hash} {out}
    (m : out ∈ (((linking modes part Fits provider key).argument.withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => ((((), ()), key name), ((), ()), key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem opening (opens : Opens provider) (weights safeguard) : CommitAndProve.Pr (CommitAndProve.Preprocessing.openExp (linking modes part Fits provider key).argument weights safeguard) (fun _ => {some false}) ≤ 0 := by
  refine never fun f out m₀ bad => ?_
  obtain ⟨yes, m, rfl⟩ := keys m₀
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, -, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl⟩ := committed m₁ m₂
  obtain ⟨a, ha, m⟩ := mem_then.1 m
  obtain ⟨b, hb, m⟩ := mem_then.1 m
  have ha := (run_ruled f _) ▸ ha
  have hb := (run_ruled f _) ▸ hb
  rw [through_run_step, PMF.mem_support_pure_iff, evaluate_bind, evaluate_pure] at ha
  rw [through_run_step, PMF.mem_support_pure_iff, evaluate_bind, evaluate_pure] at hb
  rw [mem_done.1 m, ha.trans (decide_eq_true (opens weights safeguard r _).1.symm), hb.trans (decide_eq_true (opens weights safeguard r _).2.symm)] at bad
  cases bad
theorem verify_link {f : Hash} {ck} {model guard : Sealed} {l : (Bytes × Bytes) × Bytes × Bytes} (k : Linked modes part (endRule.on f) model.1 guard.1 (some l)) :
    ((linking modes part Fits provider key).verifyLink ck model guard l.1 l.2).run f = PMF.pure true :=
  run_decides (by rw [Check.at_bind, (k l rfl).1]; exact (k l rfl).2)
theorem verify_request {f : Hash} {model guard : Sealed} {link : Option ((Bytes × Bytes) × Bytes × Bytes)} {name request proof} (linked : Linked modes part (endRule.on f) model.1 guard.1 link)
    (k : Check.at (endRule.on f) (checkRequest modes part Fits (key name).1 (key name).2 (model.1, link.elim model.2 (·.1.1)) (guard.1, link.elim guard.2 (·.1.2)) request proof) = some ()) :
    ((linking modes part Fits provider key).argument.verify (((), ()), key name) model guard (some request) (.inr (link, proof))).run f = PMF.pure true := by
  cases link with
  | none => exact run_decides k
  | some l =>
    refine (CommitAndProve.run_bind ..).trans ?_
    rw [verify_link linked, PMF.pure_bind]
    refine (CommitAndProve.run_bind ..).trans ?_
    exact (congrArg (PMF.bind · _) (run_decides k)).trans (PMF.pure_bind ..)
variable (modes part Fits provider key budget weights safeguard) in
/-- The provider's state is that of a reachable point of the service, and every proof so far passes. -/
def Kept (f : Hash) (admits : Option Mode → List ClientRequest → Prop) (r : provider.Randomness) (c : Commitment) (files : List ProofFiles)
    (sessions : List ((Key × Option Request) × (linking modes part Fits provider key).argument.Proof)) (st : (linking modes part Fits provider key).argument.State) : Prop :=
  ∃ view s, let t := turnsOf (sessions.map (·.1)); let setup := files.headD CodeToy.Argument.noFiles
    At (provider.service weights safeguard) budget endRule f admits view t s ∧ c = view.commitment ∧ files = view.published ∧
      st = (view.links.getLast?.map (linkOf modes part), ⟨weights, safeguard, r, s, t.count .batch, t.count .link⟩) ∧
      ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linking modes part Fits provider key).argument.verify (((), ()), key x.1.1)
        (cut (headLength modes.model) (c, setup.weights)).1 (cut (headLength part) (setup.safeguardCommitment, setup.safeguardWeights)).1 x.1.2 x.2)
theorem Kept.step {turns : ℕ} {admits : Mode → List ClientRequest → Prop} {f : Hash} (has : modes.safeguard = some part)
    (serves : HoldsInEveryRun (running provider budget weights safeguard) (limits admits (turns + 1)) fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash))
    (few : turns < 2 ^ 64) (any : 1 ≤ budget.batches) (first : FirstSlot provider) (takes : Takes key Valid Admits admits weights) {mode} (none' : admits mode [])
    (fits : ∀ mode prompt output, Valid mode weights prompt output → Fits mode prompt output)
    (one : ∀ mode prompt output a b, Valid mode weights prompt output → IsVerdict mode weights safeguard prompt output a → IsVerdict mode weights safeguard prompt output b → a = b)
    {r c files sessions st x out} (inv : Kept modes part Fits provider key budget weights safeguard f (limits admits (turns + 1)).admits r c files sessions st)
    (holds : (relation key Valid IsVerdict Admits).withLinks.holds x.1 weights safeguard x.2) (taken : (relation key Valid IsVerdict Admits).withLinks.takes x.1 x.2)
    (allowed : CommitAndProve.Preprocessing.renewing budget.links budget.batches turns (sessions.map (·.1)) x)
    (made : out ∈ (((linking modes part Fits provider key).argument.prove (((), ()), key x.1) st x.2).run f).support) :
    Kept modes part Fits provider key budget weights safeguard f (limits admits (turns + 1)).admits r c files (sessions ++ [(x, out.1)]) out.2 := by
  obtain ⟨view, s, a, rfl, rfl, rfl, all⟩ := inv
  obtain ⟨short, within⟩ := allowed
  have short' : (turnsOf (sessions.map (·.1))).length + 1 ≤ turns := by rw [turnsOf, List.length_map]; exact short
  obtain ⟨name, _ | request⟩ := x
  · obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨⟨file, s'⟩, m₂, e'⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    have e : out = (.inl (linkOf modes part file), some (linkOf modes part file), ⟨weights, safeguard, r, s', (turnsOf (sessions.map (·.1))).count .batch, (turnsOf (sessions.map (·.1))).count .link + 1⟩) := by
      rw [mem_done.1 e, mem_pure.1 e']; rfl
    clear made; subst e
    obtain ⟨view', a', hc', hp', hl⟩ := a.link (by rw [turnsOf_links]; exact within) rfl m₂
    have k := (a'.probe has serves few (by simpa using short') (mode := mode) (by simpa [LinkBudget.Allows] using Nat.lt_of_succ_le any) none').2
    rw [hl, List.getLast?_concat, hc', hp'] at k
    refine ⟨view', s', ?_⟩
    rw [List.map_append, turnsOf_append]
    refine ⟨a', hc'.symm, hp'.symm, by simp [hl, turnsOf], fun y hy => (List.mem_append.1 hy).elim (all y) fun hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact passes (verify_link (provider := provider) (key := key) (Fits := Fits) (ck := ((), ())) k)
  · obtain ⟨valid, bits⟩ := holds request rfl
    obtain ⟨mid, m₁, e⟩ := mem_then.1 made
    obtain ⟨⟨file, package, s'⟩, m₂, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
    obtain ⟨⟨bitCheck, s''⟩, m₄, e'⟩ : ∃ x ∈ ((if request.bits.isSome then (provider.service weights safeguard).part s' ((turnsOf (sessions.map (·.1))).count .batch) () else pure (none, s')).run (endRule.on f)).support,
        mid = (proofOf file.1 (package 0).2 x.1, ⟨weights, safeguard, r, x.2, (turnsOf (sessions.map (·.1))).count .batch + 1, (turnsOf (sessions.map (·.1))).count .link⟩) := by
      dsimp only at m₃
      split at m₃ <;> rename_i b <;> simp only [b, if_true, if_false, Bool.false_eq_true] <;> obtain ⟨x, hx, e'⟩ := mem_bind.1 m₃ <;> exact ⟨x, hx, mem_pure.1 e'⟩
    have e : out = (.inr (view.links.getLast?.map (linkOf modes part), mid.1), view.links.getLast?.map (linkOf modes part), mid.2) := mem_done.1 e
    clear made m₁ m₃; subst e e'
    obtain ⟨view', a', hc', hp', hl, ⟨own, here⟩, before, here', ask⟩ := a.serve (mode := (key name).1) (by rw [LinkBudget.Allows, turnsOf_batches]; exact within) (takes name request valid (taken request rfl)) m₂ m₄
    obtain ⟨-, linked, k⟩ := served (Fits := Fits) has (a'.shows serves few (by simpa using short'.trans (Nat.le_succ _))) here (before.trans (hl ▸ rfl)) here'
    have k := k (key name).2 request (package 0).2 bitCheck (List.mem_singleton.2 (congrArg (_, ·, _) (first _ _ _ _ _ _ _ m₂).symm)) ask valid (fits _ _ _ valid) fun b hb b' hb' => one _ _ _ _ _ valid hb' (bits b hb)
    rw [hl, hc', hp'] at k linked
    refine ⟨view', s'', ?_⟩
    rw [List.map_append, turnsOf_append]
    refine ⟨a', hc'.symm, hp'.symm, by simp [hl, turnsOf], fun y hy => (List.mem_append.1 hy).elim (all y) fun hy => ?_⟩
    obtain rfl := List.mem_singleton.1 hy
    exact passes (verify_request linked k)
end Proof.Serving
open Proof.Serving in
/-- **Completeness with links**, with error 0. -/
theorem completeness (plain : Plain modes part) (starts : Starts provider) (opens : Opens provider) (first : FirstSlot provider) {budget : LinkBudget} {turns} {admits : Weights → Safeguard → Mode → List ClientRequest → Prop}
    (some : 1 ≤ budget.batches ∧ 2 ≤ turns ∧ turns < 2 ^ 64) (takes : ∀ weights safeguard, Takes key Valid Admits (admits weights safeguard) weights)
    (empty : ∀ weights safeguard, ∃ mode, admits weights safeguard mode [])
    (fits : ∀ mode weights prompt output, Valid mode weights prompt output → Fits mode prompt output)
    (one : ∀ mode weights safeguard prompt output a b, Valid mode weights prompt output → IsVerdict mode weights safeguard prompt output a → IsVerdict mode weights safeguard prompt output b → a = b)
    (serves : ∀ weights safeguard, HoldsInEveryRun (running provider budget weights safeguard) (limits (admits weights safeguard) (turns + 1))
      fun hash => Serves modes part Valid IsVerdict budget weights safeguard (endRule.on hash)) :
    CommitAndProve.Preprocessing.Completeness (relation key Valid IsVerdict Admits).withLinks (linking modes part Fits provider key).argument
      (CommitAndProve.Preprocessing.renewing budget.links budget.batches turns) 0 := by
  refine ⟨opening opens, fun weights safeguard V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  obtain ⟨any, -, few⟩ := some
  obtain ⟨w', m, e⟩ := keys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, hr, e₁, -, e₂, rfl⟩ := committed m₁ m₂
  obtain ⟨⟨c, files, s⟩, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts weights safeguard (endRule.on f)).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩ :)
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₅, rfl⟩ := e₃
  rw [← e₄] at e₁; rw [← e₅] at e₂
  have begun : At (provider.service weights safeguard) budget endRule f (limits (admits weights safeguard) (turns + 1)).admits _ [] _ := .start started
  obtain ⟨mode, none'⟩ := empty weights safeguard
  have once := (begun.probe plain.has (serves weights safeguard) few (Nat.zero_le _) (mode := mode) any none').1
  obtain ⟨rfl, rfl⟩ := e₁; obtain ⟨rfl, rfl⟩ := e₂
  obtain ⟨ivk, _, _, _, -, -, -, -, all⟩ := loop (A := (linking modes part Fits provider key).argument) (Z := Z) (f := f)
    (start := ((((), ()), fun name => ((((), ()), key name), ((), ()), key name)), cut _ (c, (files.headD CodeToy.Argument.noFiles).weights),
      cut _ ((files.headD CodeToy.Argument.noFiles).safeguardCommitment, (files.headD CodeToy.Argument.noFiles).safeguardWeights)))
    (Kept modes part Fits provider key budget weights safeguard f (limits (admits weights safeguard) (turns + 1)).admits r c files)
    (fun v st x out _ inv asked made => Kept.step plain.has (serves weights safeguard) few any first (takes weights safeguard) none' (fits · weights) (one · weights safeguard) inv (fair v x asked).1 (fair v x asked).2.1 (fair v x asked).2.2 made)
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨_, _, begun, rfl, rfl, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  exact ⟨⟨Proof.Serving.passes (run_decides once.1), Proof.Serving.passes (run_decides once.2)⟩, all⟩
end KL.Keyed
