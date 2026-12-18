-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchFromKeyed.lean: the step from KL/KeyedNotion, with links by key and a provider that counts, to KL/ArchNotion. The errors stay.
The safeguards are the one committed block. A verifier key holds both commit keys in full. The provider notes group and kind of each turn that it served. -/
import KL.ArchNotion
import KL.KeyedGByKeyCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture.FromKeyed
open Preprocessing.Proof (bind_assoc pure_bind withTrace_map queryBound_map Pr_map PrCoins_map prob_map Pr_le)
variable {lam : ℕ} {Key Model Safeguards Request Shown Group : Type}

/-- One type for the model, one for the one block. -/
abbrev pair (M S : Type) : Part 1 → Type | none => M | some _ => S
abbrev both {M S : Type} (m : M) (s : S) : ∀ part, pair M S part | none => m | some _ => s
abbrev two {X : Type} (a b : X) : Part 1 → X | none => a | some _ => b
def relation (R : Preprocessing.Relation Key Model Safeguards Request Shown) : Relation Key (pair Model Safeguards) Request Shown :=
  ⟨fun key data => R.holds key (data none) (data (some 0)), R.takes, fun key data => R.shown key (data none) (data (some 0))⟩

section
variable (A : Preprocessing.Argument lam Key Model Safeguards Request)
/-- The fields that a rendering may choose. -/
structure Rest where
  (ProverKey VerifierKey State : Type)
  index : OracleAlgorithm lam (Option ((∀ part, pair A.ModelKey A.SafeguardsKey part) × (Key → ProverKey × VerifierKey)))
  named : VerifierKey → ∀ part, pair A.ModelKey A.SafeguardsKey part
  commitModel : A.ModelKey → Model → OracleAlgorithm lam ((A.Commitment × A.CommitProof × A.ModelCoins) × State)
  commitBlock : Fin 1 → A.SafeguardsKey → State → Safeguards → OracleAlgorithm lam ((A.Commitment × A.CommitProof × A.SafeguardsCoins) × State)
  prove : ProverKey → State → Request → OracleAlgorithm lam (Option A.Proof × State)
  verify : VerifierKey → (Part 1 → A.Commitment) → Request → A.Proof → OracleAlgorithm lam Bool
variable {A}
def Rest.argument (T : Rest A) : Argument lam Key (pair Model Safeguards) Request :=
  { T with
    CommitKey := pair A.ModelKey A.SafeguardsKey
    KeyName := pair A.ModelKey A.SafeguardsKey
    Coins := pair A.ModelCoins A.SafeguardsCoins
    Commitment := A.Commitment
    CommitProof := A.CommitProof
    Proof := A.Proof
    name := fun _ ck => ck
    opens := fun | none => A.opensModel | some _ => A.opensSafeguards
    verifyCommit := fun | none => A.verifyModel | some _ => A.verifySafeguards }
def Rest.extractor (T : Rest A) (E : Preprocessing.Extractor A) : Extractor T.argument | none => E.model | some _ => E.safeguards
end

variable (A : Preprocessing.Argument lam Key Model Safeguards Request) (group : Key → Group) (budget : Budget Group (Option Unit))
/-- The model's state; after both commitments also the turns served, the number of links of each group, and the state. -/
abbrev State (Group : Type) : Type := A.ModelState × Option (List (Group × Option Unit) × (Group → ℕ) × A.State)
/-- A turn of this group, if the budget allows it. -/
def ifAllowed {α : Type} (st : State A Group) (turn : Group × Option Unit) (step : ℕ → A.State → OracleAlgorithm lam (α × ℕ × A.State)) : OracleAlgorithm lam (Option α × State A Group) :=
  st.2.elim (.pure (none, st)) fun now => if budget now.1 turn then (step (now.2.1 turn.1) now.2.2).bind fun out => .pure (some out.1, st.1, some (now.1 ++ [turn], Function.update now.2.1 turn.1 out.2.1, out.2.2)) else .pure (none, st)
def keys (made : A.Keys) : (∀ part, pair A.ModelKey A.SafeguardsKey part) × (Key → (Group × A.ProverKey) × (A.ModelKey × A.SafeguardsKey) × A.VerifierKey) :=
  (both made.1.1 made.1.2, fun key => ((group key, (made.2 key).1), made.1, (made.2 key).2))
def rest : Rest A where
  ProverKey := Group × A.ProverKey
  VerifierKey := (A.ModelKey × A.SafeguardsKey) × A.VerifierKey
  State := State A Group
  index := A.index.bind fun made => .pure (made.map (keys A group))
  named vk := both vk.1.1 vk.1.2
  commitModel ck model := (A.commitModel ck model).bind fun out => .pure ((out.1, out.2.1, A.modelCoins out.2.2), out.2.2, none)
  commitBlock _ ck st data := (A.commitSafeguards ck st.1 data).bind fun out => .pure ((out.1, out.2.1, A.safeguardsCoins out.2.2), st.1, some ([], fun _ => 0, out.2.2))
  prove pk st request := ifAllowed A budget st (pk.1, some ()) fun n st => (A.prove pk.2 st request).bind fun out => .pure (out.1, n, out.2)
  verify vk cm := A.verify vk.2 (cm none) (cm (some 0))
/-- **The argument**: the same steps, by a provider that counts. -/
def argument : Argument lam Key (pair Model Safeguards) Request := (rest A group budget).argument
variable {A}
/-- **Its links.** -/
def links (L : Preprocessing.LinkingByKey A Group) : Links (argument A group budget) Group where
  Link := L.Link
  LinkProof := L.LinkProof
  renew ck g st := ifAllowed A budget st (g, none) fun n st => (L.renew (ck none, ck (some 0)) g n st).bind fun out => .pure ((out.1, out.2.1), n + 1, out.2.2)
  verifyLink ck g cm := L.verifyLink (ck none, ck (some 0)) g (cm none) (cm (some 0))
  verifyOn vk cm := L.verifyOn vk.2 (cm none) (cm (some 0))
def extractor (E : Preprocessing.Extractor A) : Extractor (argument A group budget) := (rest A group budget).extractor E
/-- What the provider allows itself. -/
def counts (N most : Group → ℕ) (turns : ℕ) : Budget Group (Option Unit) := byGroup id turns fun g => renewing (most g) (N g)

/-! ## A rendering carries all properties -/

section
variable {budget : Preprocessing.Budget Key Request} (T : Rest A)
variable (budget) in
/-- The steps of T are those of the provider that counts, under other names for keys and states. -/
structure Renders where
  Made : Type
  base : OracleAlgorithm lam (Option Made)
  old : Made → A.Keys
  oldIndex : A.index = base.bind fun made => .pure (made.map old)
  keys : A.Keys → T.argument.Keys
  state : A.ModelState → List (Key × Request) × A.State → T.State
  index : T.index = A.index.bind fun made => .pure (made.map keys)
  commitKeys : ∀ made, (keys made).1 = both made.1.1 made.1.2
  named : ∀ made key, T.named ((keys made).2 key).2 = both made.1.1 made.1.2
  commits : ∀ ck ck' model data, T.argument.commitAll (both ck ck') (both model data) = (A.commitModel ck model).bind fun a => (A.commitSafeguards ck' a.2.2 data).bind fun b =>
    .pure (fun | none => (a.1, a.2.1, A.modelCoins a.2.2) | some _ => (b.1, b.2.1, A.safeguardsCoins b.2.2), state a.2.2 ([], b.2.2))
  prove : ∀ made key ms st request, T.prove ((keys (old made)).2 key).1 (state ms st) request = ((A.counting budget).prove (key, ((old made).2 key).1) st request).bind fun out => .pure (out.1, state ms out.2)
  verify : ∀ made key cm request proof, T.verify ((keys (old made)).2 key).2 cm request proof = A.verify ((old made).2 key).2 (cm none) (cm (some 0)) request proof
variable {T} (P : Renders budget T)
def Renders.start (start : (A.counting budget).Keys × A.Published) : T.argument.Keys × T.argument.Published :=
  (P.keys (start.1.1, fun key => ((start.1.2 key).1.2, (start.1.2 key).2)), fun | none => start.2.1 | some _ => start.2.2)
/-- The same simulator, which counts as the provider does. -/
def Renders.simulator (S : Preprocessing.Simulator A Shown) : Simulator T.argument Shown := let S := S.counting budget
  ⟨S.State, S.start.map (Option.map fun started => (P.start started.1, started.2)), S.answer, S.prove⟩
theorem forget {α β : Type} (c : OracleAlgorithm lam α) (g : α → OracleAlgorithm lam β) : (c.withTrace.bind fun o => g o.1) = c.bind g := by
  induction c generalizing g with
  | pure a => rfl
  | query q k ih => simp only [OracleAlgorithm.withTrace, OracleAlgorithm.bind, bind_assoc, ih]
  | sample n k ih => simp only [OracleAlgorithm.withTrace, OracleAlgorithm.bind, ih]
theorem both_eq {M S : Type} (data : ∀ part, pair M S part) : both (data none) (data (some 0)) = data := funext fun | none => rfl | some 0 => rfl
theorem allParts_one (check : Part 1 → OracleAlgorithm lam Bool) : allParts check = (check none).bind fun a => (check (some 0)).bind fun b => .pure (a && b) := by
  simp only [allParts, inTurn, bind_assoc, pure_bind]
namespace Renders
theorem withKeys_eq {α} (rest : T.argument.Keys → Trace lam → OracleAlgorithm lam α) : T.argument.withKeys rest = A.withKeysAndTrace fun made => rest (P.keys made) := by
  have e : T.argument.index.withTrace = _ := (congrArg _ P.index).trans (withTrace_map A.index _)
  unfold Argument.withKeys Preprocessing.Argument.withKeysAndTrace; rw [e]
  exact (bind_assoc A.index.withTrace _ _).trans (congrArg A.index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl))
theorem withKeys_eq' {α} (rest : T.argument.Keys → OracleAlgorithm lam α) : (T.argument.withKeys fun keys _ => rest keys) = A.withKeys fun made => rest (P.keys made) := by
  rw [P.withKeys_eq]; unfold Preprocessing.Argument.withKeys Preprocessing.Argument.withKeysAndTrace
  exact Eq.trans (congrArg A.index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl)) (forget A.index _)
theorem traced_congr {α} {F G : A.Keys → Trace lam → OracleAlgorithm lam α} (same : ∀ made trace, F (P.old made) trace = G (P.old made) trace) : A.withKeysAndTrace F = A.withKeysAndTrace G := by
  unfold Preprocessing.Argument.withKeysAndTrace; rw [P.oldIndex, withTrace_map, bind_assoc, bind_assoc]
  exact congrArg _ (funext fun | (none, _) => rfl | (some made, trace) => congrArg (OracleAlgorithm.bind · _) (same made trace))
theorem keys_congr {α} {F G : A.Keys → OracleAlgorithm lam α} (same : ∀ made, F (P.old made) = G (P.old made)) : A.withKeys F = A.withKeys G := by
  unfold Preprocessing.Argument.withKeys; rw [P.oldIndex, bind_assoc, bind_assoc]
  exact congrArg _ (funext fun | none => rfl | some made => congrArg (OracleAlgorithm.bind · _) (same made))
/-- **The verifier is unchanged**, so its ties to programs stand. -/
theorem accepts (made : P.Made) (key cm π request proof) :
    T.argument.accepts ((P.keys (P.old made)).2 key).2 cm π request proof = A.acceptsAll (P.old made) (cm none) (cm (some 0)) (key, (π none, π (some 0)), request, proof) := by
  have e : T.argument.named ((P.keys (P.old made)).2 key).2 = _ := P.named _ key
  have v : T.argument.verify ((P.keys (P.old made)).2 key).2 cm request proof = _ := P.verify made key cm request proof
  simp only [Argument.accepts, allParts_one, e, v, bind_assoc, pure_bind]; rfl
theorem cheats {E : Preprocessing.Extractor A} {Answer Answer' : Type} {judge Wrong judge' Wrong' ε} (g : Answer → Answer') (same : ∀ made cm x, judge (P.keys (P.old made)) cm x = judge' (P.old made) (cm none) (cm (some 0)) (g x))
    (wrong : ∀ found x, Wrong found x → Wrong' (found none) (found (some 0)) (g x)) (h : Preprocessing.CheatsAtMost A E judge' Wrong' ε) : CheatsAtMost T.argument (T.extractor E) judge Wrong ε := by
  intro tC tP St committer prover hC hP
  refine le_trans ?_ (h tC tP St (fun made => (committer (P.keys made)).bind fun c => .pure (c.1 none, c.1 (some 0), c.2)) (fun st => (prover st).bind fun x => .pure (g x))
    (fun _ => queryBound_map _ _ _ (hC _)) fun st => queryBound_map _ _ _ (hP st))
  rw [P.withKeys_eq, P.traced_congr (G := fun made first => (committer (P.keys made)).withTrace.bind fun c => (prover c.1.2).bind fun x => (judge' made (c.1.1 none) (c.1.1 (some 0)) (g x)).bind fun yes =>
    .pure (yes, fun part => T.extractor E part ((P.keys made).1 part) (c.1.1 part) (first ++ c.2), x)) fun made first => by simp only [same]; rfl]
  refine MeasureTheory.lintegral_mono fun f => ?_
  simp only [PrCoins, Preprocessing.Argument.withKeysAndTrace, run_bind, prob_bind]
  refine expect_mono _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (.some keys, first) => ?_
  simp only [withTrace_map, bind_eq, pure_eq, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, P.commitKeys]
  refine expect_mono _ fun c => expect_mono _ fun x => expect_mono _ fun yes => ?_
  simp only [prob_pure]; split_ifs with u v
  exacts [le_rfl, absurd (by obtain ⟨_, ⟨⟩, p, q⟩ := u; exact ⟨_, rfl, p, wrong _ _ q⟩) v, zero_le, le_rfl]
def view (v : (A.counting budget).View) : T.argument.View := ⟨P.start v.ivk, v.sessions, v.trace, v.coins⟩
theorem realLoop_eq (made : P.Made) (ms) (Z : T.argument.Environment) (V : AdvVerifier lam (Key × Request) (Option A.Proof)) : ∀ (v : (A.counting budget).View) st, v.ivk.1 = (P.old made).withNames →
    realLoop T.argument Z V (P.view v) (P.state ms st) = (Preprocessing.realLoop (A.counting budget) (Z ∘ P.view) V v st).bind fun w => .pure (P.view w) := by
  induction V with
  | halt => exact fun _ _ _ => rfl
  | query q k ih => exact fun v st e => congrArg (OracleAlgorithm.query q) (funext fun r => ih r { v with trace := v.trace ++ [(q, r)] } st e)
  | sample m k ih => exact fun v st e => congrArg (OracleAlgorithm.sample m) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st e)
  | request k ih =>
    rintro ⟨⟨_, published⟩, ss, tr, cs⟩ st rfl
    erw [realLoop, Preprocessing.realLoop]; dsimp only [Function.comp]
    cases Z (P.view _) with
    | none => rfl
    | some x =>
      refine (congrArg (OracleAlgorithm.bind · _) (P.prove made x.1 ms st x.2)).trans ((bind_assoc ..).trans (Eq.trans ?_ (bind_assoc ..).symm))
      exact congrArg _ (funext fun out => ih x out.1 ⟨((P.old made).withNames, published), ss ++ [(x, out.1)], tr, cs⟩ out.2 rfl)
theorem realExp_eq (model data) (V : T.argument.Watcher) (Z : T.argument.Environment) :
    realExp T.argument (both model data) V Z = (Preprocessing.realExp (A.counting budget) model data (V ∘ P.start) (Z ∘ P.view)).bind fun o => .pure (o.map P.view) := by
  unfold realExp Preprocessing.realExp
  rw [P.withKeys_eq', ← Preprocessing.Proof.withKeys_map, Preprocessing.Proof.Counting.withKeys_eq]
  refine P.keys_congr fun made => ?_
  rw [P.commitKeys, P.commits]
  refine (bind_assoc ..).trans (Eq.trans ?_ (bind_assoc ..).symm)
  refine congrArg (A.commitModel _ model).bind (funext fun a => (bind_assoc ..).trans (Eq.trans ?_ ((bind_assoc ..).trans (bind_assoc ..)).symm))
  refine congrArg (A.commitSafeguards _ a.2.2 data).bind (funext fun b => ?_)
  refine Eq.trans ?_ (P.realLoop_eq made a.2.2 Z _ ⟨((P.old made).withNames, (a.1, a.2.1), b.1, b.2.1), [], [], []⟩ ([], b.2.2) rfl)
  exact congrArg (fun x => realLoop T.argument Z (V (P.keys (P.old made), x)) ⟨(P.keys (P.old made), x), [], [], []⟩ _) (funext fun | none => rfl | some _ => rfl)
include P in
theorem openExp_eq (model data) : openExp T.argument (both model data) = Preprocessing.openExp A model data := by
  unfold openExp Preprocessing.openExp
  rw [P.withKeys_eq']
  refine congrArg _ (funext fun made => ?_)
  rw [P.commitKeys, P.commits]
  refine (bind_assoc ..).trans (congrArg (A.commitModel made.1.1 model).bind (funext fun a => (bind_assoc ..).trans (congrArg (A.commitSafeguards made.1.2 a.2.2 data).bind (funext fun b => ?_))))
  exact (pure_bind ..).trans ((allParts_one _).trans rfl)
theorem idealLoop_eq (S : Preprocessing.Simulator A Shown) (shown) (Z : T.argument.Environment) (V : AdvVerifier lam (Key × Request) (Option A.Proof)) : ∀ (v : (A.counting budget).View) st,
    idealLoop T.argument (P.simulator S) shown Z V (P.view v) st = (Preprocessing.idealLoop (A.counting budget) (S.counting budget) shown (Z ∘ P.view) V v st).map P.view := by
  induction V with
  | halt => exact fun _ _ => (PMF.pure_map ..).symm
  | query q k ih => exact fun v st => Eq.trans (congrArg (PMF.bind _) (funext fun out => ih out.1 { v with trace := v.trace ++ [(q, out.1)] } out.2)) (PMF.map_bind ..).symm
  | sample m k ih => exact fun v st => Eq.trans (congrArg (PMF.bind _) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)) (PMF.map_bind ..).symm
  | request k ih =>
    intro v st
    erw [idealLoop, Preprocessing.idealLoop]; dsimp only [Function.comp]
    cases Z (P.view v) with
    | none => exact (PMF.pure_map ..).symm
    | some x => exact Eq.trans (congrArg (PMF.bind _) (funext fun out => ih x out.1 ⟨v.ivk, List.append v.sessions [(x, out.1)], v.trace, v.coins⟩ out.2)) (PMF.map_bind ..).symm
theorem idealExp_eq (R) (S : Preprocessing.Simulator A Shown) (model data) (V : T.argument.Watcher) (Z : T.argument.Environment) :
    idealExp (relation R) T.argument (P.simulator S) (both model data) V Z = (Preprocessing.idealExp R (A.counting budget) (S.counting budget) model data (V ∘ P.start) (Z ∘ P.view)).map (Option.map P.view) := by
  refine (PMF.bind_map _ _ _).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
  refine congrArg _ (funext fun | none => (PMF.pure_map (Option.map P.view) none).symm | some (start, st) => ?_)
  exact (congrArg (PMF.map some) (P.idealLoop_eq S _ Z _ ⟨start, [], [], []⟩ st)).trans ((PMF.map_comp ..).trans (PMF.map_comp some _ (Option.map P.view)).symm)
theorem served_eq {X Pf : Type} (l : List (X × Option Pf)) : served l = (Preprocessing.proved l).map (·.1) := by
  induction l with
  | nil => rfl
  | cons s l ih => obtain ⟨x, _ | π⟩ := s <;> simpa [served, Preprocessing.proved] using ih
theorem sameStart {B : Preprocessing.Argument lam Key Model Safeguards Request} {f Z w} (V : AdvVerifier lam (Key × Request) B.Proof) : ∀ (v : B.View) st, w ∈ ((Preprocessing.realLoop B Z V v st).run f).support → w.ivk = v.ivk := by
  induction V with
  | halt => exact fun _ _ m => congrArg _ ((PMF.mem_support_pure_iff ..).1 m)
  | query q k ih => exact fun v st m => ih _ { v with trace := v.trace ++ [(q, f q)] } st m
  | sample n k ih => exact fun v st m => let ⟨r, _, m⟩ := (PMF.mem_support_bind_iff ..).1 m; ih r { v with coins := v.coins ++ [r.val] } st m
  | request k ih =>
    intro v st m; rw [Preprocessing.realLoop] at m
    split at m; · exact congrArg _ ((PMF.mem_support_pure_iff ..).1 m)
    rw [run_bind] at m; obtain ⟨out, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact (ih _ _ _ _ m).trans rfl
theorem keys_old {f model data V Z w} (m : some w ∈ ((Preprocessing.realExp (A.counting budget) model data V Z).run f).support) : ∃ made, w.ivk.1 = (P.old made).withNames := by
  unfold Preprocessing.realExp at m
  rw [Preprocessing.Proof.Counting.withKeys_eq, Preprocessing.Argument.withKeys, P.oldIndex, bind_assoc, run_bind] at m
  obtain ⟨_ | made, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
  simp only [pure_bind, Option.map_some, bind_eq, run_bind, PMF.mem_support_bind_iff] at m
  obtain ⟨_, ⟨x, -, y, -, m⟩, e⟩ := m
  cases (PMF.mem_support_pure_iff ..).1 e
  exact ⟨made, congrArg (·.1) (sameStart _ _ _ m)⟩
theorem servedOrDeclined {f} {v : (A.counting budget).View} (old : ∃ made, v.ivk.1 = (P.old made).withNames) (ok : Preprocessing.ServedOrDeclined A budget f v) : ServedOrDeclined T.argument budget f (P.view v) := by
  obtain ⟨⟨keys, ⟨cm, π⟩, cm', π'⟩, ss, tr, cs⟩ := v; obtain ⟨made, rfl⟩ := old
  refine ⟨fun part => ?_, fun earlier session h => ?_⟩
  · rw [show (P.view _).ivk.1.1 = _ from P.commitKeys _]; cases part; exacts [ok.1.1, ok.1.2]
  · have k := ok.2 earlier session h
    rw [served_eq]; split_ifs with allowed; swap; · exact (if_neg allowed).mp k
    obtain ⟨p, m, k⟩ := (if_pos allowed).mp k; exact ⟨p, m, (congrArg (Passes f) (P.verify ..)).mpr k⟩
include P in
theorem namesCommitKeys : T.argument.NamesCommitKeys := fun f => by
  rw [show T.argument.index = _ from P.index, PrCoins_map]
  refine le_antisymm ((prob_mono _ (F := ∅) ?_).trans_eq (MeasureTheory.measure_empty)) zero_le
  rintro (_ | made) ⟨_, ⟨⟩, key, part, bad⟩
  exact bad (congrFun ((P.named made key).trans (P.commitKeys made).symm) part)
theorem isArgument {R E} {S : Preprocessing.Simulator A Shown} {α β ε ζ} (secure : Preprocessing.IsArgument R A budget E S α β ε ζ) :
    IsArgument (relation R) T.argument budget (T.extractor E) (P.simulator S) α β ε ζ := by
  have counting := secure.counting
  have fair {data Z} (k : Fair (relation R) T.argument data Z) : Preprocessing.Fair R (A.counting budget) Preprocessing.anyNumber (data none) (data (some 0)) (Z ∘ P.view) := fun v x e => ⟨(k _ x e).1, (k _ x e).2, trivial⟩
  refine ⟨P.namesCommitKeys, ⟨fun data => ?_, fun data V Z k f => ?_⟩, ⟨fun part => ?_, fun part => ?_⟩, ?_, fun data t V Z k bound => ?_⟩
  · rw [← both_eq data, P.openExp_eq]; exact secure.completeness.opens ..
  · refine le_trans ?_ (counting.serves _ _ (V ∘ P.start) _ (fair k) f)
    rw [← both_eq data, P.realExp_eq, PrCoins_map]
    refine Preprocessing.Proof.Counting.prob_on ?_
    rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, fun ok => bad (P.servedOrDeclined (P.keys_old m) ok)⟩
  · obtain _ | b := part; swap; obtain rfl := Subsingleton.elim b 0; swap
    · exact P.cheats id (fun made cm x => by rw [P.commitKeys]; rfl) (fun _ _ => id) secure.binding.1
    · exact P.cheats id (fun made cm x => by rw [P.commitKeys]; rfl) (fun _ _ => id) secure.binding.2
  · obtain _ | b := part; swap; obtain rfl := Subsingleton.elim b 0; swap
    · exact P.cheats id (fun made cm x => by rw [P.commitKeys]; rfl) (fun _ _ => id) secure.binding.3
    · exact P.cheats id (fun made cm x => by rw [P.commitKeys]; rfl) (fun _ _ => id) secure.binding.4
  · refine P.cheats (fun x => (x.1, (x.2.1 none, x.2.1 (some 0)), x.2.2)) (fun made cm x => P.accepts ..) ?_ secure.soundness
    rintro found x bad ⟨m, hm, s, hs, right⟩
    exact bad ⟨both m s, fun | none => hm | some 0 => hs, right⟩
  · obtain ⟨near, once⟩ := counting.zeroKnowledge _ _ t (V ∘ P.start) _ (fair k) fun _ => bound _
    rw [← both_eq data, P.realExp_eq, P.idealExp_eq]
    refine ⟨le_trans (iSup_le fun T => le_iSup_of_le (Option.map P.view ⁻¹' T) (le_of_eq ?_)) near, le_antisymm (le_trans ((prob_map ..).trans_le (prob_mono _ ?_)) once.le) zero_le⟩
    · simp only [Pr_map, prob_map]
    · rintro (_ | w) ⟨v, ⟨⟩, bad⟩
      exact ⟨w, rfl, bad⟩
include P in
theorem givesKeys (k : A.GivesKeys) : T.argument.GivesKeys := fun f =>
  (congrArg (PrCoins f · _) P.index).trans ((PrCoins_map f A.index _ _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (k f)))
/-- The same at one oracle at which the indexer gives these keys. -/
theorem tie {f keys} (gives : A.index.run f = .pure (some keys)) : T.argument.index.run f = .pure (some (P.keys keys)) ∧ ∀ key cm π request proof,
    T.argument.accepts ((P.keys keys).2 key).2 cm π request proof = A.acceptsAll keys (cm none) (cm (some 0)) (key, (π none, π (some 0)), request, proof) := by
  refine ⟨by rw [show T.argument.index = _ from P.index, run_bind, gives, PMF.pure_bind]; rfl, ?_⟩
  have m : some keys ∈ (A.index.run f).support := gives ▸ (PMF.mem_support_pure_iff ..).2 rfl
  rw [P.oldIndex, run_bind] at m
  obtain ⟨_ | made, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m <;> cases (PMF.mem_support_pure_iff ..).1 m
  exact P.accepts made
end Renders
end

variable (L : Preprocessing.LinkingByKey A Group) (N most : Group → ℕ) (turns : ℕ)
def turn (x : Key × Option Request) : Group × Option Unit := (group x.1, x.2.map fun _ => ())
theorem counts_iff (served : List (Key × Option Request)) (x) : counts N most turns (served.map (turn group)) (turn group x) ↔ byGroup group turns (fun g => renewing (most g) (N g)) served x := by
  have a (y : Key × Option Request) : (turn group y).2.isSome = y.2.isSome := Option.isSome_map
  have b (y : Key × Option Request) : (turn group y).2.isNone = y.2.isNone := Option.isNone_map
  obtain ⟨key, _ | r⟩ := x <;>
    simp only [counts, byGroup, renewing, List.length_map, List.filter_map, List.countP_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, a, b, id] <;> rfl
theorem counts_core (served : List (Key × Request)) (x) : counts N most turns (served.map fun y => (group y.1, some ())) (group x.1, some ()) ↔ byGroup group turns (fun g => upTo (N g)) served x := by
  have all {X : Type} (l : List X) : l.takeWhile (fun _ => true) = l := by induction l <;> simp [*]
  simp [counts, byGroup, renewing, upTo, List.filter_map, ← List.map_reverse, List.takeWhile_map, Function.comp_def, all]
def core : Renders (byGroup group turns fun g => upTo (N g)) (rest A group (counts N most turns)) where
  Made := A.Keys
  base := A.index
  old := id
  oldIndex := by rw [Option.map_id_fun]; induction A.index <;> simp only [OracleAlgorithm.bind, id] <;> congr 1 <;> funext _ <;> apply_assumption
  keys := keys A group
  state ms st := (ms, some (st.1.map fun y => (group y.1, some ()), fun _ => 0, st.2))
  index := rfl
  commitKeys _ := rfl
  named _ _ := rfl
  commits ck ck' model data := by
    simp only [Argument.commitAll, Rest.argument, rest, inTurn, bind_assoc, pure_bind]
    exact congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg (fun x => OracleAlgorithm.pure (x, _)) (funext fun | none => rfl | some 0 => rfl)))
  prove made key ms st request := by
    simp only [rest, keys, ifAllowed, Option.elim_some, Preprocessing.Argument.counting, counts_core group N most turns st.1 (key, request)]
    split_ifs <;> simp only [bind_assoc, pure_bind, Function.update_eq_self, List.map_append, List.map_cons, List.map_nil]
  verify _ _ _ _ _ := rfl
def linkedRest : Rest (L.argument group) := let B := (links group (counts N most turns) L).argument group
  ⟨B.ProverKey, B.VerifierKey, B.State, B.index, B.named, B.commitModel, B.commitBlock, B.prove, B.verify⟩
def linked : Renders (byGroup group turns fun g => renewing (most g) (N g)) (linkedRest group L N most turns) where
  Made := A.Keys
  base := A.index
  old := Preprocessing.Argument.Keys.withGroups group
  oldIndex := rfl
  keys made := let own := keys A group (Preprocessing.Proof.ByKey.downKeys group L made); (own.1, fun key => (((own.1, group key), (own.2 key).1), group key, (own.2 key).2))
  state ms st := (fun g => (st.2.1 g).head?, ms, some (st.1.map (turn group), fun g => (st.2.1 g).length, st.2.2))
  index := by
    simp only [linkedRest, Links.argument, argument, Rest.argument, rest, Preprocessing.LinkingByKey.argument, bind_assoc, pure_bind, Option.map_map]; rfl
  commitKeys _ := rfl
  named _ _ := rfl
  commits ck ck' model data := by
    simp only [Argument.commitAll, linkedRest, Links.argument, argument, Rest.argument, rest, Preprocessing.LinkingByKey.argument, inTurn, bind_assoc, pure_bind]
    exact congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg (fun x => OracleAlgorithm.pure (x, _)) (funext fun | none => rfl | some 0 => rfl)))
  prove made key ms st request := by
    have k := counts_iff group N most turns st.1 (key, request)
    cases request <;> simp only [turn, Option.map_some, Option.map_none] at k <;>
      simp only [linkedRest, Links.argument, links, argument, Rest.argument, rest, keys, ifAllowed, Option.elim_some, Preprocessing.Argument.counting, Preprocessing.LinkingByKey.argument, Preprocessing.Argument.Keys.withGroups, Preprocessing.Proof.ByKey.downKeys, k] <;>
      split_ifs <;> simp only [bind_assoc, pure_bind, Function.update_eq_self, List.map_append, List.map_cons, List.map_nil, Option.map_some, Option.map_none, Option.elim_some, Option.elim_none]
    · simp only [Function.apply_update (fun _ (l : List (L.Link × L.LinkProof)) => l.head?), Function.apply_update (fun _ (l : List (L.Link × L.LinkProof)) => l.length)]; rfl
    · rfl
  verify _ _ _ request proof := by obtain _ | ⟨_ | _, _⟩ := proof <;> cases request <;> rfl
variable {L}
def simulator (S : L.Simulator Shown) : Simulator (argument A group (counts N most turns)) Shown := (core group N most turns).simulator S.toSimulator
def linkedSimulator (S : L.Simulator Shown) : Simulator ((links group (counts N most turns) L).argument group) (Option Shown) := (linked group L N most turns).simulator (S.linked group)
theorem renewing_eq : (Preprocessing.byGroup group turns fun g => Preprocessing.renewing (Request := Request) (most g) (N g) turns) = byGroup group turns fun g => renewing (most g) (N g) := by
  funext served x
  exact propext (and_congr_right fun few => and_iff_right ((List.length_filter_le ..).trans_lt few))
/-- **At fixed public parameters.** -/
theorem isArgument {R E} {S : L.Simulator Shown} {α β ε ζ} (secure : Preprocessing.IsArgumentWithLinksByKey R A group L N most turns E S α β ε ζ) : let own := counts N most turns
    IsArgument (relation R) (argument A group own) (byGroup group turns fun g => upTo (N g)) (extractor group own E) (simulator group N most turns S) α β ε ζ ∧
    IsArgument (relation R).withLinks ((links group own L).argument group) (byGroup group turns fun g => renewing (most g) (N g)) (extractor group own E) (linkedSimulator group N most turns S) α β ε ζ :=
  ⟨(core group N most turns).isArgument secure.core, ((linked group L N most turns).isArgument (renewing_eq group N most turns ▸ secure.linked) :)⟩
section
variable (L : Preprocessing.Linking A) (N most turns : ℕ)
abbrev count : Budget Unit (Option Unit) := counts (fun _ => N) (fun _ => most) turns
def oneRest : Rest L.argument := let B := (links (fun _ => ()) (count N most turns) L.byKey).argument fun _ => ()
  ⟨B.ProverKey, B.VerifierKey, B.State, B.index, B.named, B.commitModel, B.commitBlock, B.prove, B.verify⟩
def linkedOne : Renders (byGroup (fun _ => ()) turns fun _ => renewing most N) (oneRest L N most turns) where
  Made := A.Keys
  base := A.index
  old := Preprocessing.Argument.Keys.withCommitKeys
  oldIndex := rfl
  keys made := let own := keys A (fun _ => ()) (Preprocessing.Proof.downKeys L made); (own.1, fun key => (((own.1, ()), (own.2 key).1), (), (own.2 key).2))
  state ms st := (fun _ => st.2.1, ms, some (st.1.map (turn fun _ => ()), fun _ => st.1.countP (·.2.isNone), st.2.2))
  index := by
    simp only [oneRest, Links.argument, argument, Rest.argument, rest, Preprocessing.Linking.argument, bind_assoc, pure_bind, Option.map_map]; rfl
  commitKeys _ := rfl
  named _ _ := rfl
  commits ck ck' model data := by
    simp only [Argument.commitAll, oneRest, Links.argument, argument, Rest.argument, rest, Preprocessing.Linking.argument, inTurn, bind_assoc, pure_bind]
    exact congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg (fun x => OracleAlgorithm.pure (x, _)) (funext fun | none => rfl | some 0 => rfl)))
  prove made key ms st request := by
    have k := counts_iff (fun _ => ()) (fun _ => N) (fun _ => most) turns st.1 (key, request)
    have u {X : Type} {i} (g : Unit → X) (x : X) : @Function.update Unit _ i g () x = fun _ => x := funext fun _ => @Function.update_self Unit _ i ..
    cases request <;> simp only [turn, Option.map_some, Option.map_none] at k <;>
      simp only [oneRest, Links.argument, links, argument, Rest.argument, rest, keys, ifAllowed, Option.elim_some, Preprocessing.Argument.counting, Preprocessing.Linking.argument, Preprocessing.Linking.byKey, Preprocessing.Argument.Keys.withCommitKeys, Preprocessing.Proof.downKeys, k] <;>
      split_ifs <;> simp only [bind_assoc, pure_bind, u, List.map_append, List.map_cons, List.map_nil, Option.map_some, Option.map_none, Option.elim_some, Option.elim_none, List.countP_append, List.countP_singleton] <;> rfl
  verify _ _ _ request proof := by obtain _ | ⟨_ | _, _⟩ := proof <;> cases request <;> rfl
end
/-- A judge that reads no key carries over. -/
theorem cheatsAlike {E : Preprocessing.Extractor A} {Answer : Type} {judge} {Right : Model → Safeguards → Answer → Prop} {ε} (k : Preprocessing.CheatsAtMost A E (fun _ => judge) (fun found found' x => ¬∃ m ∈ found, ∃ s ∈ found', Right m s x) ε) :
    CheatsAtMost (argument A group (counts N most turns)) (extractor group _ E) (fun _ cm => judge (cm none) (cm (some 0))) (fun found x => ¬∃ data : ∀ part, pair Model Safeguards part, (∀ part, found part = some (data part)) ∧ Right (data none) (data (some 0)) x) ε :=
  (core group N most turns).cheats id (fun _ _ _ => rfl) (fun _ _ bad ⟨m, hm, s, hs, right⟩ => bad ⟨both m s, fun | none => hm | some 0 => hs, right⟩) k
/-- The steps with links of a named argument. -/
def linkedOf (X : Preprocessing.NamedByKey lam Key Model Safeguards Request Shown Group) : Argument lam Key (pair Model Safeguards) (Option Request) := (links group (counts N most turns) X.linking).argument group
def linkedOfOne (X : Preprocessing.Named lam Key Model Safeguards Request Shown) (N most turns : ℕ) : Argument lam Key (pair Model Safeguards) (Option Request) := (links (fun _ => ()) (count N most turns) X.linking.byKey).argument fun _ => ()
/-- **Steps 5 and 7 with links are those below**, at an oracle at which the indexer gives these keys. -/
theorem linkedOf_accepts {X : Preprocessing.NamedByKey lam Key Model Safeguards Request Shown Group} {f keys} (gives : (X.linking.argument group).index.run f = .pure (some keys)) : let B := linkedOf group N most turns X
    ∃ own, B.index.run f = .pure (some own) ∧ ∀ key cm cm' π π' request proof, B.accepts (own.2 key).2 (two cm cm') (two π π') request proof = (X.linking.argument group).acceptsAll keys cm cm' (key, (π, π'), request, proof) :=
  have k := (linked group X.linking N most turns).tie gives; ⟨_, k.1, fun _ _ _ _ _ => k.2 _ _ _⟩
theorem linkedOfOne_accepts {X : Preprocessing.Named lam Key Model Safeguards Request Shown} (N most turns : ℕ) {f keys} (gives : X.linking.argument.index.run f = .pure (some keys)) : let B := linkedOfOne X N most turns
    ∃ own, B.index.run f = .pure (some own) ∧ ∀ key cm cm' π π' request proof, B.accepts (own.2 key).2 (two cm cm') (two π π') request proof = X.linking.argument.acceptsAll keys cm cm' (key, (π, π'), request, proof) :=
  have k := (linkedOne X.linking N most turns).tie gives; ⟨_, k.1, fun _ _ _ _ _ => k.2 _ _ _⟩

/-! ## For all inputs -/

def claims (C : Preprocessing.Claims) : Claims := { C with blocks := fun _ => 1, Data := fun pp => pair (C.Model pp) (C.Safeguards pp), relation := fun pp => relation (C.relation pp) }
variable {C : Preprocessing.Claims}
section
variable (X : Preprocessing.Scheme.WithLinksByKey lam C) (turns : C.PublicParameters → ℕ) (E : ∀ pp, Preprocessing.Extractor (X.argument pp)) (S : ∀ pp, (X.linking pp).Simulator (C.Shown pp))
/-- **The scheme** of one with links by key. The provider reads its counts from the public parameters. -/
def byKey : Named lam (claims C) where
  derive := X.derive
  argument pp := argument (X.argument pp) (X.group pp) (counts (X.requests pp) (X.links pp) (turns pp))
  Group := X.Group
  group := X.group
  links pp := links _ _ (X.linking pp)
  requests := X.requests
  most := X.links
  turns := turns
  extractor pp := extractor _ _ (E pp)
  simulator pp := simulator _ _ _ _ (S pp)
  linkedSimulator pp := linkedSimulator _ _ _ _ (S pp)
variable {X turns E S}
theorem byKey_isSecure {Admits α β ε ζ} (told : ∀ spec par, turns (X.derive spec par) = X.turns par) (secure : X.IsSecure Admits E S α β ε ζ) : (byKey X turns E S).IsSecure Admits α β ε ζ := fun spec par => by
  obtain ⟨k, keys⟩ := secure spec par; rw [← told spec par] at k
  exact ⟨(isArgument _ _ _ _ k).1, (isArgument _ _ _ _ k).2, fun a => ⟨(core ..).givesKeys (keys a).1, (keys a).2.1, (keys a).2.2.1.trans_eq (told spec par).symm, (keys a).2.2.2⟩⟩
end
section
variable (X : Preprocessing.Scheme.WithLinks lam C) (N most turns : C.PublicParameters → ℕ) (E : ∀ pp, Preprocessing.Extractor (X.argument pp)) (S : ∀ pp, (X.linking pp).Simulator (C.Shown pp))
/-- **The scheme** of one whose links serve all keys: one group. -/
def oneGroup : Named lam (claims C) :=
  byKey ⟨X.derive, X.argument, fun _ => Unit, fun _ _ => (), fun pp => (X.linking pp).byKey, fun pp _ => N pp, fun pp _ => most pp, X.turns⟩ turns E fun pp => (S pp).byKey
variable {X N most turns E S}
theorem oneGroup_isSecure {Admits : C.Spec → C.Par → Prop} {α β ε ζ} (told : ∀ spec par, let pp := X.derive spec par; N pp = X.requests par ∧ most pp = X.links par ∧ turns pp = X.turns par) (some : ∀ spec par, Admits spec par → 0 < X.turns par)
    (secure : X.IsSecure Admits E S α β ε ζ) : (oneGroup X N most turns E S).IsSecure Admits α β ε ζ := by
  refine byKey_isSecure (fun spec par => (told spec par).2.2) fun spec par => ⟨.of_linked ?_, fun a => ?_⟩
  · have k := Preprocessing.Proof.ByKey.linked_iff.2 (secure.2 spec par)
    rw [← Preprocessing.Proof.ByKey.oneGroup (turns := X.turns par) (budget := Preprocessing.renewing (X.links par) (X.requests par) (X.turns par)) fun _ _ k => k.1, ← (told spec par).1, ← (told spec par).2.1] at k; exact k
  · obtain ⟨keys, ⟨key⟩, more⟩ := (secure.1 spec par).2 a
    exact ⟨keys, ⟨⟨key⟩, fun _ => ⟨key, rfl⟩⟩, some spec par a, fun _ => more.trans_eq (told spec par).1.symm⟩
/-- **The seven steps alone**, with N requests under all keys together. -/
theorem oneGroup_withoutLinks {Admits : C.Spec → C.Par → Prop} {α β ε ζ} (few : ∀ spec par, let pp := X.derive spec par; N pp ≤ turns pp ∨ (X.argument pp).index = .pure none)
    (secure : (oneGroup X N most turns E S).IsSecure Admits α β ε ζ) : let Y := oneGroup X N most turns E S; (Y.withoutLinks N).IsSecure Admits Y.extractor Y.simulator α β ε ζ := fun spec par => by
  obtain ⟨k, -, keys⟩ := secure spec par
  refine ⟨?_, fun a => ⟨(keys a).1, (keys a).2.1.1, (keys a).2.2.2 ()⟩⟩
  obtain few | refuses := few spec par
  · exact (Preprocessing.Proof.ByKey.oneGroup (budget := upTo _) fun _ _ k => lt_of_lt_of_le k few) ▸ k
  · refine { k with completeness := ⟨k.completeness.opens, fun data V Z _ f => ?_⟩ }
    have e : ((oneGroup X N most turns E S).argument (X.derive spec par)).index = .pure none := congrArg (OracleAlgorithm.bind · _) refuses
    refine le_trans (le_of_eq ?_) zero_le
    unfold realExp Argument.withKeys
    erw [e]; exact (prob_pure ..).trans (if_neg (by simp))
theorem few_or_refuses {Key M G Rq Sh : Type} {Passes : Prop} {keyed : Passes → Preprocessing.Named lam Key M G Rq Sh} {n turns : ℕ} (few : Passes → n ≤ turns) : n ≤ turns ∨ (Preprocessing.Named.ifPasses Passes keyed).argument.index = .pure none := by
  by_cases passes : Passes; exacts [.inl (few passes), .inr (by rw [Preprocessing.Named.ifPasses, dif_neg passes]; rfl)]
end
end CommitAndProve.Architecture.FromKeyed
