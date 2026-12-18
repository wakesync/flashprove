-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGKitsServes.lean: completeness with links by kit, from services that each serve in every run. After KL/KeyedKitsServes and KL/KeyedOnceKitsServes. -/
import KL.KeyedGKitsSteps
import KL.KeyedOnceKitsServes
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Completeness renewing byGroup)
open scoped ENNReal Classical
namespace Kits
namespace Proof.ServingByKit
open Keyed.Proof.Serving hiding opening keys committed Kept
open Kits.Proof.Serving (Stands forM_passes each_step)
section
variable {Key Group X : Type} (group : Key → Group)
/-- What was served under the keys of a group. -/
def ofGroup (served : List (Key × X)) (g : Group) : List (Key × X) := served.filter (group ·.1 = g)
theorem ofGroup_self (served : List (Key × X)) (x) : ofGroup group (served ++ [x]) (group x.1) = ofGroup group served (group x.1) ++ [x] := by simp [ofGroup]
theorem ofGroup_other (served : List (Key × X)) (x) {g} (ne : g ≠ group x.1) : ofGroup group (served ++ [x]) g = ofGroup group served g := by simp [ofGroup, ne.symm]
theorem map_update {α β : Type} {one other : DecidableEq Group} (g : Group → α → β) (l : Group → List α) (k a) :
    @Function.update _ (fun _ => List β) one (fun j => (l j).map (g j)) k (g k a :: (l k).map (g k)) = fun j => (@Function.update _ (fun _ => List α) other l k (a :: l k) j).map (g j) :=
  funext fun j => by by_cases e : j = k <;> simp [e]
end
variable {K : Kits} {provider : K.Provider} {Key Shown : Type} {key : Key → K.Place × ℕ} {model : K.Model} {safeguards : K.Safeguards} {f : Hash}
variable (provider key) in
abbrev linked := (byKit provider key).argument fun name => (key name).1.1
/-- What the two commit steps return. -/
theorem committed {cm π mst cm' π' st} (m : (cm, π, mst) ∈ (((linked provider key).commitModel () model).run f).support)
    (m' : (cm', π', st) ∈ (((linked provider key).commitSafeguards () mst safeguards).run f).support) : ∃ r ∈ (provider.sample.run (endRule.on f)).support,
      let a kit := cut (headLength (K.modes kit).model) ((provider.releaseModel model r kit).evaluate (endRule.on f)); let b kit := cut (headLength (K.part kit)) ((provider.releaseSafeguard model safeguards r kit).evaluate (endRule.on f))
      cm = (a · |>.1) ∧ π = (a · |>.2) ∧ mst = (model, r) ∧ cm' = (b · |>.1) ∧ π' = (b · |>.2) ∧ st = (fun _ => [], ⟨model, safeguards, r, provider.begin model safeguards r, fun _ => 0, 0⟩) := by
  obtain ⟨out, m', e⟩ := mem_then.1 m'
  obtain ⟨r, hr, a, b, c, d, d', k⟩ := Kits.Proof.Serving.committed (provider := provider) (key := key) (st := (none, out.2.2)) m (mem_then.2 ⟨out, m', mem_done.2 rfl⟩)
  obtain ⟨rfl, rfl, rfl⟩ := mem_done.1 e
  exact ⟨r, hr, a, b, c, d, d', congrArg (_, ·) (Prod.mk.inj k).2⟩
theorem keys {α : Type} {rest : (linked provider key).Keys → CommitAndProve.OracleAlgorithm 256 α} {out} (m : out ∈ (((linked provider key).withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => (((((), ()), (key name).1.1), key name), (((), ()), (key name).1.1), key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem opening (opens : Opens provider) (model safeguards) : CommitAndProve.Pr (CommitAndProve.Preprocessing.openExp (linked provider key) model safeguards) (fun _ => {some false}) ≤ 0 := by
  refine le_of_eq_of_le (congrArg (CommitAndProve.Pr · _) ?_) (Kits.Proof.Serving.opening (key := key) opens model safeguards)
  refine congrArg (CommitAndProve.OracleAlgorithm.bind · _) (congrArg ((argument provider key).commitModel () model).bind (funext fun a => ?_))
  exact (CommitAndProve.Preprocessing.Proof.bind_assoc ..).trans (.symm ((CommitAndProve.Preprocessing.Proof.bind_assoc ((argument provider key).commitSafeguards () a.2.2 safeguards) ..).trans rfl))
theorem verify_link {ck kit} {a b : K.Kit → Sealed} {link} (k : Linked (K.modes kit) (K.part kit) (endRule.on f) (a kit).1 (b kit).1 (some link)) :
    ((byKit provider key).verifyLink ck kit a b link.1 link.2).run f = PMF.pure true :=
  run_decides (by rw [Check.at_bind]; exact (congrArg (Option.bind · _) (k _ rfl).1).trans (k _ rfl).2)
theorem verify_renewed {kit named} {a b : K.Kit → Sealed} {link} (k : Linked (K.modes kit) (K.part kit) (endRule.on f) (a kit).1 (b kit).1 (some link)) :
    ((linked provider key).verify ((((), ()), kit), named) a b none (.inl link)).run f = PMF.pure true := verify_link (provider := provider) (key := key) (ck := ((), ())) k
theorem verify_request {a b : K.Kit → Sealed} {name link request proof} : let kit := (key name).1.1
    Linked (K.modes kit) (K.part kit) (endRule.on f) (a kit).1 (b kit).1 link →
    Check.at (endRule.on f) (checkRequest (K.modes kit) (K.part kit) (K.Fits kit) (key name).1.2 (key name).2 ((a kit).1, link.elim (a kit).2 (·.1.1)) ((b kit).1, link.elim (b kit).2 (·.1.2)) request proof) = some () →
    ((linked provider key).verify ((((), ()), kit), key name) a b (some request) (.inr (link, proof))).run f = PMF.pure true := by
  intro kit linked k
  cases link with
  | none => exact run_decides k
  | some l =>
    refine (CommitAndProve.run_bind ..).trans ?_
    rw [verify_link linked, PMF.pure_bind]
    refine (CommitAndProve.run_bind ..).trans ?_
    exact (congrArg (PMF.bind · _) (run_decides k)).trans (PMF.pure_bind ..)
/-- One link, and one request. -/
theorem renewed {kit named} {L : K.Kit → List ((Bytes × Bytes) × Bytes × Bytes)} {st : provider.State} {out} (m : out ∈ (((linked provider key).prove ((((), ()), kit), named) (L, st) none).run f).support) :
    ∃ y ∈ (((provider.service st.model st.safeguards kit).link (st.state kit) ((L kit).length + 1)).run (endRule.on f)).support, let link := linkOf (K.modes kit) (K.part kit) y.1
      out = (.inl link, Function.update L kit (link :: L kit), { st with state := Function.update st.state kit y.2 }) := by
  obtain ⟨mid, m₁, e⟩ := mem_then.1 m
  obtain ⟨y, m₂, e'⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
  obtain rfl := mem_pure.1 e'
  exact ⟨y, m₂, (mem_done.1 e).trans (Prod.ext rfl (Prod.ext (congrArg (@Function.update _ (fun _ => List ((Bytes × Bytes) × Bytes × Bytes)) · L kit _) (Subsingleton.elim (fun _ _ => Classical.propDecidable _) _)) rfl))⟩
theorem answered {kit mode scoreClass} {L : K.Kit → List ((Bytes × Bytes) × Bytes × Bytes)} {st : provider.State} {request out} (m : out ∈ (((linked provider key).prove ((((), ()), kit), ⟨kit, mode⟩, scoreClass) (L, st) (some request)).run f).support) :
    let S := provider.service st.model st.safeguards kit
    ∃ y ∈ ((S.batch (st.state kit) mode [alone scoreClass request]).run (endRule.on f)).support, ∃ z ∈ ((if request.bits.isSome then S.part y.2.2 (st.batches kit) () else pure (none, y.2.2)).run (endRule.on f)).support,
      out = (.inr ((L kit).head?, proofOf y.1.1 (y.2.1 0).2 z.1), L, { st with state := Function.update st.state kit z.2, batches := Function.update st.batches kit (st.batches kit + 1) }) := by
  obtain ⟨mid, m₁, e⟩ := mem_then.1 m
  obtain ⟨y, m₂, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
  refine ⟨y, m₂, ?_⟩
  dsimp only at m₃
  split at m₃ <;> rename_i b <;> simp only [b, if_true, if_false, Bool.false_eq_true] <;> obtain ⟨x, hx, e'⟩ := mem_bind.1 m₃ <;> obtain rfl := mem_pure.1 e' <;> exact ⟨x, hx, mem_done.1 e⟩
variable {budget : K.Kit → LinkBudget} {turns : ℕ} {admits : ∀ kit, K.Mode kit → List ClientRequest → Prop}
variable (provider key model safeguards f budget turns admits) in
/-- Each kit stands at a reachable point of its service, its counts are those of its keys' sessions, and every proof so far passes. -/
def Kept (r : provider.Randomness) (c : K.Kit → Commitment) (files : K.Kit → List ProofFiles)
    (sessions : List ((Key × Option Request) × (linked provider key).Proof)) (st : (linked provider key).State) : Prop :=
  ∃ (made : K.Kit → List (List ProofFiles)) (t : K.Kit → List Served) (s : ∀ kit, (provider.service model safeguards kit).State),
    let served := sessions.map (·.1); let own := ofGroup (fun name => (key name).1.1) served; let setup kit := (files kit).headD CodeToy.Argument.noFiles
    (∀ kit, Stands (provider.service model safeguards kit) (budget kit) f (admits kit) turns (c kit) (files kit) (made kit).head? (t kit) (s kit) ∧
      (Linked (K.modes kit) (K.part kit) (endRule.on f) (c kit) (setup kit).safeguardCommitment ((made kit).head?.map (linkOf (K.modes kit) (K.part kit))) ∧
      (t kit).length ≤ served.length) ∧ ((t kit).count .link = (own kit).countP (·.2.isNone) ∧ (made kit).length = (t kit).count .link) ∧
      ((t kit).reverse.takeWhile (· ≠ .link)).count .batch ≤ ((own kit).reverse.takeWhile (·.2.isSome)).length) ∧
    st = (fun kit => (made kit).map (linkOf (K.modes kit) (K.part kit)), ⟨model, safeguards, r, s, fun kit => (t kit).count .batch, 0⟩) ∧
    ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linked provider key).verify ((((), ()), (key x.1.1).1.1), key x.1.1)
      (fun kit => (cut (headLength (K.modes kit).model) (c kit, (setup kit).weights)).1) (fun kit => (cut (headLength (K.part kit)) ((setup kit).safeguardCommitment, (setup kit).safeguardWeights)).1) x.1.2 x.2)
variable {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
theorem Kept.step (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit))
    (serves : ∀ kit, HoldsInEveryRun (((provider.service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash))
    (few : turns < 2 ^ 64) {links N : K.Kit → ℕ} (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (first : FirstSlot provider) (empty : ∀ kit, ∃ mode, admits kit mode [])
    {r c files sessions st} {x : Key × Option Request} {out} (inv : Kept provider key model safeguards f budget turns admits r c files sessions st)
    (right : ∀ request ∈ x.2, let kit := (key x.1).1.1; let mode := (key x.1).1.2; let prompt := (key x.1).2 :: request.words
      admits kit mode [alone (key x.1).2 request] ∧ Valid kit mode (K.weights model kit) prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧
      ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (allowed : byGroup (fun name => (key name).1.1) turns (fun kit => renewing (links kit) (N kit) turns) (sessions.map (·.1)) x)
    (made : out ∈ (((linked provider key).prove ((((), ()), (key x.1).1.1), key x.1) st x.2).run f).support) :
    Kept provider key model safeguards f budget turns admits r c files (sessions ++ [(x, out.1)]) out.2 := by
  obtain ⟨last, t, s, a, rfl, all⟩ := inv
  obtain ⟨short, -, left⟩ := allowed
  obtain ⟨name, _ | request⟩ := x
  · let kit := (key name).1.1
    replace left : (ofGroup (fun name => (key name).1.1) (sessions.map (·.1)) kit).countP (·.2.isNone) < links kit := left
    obtain ⟨y, m₂, rfl⟩ := renewed made
    clear made
    have number : ((last kit).map (linkOf (K.modes kit) (K.part kit))).length = (t kit).count .link := (List.length_map ..).trans (a kit).2.2.1.2
    have k := (a kit).1.link (has kit) (serves kit) few ((a kit).2.1.2.trans_lt short) ((a kit).2.2.1.1.trans_lt (left.trans_le (within kit).1)) (within kit).2.2 (empty kit).choose_spec
      (file := y.1) (st' := y.2) (number ▸ m₂ :)
    refine ⟨Function.update last kit (y.1 :: last kit), Function.update t kit (t kit ++ [.link]), Function.update s kit y.2, fun i => ?_, ?_, fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    · obtain ⟨u, ⟨v, w⟩, ⟨y, y'⟩, z⟩ := a i
      rw [List.map_append, List.map_singleton]
      by_cases e : i = kit
      · subst e; rw [Function.update_self, Function.update_self, Function.update_self, ofGroup_self]
        exact ⟨k.1, ⟨k.2, by simpa using w⟩, ⟨by simpa using y, by simpa using y'⟩, by simp⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e, Function.update_of_ne e, ofGroup_other _ _ _ e]
        exact ⟨u, ⟨v, by simpa using w.trans (Nat.le_succ _)⟩, ⟨y, y'⟩, z⟩
    · have : (fun j => (t j).count .batch) = fun i => (Function.update t kit (t kit ++ [.link]) i).count .batch := funext fun i => by by_cases e : i = kit <;> simp [e]
      rw [← this, ← map_update (fun j => linkOf (K.modes j) (K.part j)) last kit y.1]
    obtain rfl := List.mem_singleton.1 hz
    refine Keyed.Proof.Serving.passes (verify_renewed ?_)
    exact k.2
  · obtain ⟨fits, valid, fit, one⟩ := right request rfl
    let kit := (key name).1.1
    replace left : ((ofGroup (fun name => (key name).1.1) (sessions.map (·.1)) kit).reverse.takeWhile (·.2.isSome)).length < N kit := left
    obtain ⟨⟨file, package, s'⟩, m₂, ⟨bitCheck, s''⟩, m₄, rfl⟩ := answered (mode := (key name).1.2) (scoreClass := (key name).2) made
    clear made
    have k := (a kit).1.serve (Fits := K.Fits kit) (has kit) (serves kit) few ((a kit).2.1.2.trans short.le) (mode := (key name).1.2) ((a kit).2.2.2.trans_lt (left.trans_le (within kit).2.1)) fits m₂ (first _ _ _ _ _ _ _ _ m₂) m₄ valid fit one
    refine ⟨last, Function.update t kit (t kit ++ [.batch]), Function.update s kit s'', fun i => ?_, ?_, fun z hz => (List.mem_append.1 hz).elim (all z) fun hz => ?_⟩
    · obtain ⟨u, ⟨v, w⟩, ⟨y, y'⟩, z⟩ := a i
      rw [List.map_append, List.map_singleton]
      by_cases e : i = kit
      · subst e; rw [Function.update_self, Function.update_self, ofGroup_self]
        exact ⟨k.1, ⟨v, by simpa using w⟩, ⟨by simpa using y, by simpa using y'⟩, by simpa using z⟩
      · rw [Function.update_of_ne e, Function.update_of_ne e, ofGroup_other _ _ _ e]
        exact ⟨u, ⟨v, by simpa using w.trans (Nat.le_succ _)⟩, ⟨y, y'⟩, z⟩
    · have : Function.update (fun kit => (t kit).count .batch) kit ((t kit).count .batch + 1) = fun i => (Function.update t kit (t kit ++ [.batch]) i).count .batch :=
        funext fun i => by by_cases e : i = kit <;> simp [e]
      rw [← this]
    obtain rfl := List.mem_singleton.1 hz
    refine Keyed.Proof.Serving.passes (verify_request (name := name) (link := ((last kit).map (linkOf (K.modes kit) (K.part kit))).head?) ?_ ?_) <;> rw [List.head?_map]
    exacts [(a kit).2.1.1, k.2]
end Proof.ServingByKit
variable {K : Kits} {provider : K.Provider} {Key Shown Drawn : Type} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.service model safeguards kit).within (budget kit)).State)}
open KL.Keyed.Proof.Serving hiding opening keys committed Kept in open KL.Keyed.Kits.Proof.Serving (Stands forM_passes) in open KL.Keyed.Kits.Proof.ServingByKit in
/-- **Completeness with links by kit**, with error 0, under the premises of Kits.completeness at each kit's own counts. -/
theorem completenessByKit {R : CommitAndProve.Preprocessing.Relation Key K.Model K.Safeguards Request Shown} {links N : K.Kit → ℕ} {turns : ℕ} {admits : K.Model → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (starts : Starts provider budget draw outset) (begins : Begins provider budget draw outset) (opens : Opens provider) (first : FirstSlot provider)
    (few : turns < 2 ^ 64) (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches) (empty : ∀ model safeguards kit, ∃ mode, admits model safeguards kit mode [])
    (right : ∀ name model safeguards request, R.holds name model safeguards request → R.takes name request → let kit := (key name).1.1; let mode := (key name).1.2; let prompt := (key name).2 :: request.words
      admits model safeguards kit mode [alone (key name).2 request] ∧ Valid kit mode (K.weights model kit) prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧
      ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (serves : ∀ model safeguards kit, HoldsInEveryRun (((provider.service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits model safeguards kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash)) : let kitOf name := (key name).1.1
    Completeness R.withLinks ((byKit provider key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  refine ⟨opening opens, fun model safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  obtain ⟨w', m, e⟩ := keys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, hr, e₁⟩ := committed m₁ m₂
  obtain ⟨_, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts model safeguards (endRule.on f)).symm ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩ :)
  obtain ⟨ν, d, u⟩ := Ride.mem_bind started
  obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have b := begins model safeguards _ ν d y (Star.mem_each u')
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₅, e₆⟩ := e₃
  replace e₆ := (Prod.mk.inj e₆).1
  simp only [← congrFun e₄, ← congrFun e₅] at e₁
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := e₁
  have begun kit : Stands (provider.service model safeguards kit) (budget kit) f (admits model safeguards kit) turns (y kit).1 (y kit).2.1 none [] (provider.begin model safeguards r kit) := by
    obtain ⟨z, hz, e⟩ := mem_bind.1 (b kit).1
    have e := mem_pure.1 e
    have e' := congrFun e₆ kit
    rw [e] at e' ⊢
    exact .start ((Prod.mk.inj e').2 ▸ hz)
  have once kit := ((begun kit).probe (has kit) (serves model safeguards kit) few (Nat.zero_le _) (within kit).2.2 (empty model safeguards kit).choose_spec).1
  obtain ⟨ivk, _, _, _, _, -, -, all⟩ := loop (A := linked provider key) (Z := Z) (f := f) (start := _)
    (Kept provider key model safeguards f budget turns (admits model safeguards) r (y · |>.1) (y · |>.2.1))
    (fun v st x out _ inv asked made => Kept.step has (serves model safeguards) few within first (empty model safeguards) inv
      (fun request e => right _ _ _ _ ((fair v x asked).1 request e) ((fair v x asked).2.1 request e)) (fair v x asked).2.2 (by exact made))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨fun _ => [], fun _ => [], _, fun kit => ⟨begun kit, ⟨nofun, le_rfl⟩, ⟨rfl, rfl⟩, le_rfl⟩, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  refine ⟨⟨Keyed.Proof.Serving.passes (run_decides ?_), Keyed.Proof.Serving.passes (run_decides ?_)⟩, all⟩
  · rw [checkModel, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.1)]; exact forM_passes (fun kit => (once kit).1) _
  · rw [checkSafeguards, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2.2)]; exact forM_passes (fun kit => (once kit).2) _
end Kits
namespace Beside
open KL.Klv KL.Final
variable {J : Final.Beside} (rule : Rule J) (made : J.Made)
set_option maxHeartbeats 800000 in
/-- **Completeness with links by kit where the one-time indexes are held**, with error 0, for every rule. -/
theorem onceCompleteByKit [Lifetime] (formed : J.FormedOnce) {Key : Type} (key : Key → (tagged J).Place × ℕ) {links N : Fin (J.last + 1) → ℕ} {turns}
    (within : ∀ kit, links kit ≤ (J.site kit).budget.links ∧ N kit ≤ (J.site kit).budget.batches) (some : ∀ kit, 1 ≤ N kit) (few : turns ≤ Lifetime.turns) : let kitOf name := (key name).1.1
    Completeness (taggedRelation J key).withLinks ((Kits.byKit ((outers J).heldBy made (rule.onceProvider made)) key).argument kitOf) (byGroup kitOf turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  let own w s kit := Final.Rooms.Proof.adopting (rule.routines w s kit)
  have F : J.Formed := fun kit => (formed kit).1
  have fits w s kit (m : J.Tagged kit) l (total : ¬(J.site kit).provider.first m.1) (takes : ((J.sets kit).setup m.1).Admitted m.2.1 l) : (own w s kit).tagged.Fits (w.1 kit, s.1 kit) m l :=
    (Final.Keyed.Proof.fits (F kit) ..).2 (Final.Rooms.Proof.fitted (own w s kit) ⟨m.1, m.2.1⟩ _ _ (absurd · total) takes)
  refine Kits.completenessByKit (K := (outers J).held made) (provider := (outers J).heldBy made (rule.onceProvider made)) (budget := (J.site · |>.budget)) (draw := J.masters) (outset := rule.onceOutset made)
    (admits := fun w s kit => (own w s kit).tagged.Fits (w.1 kit, s.1 kit)) (Valid := fun kit m w => ((J.sets kit).setup m.1).ValidOutput (w.at m.1))
    (IsVerdict := fun kit m w s => ((J.sets kit).setup m.1).IsVerdict (w.at m.1) (s.at m.1)) (fun _ => rfl) (onceStarts rule made) (onceBegins rule made F) (heldOpens (onceOpens rule made)) (onceFirstSlot rule made)
    (by have := Lifetime.most; omega) (fun kit => ⟨(within kit).1, (within kit).2, (some kit).trans (within kit).2⟩) (fun w s kit => ?_) (fun name w s request right takes => ?_) fun w s kit => onceServes rule kit (made kit) (formed kit) w s _ _
  · exact ⟨⟨0, (Final.Proof.facts ((J.sets kit).setup 0)).2.1.some, someTag⟩, fits w s kit _ _ (Final.Rooms.Proof.sizes (J.site kit).provider.accepted).1 (OneSetup.Proof.idle _)⟩
  · exact ⟨fits w s _ _ _ takes.1 takes.2, right.1, right.1.1, fun bits e b is => (Final.Proof.oneVerdict _ _ _ right.1.1).unique is (right.2 bits e)⟩
end Beside
end KL.Keyed
