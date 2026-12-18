-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootServes.lean: completeness with links for kits under a root, from services that each serve in every run and twins that pass at the start. -/
import KL.KeyedRootWrap
import KL.KeyedKitsServes
noncomputable section
namespace KL.Keyed.Kits.Root
open FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal Classical
open KL.Keyed.Proof.Serving hiding opening keys committed Kept
open KL.Keyed.Kits.Proof.Serving (each_step forM_passes Stands Kept Kept.step)
variable {K : Kits} {T : K.Root} {provider : T.Provider} {Key Shown Drawn : Type} {key : Key → K.Place × ℕ} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
  {outset : ∀ model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × ((provider.kits.service model safeguards kit).within (budget kit)).State)}
  {more : ∀ rows safeguards, (provider.kits.whole budget draw outset (provider.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files}
variable (provider) in
/-- The provider's coins open the root and the safeguards' digests. -/
def Opens : Prop := ∀ rows safeguards randomness hash, let model := provider.weights rows
  (∀ made ∈ ((provider.files rows randomness).run (endRule.on hash)).support, (T.posted made.2).1 = (T.commit rows made.1).evaluate hash) ∧ ∀ master, let kit := K.keeper master
    ((provider.kits.releaseSafeguard model safeguards randomness kit).evaluate (endRule.on hash)).1 =
      ((K.part kit).commit (K.modes kit).randomString (K.safeguard safeguards kit) (provider.kits.safeguardCoins model safeguards randomness master)).evaluate (endRule.on hash)
variable (provider budget draw outset) in
/-- After the common draw each kit begins as it may alone, and kits on one master of a safeguard name one digest. -/
def Begins : Prop := ∀ rows safeguards hash, let model := provider.weights rows; ∀ drawn ∈ (draw.run hash).support, ∀ begun : ∀ kit, Commitment × List ProofFiles × ((provider.kits.service model safeguards kit).within (budget kit)).State,
  (∀ kit, begun kit ∈ ((outset model safeguards kit drawn).run hash).support) → let guard kit := ((begun kit).2.1.headD CodeToy.Argument.noFiles).safeguardCommitment
  ∀ kit, begun kit ∈ (((provider.kits.service model safeguards kit).within (budget kit)).start.run hash).support ∧ guard kit = guard (K.leader kit)
variable (provider budget draw outset more) in
/-- Each twin passes on the files of the start. -/
def TwinsPass : Prop := ∀ rows safeguards hash, (provider.whole budget draw outset more rows safeguards).Begins (endRule.on hash) fun _ published => ∀ kit,
  let own := published.1 kit; let root := T.posted published.2; let filed := Star.filed false own.1 (own.2.headD CodeToy.Argument.noFiles) root (T.made published.2 kit)
  (T.compares kit root.1 own.1 ((T.request kit).1, (T.request kit).2, (filed.2.1, none, none), [filed.2.2])).evaluate hash = true
namespace Proof
variable {rows : T.Rows} {safeguards : K.Safeguards} {f : Hash}
/-- What the two commit steps return. -/
theorem committed {cm π mst cm' π' st} (m : (cm, π, mst) ∈ (((linking provider key).argument.commitModel () rows).run f).support)
    (m' : (cm', π', st) ∈ (((linking provider key).argument.commitSafeguards () mst safeguards).run f).support) : let model := provider.weights rows
    ∃ r ∈ (provider.kits.sample.run (endRule.on f)).support, ∃ made ∈ ((provider.files rows r).run (endRule.on f)).support,
      let a kit := cut (headLength (K.modes kit).model) ((provider.kits.releaseModel model r kit).evaluate (endRule.on f)); let b kit := cut (headLength (K.part kit)) ((provider.kits.releaseSafeguard model safeguards r kit).evaluate (endRule.on f))
      let root := T.laid made.2 fun kit => (provider.names model r kit).evaluate (endRule.on f)
      cm = (root.1, (a · |>.1)) ∧ π = (root.2, (a · |>.2)) ∧ mst = (made.1, model, r) ∧ cm' = (noRoot, (b · |>.1)) ∧ π' = (noTwins, (b · |>.2)) ∧
      st = (none, ⟨model, safeguards, r, provider.kits.begin model safeguards r, fun _ => 0, 0⟩) := by
  obtain ⟨out, m₁, m⟩ := mem_then.1 m
  obtain ⟨r, hr, m₁⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
  obtain ⟨x, hx, m₁⟩ := mem_bind.1 m₁
  obtain rfl := each_step hx
  obtain rfl := mem_pure.1 m₁
  obtain ⟨x, hx, m⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain rfl := each_step hx
  obtain ⟨made, hm, m⟩ := mem_bind.1 m
  obtain ⟨rfl, rfl, rfl⟩ := mem_pure.1 m
  obtain ⟨out, m', e⟩ := mem_then.1 m'
  obtain ⟨out', m', e'⟩ := mem_then.1 m'
  obtain ⟨y, hy, m'⟩ := mem_bind.1 ((run_ruled f _) ▸ m' :)
  obtain rfl := each_step hy
  obtain rfl := mem_pure.1 m'
  obtain rfl := mem_done.1 e'
  obtain ⟨rfl, rfl, rfl⟩ := mem_done.1 e
  exact ⟨r, hr, made, hm, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem withKeys {α : Type} {rest : (linking provider key).argument.Keys → CommitAndProve.OracleAlgorithm 256 α} {out} (m : out ∈ (((linking provider key).argument.withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => ((((), ()), key name), ((), ()), key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem run_step {α : Type} (x : DeterministicOracleAlgorithm α) : x.asExperimentStep.toCommitAndProve.run f = PMF.pure (x.evaluate f) :=
  (RandomizedOracleAlgorithm.run_toCommitAndProve ..).trans (through_run_step ..)
theorem opening (opens : Opens provider) (rows safeguards) : CommitAndProve.Pr (CommitAndProve.Preprocessing.openExp (linking provider key).argument rows safeguards) (fun _ => {some false}) ≤ 0 := by
  refine Keyed.Proof.Serving.never fun f out m₀ bad => ?_
  obtain ⟨yes, m, rfl⟩ := withKeys m₀
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, -, made, hm, rfl, rfl, rfl, rfl, rfl, rfl⟩ := committed m₁ m₂
  obtain ⟨a, ha, m⟩ := mem_then.1 m
  obtain ⟨b, hb, m⟩ := mem_then.1 m
  have k := opens rows safeguards r f
  obtain ⟨c, hc, ha⟩ := mem_then.1 ha
  rw [run_step, PMF.mem_support_pure_iff] at hc
  have ha : a = true := (mem_done.1 ha).trans (decide_eq_true (hc.trans (k.1 made hm).symm))
  have said {a} {check : Check Unit} (m : a ∈ ((decides check).run f).support) (yes : Check.at (endRule.on f) check = some ()) : a = true := (PMF.mem_support_pure_iff ..).1 (run_decides yes ▸ m)
  have hb := said hb (forM_passes (fun master => by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos (k.2 master).symm) _)
  rw [mem_done.1 m, ha, hb] at bad
  cases bad
theorem verify_model {told shown} (kits : Check.at (endRule.on f) (checkKits told.2 shown.2) = some ()) (twins : ∀ kit, (T.compares kit told.1.1 (told.2 kit).1 (T.given told shown kit)).evaluate f = true) :
    (T.verifyModel told shown).run f = PMF.pure true := by
  have all : (T.checkTwins told shown).evaluate f = true := by simp [checkTwins, evaluate_mapM, twins]
  rw [verifyModel, CommitAndProve.run_bind, run_decides kits, PMF.pure_bind, CommitAndProve.run_bind, run_step, PMF.pure_bind, all]; rfl
end Proof
open _root_.KL.Keyed.Kits.Root.Proof in
/-- **Completeness with links for kits under a root**, with error 0, at any relation whose right requests are right at the key's kit and admitted there. -/
theorem serves {R : CommitAndProve.Preprocessing.Relation Key T.Rows K.Safeguards Request Shown} {links N turns : ℕ} {admits : T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (starts : Starts provider budget draw outset more) (begins : Begins provider budget draw outset) (twins : TwinsPass provider budget draw outset more)
    (opens : Opens provider) (first : FirstSlot provider.kits) (few : turns < 2 ^ 64) (within : ∀ kit, links ≤ (budget kit).links ∧ N ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches)
    (empty : ∀ rows safeguards kit, ∃ mode, admits rows safeguards kit mode [])
    (right : ∀ name rows safeguards request, R.holds name rows safeguards request → R.takes name request →
      let kit := (key name).1.1; let mode := (key name).1.2; let prompt := (key name).2 :: request.words; let own := K.weights (provider.weights rows) kit
      admits rows safeguards kit mode [alone (key name).2 request] ∧ Valid kit mode own prompt request.reply ∧ K.Fits kit mode prompt request.reply ∧
      ∀ bits ∈ request.bits, ∀ b, IsVerdict kit mode own (K.safeguard safeguards kit) prompt request.reply b → b = bits)
    (serves : ∀ rows safeguards kit, let model := provider.weights rows
      HoldsInEveryRun (((provider.kits.service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits rows safeguards kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash)) :
    CommitAndProve.Preprocessing.Completeness R.withLinks (linking provider key).argument (CommitAndProve.Preprocessing.renewing links N turns) 0 := by
  refine ⟨opening opens, fun rows safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  let model := provider.weights rows
  obtain ⟨w', m, e⟩ := withKeys m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨r, hr, made, hm, e₁⟩ := committed m₁ m₂
  obtain ⟨z, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts rows safeguards (endRule.on f)).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, (PMF.mem_support_map_iff ..).2 ⟨made, hm, rfl⟩⟩ :)
  have passes := twins rows safeguards f z started
  obtain ⟨_, begun, u⟩ := Ride.mem_bind started
  obtain ⟨files, -, rfl⟩ := Ride.mem_map_run u
  obtain ⟨ν, d, u⟩ := Ride.mem_bind begun
  obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have b := begins rows safeguards _ ν d y (Star.mem_each u')
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₇, rfl, e₅, e₆⟩ := e₃
  replace e₆ := (Prod.mk.inj e₆).1
  simp only [← congrFun e₄, ← congrFun e₅, ← congrFun e₇] at e₁
  obtain ⟨rfl, rfl, -, rfl, rfl, rfl⟩ := e₁
  have begun kit : Stands (provider.kits.service model safeguards kit) (budget kit) f (admits rows safeguards kit) turns (y kit).1 (y kit).2.1 none [] (provider.kits.begin model safeguards r kit) := by
    obtain ⟨z, hz, e⟩ := mem_bind.1 (b kit).1
    have e := mem_pure.1 e
    have e' := congrFun e₆ kit
    rw [e] at e' ⊢
    exact .start ((Prod.mk.inj e').2 ▸ hz)
  have once kit := ((begun kit).probe (has kit) (serves rows safeguards kit) few (Nat.zero_le _) (within kit).2.2 (empty rows safeguards kit).choose_spec).1
  obtain ⟨ivk, _, _, _, _, -, -, all⟩ := loop (A := (linking provider key).argument) (Z := Z) (f := f) (start := _)
    (Kept provider.kits key model safeguards f budget turns (admits rows safeguards) r (y · |>.1) (y · |>.2.1))
    (fun v st x out _ inv asked made => Kept.step has (serves rows safeguards) few within first (empty rows safeguards) inv
      (fun request e => right _ _ _ _ ((fair v x asked).1 request e) ((fair v x asked).2.1 request e)) (fair v x asked).2.2 (by obtain ⟨_, _ | _⟩ := x <;> exact made))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨none, fun _ => [], _, fun kit => ⟨begun kit, ⟨nofun, le_rfl⟩, rfl, le_rfl⟩, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  refine ⟨⟨Keyed.Proof.Serving.passes (verify_model (forM_passes (fun kit => (once kit).1) _) fun kit => ?_), Keyed.Proof.Serving.passes (run_decides ?_)⟩, fun x hx => (congrArg (CommitAndProve.Preprocessing.Passes f) (verify_below ..)).mpr (all x hx)⟩
  · have := passes kit
    simp only [given, laid, cut, List.take_append_drop]; exact this
  · rw [checkSafeguards, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2)]; exact forM_passes (fun kit => (once kit).2) _
end KL.Keyed.Kits.Root
