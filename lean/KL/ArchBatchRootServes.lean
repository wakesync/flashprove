-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRootServes.lean: completeness of batches under a root, for a provider that draws one of several; and for steps that give nothing new. After KL/KeyedRootRunTree and KL/ArchBatchKitsServes. -/
import KL.ArchBatchRootWrap
import KL.ArchBatchKitsServes
noncomputable section
namespace KL.Keyed.InBatches.Rooted
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve (BatchOf OracleAlgorithm)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open KL.Keyed.Proof.Serving hiding opening keys committed Kept
open KL.Keyed.Kits.Proof.Serving (Stands forM_passes)
open KL.Keyed.Kits.Root (TwinsPass Several Providers Twinned noRoot noTwins)
variable {K : Keyed.Kits} {T : K.Root} {Key : Type}
theorem prove_below {P : T.Provider} {key : Key → K.Place} (ck name st) : ∀ request, (directLinked (.of P) P key).prove (ck, Kits.zero key name) st request = (Kits.Proof.Serving.linked P.kits key).prove (ck, Kits.zero key name) st request
  | none | some _ => rfl
theorem keyed {U : Steps T} {P : T.Provider} {key : Key → K.Place} {f} {α : Type} {rest : (directLinked U P key).Keys → OracleAlgorithm 256 α} {out} (m : out ∈ (((directLinked U P key).withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => (((((), ()), (key name).1), Kits.zero key name), (((), ()), (key name).1), Kits.zero key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (OracleAlgorithm.run f (OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
attribute [local irreducible] endRule in
theorem directServes {key : Key → K.Place} {X Drawn : Type} {n : ℕ} {D : T.Several X n} {x : X} {budget : K.Kit → LinkBudget} {draw : RandomizedOracleAlgorithm Drawn}
    {outset : ∀ i model safeguards kit, Drawn → RandomizedOracleAlgorithm (Commitment × List ProofFiles × (((D.kits i x).service model safeguards kit).within (budget kit)).State)}
    {more : ∀ i rows safeguards, ((D.kits i x).whole budget draw (outset i) (D.weights rows) safeguards).State → RandomizedOracleAlgorithm T.Files}
    {Q : Relation Key T.Rows K.Safeguards (BatchOf Asked) Unit} {links N : K.Kit → ℕ} {turns : ℕ} {admits : Fin (n + 1) → T.Rows → K.Safeguards → ∀ kit, K.Mode kit → List ClientRequest → Prop}
    {Valid : ∀ kit, K.Mode kit → K.Weights kit → List Token → List Token → Prop} {IsVerdict : ∀ kit, K.Mode kit → K.Weights kit → K.Safeguard kit → List Token → List Token → ℕ → Prop}
    (has : ∀ kit, (K.modes kit).safeguard = some (K.part kit)) (starts : ∀ i, Keyed.Kits.Root.Starts ((D.one i).at x) budget draw (outset i) (more i)) (begins : ∀ i, Keyed.Kits.Root.Begins ((D.one i).at x) budget draw (outset i)) (twins : ∀ i, TwinsPass ((D.one i).at x) budget draw (outset i) (more i))
    (opens : ∀ i, Keyed.Kits.Root.Opens ((D.one i).at x)) (ordered : ∀ i, Keyed.Kits.InOrder (D.kits i x)) (few : turns < 2 ^ 64) (within : ∀ kit, links kit ≤ (budget kit).links ∧ N kit ≤ (budget kit).batches ∧ 1 ≤ (budget kit).batches)
    (empty : ∀ i rows safeguards kit, ∃ mode, admits i rows safeguards kit mode [])
    (right : ∀ name rows safeguards batch, Q.holds name rows safeguards batch → Q.takes name batch → let kit := (key name).1; let mode := (key name).2; let model := D.weights rows
      (∀ i, admits i rows safeguards kit mode (batch.requests.map Asked.client)) ∧ ∀ m ∈ batch.marked, let prompt := m.1.score :: m.1.words
      Valid kit mode (K.weights model kit) prompt m.1.reply ∧ K.Fits kit mode prompt m.1.reply ∧ ∀ bits ∈ m.1.bits, ∀ b, IsVerdict kit mode (K.weights model kit) (K.safeguard safeguards kit) prompt m.1.reply b → b = bits)
    (serves : ∀ i rows safeguards kit, let model := D.weights rows
      HoldsInEveryRun ((((D.kits i x).service model safeguards kit).within (budget kit)).underRule endRule) (limits (admits i rows safeguards kit) (turns + 1))
      fun hash => Serves (K.modes kit) (K.part kit) (Valid kit) (IsVerdict kit) (budget kit) (K.weights model kit) (K.safeguard safeguards kit) (endRule.on hash)) : let P := (drawn D).at x
    Completeness Q.withLinks (directLinked (.of P) P key) (byGroup (fun name => (key name).1) turns fun kit => renewing (links kit) (N kit) turns) 0 := by
  intro P
  refine ⟨fun w s => (Keyed.Kits.Root.ByKit.opening (provider := P) (key := Kits.zero key) (fun w s r h => opens r.1 w s r.2 h) w s :), fun rows safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  let model := D.weights rows
  obtain ⟨w', m, e⟩ := keyed m₀
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  obtain ⟨⟨i, r⟩, hr, made, hm, e₁⟩ := Keyed.Kits.Root.ByKit.committed (provider := P) (key := Kits.zero key) m₁ m₂
  replace hr : r ∈ ((D.kits i x).sample.run (endRule.on f)).support := by
    obtain ⟨j, k⟩ := AsRun.Proof.mem_sample (f := fun i => (D.kits i x).sample.bind fun drawn => .done (⟨i, drawn⟩ : Σ i, (D.kits i x).Randomness)) hr
    obtain ⟨r', k, e⟩ := mem_bind.1 k
    cases mem_pure.1 e; exact k
  obtain ⟨z, started, e₃⟩ := (PMF.mem_support_map_iff ..).1 ((starts i rows safeguards (endRule.on f)).symm ▸ (PMF.mem_support_bind_iff ..).2 ⟨r, hr, (PMF.mem_support_map_iff ..).2 ⟨made, hm, rfl⟩⟩ :)
  have passes := twins i rows safeguards f z started
  obtain ⟨_, begun, u⟩ := Ride.mem_bind started
  obtain ⟨files, -, rfl⟩ := Ride.mem_map_run u
  obtain ⟨ν, d, u⟩ := Ride.mem_bind begun
  obtain ⟨y, u', rfl⟩ := Ride.mem_map_run u
  have b := begins i rows safeguards _ ν d y (Star.mem_each u')
  simp only [Prod.mk.injEq] at e₃
  obtain ⟨e₄, e₇, rfl, e₅, e₆⟩ := e₃
  replace e₆ := (Prod.mk.inj e₆).1
  replace e₁ : let a kit := cut (headLength (K.modes kit).model) (((D.kits i x).releaseModel (D.weights rows) r kit).evaluate (endRule.on f)); let b kit := cut (headLength (K.part kit)) (((D.kits i x).releaseSafeguard (D.weights rows) safeguards r kit).evaluate (endRule.on f))
      let root := T.laid made.2 fun kit => (D.names i x (D.weights rows) r kit).evaluate (endRule.on f)
      cm = (root.1, (a · |>.1)) ∧ π = (root.2, (a · |>.2)) ∧ cm' = (noRoot, (b · |>.1)) ∧ π' = (noTwins, (b · |>.2)) ∧ st = (fun _ => [], ⟨model, safeguards, ⟨i, r⟩, fun kit => ⟨i, (D.kits i x).begin model safeguards r kit⟩, fun _ => 0, 0⟩) := ⟨e₁.1, e₁.2.1, e₁.2.2.2⟩
  dsimp only [Several.one, Providers.at] at e₄ e₅ e₇
  simp only [← congrFun e₄, ← congrFun e₅, ← congrFun e₇] at e₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e₁
  have begun kit : Stands ((D.kits i x).service model safeguards kit) (budget kit) f (admits i rows safeguards kit) turns (y kit).1 (y kit).2.1 none [] ((D.kits i x).begin model safeguards r kit) := by
    obtain ⟨z, hz, e⟩ := mem_bind.1 (b kit).1
    have e := mem_pure.1 e
    have e' := congrFun e₆ kit
    rw [e] at e' ⊢
    exact .start ((Prod.mk.inj e').2 ▸ hz)
  have once kit := ((begun kit).probe (has kit) (serves i rows safeguards kit) few (Nat.zero_le _) (within kit).2.2 (empty i rows safeguards kit).choose_spec).1
  obtain ⟨ivk, _, _, _, _, -, -, all⟩ := loop (A := directLinked (.of P) P key) (Z := Z) (f := f) (start := _)
    (Kits.Proof.Serving.Kept (D.kits · x) key model safeguards f budget turns (admits i rows safeguards) i ⟨i, r⟩ (y · |>.1) (y · |>.2.1))
    (fun v st u out _ inv asked made => Kits.Proof.Serving.Kept.step (p := (D.kits · x)) (model := model) has (serves i rows safeguards) few within (ordered i) (empty i rows safeguards) inv
      (fun request e => (right _ _ _ _ ((fair v u asked).1 request e) ((fair v u asked).2.1 request e)).imp_left (· i)) (fair v u asked).2.2 (by have := prove_below (P := P) (key := key) (((), ()), (key u.1).1) u.1 st u.2; exact this ▸ made))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨fun _ => [], fun _ => [], _, fun kit => ⟨⟨_, rfl, begun kit⟩, ⟨nofun, le_rfl⟩, ⟨rfl, rfl⟩, le_rfl⟩, rfl, fun _ k => nomatch k⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  refine ⟨⟨Keyed.Proof.Serving.passes (Keyed.Kits.Root.Proof.verify_model (forM_passes (fun kit => (once kit).1) _) fun kit => ?_), Keyed.Proof.Serving.passes (run_decides ?_)⟩,
    fun u hu => (congrArg (CommitAndProve.Preprocessing.Passes f) (Proof.direct_kits ..)).mpr (all u hu)⟩
  · have := passes kit
    simp only [Keyed.Kits.Root.given, Keyed.Kits.Root.laid, cut, List.take_append_drop]; exact this
  · rw [Keyed.Kits.checkSafeguards, Check.at_bind, Check.at_guard, if_pos (by exact fun kit => (b kit).2)]; exact forM_passes (fun kit => (once kit).2) _

/-! ## Other steps -/

/-- At each hash function these steps give only what those can give. -/
structure Steps.Within (U U' : Steps T) where
  Begun : U.ModelState → U'.ModelState → Prop
  Rel : U.State → U'.State → Prop
  model : ∀ f w, ∀ a ∈ ((U.commitModel w).run f).support, ∃ st, (a.1, a.2.1, st) ∈ ((U'.commitModel w).run f).support ∧ Begun a.2.2 st ∧ U.modelCoins a.2.2 = U'.modelCoins st
  safeguards : ∀ f s' st s, Begun s' st → ∀ a ∈ ((U.commitSafeguards s' s).run f).support, ∃ σ, (a.1, a.2.1, σ) ∈ ((U'.commitSafeguards st s).run f).support ∧ Rel a.2.2 σ ∧ U.safeguardsCoins a.2.2 = U'.safeguardsCoins σ
  prove : ∀ f pk s' σ x, Rel s' σ → ∀ a ∈ ((U.prove pk s' x).run f).support, ∃ τ, (a.1, τ) ∈ ((U'.prove pk σ x).run f).support ∧ Rel a.2 τ
  renew : ∀ f g n s' σ, Rel s' σ → ∀ a ∈ ((U.renew g n s').run f).support, ∃ τ, (a.1, a.2.1, τ) ∈ ((U'.renew g n σ).run f).support ∧ Rel a.2.2 τ
variable {Y : K.Outers} {compare : Twinned Y} {P : T.Providers Y.Made} {key : Key → Y.seals.Place} {index : DeterministicOracleAlgorithm (Key → Paths.Indexed Y.Tag)} {U : Steps T}
variable (U compare P key index) in
def asProver (U' : Steps T) : Prover ((ownBatches U' compare P key index).linkingByKey (ownLinks U' compare P key index)) := let A := (ownBatches U compare P key index).argument
  ⟨A.ModelState, A.State, A.commitModel, A.commitSafeguards, A.modelCoins, A.safeguardsCoins, A.prove, (ownLinks U compare P key index).renew⟩
def asProver_within {U' : Steps T} (k : U.Within U') : (asProver compare P key index U U').Within where
  Begun a b := (a.1 = b.1 ∧ a.2.1 = b.2.1) ∧ k.Begun a.2.2 b.2.2
  Rel a b := (a.1 = b.1 ∧ a.2.1 = b.2.1) ∧ k.Rel a.2.2 b.2.2
  model f ck w a m := by
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨c, m₂, u⟩ := mem_then.1 m₁; obtain ⟨π, m₃, e⟩ := mem_then.1 u; obtain rfl := mem_done.1 e
    obtain ⟨d, m₄, e⟩ := mem_then.1 m₂; obtain rfl := mem_done.1 e; obtain ⟨st, v, r, c⟩ := k.model f w d m₄
    exact ⟨(_, _, st), mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_then.2 ⟨π, m₃, mem_done.2 rfl⟩⟩, mem_done.2 rfl⟩, ⟨⟨rfl, rfl⟩, r⟩, c⟩
  safeguards := by
    rintro f ck ⟨p, q, s'⟩ ⟨_, _, st⟩ s ⟨⟨⟨⟩, ⟨⟩⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨c, m₂, u⟩ := mem_then.1 m₁; obtain ⟨π, m₃, e⟩ := mem_then.1 u; obtain rfl := mem_done.1 e
    obtain ⟨d, m₄, e⟩ := mem_then.1 m₂; obtain rfl := mem_done.1 e; obtain ⟨σ, v, r, c⟩ := k.safeguards f _ _ s r d m₄
    exact ⟨(_, _, σ), mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_then.2 ⟨π, m₃, mem_done.2 rfl⟩⟩, mem_done.2 rfl⟩, ⟨⟨rfl, rfl⟩, r⟩, c⟩
  prove := by
    rintro f pk ⟨p, q, s'⟩ ⟨_, _, σ⟩ x ⟨⟨⟨⟩, ⟨⟩⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨c, m₂, e⟩ := mem_then.1 m₁; obtain rfl := mem_done.1 e
    obtain ⟨d, m₃, u⟩ := mem_then.1 m₂; obtain ⟨π, m₄, e⟩ := mem_then.1 u; obtain rfl := mem_done.1 e; obtain ⟨τ, v, r⟩ := k.prove f _ _ _ _ r d m₃
    exact ⟨(_, _, τ), mem_then.2 ⟨_, mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_then.2 ⟨π, m₄, mem_done.2 rfl⟩⟩, mem_done.2 rfl⟩, mem_done.2 rfl⟩, ⟨rfl, rfl⟩, r⟩
  renew := by
    rintro f ck g n ⟨p, q, s'⟩ ⟨_, _, σ⟩ ⟨⟨⟨⟩, ⟨⟩⟩, r⟩ a m
    obtain ⟨b, m₁, e⟩ := mem_then.1 m; obtain rfl := mem_done.1 e; obtain ⟨c, m₂, e⟩ := mem_then.1 m₁; obtain rfl := mem_done.1 e; obtain ⟨τ, v, r⟩ := k.renew f _ _ _ _ r c m₂
    exact ⟨(_, _, τ), mem_then.2 ⟨_, mem_then.2 ⟨_, v, mem_done.2 rfl⟩, mem_done.2 rfl⟩, ⟨rfl, rfl⟩, r⟩
attribute [local irreducible] endRule in
theorem servesWithin (keeps : ∀ master, K.guardOf (K.keeper master) = master) (opened : ∀ x, Keyed.Kits.Root.Opens (P.at x)) (within : U.Within (.of (P.behind Y.make))) {Q : Relation Key T.Rows K.Safeguards (Option (BatchOf Asked)) (Option Unit)} {bound}
    (k : Completeness Q (ownLinked (.of (P.behind Y.make)) compare P key index) bound 0) : Completeness Q (ownLinked U compare P key index) bound 0 := by
  suffices h : Completeness Q ((asProver compare P key index U (.of (P.behind Y.make))).linking.argument fun name => (key name).1) bound 0 from h
  have steady f : ∃ keys, (ownBatches (.of (P.behind Y.make)) compare P key index).argument.index.run f = .pure (some keys) := ⟨_, show (own (.of (P.behind Y.make)) compare P key index).index.run f = _ from Proof.own_run f⟩
  refine (Prover.completeness (asProver_within within) steady (fun f ck w s m => Keyed.Kits.Root.opensAlways (key := Kits.zero id) (provider := P.behind Y.make) (fun w s r h => opened r.1 w s r.2 h) f w s ?_) k :)
  refine (congrArg (false ∈ PMF.support ·) ?_).mp m
  simp only [Argument.opens, Batching.argument, own, CommitKeys.argument, sealed, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Indexed.Proof.run_reading]
  refine congrArg _ (funext fun a => congrArg _ (funext fun b => congrArg₂ _ rfl (funext fun x => ?_)))
  simp only [Pins.argument, Keyed.Kits.Root.pins, CommitKeys.argument, Keyed.Kits.Root.sealedBy, Keyed.Kits.Root.argument, Keyed.Kits.argument, Keyed.Kits.Outers.Own.Proof.master_ofFn, keeps]; rfl
theorem opensAhead (opened : ∀ x, Keyed.Kits.Root.Opens (P.at x)) (w s) : CommitAndProve.Pr (openExp (aheadLinked (.of (P.behind Y.make)) compare P key index) w s) (fun _ => {some false}) ≤ 0 := by
  refine Keyed.Proof.Serving.never fun f out m bad => ?_
  rw [Once.Proof.open_run (Proof.runs f).named] at m
  obtain ⟨yes, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  obtain rfl : yes = false := Option.some.inj bad
  refine Keyed.Kits.Root.opensAlways (key := Kits.zero id) (provider := P.behind Y.make) (fun w s r h => opened r.1 w s r.2 h) f w s ((congrArg (false ∈ PMF.support ·) ?_).mp m')
  simp only [Argument.opens, LinkingByKey.argument, Batching.argument, CommitKeys.argument, sealed, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, Indexed.Proof.run_reading]; rfl
end KL.Keyed.InBatches.Rooted
