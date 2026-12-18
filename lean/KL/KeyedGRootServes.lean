-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRootServes.lean: completeness, zero knowledge and openings of the argument on the root's digest, from those of the argument below. After KL/KeyedGOwnServes. -/
import KL.KeyedGRootScheme
import KL.KeyedGOwnServes
noncomputable section
namespace KL.Keyed
open FlashProve FlashProve.Compiler VerifiableInference Paths
open CommitAndProve (OracleAlgorithm prob)
open CommitAndProve.Preprocessing
open scoped ENNReal Classical
open Keyed.Proof Keyed.Proof.Sound
local notation "Det" => DeterministicOracleAlgorithm
local notation "Yes" => CommitAndProve.Preprocessing.Passes
namespace Pins
variable {Key Model Safeguards Request Shown : Type} {A : Argument 256 Key Model Safeguards Request} {L : Linking A} (P : Pins L)
def relays : Relays L.argument P.linking.argument where
  keys below := Argument.Keys.withCommitKeys (A := P.argument) (P.keys (CommitAndProve.Preprocessing.Proof.downKeys L below))
  published := P.published
  proof p name := Sum.map (·, ()) (Prod.map (Option.map (·, ())) (P.brought name p, ·))
  state p s := (s.1.map (·, ()), p, s.2)
variable {P}
theorem index_eq : P.linking.argument.index = L.argument.index.bind fun o => .pure (o.map P.relays.keys) := by
  simp only [Linking.argument, argument, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]
  exact congrArg _ (funext fun | none => rfl | some _ => rfl)
theorem runs {f} {names : A.Keys} (named : A.index.run f = .pure (some names)) : P.relays.Runs f names.withCommitKeys := by
  have k : L.argument.index.run f = .pure (some names.withCommitKeys) := by simp only [Linking.argument, CommitAndProve.run_bind, named, PMF.pure_bind]; rfl
  refine ⟨k, by rw [index_eq, CommitAndProve.run_bind, k, PMF.pure_bind]; rfl, fun model guard => ?_, fun p s name request => ?_⟩
  · simp only [Argument.commits, Linking.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map]; rfl
  · cases request <;> simp only [Linking.argument, linking, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, PMF.map_bind, PMF.pure_map] <;> rfl
def simulates (S : L.Simulator Shown) : P.relays.Simulates S.linked (P.simulator S).linked where
  state p s := (s.1.map (·, ()), p, s.2)
  start := by
    simp only [Linking.Simulator.linked, simulator, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun | none => rfl | some _ => rfl)
  answer _ _ _ := by simp only [Linking.Simulator.linked, simulator, PMF.map_comp]; rfl
  prove _ _ x shown := by obtain ⟨_, _ | _⟩ := x <;> cases shown <;> simp only [Linking.Simulator.linked, simulator, PMF.map_comp] <;> rfl
theorem givesKeys (below : A.GivesKeys) : P.argument.GivesKeys := fun f =>
  (CommitAndProve.Preprocessing.Proof.PrCoins_map f _ (Option.map _) _).trans ((congrArg _ (Set.ext fun | none => ⟨fun _ => rfl, fun _ => rfl⟩ | some _ => ⟨nofun, nofun⟩)).trans (below f))
/-- What step 7 with links says. -/
def lastStep (P : Pins L) (h : Hash) (vk : P.VerifierKey) (c c' : P.Pinned) : Option Request → (L.Link × L.LinkProof) × Unit ⊕ (Option ((L.Link × L.LinkProof) × Unit) × P.Brought × A.Proof) → Bool
  | none, .inl _ => true
  | some request, .inr (link, proof) => (Check.at h (P.check vk c c' proof.1 (link.map (P.link vk ·.1)) request proof.2)).isSome
  | _, _ => false
theorem run_verify (hash : Hash) (keys vk c c') : ∀ request proof, (P.linking.argument.verify (keys, vk) c c' request proof).run hash = PMF.pure (P.lastStep (endRule.on hash) vk c c' request proof)
  | none, .inl _ | none, .inr _ | some _, .inl _ => rfl
  | some _, .inr (none, _) => run_decides ..
  | some _, .inr (some _, _) => by
    refine (CommitAndProve.run_bind ..).trans ((PMF.pure_bind ..).trans ?_)
    exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides ..)).trans (PMF.pure_bind ..))
variable {R : Relation Key Model Safeguards (Option Request) (Option Shown)} {budget}
/-- **Zero knowledge**, at the error below. -/
theorem zeroKnowledge (steady : ∀ f, ∃ names, A.index.run f = .pure (some names)) {S : L.Simulator Shown} {ζ} (below : ZeroKnowledge R L.argument budget S.linked ζ) :
    ZeroKnowledge R P.linking.argument budget (P.simulator S).linked ζ := Relays.zeroKnowledge (fun f => let ⟨_, k⟩ := steady f; ⟨_, runs k⟩) (simulates S) below
/-- **Completeness**, if openings read the pinned part alone and what passes below passes here. -/
theorem completeness {α} (below : Completeness R L.argument budget α)
    (opens : (∀ key c, A.opensModel key (P.asModel (P.ofModel c)) = A.opensModel key c) ∧ ∀ key c, A.opensSafeguards key (P.asSafeguards (P.ofSafeguards c)) = A.opensSafeguards key c)
    (passes : ∀ f, ∃ names, A.index.run f = .pure (some names) ∧ ∀ p : A.Published, let h := endRule.on f; let c := P.ofModel p.1.1; let c' := P.ofSafeguards p.2.1
      Yes f (A.verifyModel names.1.1 p.1.1 p.1.2) → Yes f (A.verifySafeguards names.1.2 p.2.1 p.2.2) →
      (Check.at h (P.checkModel names.1.1 c (P.showModel p.1)) = some () ∧ Check.at h (P.checkSafeguards names.1.2 c' (P.showSafeguards p.2)) = some ()) ∧
      ∀ name request link π, Yes f (L.argument.verify (names.1, (names.2 name).2) p.1.1 p.2.1 (some request) (.inr (link, π))) →
        Check.at h (P.check (P.key names name) c c' (P.brought name p) (link.map (P.link (P.key names name))) request π) = some ()) : Completeness R P.linking.argument budget α := by
  refine Relays.completeness (X := P.relays) below fun f => ?_
  obtain ⟨names, k, passes⟩ := passes f
  refine ⟨_, runs k, fun model guard => ?_, fun p => ?_⟩
  · simp only [Argument.opens, Linking.argument, argument, CommitAndProve.run_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, opens.1, opens.2]; rfl
  intro q keys a b
  obtain ⟨u, v⟩ := passes p a b
  refine ⟨⟨CommitKeys.decides_iff.2 u.1, CommitKeys.decides_iff.2 u.2⟩, fun name request π yes => (Indexed.Proof.passes_iff (run_verify ..)).2 ?_⟩
  match request, π, yes with
  | none, .inl _, _ => rfl
  | some _, .inr (link, _), yes => have := v _ _ _ _ yes; cases link <;> exact isSome_unit.2 this
  | none, .inr _, yes | some _, .inl _, yes => exact nomatch (Indexed.Proof.passes_iff (b := false) rfl).1 yes
/-- **Openings** are those below, at the commitments that are read back. -/
theorem opened {E : Extractor A} {E' : Extractor P.argument} {β} (below : Binding L.argument (L.extractor E) β) : let B := P.linking.argument
    ((∀ key c log m, E.model key (P.asModel c) log = some m → E'.model key c log = some m) →
      CheatsAtMost B (P.linking.extractor E') (fun keys cm _ (x : Model × B.ModelCoins) => B.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) β) ∧
    ((∀ key c log s, E.safeguards key (P.asSafeguards c) log = some s → E'.safeguards key c log = some s) →
      CheatsAtMost B (P.linking.extractor E') (fun keys _ cm' (x : Safeguards × B.SafeguardsCoins) => B.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) β) :=
  ⟨fun same => Relays.cheats index_eq P.asModel P.asSafeguards below.oneModel (fun _ _ _ _ => rfl) fun _ _ _ _ _ no yes => no (same _ _ _ _ yes),
    fun same => Relays.cheats index_eq P.asModel P.asSafeguards below.oneSafeguards (fun _ _ _ _ => rfl) fun _ _ _ _ _ no yes => no (same _ _ _ _ yes)⟩
end Pins
namespace Kits.Root
open Outers.Own (modelDigest masterDigest modelOf safeguardOf checkModelAt checkSafeguardAt)
open Outers.Own.Proof (eachGiven_iff checkAt_iff master_ofFn cut_joined)
variable {K : Kits} {R : K.Root} {Y : K.Outers} {compare : Twinned Y} {P : R.Providers Y.Made} {Key : Type} {key : Key → Y.seals.Place × ℕ} {index : Det (Key → Paths.Indexed Y.Tag)}
namespace Served
theorem steady (f) : (ahead compare P key index).argument.index.run f = .pure (some ((ahead compare P key index).keys (Proof.keys Y.seals _ key index endRule (index.evaluate (endRule.on f))) ((ahead compare P key index).index.evaluate (endRule.on f)))) :=
  CommitKeys.index_run (Held.index_run f)
theorem guarded {h} {d : Det Bool} {rest : Check Unit} (a : d.evaluate h = true) (b : Check.at h rest = some ()) : Check.at h (do guard ((← d) = true); rest) = some () := by
  simp only [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard, a, if_true, b]
end Served
variable {Rel : Relation Key R.Rows K.Safeguards (Option Request) (Option Unit)} {budget}
theorem pinnedHidden {S : (ahead compare P key index).linking.Simulator Unit} {ζ} (below : ZeroKnowledge Rel (ahead compare P key index).linking.argument budget S.linked ζ) :
    ZeroKnowledge Rel (pins compare P key index).linking.argument budget ((pins compare P key index).simulator S).linked ζ := Pins.zeroKnowledge (fun f => ⟨_, Served.steady f⟩) below
theorem pinnedComplete (keeps : ∀ master, K.guardOf (K.keeper master) = master) {α} (below : Completeness Rel (ahead compare P key index).linking.argument budget α) :
    Completeness Rel (pins compare P key index).linking.argument budget α := by
  refine Pins.completeness below ⟨fun _ _ => rfl, fun _ c => ?_⟩ fun f => ⟨_, Served.steady f, fun p => ?_⟩
  · simp only [pins, CommitKeys.argument, sealedBy, argument, Kits.argument, master_ofFn, keeps]
  intro h c c' a b
  replace a := Proof.modelOnce_iff.1 (CommitKeys.decides_iff.1 a); replace b := Outers.Proof.safeguards_iff.1 (CommitKeys.decides_iff.1 b)
  have e kit : modelOf kit [(p.1.1.2 kit).1] ((p.1.1.2 kit).2 ++ p.1.2.2 kit) = (p.1.1.2 kit, p.1.2.2 kit) := cut_joined rfl (Once.Proof.under_iff.1 (a kit).1).1.2
  have d kit : masterDigest c' (K.guardOf kit) = (p.2.1.2 kit).1 := (congrFun (master_ofFn _) _).trans (b kit).1.symm
  have e' kit : safeguardOf kit c' ((p.2.1.2 kit).2 ++ p.2.2.2 kit) = (p.2.1.2 kit, p.2.2.2 kit) := cut_joined (d kit).symm (Once.Proof.under_iff.1 (b kit).2).1.2
  have u kit ck (k : Check.at h (Once.checkUnder (K.modes kit).model (K.modes kit).randomString ck (p.1.1.2 kit) (p.1.2.2 kit)) = some ()) : Check.at h (checkModelAt kit ck [(p.1.1.2 kit).1] ((p.1.1.2 kit).2 ++ p.1.2.2 kit)) = some () := by
    rw [checkModelAt, e]; exact k
  have v kit ck (k : Check.at h (Once.checkUnder (K.part kit) (K.modes kit).randomString ck (p.2.1.2 kit) (p.2.2.2 kit)) = some ()) : Check.at h (checkSafeguardAt kit ck c' ((p.2.1.2 kit).2 ++ p.2.2.2 kit)) = some () := by
    rw [checkSafeguardAt, e']; exact k
  refine ⟨⟨eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact Served.guarded (a kit).2 (u kit _ (a kit).1)⟩, eachGiven_iff.2 ⟨⟨0, rfl⟩, by rintro kit _ ⟨⟩; exact v kit _ (b kit).2⟩⟩, fun name request link π yes => ?_⟩
  obtain ⟨x, y⟩ := Outers.Proof.lastStep_iff.1 ((Indexed.Proof.passes_iff (Held.run_verify ..)).1 yes)
  let kit := (key name).1.1
  refine Served.guarded (a kit).2 ((Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨(), ?_, checkAt_iff.2 ⟨⟨u _ _ (a kit).1, v _ _ (b kit).2⟩, ?_⟩⟩))
  · obtain _ | l := link; · rfl
    have := Outers.Proof.links_iff.1 (x l rfl) kit
    erw [Option.map_some, Option.elim_some, d]; exact this
  · erw [e, e']; cases link <;> exact y
theorem pinnedGivesKeys : (pins compare P key index).argument.GivesKeys := Pins.givesKeys Held.givesKeys
/-- **Openings**, for an extractor of the safeguards that finds at least as much. -/
theorem pinnedOpened (keeps : ∀ master, K.guardOf (K.keeper master) = master) {rows safeguards safeguards' inner count β} : let N := namedOnce compare P key index rows safeguards inner count
    let N' := namedPinned compare P key index rows safeguards' inner count; let B := N'.linking.argument
    Binding N.linking.argument (N.linking.extractor N.extractor) β →
    CheatsAtMost B (N'.linking.extractor N'.extractor) (fun keys cm _ (x : R.Rows × B.ModelCoins) => B.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) β ∧
    ((∀ d log s, safeguards d log = some s → safeguards' d log = some s) →
      CheatsAtMost B (N'.linking.extractor N'.extractor) (fun keys _ cm' (x : K.Safeguards × B.SafeguardsCoins) => B.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) β) := by
  intro N N' B below
  have k := Pins.opened (P := pins compare P key index) (E' := N'.extractor) below
  refine ⟨k.1 fun _ _ _ _ => id, fun more => k.2 fun _ c log s yes => more _ _ _ ?_⟩
  exact (congrArg (safeguards · log) (funext fun j => congrArg (masterDigest c) (keeps j).symm)).trans yes
theorem anyProvidersPinned (one other : R.Providers Y.Made) (rows safeguards inner count) :
    let S := (namedPinned compare one key index rows safeguards inner count).simulator; let S' := (namedPinned compare other key index rows safeguards inner count).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew := ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩
end Kits.Root
namespace Tree
open KL.Final
variable [Lifetime] {T : Tree} {Key : Type} {key : Key → (Beside.seals T.beside).Place × ℕ} {rule : T.Rule} {standIn : T.ring.circle.Secrets}
theorem pinnedGivesKeys : (pinned key rule standIn).argument.GivesKeys := Kits.Root.pinnedGivesKeys (R := T.rooted) (Y := Beside.outers T.beside)
variable {Rel : Relation Key T.Model (Beside.Safeguards T.beside) Request Unit} {N links turns α β ε ζ} (below : (sealedOnce key rule standIn).Secure Rel N links turns α β ε ζ)
include below
/-- **Completeness on the root's digest.** -/
theorem pinnedComplete : Completeness Rel.withLinks (pinned key rule standIn).linking.argument (renewing links N turns) α :=
  Kits.Root.pinnedComplete (R := T.rooted) (Y := Beside.outers T.beside) T.keeps below.linked.completeness
/-- **Zero knowledge on the root's digest**, at the same error. -/
theorem pinnedHidden : ZeroKnowledge Rel.withLinks (pinned key rule standIn).linking.argument (renewing links N turns) (pinned key rule standIn).simulator.linked ζ :=
  Kits.Root.pinnedHidden (R := T.rooted) (Y := Beside.outers T.beside) below.linked.zeroKnowledge
/-- **Openings**: of the root, and of the safeguards if someSafeguards finds what all keepers find. -/
theorem pinnedOpened : let N' := pinned key rule standIn; let B := N'.linking.argument
    CheatsAtMost B (N'.linking.extractor N'.extractor) (fun keys cm _ (x : T.Model × B.ModelCoins) => B.opensModel keys.1.1 cm x.1 x.2) (fun found _ x => found ≠ some x.1) β ∧
    ((∀ d log s, Beside.safeguardsExtractor T.beside d log = some s → Beside.someSafeguards T.beside d log = some s) →
      CheatsAtMost B (N'.linking.extractor N'.extractor) (fun keys _ cm' (x : Beside.Safeguards T.beside × B.SafeguardsCoins) => B.opensSafeguards keys.1.2 cm' x.1 x.2) (fun _ found x => found ≠ some x.1) β) :=
  Kits.Root.pinnedOpened (R := T.rooted) (Y := Beside.outers T.beside) T.keeps below.linked.binding
end Tree
open KL.Klv KL.Final in
theorem UnderRoot.Pinned.Proof.oneSimulator [Lifetime] {copies : ℕ} {pp : UnderRoot.PublicParameters} (passes : pp.Passes copies) (rule other : passes.tree.Rule) :
    let S := (UnderRoot.Pinned.keyed passes rule).simulator; let S' := (UnderRoot.Pinned.keyed passes other).simulator
    S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew :=
  Kits.Root.anyProvidersPinned (R := passes.tree.rooted) (Y := Beside.outers passes.tree.beside) rule.providers other.providers ..
end KL.Keyed
