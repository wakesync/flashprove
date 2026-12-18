-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManyServes.lean: completeness with links for one copy under several safeguards, from what each step of the service keeps. After KL/KeyedServes. -/
import KL.KeyedManyHides
import KL.KeyedKitsSound
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.Keyed.Many
open FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Argument Linking Relation CheatsAtMost)
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
open Proof.Serving
section
variable {Mode Weights Safeguard : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {g : Hash}
/-- **One served batch**, on the files of the setup or of a link: they pass, and so does a request in the first slot. -/
theorem served (has : modes.safeguard = some part) {c c' : Commitment} {setup : Bytes × Bytes} {later : Option (Bytes × Bytes)} {mode} {file : ProofFiles} {evidence} {verdicts : ℕ → ℕ}
    (empty : file.client = []) (same : file.safeguardCommitment = c') (on : (file.weights, file.safeguardWeights) = later.getD setup) (marks : ∀ l ∈ later, l.1.head? = some 1) :
    let P := modes.at mode; let links := (modes.linked mode).links; let held := besideSetup setup
    let link := later.map fun l => linkOf modes part [{ CodeToy.Argument.noFiles with weights := l.1, safeguardWeights := l.2 }]
    let model := cut (headLength modes.model) (c, setup.1); let guard := cut (headLength part) (c', setup.2)
    Check.at g (P.bitCheckLinked links (c, c') (held file).1 (held file).2 evidence (none, none) (none, none)) = some ((List.range P.slots).map fun i => (i, verdicts i)) →
    Proof.Serving.Once modes part g model guard ∧ Linked modes part g c c' link ∧ ∀ scoreClass (request : Request) client bitCheck, let prompt := scoreClass :: request.words; let own := held { file with client }
      0 < P.slots → number ((client.drop 1).take 4) = 0 → Check.at g (P.checkLinked links false c prompt request.reply own.1 own.2 (none, none) (none, none)) = some () → Fits mode prompt request.reply →
      (∀ bits ∈ request.bits, verdicts 0 = bits ∧ ∃ reports, bitCheck = some (file, evidence, reports)) →
      Check.at g (checkRequest modes part Fits mode scoreClass (c, link.elim model.1.2 (·.1.1)) (c', link.elim guard.1.2 (·.1.2)) request (proofOf file (some client) bitCheck)) = some () := by
  intro P links held link model guard bitCheck
  obtain ⟨w, w'⟩ := Prod.mk.inj on
  have kept : (held file).1 = { file with weights := setup.1, safeguardWeights := setup.2 } := by
    unfold held besideSetup; split; · rfl
    rename_i no
    cases later with
    | some l => exact absurd (w ▸ marks l rfl) no
    | none => dsimp only [Option.getD] at w w'; rw [← w, ← w']
  have cutUp := once_of_bitCheck (mode := mode) (c := c) (files := (held file).1) has g (by rw [show (held file).1.safeguardCommitment = c' by rw [kept]; exact same]; exact bitCheck)
  simp only [kept, same] at cutUp
  obtain ⟨once, l, l'⟩ := cutUp
  have holds : ∀ client, held { file with client } = ({ file with weights := setup.1, safeguardWeights := setup.2, client }, linkFiles link) := by
    intro client
    cases later with
    | some l => dsimp only [Option.getD] at w w'; simp only [held, besideSetup, w, w', marks l rfl, if_true, link, linkFiles, linkOf, List.headD_cons, Option.map_some, List.take_append_drop]
    | none => dsimp only [Option.getD] at w w'; simp [held, besideSetup, w, w', once_mark once.1, link, linkFiles]
  have held' := holds []
  rw [← empty] at held'
  have linked : Linked modes part g c c' link := by
    intro x hx
    obtain ⟨files, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    have a := l _ (by rw [held', linkFiles, hx]; rfl)
    have b := l' _ (by rw [held', linkFiles, hx]; rfl)
    simp only [linkOf, List.take_append_drop] at a b
    exact ⟨a, b⟩
  refine ⟨once, linked, fun scoreClass request client answer => ?_⟩
  intro prompt own lt slotIs check fits told
  have files : whole model guard (proofOf file (some client) answer) = { file with weights := setup.1, safeguardWeights := setup.2, client } := by
    simp only [whole, proofOf, model, guard, cut, List.take_append_drop, Option.getD_some, same]
  refine (request_iff has g once linked mode scoreClass request _).2 ⟨fits, ?_, fun bits hb => ⟨((List.range (modes.at mode).slots).map fun i => (i, verdicts i)).take 1, ?_, ?_⟩⟩
  · rw [files]; simp only [own, holds] at check; exact check
  · obtain ⟨-, _, rfl⟩ := told bits hb
    rw [files]; rw [held', empty] at bitCheck; exact OwnSlot.bitCheckLinked_first bitCheck 1
  · rw [← (told bits hb).1]; simp only [proofOf, Option.getD_some, slotIs]
    obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero lt.ne'
    rw [show (modes.batch mode).slots = n + 1 from e, List.range_succ_eq_map]; rfl
end
variable {K : Kits} {Key : Type} {provider : Provider K} {key : Key → K.Place × ℕ} {Valid : K.Place → K.Model → List Token → List Token → Prop}
  {IsVerdict : K.Place → K.Model → K.Safeguards → List Token → List Token → ℕ → Prop} {Admits : K.Place → List ClientRequest → Prop}
variable (provider) in
/-- The provider's coins open its digests. -/
def Opens : Prop := Kits.Opens provider.idle
variable (provider key Valid IsVerdict Admits) in
/-- What each step of the service keeps at one hash function: the last link, the number of batches and the state. -/
structure Steps (model : K.Model) (safeguards : K.Safeguards) (g : Hash) (drawn : provider.Randomness) where
  Inv : Option (Posts K) → ℕ → (provider.service model safeguards).State → Prop
  start : Inv none 0 ((provider.begin model safeguards drawn).evaluate g)
  link : ∀ l n st i, Inv l n st → ∀ made ∈ (((provider.service model safeguards).link st i).run g).support, Inv (some made.1) n made.2
  once : ∀ l n st, Inv l n st → ∀ kit, let a := cut (headLength (K.modes kit).model) ((provider.releaseModel model drawn).evaluate g); let b := cut (headLength (K.part kit)) ((provider.releaseSafeguard safeguards drawn kit).evaluate g)
    Proof.Serving.Once (K.modes kit) (K.part kit) g a b ∧ Linked (K.modes kit) (K.part kit) g a.1.1 b.1.1 (l.map (linkAt · kit))
  batch : ∀ l n st name request, Inv l n st → (relation key Valid IsVerdict Admits).holds name model safeguards request → (relation key Valid IsVerdict Admits).takes name request →
    ∀ made ∈ (((provider.service model safeguards).batch st (key name).1 [alone (key name).2 request]).run g).support,
    ∀ bitCheck ∈ ((if request.bits.isSome then (provider.service model safeguards).part made.2.2 n () else pure (none, made.2.2)).run g).support, Inv l (n + 1) bitCheck.2 ∧
      let a := (sealedModel ((provider.releaseModel model drawn).evaluate g)).1; let b := (sealedSafeguards fun kit => (provider.releaseSafeguard safeguards drawn kit).evaluate g).1
      Check.at g (K.checkAt (key name) (fun kit => ((a kit).1, (l.map (linkAt · kit)).elim (a kit).2 (·.1.1))) (fun kit => ((b kit).1, (l.map (linkAt · kit)).elim (b kit).2 (·.1.2))) request (proofOf made.1.1 (made.2.1 0).2 bitCheck.1)) = some ()
variable {model : K.Model} {safeguards : K.Safeguards}
theorem committed {f : Hash} {cm π mst cm' π' st} (m : (cm, π, mst) ∈ (((linking provider key).argument.commitModel () model).run f).support)
    (m' : (cm', π', st) ∈ (((linking provider key).argument.commitSafeguards () mst safeguards).run f).support) : let g := endRule.on f
    ∃ r ∈ (provider.sample.run g).support, (cm, π) = sealedModel ((provider.releaseModel model r).evaluate g) ∧ mst = (model, r) ∧
      (cm', π') = sealedSafeguards (fun kit => (provider.releaseSafeguard safeguards r kit).evaluate g) ∧ st = (none, ⟨model, safeguards, r, (provider.begin model safeguards r).evaluate g, 0, 0⟩) := by
  obtain ⟨r, hr, m⟩ := mem_bind.1 ((run_ruled f _) ▸ m :)
  obtain ⟨x, hx, m⟩ := mem_bind.1 m
  rw [through_run_step, PMF.mem_support_pure_iff] at hx
  obtain ⟨rfl, rfl, rfl⟩ := mem_pure.1 m
  obtain ⟨out, m', e⟩ := mem_then.1 m'
  obtain ⟨y, hy, m'⟩ := mem_bind.1 ((run_ruled f _) ▸ m' :)
  obtain ⟨z, hz, m'⟩ := mem_bind.1 m'
  rw [each_step, PMF.mem_support_pure_iff] at hy
  rw [through_run_step, PMF.mem_support_pure_iff] at hz
  obtain rfl := mem_pure.1 m'
  obtain ⟨rfl, rfl, rfl⟩ := mem_done.1 e
  exact ⟨r, hr, hx ▸ rfl, rfl, hy ▸ rfl, hz ▸ rfl⟩
theorem keys {α : Type} {rest : (linking provider key).argument.Keys → CommitAndProve.OracleAlgorithm 256 α} {f : Hash} {out} (m : out ∈ (((linking provider key).argument.withKeys rest).run f).support) :
    ∃ a ∈ ((rest (((), ()), fun name => ((((), ()), key name), ((), ()), key name))).run f).support, out = some a := by
  obtain ⟨a, m, e⟩ := mem_then.1 (show out ∈ (CommitAndProve.OracleAlgorithm.run f (CommitAndProve.OracleAlgorithm.bind (rest _) _)).support from m)
  exact ⟨a, m, mem_done.1 e⟩
theorem all {g : Hash} {check : K.Kit → Check Unit} (yes : ∀ kit, Check.at g (check kit) = some ()) : Check.at g (K.forAll check) = some () := Proof.at_forM.2 fun kit _ => yes kit
theorem links_pass {g : Hash} {a b : K.Kit → Sealed} {posts : Posts K} (k : ∀ kit, Linked (K.modes kit) (K.part kit) g (a kit).1 (b kit).1 (some (linkAt posts kit))) : Check.at g (K.checkLinks a b (linkOfAll posts).1 (linkOfAll posts).2) = some () :=
  all fun kit => by rw [Check.at_bind]; erw [(k kit _ rfl).1]; exact (k kit _ rfl).2
/-- **Completeness with links**, with error 0, if each safeguard is its own master. -/
theorem completeness (own : ∀ kit, K.leader kit = kit) (opens : Opens provider) {budget} (steps : ∀ model safeguards f, ∀ r ∈ (provider.sample.run (endRule.on f)).support, Nonempty (Steps provider key Valid IsVerdict Admits model safeguards (endRule.on f) r)) :
    CommitAndProve.Preprocessing.Completeness (relation key Valid IsVerdict Admits).withLinks (linking provider key).argument budget 0 := by
  refine ⟨fun model safeguards => Proof.Serving.never fun f out m₀ bad => ?_, fun model safeguards V Z fair f => le_of_eq ((PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m₀ ⟨w, hw, bad⟩ => bad ?_))⟩
  all_goals obtain ⟨w', m, e⟩ := keys m₀
  all_goals obtain ⟨⟨cm, π, mst⟩, m₁, m⟩ := mem_then.1 m
  all_goals obtain ⟨⟨cm', π', st⟩, m₂, m⟩ := mem_then.1 m
  all_goals obtain ⟨r, hr, ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, rfl⟩ := committed m₁ m₂
  · obtain ⟨a, ha, m⟩ := mem_then.1 m
    obtain ⟨b, hb, m⟩ := mem_then.1 m
    obtain ⟨u, v⟩ := opens model safeguards r (endRule.on f)
    erw [run_decides (by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos u.symm), PMF.mem_support_pure_iff] at ha
    erw [run_decides (Proof.at_forM.2 fun j _ => by rw [Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_guard]; exact if_pos (v j).symm), PMF.mem_support_pure_iff] at hb
    rw [e, mem_done.1 m, ha, hb] at bad; cases bad
  obtain rfl : w' = w := Option.some.inj (e.symm.trans hw)
  obtain ⟨S⟩ := steps model safeguards f r hr
  let g := endRule.on f; let a := sealedModel (K := K) ((provider.releaseModel model r).evaluate g); let b := sealedSafeguards (K := K) fun kit => (provider.releaseSafeguard safeguards r kit).evaluate g
  obtain ⟨ivk, _, _, _, _, _, -, -, passed⟩ := loop (A := (linking provider key).argument) (Z := Z) (f := f) (start := ((((), ()), fun name => ((((), ()), key name), ((), ()), key name)), a, b))
    (fun sessions st => ∃ l s n i, S.Inv l n s ∧ st = (l.map linkOfAll, ⟨model, safeguards, r, s, n, i⟩) ∧ ∀ x ∈ sessions, CommitAndProve.Preprocessing.Passes f ((linking provider key).argument.verify (((), ()), key x.1.1) a.1 b.1 x.1.2 x.2))
    (by
      rintro v _ ⟨name, _ | request⟩ out - ⟨l, s, n, i, inv, rfl, old⟩ asked made
      · obtain ⟨mid, m₁, e⟩ := mem_then.1 made
        obtain ⟨u, m₂, e'⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
        have inv' := S.link _ _ _ _ inv u m₂
        obtain rfl := mem_pure.1 e'; obtain rfl := mem_done.1 e
        refine ⟨some u.1, u.2, n, i + 1, inv', rfl, fun y hy => (List.mem_append.1 hy).elim (old y) fun hy => ?_⟩
        obtain rfl := List.mem_singleton.1 hy
        exact Proof.Serving.passes (run_decides (links_pass fun kit => (S.once _ _ _ inv' kit).2))
      obtain ⟨mid, m₁, e⟩ := mem_then.1 made
      obtain ⟨u, m₂, m₃⟩ := mem_bind.1 ((run_ruled f _) ▸ m₁ :)
      obtain ⟨z, m₄, rfl⟩ : ∃ x ∈ ((if request.bits.isSome then (provider.service model safeguards).part u.2.2 n () else pure (none, u.2.2)).run g).support,
          mid = (proofOf u.1.1 (u.2.1 0).2 x.1, ⟨model, safeguards, r, x.2, n + 1, i⟩) := by
        dsimp only at m₃
        split at m₃ <;> rename_i c <;> simp only [c, if_true, if_false, Bool.false_eq_true] <;> obtain ⟨x, hx, e'⟩ := mem_bind.1 m₃ <;> exact ⟨x, hx, mem_pure.1 e'⟩
      obtain ⟨inv', yes⟩ := S.batch _ _ _ name request inv ((fair v _ asked).1 request rfl) ((fair v _ asked).2.1 request rfl) u m₂ z m₄
      obtain rfl := mem_done.1 e
      refine ⟨l, z.2, n + 1, i, inv', rfl, fun y hy => (List.mem_append.1 hy).elim (old y) fun hy => ?_⟩
      obtain rfl := List.mem_singleton.1 hy
      refine Proof.Serving.passes ?_
      cases l; · exact run_decides yes
      refine (CommitAndProve.run_bind ..).trans ?_
      erw [run_decides (links_pass fun kit => (S.once _ _ _ inv kit).2), PMF.pure_bind]
      exact (CommitAndProve.run_bind ..).trans ((congrArg (PMF.bind · _) (run_decides yes)).trans (PMF.pure_bind ..)))
    (V _) ⟨_, [], [], []⟩ _ rfl ⟨none, _, 0, 0, S.start, rfl, nofun⟩ _ m
  unfold CommitAndProve.Preprocessing.Served
  rw [ivk]
  have once := S.once _ _ _ S.start
  exact ⟨⟨Proof.Serving.passes (run_decides (by rw [Kits.checkModel, Check.at_bind, Check.at_guard]; erw [if_pos fun _ => rfl]; exact all fun kit => (once kit).1.1)),
    Proof.Serving.passes (run_decides (by rw [Kits.checkSafeguards, Check.at_bind, Check.at_guard]; erw [if_pos fun kit => by rw [own]]; exact all fun kit => (once kit).1.2))⟩, passed⟩
end KL.Keyed.Many
