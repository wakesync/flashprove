-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchPickedAhead.lean: the batches of KL/ArchBatchSystem after given answers: they hide, fall to games on digests, and hold one request at each place. No line-up is named. After KL/PickedAt, PickedWraps and PickedAhead. -/
import KL.ArchBatchPickedKeyed
import KL.ArchBatchSecure
import KL.ArchBatchSpun
import KL.ArchBatchPlacesTop
set_option linter.unusedSectionVars false
noncomputable section
open scoped ENNReal Classical
namespace KL.Keyed.InBatches
open FlashProve FlashProve.Compiler VerifiableInference Paths Counted Given
open CommitAndProve (OracleAlgorithm BatchOf Trace)
open CommitAndProve.Preprocessing CommitAndProve.Preprocessing.Picked
open KL.Picked (Forged Falls Pays)
local notation "Det" => DeterministicOracleAlgorithm
variable {l : QueryLog}

/-! ## The service, by slot -/

section
variable {T : ServiceTypes} {G Z X : Type} {Tape : T.Mode → Type} {protocol : X → T.Mode → Protocol T.Weights G ℕ} (first : Det X) (honest : ∀ x, Honest (protocol x) Z Tape ℕ) (later : ∀ x, LinkStrategies (protocol x) Z Tape)
/-- The simulator runs the first step on the given answers and on new ones, and opens slots when asked. -/
def slotsFrom (budget : LinkBudget) (l : QueryLog) := ServiceSimulator.behind (first.asExperimentStep.withValues (l.lookup ·)) fun x table => (honest x).slotsSimulator (later x) (Given.joined l table) budget
variable {first}
attribute [local irreducible] ZeroKnowledgeAtValuesBy in
theorem slotsFrom_hides {W S A B : Type} {p : X → Provider T.Mode W S A B} {budget w s most n more turns q tells admits ε} (small : ∀ x mode, (protocol x mode).slots ≤ most) (few : first.asExperimentStep.QueryBound n) (le : l.length + n ≤ more)
    (still : ∀ x, (((p x).service w s).within budget).Still)
    (zk : ∀ x, Sealed.FromTables more (fun table => ((honest x).linkingSimulator (later x) table).within budget) (((p x).service w s).within budget) (leakWithLinks tells) (Limits.withLinks ⟨admits, turns, q, q + turns⟩) ε) :
    Hidden l (slotsFrom first honest later budget l).perAsk (bySlot (.behind first p) budget w s) (slotLeak (leakWithLinks tells)) (Limits.withLinks ⟨admits, turns, q, q⟩)
      (ε + (q + turns * most : ℕ) * ((turns * most : ℕ) * (1 / 256 ^ 32)) + stuckAt l) := by
  have k := Given.behind (l := l) (c := 0) (S := fun x table => ((honest x).slotsSimulator (later x) table budget).perAsk) few (Proof.real_asking _ (fun x => (p x).service w s) budget () slotPart)
    (Mix.ideal_behind fun x table => ((honest x).slotsSimulator (later x) (Given.joined l table) budget).perAsk) fun x l' u => Hidden.mono
      (OwnSlot.hides_bySlot (honest x) (later x) (l'.lookup ·) budget most (small x) (limits := Limits.withLinks ⟨admits, turns, q, q⟩) (parts := q) (still x) (.withLinks _) (zk x l' (u.trans le))) le_self_add
  rw [zero_mul, add_zero] at k
  exact k.underRule
end
open Lifetime (turns) in
open KL.Klv hiding turns in
open KL.Final in
theorem sumsAt [Lifetime] {links hashes : ℕ} (few : links ≤ 2 ^ 15) (m : hashes = 2 ^ 48 ∨ hashes = 2 ^ 51) {ρ : ℝ≥0∞} : let later := Once.later
    linkBound links turns (later + Once.earlier) hashes + (later + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + ρ + ρ + ρ ≤ Once.plainError + 3 * ρ := by
  intro later
  have : hashes ≤ 2 ^ 51 := by omega
  have a : linkBound links turns (later + Once.earlier) hashes ≤ linkBound (2 ^ 15) turns (Indexed.Proof.most + 2 ^ 42) (2 ^ 51) := by rw [Once.both_eq]; simp only [linkBound]; gcongr
  have b : later + turns * 2 ^ 24 ≤ Indexed.Proof.most := by unfold later Once.later Indexed.Proof.most; omega
  exact le_of_le_of_eq (by grw [a, b]) (by unfold Once.plainError; ring)
theorem slotsFit [Lifetime] : Lifetime.turns * 2 ^ 24 ≤ Once.later := by unfold Once.later; omega

/-! ## Zero knowledge after given answers -/

section
variable {Mode Weights Safeguard Key : Type} {modes : Modes Mode Weights Safeguard ℕ} {part : Committed modes.Name Safeguard} {Fits : Mode → List Token → List Token → Prop} {provider : Provider Mode Weights Safeguard modes.model.Randomness part.Randomness} {key : Key → Mode}
  {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
open InBatches.Proof.Hides InBatches.Loop in
theorem directHidesAt {budget : LinkBudget} {turns slots most} {T : Weights → Safeguard → Service (AsRun.Proof.slotTurns Mode)} (mirrors : ∀ w s hash, Mirrors provider budget w s (T w s) hash)
    {admits : Weights → Safeguard → Mode → List ClientRequest → Prop} (few : turns * slots ≤ most) {inner : BySlot Mode} {tells : Weights → Safeguard → VerifiableInference.Batch Mode → PMF ((List Bool × List ℕ) × List ℕ)} {error}
    (asked : ∀ w s name batch, R.holds name w s batch → R.takes name batch → (admits w s (key name) (batch.requests.map Asked.client) ∧ batch.length ≤ slots) ∧ Told (tells w s) (key name) batch)
    (hides : ∀ w s, Hidden l inner.perAsk (T w s) (slotLeak (leakWithLinks (tells w s))) (Limits.withLinks ⟨admits w s, turns, most, most⟩) error) :
    HidesAt l R.withLinks (directLinked modes part Fits provider key).argument (renewing budget.links budget.batches turns) (directSimulator modes part Fits provider key inner turns).linked fun queries => if queries ≤ most then error else 1 := fun w s t V Z fair bound => by
  dsimp only; split; swap; · exact Under.one
  let run : Run _ (Limits.withLinks ⟨admits w s, turns, most, most⟩) := ⟨scheduler V Z, watching V Z, turns, fun u batch mem => by
      obtain ⟨⟨name, _ | request⟩, chosen, rfl⟩ := Option.map_eq_some_iff.1 (show (Z (rebuilt V Z u)).map (reads modes part key).batch = some batch from mem)
      · rfl
      · exact (congrArg _ (members_eq request)).mpr (asked w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.1,
    fun _ _ => bounded (each := slots) _ Z (fun v x chosen => ⟨fewer Z fair v x chosen, by
      obtain ⟨name, _ | request⟩ := x; · exact Nat.zero_le _
      exact (asks_short request).trans (asked w s name request ((fair _ _ chosen).1 request rfl) ((fair _ _ chosen).2.1 request rfl)).1.2⟩) _ ⟨_, [], [], []⟩ t _ _ (bound _) ‹_› (few.trans (Nat.le_add_right ..)), le_rfl⟩
  have once := (hides w s run).2
  dsimp only at once
  erw [ideal_eq V Z fair fun n b x y => (asked w s n b x y).2, Keyed.Proof.Hides.repeating_experiment _ _ _ _ once]
  exact (hides w s).under run _ fun h => real_eq V Z fair (mirrors w s h)
end
variable {M Mode Tag Weights Safeguard Key : Type} {modes : Modes M Weights Safeguard ℕ} {place : Mode × Tag → M} {part : Committed modes.Name Safeguard} {Fits : M → List Token → List Token → Prop}
  {key : Key → Mode} {index : Det (Key → Paths.Indexed Tag)} {first each turns links N : ℕ} {R : Relation Key Weights Safeguard (BatchOf Asked) Unit}
open InBatches.Proof Indexed.Proof in
attribute [local irreducible] endRule realExp idealExp in
theorem indexedHidesAt {X : Sealing (Indexed.paired modes place)} {provider : Provider M Weights Safeguard modes.model.Randomness part.Randomness}
    (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted X part mode made model safeguard proof) each Any)
    {S : (directLinked modes part Fits provider (tagged place key)).Simulator Unit} {ζ} (below : HidesAt l (withTags Tag R).withLinks (directLinked modes part Fits provider (tagged place key)).argument (renewing links N turns) S.linked ζ) :
    HidesAt l R.withLinks (indexedLinked X part Fits provider key index endRule).argument (renewing links N turns) (indexedSimulator X part Fits provider key index S).linked fun queries => ζ (queries + turns * each + first) + stuckAt l := by
  obtain ⟨brief, brief'⟩ := brief_of short
  intro model guard t V Z fair bound
  rw [ideal_same endRule plainly]
  exact Under.ruled (fun h e => InBatches.Proof.real_same brief brief' e.symm model guard V Z) (HidesAt.wraps (X := InBatches.Proof.wraps Fits provider key brief turns) (InBatches.Proof.carries brief) (InBatches.Proof.simulates brief S) below model guard t V Z fair bound)

/-! ## One request at each place -/

/-- Two clients whose checks pass on one shared part at one place, with unlike requests, show a collision. -/
theorem forged {X : Sealing (Indexed.paired modes place)} {n} (slotted : ∀ mode, Slotted (modes.at (place mode))) (few : ∀ mode sealed cs files kept, Few ((X.key mode sealed).batch cs files kept) n Any) (small : n ≤ 2 ^ 50)
    (mode sealed model safeguard shared) {one other : Asked × Own} (same : placeOf one.2 = placeOf other.2) (unlike : ¬one.1.Same other.1) : ∃ c : Forged (2 ^ 51), ∀ hash,
      let passes (x : Asked × Own) := Check.at (endRule.on hash) (Indexed.checkRequest X part Fits mode sealed x.1.score model safeguard x.1.request (proofFor shared x.2)) = some (); passes one → passes other → c.Passes hash :=
  ⟨⟨pairCheck _ (sharedCheck part X mode sealed model safeguard shared) one other, few_le (few_pair (slotted _) (few_shared few ..) ..) (by omega), fun _ _ _ _ good run logged => unlike (pair_same (slotted _) good run logged same)⟩,
    fun _ a b => passes_pair a b⟩
theorem sure {hash} {c : Check Unit} (m : true ∈ ((decides c).run hash).support) : Check.at (endRule.on hash) c = some () := by
  rw [Keyed.Proof.Sound.run_decides, PMF.mem_support_pure_iff] at m; exact Keyed.Proof.Sound.isSome_unit.1 m.symm

/-! ## A key for each commitment -/

variable (Y : Outer (Indexed.paired modes place)) (part : Committed modes.Name Safeguard) (Fits : M → List Token → List Token → Prop) (provider : (Bool → Paths.Indexed Tag) → Provider M Weights Safeguard modes.model.Randomness part.Randomness) (key : Key → Mode) (index : Det (Key → Paths.Indexed Tag))
  (model : Commitment → QueryLog → Option Weights) (safeguard : Commitment → QueryLog → Option Safeguard) (inner : Trace 256 → BySlot M) (turns : ℕ)
/-- **InBatches.batched**, with the simulator of a service for each list of earlier queries. -/
def madeAfter : BatchedAfter 256 Key Weights Safeguard Asked Unit Unit := let X l := batched Y part Fits provider key index model safeguard (inner l) turns
  .ofLinks (X []).linking (X []).batching (X []).extractor fun l => (X l).simulator
variable {Y part Fits provider key index model safeguard inner turns}
theorem index_after : (madeAfter Y part Fits provider key index model safeguard inner turns).argument.index = (Indexed.reading endRule (Once.both index Y.make)).bind fun made =>
    .pure (some ((ahead Y part Fits provider key index).keys (((), ()), fun name => ((key name, made.1 name), key name, (made.1 name).tag, (made.1 name).sealed)) (Y.keys made.2))) := by
  simp only [madeAfter, BatchedAfter.ofLinks, batched, CommitKeys.batched, CommitKeys.argument, indexedBy, ahead, Once.ahead, Once.both, Once.Proof.reading_bind, CommitAndProve.Preprocessing.Proof.bind_assoc, CommitAndProve.Preprocessing.Proof.pure_bind]; rfl
theorem keysAfter : (madeAfter Y part Fits provider key index model safeguard inner turns).argument.GivesKeys := givesKeys (model := model) (safeguard := safeguard) (turns := turns) (inner := inner [])
theorem blindAfter : (madeAfter Y part Fits provider key index model safeguard inner turns).Blind := fun l => blind (model := model) (safeguard := safeguard) (inner := inner l)
theorem apartAfter {n} (slotted : ∀ mode, Slotted (modes.at (place mode))) (few : ∀ mode sealed cs files kept, Few ((Y.inner.key mode sealed).batch cs files kept) n Any) (small : n ≤ 2 ^ 50) :
    (madeAfter Y part Fits provider key index model safeguard inner turns).Apart Asked.Same (2 ^ 51) := by
  rintro vk cm cm' (_ | link) shared one other same unlike
  · exact (forged (Fits := Fits) slotted few small (vk.1, vk.2.1) vk.2.2 cm cm' shared same unlike).imp fun _ k hash a b => k hash (sure a) (sure b)
  · exact (forged (Fits := Fits) slotted few small (vk.1, vk.2.1) vk.2.2 (cm.1, link.1) (cm'.1, link.2) shared same unlike).imp fun _ k hash a b => k hash (sure a) (sure b)
section
variable {n m : ℕ} {takes : (Bool → Paths.Indexed Tag) → Check Unit} (has : modes.safeguard = some part) (honest : ∀ h, Y.Honest h (Y.make.evaluate h) ∧ Check.at h (takes (Y.make.evaluate h)) = some ())
include has honest
theorem hidesAfter (once : FewAlg Y.make n Any ∧ Y.make.underRule endRule = Y.make)
    (pastes : ∀ made own : Bool → Paths.Indexed Tag, (∀ c π, FewAlg (Once.pasted modes.model modes.randomString ((Y.keys made).1, own false) c π) m Any) ∧ ∀ c π, FewAlg (Once.pasted part modes.randomString ((Y.keys made).2, own true) c π) m Any)
    (short : FewAlg index first Any ∧ ∀ mode made model safeguard proof, FewAlg (Indexed.pasted Y.inner part mode made model safeguard proof) each Any)
    (short' : ∀ x mode made model safeguard proof, FewAlg (Indexed.pasted (modes := held modes (Y.direct x)) (Y.inner.held (Y.direct x)) (Direct.part (Y.direct x true) part) mode made model safeguard proof) each Any)
    (plain : index.underRule endRule = index) (indexed : ∀ h name, Y.inner.Honest h (index.evaluate h name) (key name)) (opened : ∀ x, Opens (provider x))
    (below : ∀ x, Completeness (withTags Tag R).withLinks (heldLinked Y part Fits provider key place x).argument (renewing links N turns) 0) {all few most ε a} (brief : first + n ≤ all) (fits : few + (n + 2 * (n + m)) + turns * each + first ≤ most)
    (hidden : ∀ l, l.length ≤ few + 2 * all → let P := Once.serving Y part provider; HidesAt l (withTags Tag R).withLinks (directLinked modes part Fits P (tagged place key)).argument (renewing links N turns)
      (directSimulator modes part Fits P (tagged place key) (inner l) turns).linked fun q => if q ≤ most then a + stuckAt l else 1) (small : ∀ ρ, a + ρ + ρ + ρ ≤ ε + 3 * ρ) :
    (madeAfter Y part Fits provider key index model safeguard inner turns).named.Hides R (fun _ => ()) (fun _ => N) (fun _ => links) turns all few ε 3 := by
  let O := atop Y part Fits provider key index
  have e l := CommitKeys.batched_named (ahead Y part Fits provider key index) (belowBatches Y part Fits provider key index) ⟨fun _ sealed => model sealed.1, fun _ sealed => safeguard sealed.1⟩
    (indexedSimulator Y.inner part Fits (Once.serving Y part provider) key index (directSimulator modes part Fits _ (tagged place key) (inner l) turns))
  refine BatchedAfter.hides_ofLinks (Once.Coinless.more (Once.plainKeys (O := ahead Y part Fits provider key index) (P := Any) (.map (Once.plainReading plain short.1) _) ((Once.Proof.ruled_bind ..).trans (by rw [once.2]; rfl)) (Indexed.Proof.few_map _ once.1)) brief)
    ((congrArg (fun X : Named .. => Completeness R.withLinks X.linking.argument (renewing links N turns) 0) (e [])).mpr (complete has honest (fun x => ⟨short.1, short' x⟩) indexed opened below)) fun l le => ?_
  refine (congrArg (fun X : Named .. => HidesAt l R.withLinks X.linking.argument (renewing links N turns) X.simulator.linked _) (e l)).mpr (HidesAt.upTo
    (CommitKeys.hidesAt (O := O) (fun f => ⟨_, Proof.index_runs f⟩) (Proof.brief once pastes) (indexedHidesAt short (hidden l le))) fun q u => ?_)
  rw [if_pos (by omega)]; exact small _
open Keyed.Proof.Sound Keyed.Once Keyed.Once.Proof Indexed.Proof in
/-- As Picked.fallsAhead, with the score from the request. -/
theorem fallsAfter {Valid IsVerdict Admits X W W' most loud all} {Ok : Hash → Prop} {Bad Other Other'} {room shown}
    (taken : ∀ hash name, let made := index.evaluate hash name; Check.at hash (Y.inner.take (key name, made.tag) made.sealed) = some ()) (pays : Pays (Indexed.reading endRule (both index Y.make)) loud all) (two : 2 ≤ most)
    (wrap : Commitment × Commitment → _ → Option X) (wins : ∀ h, Ok h → ∀ c log m, Y.Wrong takes part model safeguard Valid IsVerdict (endRule.on h) c log m → ∃ y ∈ wrap c m, Bad h [c.1, c.2] log y)
    (open₁ : _ → _ → Option W) (other : ∀ h, Ok h → ∀ c' log w r, let c := (modes.model.commit modes.randomString w r).evaluate (endRule.on h); model c log ≠ some w → ∃ y ∈ open₁ w r, Other h [c, c'] log y)
    (open₂ : _ → _ → Option W') (other' : ∀ h, Ok h → ∀ c log s r, let c' := (part.commit modes.randomString s r).evaluate (endRule.on h); safeguard c' log ≠ some s → ∃ y ∈ open₂ s r, Other' h [c, c'] log y) :
    KL.Picked.FallsByKey (madeAfter Y part Fits provider key index model safeguard inner turns).named ((relation key Valid IsVerdict Admits).inBatches room shown) (fun _ => ()) most loud all Ok Bad Other Other' Bad := by
  let key' (x : Key × ℕ) := (key x.1, x.2); let index' := index.bind fun made => .done fun x : Key × ℕ => made x.1
  let X := batched Y part Fits provider key index model safeguard (inner []) turns
  have made {hash x} (m : x ∈ ((Indexed.reading endRule (both index Y.make)).run hash).support) : x = (index.evaluate (endRule.on hash), Y.make.evaluate (endRule.on hash)) := by
    rwa [run_reading, PMF.mem_support_pure_iff, both_eq] at m
  have told {hash} {a : OracleAlgorithm 256 Bool} {b} (e : a.run hash = .pure b) (m : true ∈ (a.run hash).support) : b = true := by rw [e, PMF.mem_support_pure_iff] at m; exact m.symm
  refine BatchedAfter.falls_inBatches (Sh := Unit) (Falls.ofLinks (A := X.argument) (S' := fun _ => ⟨⟨Empty, .pure none, nofun, nofun⟩, nofun⟩) ?_)
  refine ⟨_, _, _, index_after (inner := inner) (turns := turns), pays, fun c c' => [c.1, c'.1], fun _ _ => two, ⟨⟨fun m c c' _ (x : Bytes) => wrap (c.1, c'.1) (.inl (m.2, some (c.2 ++ x), none)), ?_⟩, fun m c c' _ (x : Bytes) => wrap (c.1, c'.1) (.inl (m.2, none, some (c'.2 ++ x))), ?_⟩,
    ⟨⟨fun _ _ _ _ x => open₁ x.1 x.2, ?_⟩, fun _ _ _ _ x => open₂ x.1 x.2, ?_⟩, fun m c c' _ (x : Key × (Bytes × Bytes) × Option Asked × (Link ⊕ (Option Link × Keyed.Proof))) => let own := m.1 x.1
      wrap (c.1, c'.1) (x.2.2.1.elim (Sum.inl (m.2, some (c.2 ++ x.2.1.1), some (c'.2 ++ x.2.1.2))) fun r => Sum.inr (r.score :: r.words, r.reply,
        (((key x.1, own.tag), Y.pack (key x.1) own.sealed m.2, whole (c, x.2.1.1) (c', x.2.1.2) (Keyed.Proof.Sound.given x.2.2.2).2, linkFiles (Keyed.Proof.Sound.given x.2.2.2).1) : Y.Proof), (Keyed.Proof.Sound.given x.2.2.2).2.evidence)), ?_⟩ <;>
    rintro hash ok _ m _ ⟨⟩ cm cm' log x yes no <;> obtain rfl := made m
  · exact wins hash ok (cm.1, cm'.1) log _ ⟨⟨(honest _).2, loneFile (sure yes), rfl⟩, fun k => (Option.isSome_iff_ne_none.1 (k.1 rfl)) no⟩
  · exact wins hash ok (cm.1, cm'.1) log _ ⟨⟨(honest _).2, rfl, loneFile (sure yes)⟩, fun k => (Option.isSome_iff_ne_none.1 (k.2 rfl)) no⟩
  · have e : _ = cm.1 := of_decide_eq_true ((through_evaluate_bind ..).symm.trans (told (run_step ..) yes))
    have k := other hash ok cm'.1 log x.1 x.2; dsimp only at k; rw [e] at k; exact k no
  · have e : _ = cm'.1 := of_decide_eq_true ((through_evaluate_bind ..).symm.trans (told (run_step ..) yes))
    have k := other' hash ok cm.1 log x.1 x.2; dsimp only at k; rw [e] at k; exact k no
  obtain ⟨name, ⟨π, π'⟩, request, proof⟩ := x
  have run keys (vk : Mode × Tag × Bytes) : (X.linking.argument.verify (keys, vk) cm cm' request proof).run hash =
      .pure (lastStep part (endRule.on hash) (keys.1.2, keys.2.2) (Indexed.checkRequest Y.inner part Fits (vk.1, vk.2.1) vk.2.2 (request.elim 0 (·.score))) cm cm' (request.map Asked.request) proof) := by
    refine Eq.trans ?_ (run_ahead (Y := Y) (Fits := Fits) (provider := provider) (key := key') (index := index') hash keys ((vk.1, request.elim 0 (·.score)), vk.2) cm cm' (request.map Asked.request) proof)
    obtain _ | ⟨_ | _, _⟩ := proof <;> cases request <;> rfl
  replace yes := told (run_acceptsAll hash (run_decides ..) (run_decides ..) (run ..)) yes
  simp only [Bool.and_eq_true] at yes
  obtain ⟨⟨once, once'⟩, last⟩ := yes
  change ¬∃ w ∈ model cm.1 log, ∃ s ∈ safeguard cm'.1 log, ∀ r ∈ request, (relation key Valid IsVerdict Admits).holds name w s r at no
  refine wins hash ok (cm.1, cm'.1) log _ ?_
  rcases request with _ | r
  · exact ⟨⟨(honest _).2, loneFile (isSome_unit.1 once), loneFile (isSome_unit.1 once')⟩, fun ⟨a, b⟩ => no ⟨_, Option.get_mem (a rfl), _, Option.get_mem (b rfl), nofun⟩⟩
  obtain _ | ⟨link, proof⟩ := proof; · cases last
  obtain ⟨linked, last⟩ := lastStep_iff.1 last
  exact wrong_of (key := fun name => (key name, r.score)) (Admits := Admits) (takes := takes) (r := r.request) has ((honest _).1.own (_, _) _ (taken ..)) (taken ..) ⟨isSome_unit.1 once, isSome_unit.1 once'⟩ linked last
    fun ⟨w, a, s, b, k⟩ => no ⟨w, a, s, b, by rintro _ ⟨⟩; exact k⟩
end
end KL.Keyed.InBatches
