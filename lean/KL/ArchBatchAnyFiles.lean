-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchAnyFiles.lean: batches for any number of setups on one pair of commitments, where keys still name places: all four properties, by one rule and by drawn rules with all draws from keys. After KL/ArchBatchSpun and KL/ArchBatchFiles. -/
import KL.ArchBatchAnyLate
import KL.ArchBatchSpun
import KL.ArchBatchPlacesTop
import KL.KeyedGRunAny
noncomputable section
namespace KL.Keyed.InBatches
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing
open Keyed.Once (stamped providerAt)
open AsRun (Begins)
open Lifetime (turns)
open scoped ENNReal Classical
variable [Lifetime]
namespace Any.Proof
open Keyed.Any (PublicParameters)
open Keyed.Any.Proof (right slots)
open Keyed.Once.Any (serving)
open Keyed.Late.Any (Tagged place modes)
open AsRun.Any.Proof (own service fit across begins starts inOrder opens)
open AsRun.Proof InBatches.Proof InBatches.Proof.Hides
section
variable {Name : Type} {rooms : Final.Keys Name} {w : rooms.Weights} {s : rooms.Safeguard}
theorem told (C : rooms.Staff) (m : rooms.Places) (tag) {batch : BatchOf Asked} (fits : C.troupe.Fits (w, s) m (batch.requests.map Asked.client))
    (ok : Right (fun w : rooms.Weights => (rooms.setup m.1).ValidOutput (w.at m.1)) (fun w (s : rooms.Safeguard) => (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) w s batch) :
    InBatches.Told (C.tagged.best.tells (w, s)) (place rooms (m, tag)) batch := by
  have rel x (mem : x ∈ batch.marked) := (Final.Keys.Proof.relation_iff C w m.1 m.2 _ _).2 (ok x mem).1
  refine ⟨C.tagged.best.reports (w, s) (place rooms (m, tag)) (batch.requests.map Asked.client), ?_, fun x mem b is => ?_⟩
  · simp only [Troupe.tells, marked_eq, members_eq]; simp only [List.map_map (l := batch.marked), Function.comp_def]
    exact congrArg (fun l => PMF.pure ((l, _), _)) (List.map_congr_left fun x mem => decide_eq_true (rel x mem))
  have sits := client_at mem
  have lt := (List.getElem?_eq_some_iff.1 sits).1.trans_le (fits.met []).1
  have r := (Final.Keys.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
  have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e
  dsimp only at shown; rw [textAt sits] at shown
  have good : C.troupe.best.right (w, s) m x.1.client.prompt x.1.client.output (C.troupe.best.verdict m (w, s) (System.texts (batch.requests.map Asked.client)) x.2) := Eq.mp (congrFun₃ e _ _ _).symm (shown (rel x mem))
  exact (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((Final.Proof.oneVerdict _ _ _ (ok x mem).1.1).unique (right C good) ((ok x mem).2 b is)))
theorem few (C : rooms.Staff) (m : rooms.Places) {batch : BatchOf Asked} (fits : C.troupe.Fits (w, s) m (batch.requests.map Asked.client)) : batch.length ≤ 2 ^ 24 := ((length_eq batch).ge.trans (fits.met []).1).trans (slots C m).2
end
variable {pp : PublicParameters} {Key ι : Type} {key : Key → pp.Mode} {R : Relation Key pp.Weights pp.Safeguard (BatchOf Asked) Unit}
variable (key R) in
/-- **What is asked fits the tables of each rule**, also in a first room, and its marked requests are right. -/
def Asks {passes : pp.Passes} (rules : ι → passes.Rule) : Prop := ∀ w s name batch, R.holds name w s batch → R.takes name batch →
  (∀ i, (own (rules i) w s).troupe.Fits (w, s) (key name) (batch.requests.map Asked.client)) ∧ Right (pp.Valid (key name)) (pp.IsVerdict (key name)) w s batch
theorem asks {passes : pp.Passes} (rules : ι → passes.Rule) : Asks key (batchRelation key pp.Valid pp.IsVerdict pp.Admitted) rules := fun w s _ _ a b => ⟨fun i => fit (rules i) w s _ _ b, a⟩
abbrev drawn {passes : pp.Passes} {count} (rules : Fin (count + 1) → passes.Rule) (keys : KeyPlan (Turn (Tagged passes.keys) pp.Weights pp.Safeguard)) (made : Stamps) :
    Provider (Tagged passes.keys) pp.Weights pp.Safeguard (modes passes.keys).model.Randomness (pp.publicFiles pp.base).safeguardPart.Randomness := (Provider.drawn fun i => serving passes (rules i) made).fromKeys keys
theorem openedFromKeys {passes : pp.Passes} {count} (rules : Fin (count + 1) → passes.Rule) (keys made) : Opens (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (drawn rules keys made) := opensFromKeys fun i => opens made (rules i)
variable (passes : Keyed.Once.Any.Passes pp)
theorem completeBy {rules : ι → passes.toPasses.Rule} (asked : Asks key R rules) (made : Stamps) {P} (X : Follows P fun i => serving passes.toPasses (rules i) made) (opened : Opens (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) P) :
    let D := passes.keys.outer.direct made
    Completeness (withTags Tag R).withLinks (directLinked (Paths.held (modes passes.keys) D) (Paths.Direct.part (D true) (pp.publicFiles pp.base).safeguardPart) (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) key)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most; have formed := passes.formed
  intro D; let rooms := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; let flat := AsRun.Any.flat passes.toPasses
  refine directServes (modes := Paths.held (modes rooms) D) (part := Paths.Direct.part (D true) (pp.publicFiles pp.base).safeguardPart) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget)
    (admits := fun i w s => (own (rules i) w s).tagged.Fits (w, s)) X rfl (fun i => starts made (rules i)) opened (fun i => inOrder made (rules i)) ⟨passes.requests.1, by omega⟩
    (fun i w s name batch a b => (asked w s name.1 batch a b).imp_left fun k => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (k i))
    (fun i w s => ⟨place rooms (passes.toPasses.first, someTag), AsRun.Any.Proof.fitTagged (rules i) formed w s _ _ ⟨(Final.Keys.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun i w s => ?_
  rw [running, service]
  exact Keyed.Once.Any.Proof.serves (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) formed made (own (rules i) w s) (turns + 1) (fun _ _ _ ⟨_, v⟩ => v) fun _ _ _ _ v => ⟨passes.toAreKeys, v⟩
theorem complete {rule : passes.toPasses.Rule} (asked : Asks key R fun _ : Unit => rule) (made : Stamps) : let D := passes.keys.outer.direct made
    Completeness (withTags Tag R).withLinks (directLinked (Paths.held (modes passes.keys) D) (Paths.Direct.part (D true) (pp.publicFiles pp.base).safeguardPart) (fun m => (pp.publicFiles m.1).WellFormed) (serving passes.toPasses rule made) (tagged (place passes.keys) key)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := completeBy passes asked made (.same _) (opens made rule)
theorem completeFromKeys {count} {rules : Fin (count + 1) → passes.toPasses.Rule} (asked : Asks key R rules) (keys made) : let D := passes.keys.outer.direct made
    Completeness (withTags Tag R).withLinks (directLinked (Paths.held (modes passes.keys) D) (Paths.Direct.part (D true) (pp.publicFiles pp.base).safeguardPart) (fun m => (pp.publicFiles m.1).WellFormed) (drawn rules keys made) (tagged (place passes.keys) key)).argument
      (renewing pp.par.links pp.par.requests turns) 0 := completeBy passes asked made (.fromKeys _ keys) (openedFromKeys rules keys made)
theorem hiddenBy {rules : ι → passes.toPasses.Rule} (i₀ : ι) (asked : Asks key R rules) {P ζ} {T : _ → _ → Service (slotTurns _)} (X : ∀ w s hash, Mirrors P ⟨pp.par.links, pp.par.requests⟩ w s (T w s) hash)
    (hides : ∀ w s, ZeroKnowledgeBy (AsRun.Any.inner passes.toPasses).perAsk (T w s) (slotLeak (leakWithLinks ((passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s))))
      (Limits.withLinks ⟨fun m l => ∀ i, (own (rules i) w s).tagged.Fits (w, s) m l, turns, Indexed.Proof.most, Indexed.Proof.most⟩) ζ) :
    ZeroKnowledge (withTags Tag R).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) key) (AsRun.Any.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ else 1 :=
  directHides (budget := ⟨pp.par.links, pp.par.requests⟩) X asksFit (fun w s name batch a b => let k := asked w s name.1 batch a b
    ⟨⟨fun i => (Final.Keys.Keyed.Proof.fits passes.formed.1 ..).2 (k.1 i), few _ _ (k.1 i₀)⟩, told (own (rules i₀) w s) (key name.1) name.2 (k.1 i₀) fun m y => ⟨(k.2 m y).1.2, fun b is => ((k.2 m y).2 b is).2⟩⟩) hides
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidden {rule : passes.toPasses.Rule} (asked : Asks key R fun _ : Unit => rule) : let P := Provider.behind passes.keys.outer.make (serving passes.toPasses rule)
    ZeroKnowledge (withTags Tag R).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) key) (AsRun.Any.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine hiddenBy passes () asked (Mirrors.plain (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (Keyed.Once.Proof.starts (starts · rule)) (stillBehind (begins rule)) _) fun w s => ?_
  let rooms := passes.keys; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Any.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hidesBehind (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made))
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 rooms.base).1 (rooms.accepted _)).1 (fun x => still_within (begins rule x w s).2.1 _) fun x => ?_) (less (InBatches.Proof.sums passes.links.2 (.inr rfl)))
  erw [service]; exact fewerBatches (across formed (own rule w s) B rfl renews x _ _) fun _ _ k => k ()
attribute [local irreducible] ZeroKnowledgeBy in
theorem hiddenFromKeys {count} {rules : Fin (count + 1) → passes.toPasses.Rule} (asked : Asks key R rules) (keys) : let P := Provider.behind passes.keys.outer.make (drawn rules keys)
    ZeroKnowledge (withTags Tag R).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) key)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) key) (AsRun.Any.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine hiddenBy passes 0 asked (Mirrors.derived (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (first := passes.keys.outer.make) (p := fun i => serving passes.toPasses (rules i)) (keys := keys) (fun i => begins (rules i)) _) fun w s => ?_
  let rooms := passes.keys; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Any.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hides (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made)) keys (a := 2 ^ 48) (b := 2 ^ 54)
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 rooms.base).1 (rooms.accepted _)).1 (fun i x => ?_) (fun i x => still_within (begins (rules i) x w s).2.1 _) fun i x => ?_)
    (less (AsRun.Proof.sums passes.links.2 (.inr rfl) (by norm_num) (by norm_num)))
  · erw [service]; exact AsRun.Any.Proof.asks formed ..
  · erw [service]; exact fewerBatches (across formed (own (rules i) w s) B rfl renews x _ _) fun _ _ k => k i
end Any.Proof
namespace Any
open Keyed.Any (PublicParameters)
open Keyed.Late.Any (Tagged place modes)
variable {pp : PublicParameters}
abbrev Serving (passes : pp.Passes) := Stamps → Provider (Tagged passes.keys) pp.Weights pp.Safeguard (modes passes.keys).model.Randomness (pp.publicFiles pp.base).safeguardPart.Randomness
def keyed (passes : pp.Passes) (provider : Serving passes) : Batched 256 pp.Mode pp.Weights pp.Safeguard Asked Unit :=
  Late.batched (modes := modes passes.keys) (place := place _) passes.keys.outer (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) provider id
    passes.keys.extractor passes.keys.safeguardExtractor (AsRun.Any.inner passes) turns
abbrev forBatches (pp : PublicParameters) := batchRelation id pp.Valid pp.IsVerdict pp.Admitted
omit [Lifetime] in
theorem after {Name : Type} {keys : Final.Keys Name} (formed : keys.FormedOnce) (apart : keys.Apart) : let first := keys.setup keys.base; AnyFiles.After (logged keys.outer.make) (keys.outer.Wrong (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart keys.extractor keys.safeguardExtractor
    (fun m w => (keys.setup m.1).ValidOutput (w.at m.1)) fun m w s => (keys.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) indexedError := by
  refine (Final.Once.Proof.after (Keys.Once.Proof.kin keys formed apart) (made := []) (by simp) (once := [keys.base]) (by simp) ((few_logged (Once.Proof.fewOnce (formed.2 keys.base).1.2.1 _).1).mono (fun _ => id) (by norm_num)) fun h => by rw [asks_logged, List.flatMap_singleton]; rfl).via
    (Sum.elim (fun x => ⟨keys.base, .inl x⟩) fun x => ⟨x.2.2.1.1.1.1, .inr (x.1, x.2.1, ((x.2.2.1.1.1.2, x.2.2.1.1.2), x.2.2.1.2), x.2.2.2)⟩) ?_ fun _ => le_rfl
  rintro h c log (⟨z, a, b⟩ | ⟨p, o, π, y⟩) ⟨yes, no⟩
  · exact ⟨yes, fun k => no ⟨fun x => Option.isSome_map.symm.trans ((Keys.Proof.finds keys keys.base c.1 log).1 ▸ k.1 x), fun x => Option.isSome_map.symm.trans ((Keys.Proof.finds keys keys.base c.2 log).2 ▸ k.2 x)⟩⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨yes, l, (congrArg (Check.at h <| · >>= _) (Keys.Once.Proof.batch_eq keys formed c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys _ c.1 log).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys _ c.2 log).2.symm.trans b)
  exact ⟨w, a', g, b', k⟩
theorem secure (passes : Once.Any.Passes pp) {provider : Serving passes.toPasses} {ζ} (opened : ∀ x, Opens (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (provider x))
    (complete : ∀ x, let D := passes.keys.outer.direct x; Completeness (withTags Tag (forBatches pp)).withLinks (directLinked (Paths.held (modes passes.keys) D) (Paths.Direct.part (D true) (pp.publicFiles pp.base).safeguardPart) (fun m => (pp.publicFiles m.1).WellFormed) (provider x) (tagged (place passes.keys) id)).argument (renewing pp.par.links pp.par.requests turns) 0)
    (hidden : let P := Provider.behind passes.keys.outer.make provider; ZeroKnowledge (withTags Tag (forBatches pp)).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) id)).argument (renewing pp.par.links pp.par.requests turns)
      (directSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) id) (AsRun.Any.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1) (back : ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ) :
    (keyed passes.toPasses provider).named.Secure (forBatches pp) pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b)) fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  let keys := passes.keys; have formed := passes.formed; let A := keys.setup keys.base
  have once := Final.Keyed.Proof.opensOnce A; have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  refine Late.secure (modes := modes keys) (place := place keys) (Y := keys.outer) (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (Once.Any.Proof.honest formed) someTag (Once.Proof.fewOnce F A.onceFrame)
    (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := keys.fronts keys.base) · c.1.passes c.2.1 F) (le_min_iff.1 passes.requests.2).2 opened complete
    ⟨oneModel (modes := modes keys) (model := keys.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done (place _ (passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))),
      oneSafeguard (modes := modes keys) once.2⟩ hidden (Keyed.Late.Any.Proof.counted formed.1)
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes keys) (keys.outer.direct x)) (place := place keys) (X := keys.sealing.held _) (Once.Any.Proof.fewHeld formed x)) (Keyed.Late.Any.Proof.honest formed.1) (Final.Keyed.Proof.opensWithin (by norm_num)) ?_ fun q le => ?_
  · rw [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreKeys)]
    exact after formed passes.apart
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
theorem places (passes : Once.Any.Passes pp) {provider : Serving passes.toPasses} : let X := (keyed passes.toPasses provider).byKey; let ε a b := indexedError (a + b)
    X.batching.SameAtEachPlace X.extractor Asked.Same ε ∧ X.batching.SameOnLinks X.linking X.extractor Asked.Same ε := by
  let keys := passes.keys; have formed := passes.formed
  refine Late.places (modes := modes keys) (place := place keys) (Y := keys.outer) (n := 2 ^ 50) (fun mode => let k := InBatches.slotted (keys.setup mode.1.1) (mode.1.2, mode.2); ⟨k.form, k.slots, k.words⟩)
    (Once.Proof.fewOnce (formed.2 keys.base).1.2.1 _).1 (fun m sealed cs files kept => ?_) ⟨by norm_num, le_rfl⟩
  have := InBatches.fewBatch (keys.setup m.1.1) (formed.1 m.1.1).1 (m.1.2, m.2) sealed cs files kept
  let S := (keys.setup m.1.1).taggedKernel; let K := (keys.setup m.1.1).sealing.key (m.1.2, m.2) sealed
  exact (Keys.Proof.once keys (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Few (Paths.Key.batch (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs files kept) (2 ^ 50) Any) m.1.1).mp this
end Any
end KL.Keyed.InBatches
