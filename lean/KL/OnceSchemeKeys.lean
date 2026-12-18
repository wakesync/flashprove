-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceSchemeKeys.lean: the single theorem for any number of setups on one pair of commitments, with a key for each commitment. Inputs, planner, rules and relation are those of KL/KeyedAny. -/
import KL.OnceSchemeSpun
import KL.FinalAnyKeysOnceServe
noncomputable section
namespace KL.Keyed.Once.Any
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve.Preprocessing
open Keyed.Any (Planner PublicParameters Routines claims)
open Late.Any (Tagged place modes)
open Lifetime (turns)
open scoped ENNReal Classical
section
variable {Name : Type} {keys : Final.Keys Name} {staff : keys.Staff}
/-- **The provider** at these one-time indexes, before pasting: commit proofs and links hash their tags, and batches the tag of their key. -/
def provider (routines : Routines staff) (made : Stamps) : Keyed.Provider (Tagged keys) keys.Weights keys.Safeguard ((List ℕ → ZMod p128) × Salts) (((List ℕ → ZMod p128) × (List Bytes → List ℕ → ZMod p128)) × Salts) :=
  let N := keys.namesAt made; let C := staff.tagged.named N
  .ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (X := staff.troupe.Secrets) (Tape := fun _ => staff.troupe.S.Reel staff.troupe.H × Salts)
    (fun weights safeguard => Cards.Rooms.sideUnder (routines.routine weights safeguard).tagged staff.someTagged (weights, safeguard) N)
    (fun weights safeguard => Cards.Rooms.renewalsUnder (routines.routine weights safeguard).tagged staff.links staff.someTagged (weights, safeguard) N) Prod.mk
    (withSalts (CodeToy.uniform _) (2 ^ 26) (2 ^ 35) 32) staff.someTagged (fun weights => modelProver C.S C.H { routines.model weights with } weights) ((C.firstAt staff.someTagged).safeguard.get rfl) rfl
/-- The simulator of the service. It makes the one-time indexes on answers of its own, and opens the first slot alone. -/
def innerBy (staff : keys.Staff) : LinkingSimulator (face (Tagged keys)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) :=
  .behind keys.outer.make.asExperimentStep fun made table => (Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (keys.namesAt made)).firstSlotsSimulator (Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (keys.namesAt made)) table 1
end
variable [Lifetime]
/-- **The check of the public parameters**: that of KL/KeyedAny and the form that seals ask of batch and one-time programs. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes where
  formed : toAreKeys.keys.FormedOnce
variable {pp : PublicParameters} (passes : pp.Passes)
def serving (rule : passes.Rule) (made : Stamps) : Keyed.Provider (Tagged passes.keys) pp.Weights pp.Safeguard (modes passes.keys).model.Randomness (pp.publicFiles pp.base).safeguardPart.Randomness :=
  if some : Nonempty pp.Weights then provider (rule some) made else Keyed.Rooms.nobody some
/-- It reads no rule. -/
def inner : LinkingSimulator (face (Tagged passes.keys)) (List ProofFiles) (List Bool × List ℕ) (List ℕ) := if some : Nonempty pp.Weights then innerBy (passes.staff some) else Keyed.OneSetup.idle
def keyed (rule : passes.Rule) : Named 256 pp.Key pp.Weights pp.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired (modes passes.keys) (place _)) := passes.keys.outer; let part := (pp.publicFiles pp.base).safeguardPart; let Fits (m : Tagged passes.keys) := (pp.publicFiles m.1).WellFormed
  let P := Once.serving Y part (serving passes rule)
  (late Y part Fits (serving passes rule) pp.key).named (Late.extractor Y.inner part Fits P pp.key passes.keys.extractor passes.keys.safeguardExtractor)
    (Late.simulator Y.inner part Fits P pp.key (Keyed.simulator (modes passes.keys) part Fits P _ (inner passes) turns))
namespace Proof
open Keyed.Any.Proof (right slots)
open Late.Any.Proof (told counted)
open Final.Keys.Once.Serve (onceAt namesOf)
section
variable {Name : Type} {keys : Final.Keys Name} (formed : keys.FormedOnce) {w : keys.Weights} {s : keys.Safeguard} {staff : keys.Staff} (routines : Routines staff) (made : Stamps)
omit [Lifetime] in
theorem parts : let A := keys.setup keys.base; let M := A.kernel.modesAt (keys.stampedNames made) (keys.fronts keys.base); let H := Paths.held (modes keys) (keys.outer.direct made)
    (H.model, H.safeguard, H.modelLink, H.safeguardLink) = (M.model, M.safeguard, M.modelLink, M.safeguardLink) := Spun.heldAt (keys.setup keys.base).kernel.ownNames (keys.fronts keys.base) [] (fun _ => []) made
omit [Lifetime] in
theorem starts : Starts (provider routines made) :=
  starts_ofHonest (fun _ _ => rfl) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (keys.namesAt made); (congrArg (fun t : Witness (keys.setup keys.base).kernel.model => modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
omit [Lifetime] in
theorem opens : Opens (modes := modes keys) (part := (keys.setup keys.base).safeguardPart) (provider routines made) := fun w s r h =>
  let C := staff.tagged.named (keys.namesAt made); let P := provider routines made; let S := (keys.setup keys.base).kernel
  have k : Opens (modes := { S.modesAt (keys.stampedNames made) (keys.fronts keys.base) with Name := ℕ, Proof := ProofFiles, batch := (modes keys).batch }) (part := partAt S (keys.stampedNames made) (keys.fronts keys.base)) P :=
    opens_ofHonest (T := staff.tagged.dressedTypes) (protocol := C.firstAt) (first := staff.someTagged) (fun _ _ => rfl) fun _ _ _ => rfl
  have e := Once.Proof.heldParts (x := S.ownNames) (n := keys.fronts keys.base) made
  ⟨(k w s r h).1.trans (congrArg _ (Once.Proof.commit_eq e.1 (HEq.refl (P.modelCoins w r)))), (k w s r h).2.trans (congrArg _ (Once.Proof.commit_eq e.2 (HEq.refl (P.safeguardCoins w s r))))⟩
include formed
theorem serves (C : keys.Staff) {budget} {Valid IsVerdict} (count) (valid : ∀ (m : Tagged keys) p o, Valid m w p o → (keys.setup m.1).ValidOutput (w.at m.1) p o)
    (verdict : ∀ (m : Tagged keys) p o v, (keys.setup m.1).IsVerdict (w.at m.1) (s.at m.1) p o v → IsVerdict m w s p o v) : let D := keys.outer.direct made
    HoldsInEveryRun ((C.bareAt budget made (w, s)).underRule endRule) (limits (C.tagged.Fits (w, s)) count) fun hash =>
      Serves (Paths.held (modes keys) D) (Paths.Direct.part (D true) (keys.setup keys.base).safeguardPart) Valid IsVerdict budget w s (endRule.on hash) := by
  intro D
  let N := keys.namesAt made; let B := C.tagged.best.named N; let M := Paths.held (modes keys) D; let G := Paths.Direct.part (D true) (keys.setup keys.base).safeguardPart; let S := (keys.setup keys.base).kernel
  have u := Final.Keys.Keyed.Proof.steady formed.1 C
  have same a b c d (m : Tagged keys) : ({ keys.tagged with model := a, safeguard := b, modelLink := c, safeguardLink := d } : Modes _ keys.Weights keys.Safeguard ℕ).linked (keys.named m) =
    ({ modes keys with model := a, safeguard := b, modelLink := c, safeguardLink := d } : Modes _ keys.Weights keys.Safeguard ℕ).linked m := rfl
  have back := Once.Proof.linked_held (modes keys) D (parts made)
  have checks hash : ChecksAs (T := B.dressedTypes) (Cards.Rooms.renewalsUnder C.tagged C.links C.someTagged C.blank N) M hash :=
    Once.Proof.checksBy (T := B.dressedTypes) (protocol := B.firstAt) (fun m => ((Final.Keys.Once.Serve.linkedAt C made C.blank (2 ^ 26) m).trans (same _ _ _ _ m)).trans (back m)) hash
  have e := Once.Proof.heldParts (x := S.ownNames) (n := keys.fronts keys.base) made
  have opens g a b (y : B.Opens C.someTagged (w, s) g a b) : (∃ r, a = (M.model.commit M.randomString w r).evaluate g) ∧ ∃ r, b = (G.commit M.randomString s r).evaluate g :=
    ⟨(congrArg (fun p : Committed ℕ _ => ∃ r, a = (p.commit S.index.pieces w r).evaluate g) e.1).mpr y.1, (congrArg (fun p : Committed ℕ _ => ∃ r, b = (p.commit S.index.pieces s r).evaluate g) e.2).mpr (y.2 _ rfl)⟩
  have fits m p o (v : Valid m w p o) : (Cards.Rooms.sideUnder C.tagged C.someTagged C.blank N).relation (w, s) m p o := (Keys.Proof.relation_iff C w m.1 m.2.1 p o).2 (valid m p o v)
  have rights m p o v (k : B.right (w, s) m p o v) : IsVerdict m w s p o v := verdict m p o v (right C (y := m.2.1) k)
  have k := Cards.Rooms.servesUnder (J := C.links) (blank := C.blank) (budget := budget) C.someTagged N u.1 u.2 count (2 ^ 64) (2 ^ 64) (w, s)
  have := serves_inRuns (T := B.dressedTypes) (modes := M) (part := G) (Once.Proof.onCopiesBy B C.links C.someTagged C.blank _ _ (w, s)) (fun _ => checks _) (fun _ => opens _) fits (fun m p o v _ => rights m p o v) k
  exact this
omit made
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
theorem hides (C standIn : keys.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) (q) {t} (mix : Mix.Real keys.outer.make.asExperimentStep t fun made => C.bareAt budget made (w, s)) :
    ZeroKnowledgeBy ((innerBy standIn).within budget) ((t.underRule endRule).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks (C.tagged.best.tells (w, s)))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, q⟩)
      (linkBound budget.links turns (q + 2 ^ 42) (2 ^ 51) + 1 / 2 ^ 250 + q * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have across made : Sealed.FromTables (I := turnsAt C.tagged.Mode) (2 ^ 42) (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (keys.namesAt made)) (C.bareAt budget made (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, q⟩) (linkBound budget.links turns (q + 2 ^ 42) (2 ^ 51)) := by
    obtain ⟨-, a, b⟩ := Keys.Proof.steady C; have r := Final.Keys.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keys.Keyed.Proof.steady formed.1 standIn; have e := Final.Keys.Keyed.Proof.idle formed.1 standIn
    generalize standIn.blank = z at e ⊢
    obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
    exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns q q (w, s) _
  have k := Sealed.hides (PublicFiles.cheap (formed.2 keys.base).1 (keys.accepted _)).1 across
  have b : Mix.Ideal keys.outer.make.asExperimentStep ((LinkingSimulator.behind keys.outer.make.asExperimentStep fun made => (Cards.Rooms.sideUnder standIn.tagged standIn.someTagged standIn.blank (keys.namesAt made)).linkingSimulator
    (Cards.Rooms.renewalsUnder standIn.tagged standIn.links standIn.someTagged standIn.blank (keys.namesAt made))).within budget) fun made => Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (keys.namesAt made) := Mix.ideal_within _ budget
  have k := (Mix.hides (I := turnsAt C.tagged.Mode) mix b k).underRule endRule_rare
  exact Mix.firstSlots (U := standIn.tagged.best.dressedTypes) (G := keys.Safeguard) (V := ℕ) (Z := standIn.troupe.Secrets) (Tape := fun _ => standIn.troupe.S.Reel standIn.troupe.H × Salts) (protocol := fun made => (standIn.tagged.best.named (keys.namesAt made)).firstAt) (fun made => Cards.Rooms.sideUnder standIn.tagged standIn.someTagged standIn.blank (keys.namesAt made)) (fun made => Cards.Rooms.renewalsUnder standIn.tagged standIn.links standIn.someTagged standIn.blank (keys.namesAt made))
    budget 1 (most := 2 ^ 24) (fun _ m => (slots standIn ⟨m.1, m.2.1⟩).2) k
omit [Lifetime] in
theorem honest (h) : keys.outer.Honest h (keys.outer.make.evaluate h) ∧ Check.at h (Paths.takeBoth ((keys.setup keys.base).kernel.takeOnce (keys.setup keys.base).onceFrame) (keys.outer.make.evaluate h)) = some () :=
  let A := keys.setup keys.base; have F := (formed.2 keys.base).1.2.1; have k := Once.Proof.honestAt (n := keys.fronts keys.base) F A.onceFrame A.indexFrame A.kernel.bareKinds id h
  ⟨⟨fun _ _ yes => F.packs _ h (Guarded.unseals_length yes), k.1.2, k.1.3⟩, k.2⟩
omit [Lifetime] in
theorem fewHeld (made) (m : keys.Places × Tag) (sealed cs one kept word tree) : FewAlg (((keys.sealing.held (keys.outer.direct made)).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any := by
  have c := Final.Proof.checked (keys.accepted m.1.1)
  have := Once.Proof.fewPasteAt (x := namesOf made m.1.1) (n := keys.fronts m.1.1) c.1.passes c.2.1 (formed.1 m.1.1).1 (keys.setup m.1.1).indexFrame (m.1.2, m.2) sealed cs one kept word tree
  let S := (keys.setup m.1.1).taggedKernel; let K := (keys.setup m.1.1).sealing.key (m.1.2, m.2) sealed
  refine (congrArg (fun t : _ × _ × _ × _ => FewAlg (((keys.sealing.over t.1 t.2.1 t.2.2.1 t.2.2.2).key m sealed).paste cs one kept word tree) (2 ^ 49 + 4 + 2 ^ 47) Any) (parts made)).mpr ?_
  exact (congrArg (FewAlg · _ Any) (onceAt made (fun O => let P := Iop.Family.linked (T := typesBy _ Unit) (O.family fun _ => S.strings.batch (m.1.2, m.2)) (O.layout fun _ => S.spun.batch (m.1.2, m.2)) ()
    Paths.Key.paste (P := P.toProtocol) ⟨K.name, K.shape, K.root, K.rounds⟩ cs one kept word tree) m.1.1)).mp this
omit [Lifetime] in
open AnyFiles in
theorem after (apart : keys.Apart) : let first := keys.setup keys.base; After keys.outer.make (keys.outer.Wrong (Paths.takeBoth (first.kernel.takeOnce first.onceFrame)) first.safeguardPart keys.extractor keys.safeguardExtractor
    (fun m w => (keys.setup m.1).ValidOutput (w.at m.1)) fun m w s => (keys.setup m.1).IsVerdict (w.at m.1) (s.at m.1)) indexedError := by
  refine (Final.Once.Proof.after (Keys.Once.Proof.kin keys formed apart) (made := []) (by simp) (once := [keys.base]) (by simp) ((Once.Proof.fewOnce (formed.2 keys.base).1.2.1 _).1.mono (fun _ => id) (by norm_num)) fun h => by rw [List.flatMap_singleton]; rfl).via
    (Sum.elim (fun x => ⟨keys.base, .inl x⟩) fun x => ⟨x.2.2.1.1.1.1, .inr (x.1, x.2.1, ((x.2.2.1.1.1.2, x.2.2.1.1.2), x.2.2.1.2), x.2.2.2)⟩) ?_ fun _ => le_rfl
  rintro h c log (⟨z, a, b⟩ | ⟨p, o, π, y⟩) ⟨yes, no⟩
  · exact ⟨yes, fun k => no ⟨fun x => Option.isSome_map.symm.trans ((Keys.Proof.finds keys keys.base c.1 log).1 ▸ k.1 x), fun x => Option.isSome_map.symm.trans ((Keys.Proof.finds keys keys.base c.2 log).2 ▸ k.2 x)⟩⟩
  obtain ⟨l, pass, no⟩ := no
  refine ⟨yes, l, (congrArg (Check.at h <| · >>= _) (Keys.Once.Proof.batch_eq keys formed c π)).symm.trans pass, fun ⟨w, a, g, b, k⟩ => no ?_⟩
  obtain ⟨w, a', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys _ c.1 log).1.symm.trans a)
  obtain ⟨g, b', rfl⟩ := Option.map_eq_some_iff.1 ((Keys.Proof.finds keys _ c.2 log).2.symm.trans b)
  exact ⟨w, a', g, b', k⟩
end
theorem givesKeys (rule : passes.Rule) : (keyed passes rule).argument.GivesKeys := CommitKeys.givesKeys fun _ => ⟨_, rfl⟩
theorem secure (passes : Passes pp) (rule : passes.toPasses.Rule) : (keyed passes.toPasses rule).Secure pp.relation pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) else 1 := by
  let keys := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩; have formed := passes.formed; have := Lifetime.least; have := Lifetime.most
  let P := serving passes.toPasses rule; let part := (pp.publicFiles pp.base).safeguardPart; let Fits (m : Tagged keys) := (pp.publicFiles m.1).WellFormed
  let names (name : pp.Key × Tag) : Tagged keys × ℕ := (place keys ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let flat (m : Tagged keys) : pp.Mode := ⟨m.1, m.2.1⟩; let Admitted := pp.Admitted
  have e some x : P x = provider (rule some) x := dif_pos some
  have e' some : inner passes.toPasses = _ := dif_pos some
  have renews some : (passes.toPasses.staff some).Renews budget := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  have begins x : Starts (P x) := fun w => (e ⟨w⟩ x ▸ starts (rule ⟨w⟩) x : Starts (P x)) w
  have first x : FirstSlot (P x) := fun w => (e ⟨w⟩ x ▸ firstSlot_ofHonest fun _ _ _ _ => rfl : FirstSlot (P x)) w
  have opened x : Opens (modes := modes keys) (part := part) (P x) := fun w => (congrArg (Opens (modes := modes keys) (part := part)) (e ⟨w⟩ x)).mpr (opens (rule ⟨w⟩) x) w
  let own w s := Keys.Proof.adopting ((rule ⟨w⟩).routine w s)
  have service x w s : ((P x).service w s).within budget = (own w s).bareAt budget x (w, s) := by rw [e ⟨w⟩, ← Final.Keys.Once.Serve.adopted]; rfl
  have fit w s (m : Tagged keys) l (k : Admitted (flat m) l) := Keys.Proof.fitted (own w s) (flat m) (w, s) l (absurd · k.1) k.2
  have takes w s : Takes names (pp.Valid <| flat ·) (Admitted <| flat ·) ((own w s).tagged.Fits (w, s)) w := fun name _ _ k => (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit w s (names name).1 _ k)
  have complete x := Keyed.completeness (modes := Paths.held (modes keys) (keys.outer.direct x)) (part := Paths.Direct.part (keys.outer.direct x true) part) (provider := P x) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) ⟨rfl, id, fun _ _ => rfl⟩
    (begins x) (opened x) (first x) ⟨passes.requests.1, by omega, by omega⟩ takes
    (fun w s => ⟨(names ((passes.toPasses.first, 0), someTag)).1, (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit w s (names ((passes.toPasses.first, 0), someTag)).1 _ ⟨(Keys.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩)⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (keys.setup m.1) _ _ v.2.1).unique x.2 y.2) fun w s => by
      rw [running, service]; exact serves (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) formed x (own w s) (turns + 1) (fun _ _ _ ⟨_, v⟩ => v) fun _ _ _ _ v => ⟨passes.toAreKeys, v⟩
  have hidden := Indexed.Proof.hiddenUpTo (modes := modes keys) (part := part) (provider := .behind keys.outer.make P) (Fits := Fits) (IsVerdict := (pp.IsVerdict <| flat ·)) (budget := budget) (turns := turns) (most := Indexed.Proof.most) (inner := inner passes.toPasses)
    (tells := fun w s => (own w s).tagged.best.tells (w, s)) (Once.Proof.starts begins) (by unfold Indexed.Proof.most; omega) takes
    (fun w s name request v ok => (told (own w s) name.1.1 name.2 (fit w s (names name).1 _ ok) v.1.2).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked).2) fun w s => by
      rw [e' ⟨w⟩]
      exact hides formed (own w s) (passes.toPasses.staff ⟨w⟩) rfl (renews ⟨w⟩) _ (funext (service · w s) ▸ Mix.real_within (fun x => (P x).service w s) budget)
  let A := keys.setup keys.base
  have once := Final.Keyed.Proof.opensOnce A; have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  refine secureLate (modes := modes keys) (place := place keys) (Y := keys.outer) (part := part) (provider := P) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (Admitted <| flat ·))
    (model := keys.extractor) (safeguard := keys.safeguardExtractor) (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (honest formed) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (le_min_iff.1 passes.requests.2).2 (Once.Proof.fewOnce F A.onceFrame)
    (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := keys.fronts keys.base) · c.1.passes c.2.1 F) opened complete
    ⟨oneModel (modes := modes keys) (model := keys.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done (place _ (passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))),
      oneSafeguard (modes := modes keys) once.2⟩ hidden someTag (counted formed.1)
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes keys) (keys.outer.direct x)) (place := place keys) (X := keys.sealing.held _) (fewHeld formed x)) (Late.Any.Proof.honest formed.1) (Final.Keyed.Proof.opensWithin (by norm_num)) ?_ fun q le => ?_
  · rw [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreKeys)]
    exact after formed passes.apart
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact Once.Proof.sums passes.links.2 (.inr rfl)
end Proof
end KL.Keyed.Once.Any
