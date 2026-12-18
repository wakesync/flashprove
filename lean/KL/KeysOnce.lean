-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysOnce.lean: the holder of one copy, under keys for batches and one-time files: definitions, and what all its forms share. After KL/FinalKeysKeyed. -/
import KL.KeysOnceShare
import KL.KeysTaggedProof
import KL.FinalOnceSets
noncomputable section
namespace KL.Final.Sets
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Rooms (kinds kit))
/-- The one-time programs: that of the weights, and one for each safeguard. -/
abbrev Sides : Type := Option (Fin (last + 1))
def side (kit : Fin (last + 1)) (guard : Bool) : Sides (last := last) := bif guard then some kit else none
def indexes : Indexes p128 (Sides (last := last)) := ⟨none :: (List.finRange _).map some, fun i => Guarded.stack ((sets (i.getD 0)).setup 0).kernel i.isSome, fun i => ((sets (i.getD 0)).setup 0).onceFrame i.isSome⟩
abbrev Made : Type := Sides (last := last) → Indexed Tag
/-- **The first step** makes their indexes. -/
def making : DeterministicOracleAlgorithm (Made (last := last)) := let one kit := Guarded.makeOne ((sets kit).setup 0).kernel ((sets kit).setup 0).onceFrame; do
  let model ← one 0 false
  let guards ← DeterministicOracleAlgorithm.each (one · true)
  pure (·.elim model guards)
/-- A kit's bytes with the tags behind the first bytes of the one-time programs, and what the indexes add. -/
def bytesAt (tags : Sides (last := last) → Bytes) (kit) : (sets kit).Seal := (sets kit).own.stamped (tags ∘ side kit)
variable (made : Made (last := last))
abbrev bytesOf (kit) := bytesAt sets ((indexes sets).tags made) kit
def stampOf (kit) : Paths.Stamp (sets kit).Places := (sets kit).outer.stamp (made ∘ side kit)
abbrev indexingOf (kit) := (sets kit).indexingUnder (bytesOf sets made kit)
abbrev adder (kit) := ((sets kit).sealingUnder (bytesOf sets made kit)).stamped (indexingOf sets made kit) (sets kit).named ℕ (stampOf sets made kit)
def modelAnew (c : Commitment) (file : Bytes) : DeterministicOracleAlgorithm Bytes := do pure (← (stampOf sets made 0).paste (c, c) (file, [])).1
def bothAnew (c : Commitment) (kit) (first : ProofFiles) := (stampOf sets made kit).paste (c, first.safeguardCommitment) (first.weights, first.safeguardWeights)
omit sets made in
/-- The posts with these one-time files. -/
def anew (model : Bytes) (guards : Fin (last + 1) → Bytes) (p : Posts (last := last)) : Posts (last := last) :=
  if p.1.2.1.head? = some 0 ∧ model.head? = some 0 then ((p.1.1, model, p.1.2.2), fun kit => ((p.2 kit).1, guards kit, (p.2 kit).2.2)) else p
/-- As adding, with the openings in the posted files and the packed seals. -/
def stamping : Recast (taggedFace sets) (Places sets) (Posts (last := last)) (keyedAsRun sets).BatchFile where
  Known := (Commitment × Posts (last := last) × ∀ kit, (indexingOf sets made kit).Made) × Bytes × (Fin (last + 1) → Bytes × Bytes)
  start c p := do pure ((c, p, ← DeterministicOracleAlgorithm.each fun kit => (indexingOf sets made kit).run), ← modelAnew sets made c p.1.2.1, ← DeterministicOracleAlgorithm.each fun kit => bothAnew sets made c kit (firstOf p kit))
  shows p k := anew k.2.1 (k.2.2 · |>.2) p
  mode k m := ⟨m.1, (adder sets made m.1).mode ((k.1.1, CodeToy.Argument.noFiles, k.1.2.2 m.1), [], []) m.2⟩
  back m := ⟨m.1, ((sets m.1).named m.2).1⟩
  back_mode _ _ := rfl
  file k m := (adder sets made m.1).file ((k.1.1, firstOf k.1.2.1 m.1, k.1.2.2 m.1), k.2.2 m.1) m.2
  part f x := (f.2.1, x.2)
variable {sets}
namespace Keeper
variable (keeper : Keeper sets) (tags : Sides (last := last) → Bytes)
/-- The provers at these tags. -/
abbrev bandAt : Band p128 := Band.of (fun k => (keeper.staff k).tagged.best.named ((sets k).namesTagged (bytesAt sets tags k))) (fun k (w : Weights sets) => w.1 k) keeper.blank (fun kit => (keeper.staff kit).tables.blank) (2 ^ 26)
abbrev linksAt : (keeper.bandAt tags).Links := Band.linksOf fun kit => (keeper.staff kit).links
variable (safeguards : Safeguards sets) (weights : Weights sets) (hash : Hash)
/-- A batch on these first files passes the verifier and the bit check under all keys. -/
def Proves (kit) (c : Commitment) (first : ProofFiles) (shown : VerifiableInference.Shown (keyedBatches (sets kit).Places)) (Told : Option (keyedAsRun sets).Part → Prop) : Prop :=
  let rooms := sets kit; let told := (c, first.safeguardCommitment); let shared := shown.2.1.2.1; let proof (files : ProofFiles) : rooms.KeyedProof := rooms.sealing.proofOf first shown.1 shown.2.1.1 files
  ∃ evidence reports, let readings : ℕ → Option (rooms.Places × ℕ) := (rooms.onceBitCheck.read told (rooms.onceBitCheck.shared (proof shared)) evidence).evaluate hash
    (∀ part, Told part → part = some (shared, evidence, reports)) ∧ (∀ slot < (rooms.files shown.1.1).schedules.slots, (readings slot).isSome ∧ ∃ bits, rooms.outer.OpensAt hash told (proof shared) evidence slot bits) ∧
    ∀ member slot own, (member, slot, own) ∈ shown.2.2 → if (rooms.setup ((keeper.provider kit).standsFor shown.1).1).WellFormed (0 :: member.prompt) member.output then
      ∃ client ∈ own, ∃ scoreClass ∈ (keeper.provider kit).score (weights.1 kit) shown.1.1 member, let prompt := scoreClass :: member.prompt; let mine := proof { shared with client }
        (rooms.onceVerify c prompt member.output mine).evaluate hash = true ∧ (rooms.onceBitCheck.check told prompt member.output mine).evaluate hash = true ∧ rooms.onceBitCheck.shared mine = rooms.onceBitCheck.shared (proof shared) ∧
        ∃ reading ∈ readings (rooms.onceBitCheck.slot mine), rooms.IsOnceReading (weights.1 kit) (safeguards kit) prompt member.output reading ∧
          reading.1 = shown.1 ∧ rooms.onceBitCheck.slot mine = slot ∧ rooms.outer.OpensAt hash told (rooms.onceBitCheck.shared mine) evidence slot reading.2 ∧
          ∃ report ∈ reports[slot]?, rooms.IsOnceReading (weights.1 kit) (safeguards kit) prompt member.output (shown.1, report)
    else own = none
end Keeper
namespace Proof
theorem firstOf_anew (model guards) (p : Posts (last := last)) (kit) : firstOf (anew model guards p) kit = newly (model, guards kit) (firstOf p kit) := by
  unfold anew newly; split <;> rename_i e; exacts [(if_pos e).symm, (if_neg e).symm]
section
variable {kinds : ℕ → Bool} {rooms : Rooms kinds} (formed : rooms.Formed) (staff : rooms.Staff) (bytes : rooms.Seal) {z h} (bridge : rooms.outer.Bridges (rooms.sealingUnder bytes) z h)
include formed bridge
set_option maxHeartbeats 800000 in
theorem passes {x c first m f own requests files} (tag : Sealing.Tagged (rooms.indexingUnder bytes) rooms.named h m) (shared : Prod.fst f = { (files 0).1 with client := [] }) (on : f.1.weights.head? = Option.some 1 ∨ OnFiles [first] f.1) :
    let C := staff.tagged.best.named (rooms.namesTagged bytes); C.WroteBeside x h (c, first.safeguardCommitment) (first.weights, first.safeguardWeights) m requests files →
    (∀ request slot z, (request, slot, z) ∈ own → ∃ j, requests[j]? = Option.some request ∧ slot = j ∧ z = if C.relation x.1 m request.prompt request.output then Option.some (files slot).1.client else none) →
    let new := (z.paste (c, first.safeguardCommitment) (first.weights, first.safeguardWeights)).evaluate h
    let y := ((rooms.sealingUnder bytes).stamped (rooms.indexingUnder bytes) rooms.named ℕ z).shown h ((c, first, (rooms.indexingUnder bytes).run.evaluate h), new) (m, f, own)
    rooms.outer.Passes (staff.troupe.relation x.1) (staff.troupe.right x) (fun m => (staff.troupe.room m.1).slots) h c (newly new first) y (y.2.1.2.1, (List.range (C.firstAt m).slots).map fun i => (files i).2, C.reports x m requests) := by
  rintro C ⟨same, verdicts, read, all⟩ mine new y
  have key := Sealing.passes (T := staff.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesTagged bytes)) (later := Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (rooms.namesTagged bytes)) (x := x)
    (relation := staff.troupe.relation x.1) (right := staff.troupe.right x) (slots := fun m => (staff.troupe.room m.1).slots) (right' := C.right x)
    (Rooms.Keyed.Proof.linkedUnder bytes staff _ _) (Rooms.Keyed.Proof.honestAll bytes formed h) (fun _ => ⟨rfl, rfl, rfl⟩) (c := c) (first := first) (y := (m, f, own)) (bitCheck := (f.1, (List.range (C.firstAt m).slots).map fun i => (files i).2, C.reports x m requests)) tag (by
      dsimp only at same read all
      refine ⟨rfl, by rw [shared], by rw [shared]; exact same, verdicts, by rw [shared]; exact read, fun request slot z mem => ?_⟩
      obtain ⟨j, entry, rfl, rfl⟩ := mine request slot z mem
      split <;> rename_i rel
      · obtain ⟨lt, right, n, yes⟩ := all _ _ entry rel
        exact ⟨lt, right, _, if_pos rel, n, by rw [shared]; exact yes⟩
      · exact if_neg rel)
  have t : ∃ b, (((rooms.sealingUnder bytes).recast (rooms.indexingUnder bytes) rooms.named ℕ).shown h (c, first, (rooms.indexingUnder bytes).run.evaluate h) (m, f, own)).2.1.2.1 = { f.1 with batch := b } := by
    simp only [Recast.shown, Sealing.recast, Sealing.pasted, evaluate_bind, evaluate_pure]; exact ⟨_, rfl⟩
  obtain ⟨b, t⟩ := t
  have g := Outer.passes_of bridge (by erw [t]; exact on) key
  simp only [y, Outer.shown_eq]; exact g
end
variable (keeper : Keeper sets) (safeguards : Safeguards sets) (weights : Weights sets)
theorem proves {hash kit c first places file} {packages : List (ClientRequest × ℕ × Option Bytes)} {bitCheck : ProofFiles × List Bytes × List ℕ} {Told : _ → Prop} (parts : ∀ part, Told part → part = Option.some bitCheck) : let C := (keeper.staff kit).troupe
    (sets kit).outer.Passes (C.relation (weights.1 kit)) (C.right (weights.1 kit, safeguards kit)) (fun m => (C.room m.1).slots) (endRule.on hash) c first (places, file, List.map (fun o => ((keeper.scores weights).tag ⟨kit, places⟩ o.1, o.2)) packages) bitCheck →
    keeper.Proves safeguards weights hash kit c first (places, file, packages) Told := by
  intro C a
  obtain ⟨room, y⟩ := places; obtain ⟨_, evidence, reports⟩ := bitCheck
  obtain ⟨rfl, b, d⟩ := Outer.delivered a
  let provider := keeper.provider kit; let w := weights.1 kit; let s := safeguards kit
  refine ⟨evidence, reports, parts, b, fun member slot mine m => ?_⟩
  have g := d ((keeper.scores weights).tag ⟨kit, room, y⟩ member) slot mine (List.mem_map_of_mem m); have z := Rooms.Proof.claimed provider.toStaff w room y member
  rw [show ((sets kit).setup ((keeper.provider kit).standsFor ⟨room, y⟩).1).WellFormed = _ from Rooms.Proof.formed provider ⟨room, y⟩]
  dsimp only at z; split <;> rename_i fit
  · rw [if_pos fit] at z; erw [if_pos z.2] at g
    obtain ⟨client, o, u, v, x, ⟨_, n⟩, r, right, ⟨⟩, t, t', q, a, b⟩ := g
    have true {p o n} (right : C.right (w, s) ⟨room, y⟩ p o n) := (Final.Proof.right_iff _ (w.at room) (s.at room) ..).1 ((congrFun₃ (congrFun₂ (Rooms.Proof.same (Rooms.Proof.own provider.toStaff room) (m := y) (m' := y) .rfl (w := w) (w' := w.at room) rfl).2 w.1 s.1) ..).mp right)
    exact ⟨client, o, _, z.1, u, v, x, _, r, true right, rfl, t, t', q, a, true b⟩
  · rw [if_neg fit] at z; erw [if_neg z] at g; exact g
variable (formed : AllFormedOnce sets) (tags : Sides (last := last) → Bytes)
include formed
omit keeper safeguards weights in
theorem each (k) : (sets k).Formed := (formed.2.1 k).1
omit keeper safeguards weights in
theorem goodIndexes : (indexes sets).Good := have pt : ∀ i, ((indexes sets).system i).pt = Word.point := fun | none => rfl | .some _ => rfl
  ⟨by rintro (_ | k) <;> simp [indexes], fun i u => ((formed.2.1 _).2 0).1.2.1.1 _ u, fun i j u v e => have k := ((formed.2.2 _ 0 _ 0 _).2 u).2 _ v e; ⟨by simp only [Programs.onceSizes, indexes, k.1], k.2, (pt i).trans (pt j).symm⟩⟩
omit safeguards weights in
include keeper in
/-- At what the first step makes, each kit has its own indexes, and pastes the same openings into the file of the weights. -/
theorem madeOwn (h) : let made := (making sets).evaluate h; made = (indexes sets).made h ∧ ∀ kit, (sets kit).outer.Bridges ((sets kit).sealingUnder (bytesOf sets made kit)) (stampOf sets made kit) h ∧
    ∀ c first, ((bothAnew sets made c kit first).evaluate h).1 = (modelAnew sets made c first.weights).evaluate h := by
  intro made
  have a kit := (Final.Proof.checked ((sets kit).accepted 0)).1; have F kit := ((formed.2.1 kit).2 0).1.2.1
  have e : made = fun i => (Guarded.makeOne ((sets (i.getD 0)).setup 0).kernel ((sets (i.getD 0)).setup 0).onceFrame i.isSome).evaluate h := by
    simp only [made, making, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate_each]; funext i; cases i <;> rfl
  refine ⟨e.trans (funext fun i => by unfold Guarded.makeOne Indexes.made; exact (apply_ite _ _ _ _).trans rfl), fun kit => ?_⟩
  have s := Guarded.makes_same (a kit) (a 0) (F kit) (F 0) (keeper.one.sameOnce kit) ((sets kit).setup 0).onceFrame ((sets 0).setup 0).onceFrame (congrArg (·.indexFrame) (keeper.one.half kit)) h
  have own : made ∘ side kit = (sets kit).outer.make.evaluate h := by
    refine .symm ((evaluate_bind ..).trans ((evaluate_bind ..).trans (funext fun g => ?_))); rw [e]; cases g; exacts [s.2, rfl]
  refine ⟨?_, fun c first => ?_⟩
  · have b : bytesOf sets made kit = (sets kit).stamped (sets kit).own (made ∘ side kit) := congrArg (Rooms.Seal.stamped _) (funext fun g => by cases g; exacts [if_congr (iff_of_eq (congrArg (· = true) s.1.symm)) rfl rfl, rfl])
    rw [b, stampOf, own]; exact Rooms.bridged (formed.2.1 kit) h
  simp only [bothAnew, modelAnew, stampOf, Outer.stamp, Outer.paste, evaluate_bind, evaluate_pure]
  exact congrArg (DeterministicOracleAlgorithm.evaluate h) (Guarded.pastes_same (a kit) (a 0) (F kit) (F 0) (keeper.one.sameOnce kit) ((made none).tag, (made none).sealed) ..)
theorem steadyAt (k) : let C := (keeper.bandAt tags).C k; let links i := ((keeper.staff k).plans i).links ((sets k).files i).schedules.pair
    C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink (links 0) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) :=
  have r := Keyed.Proof.steady (each formed k) (keeper.staff k); ⟨r.1.named (C := (keeper.staff k).tagged.best) _, r.2.namedLink (C := (keeper.staff k).tagged.best) _⟩
theorem lendsAt : (keeper.bandAt tags).Lends ∧ (keeper.linksAt tags).Lend :=
  have same k : ((keeper.bandAt tags).C k).S.model.SameOnce ((keeper.bandAt tags).C (0 : Fin (last + 1))).S.model := (keeper.one.sameOnce k).tagged (tags none)
  ⟨Band.of_lends (steadyAt keeper formed tags · |>.1) same (fun k w => w.2 k) keeper.deaf keeper.one.unfed, Band.linksOf_lend (steadyAt keeper formed tags · |>.1) (steadyAt keeper formed tags · |>.2) same (fun k w => w.2 k) keeper.deaf keeper.one.unfed⟩
theorem firmAt {once} (le : 2 ^ 48 ≤ once) : ((keeper.bandAt tags).model.Firm (2 ^ 24) once (1 / 2 ^ 180) ∧ ∀ k, ((keeper.bandAt tags).guard k).Firm (2 ^ 24) once (1 / 2 ^ 180)) ∧ (keeper.linksAt tags).Firm (2 ^ 24) once (1 / 2 ^ 180) :=
  have k kit := (steadyAt keeper formed tags kit).1.firm ((Rooms.Proof.steady (keeper.staff kit)).2.2.1.trans le) (fun w : Weights sets => w.1 kit) keeper.blank (keeper.staff kit).tables.blank
  ⟨⟨(k (0 : Fin (last + 1))).1, fun kit => (k kit).2⟩, Band.linksOf_firm (steadyAt keeper formed tags · |>.2) fun k => (Rooms.Proof.steady (keeper.staff k)).2.2.2.trans le⟩
omit formed in
abbrev fittingAt : (keeper.bandAt tags).Admits := fun k => (keeper.staff k).tagged.Fits (weights.1 k, safeguards k)
omit formed in
theorem metAt (k m l) (y : fittingAt keeper safeguards weights tags k m l) : ((keeper.bandAt tags).C k).Met ((keeper.bandAt tags).mix k (weights, safeguards k)) m l := y.met
def goodAt {serves spare} (few : last < 16) (room : ∀ k, let H := (keeper.staff k).planned 0; keeper.opens * serves ≤ H.opens * H.serves) : ((keeper.bandAt tags).shade (fittingAt keeper safeguards weights tags)).Good (weights, safeguards) ⟨keeper.opens, serves, spare, 1 / 2 ^ 180, 1 / 2 ^ 381⟩
    ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) :=
  have idle := (keeper.one.one.idle keeper.staff).choose_spec
  (lendsAt keeper formed tags).1.good (steadyAt keeper formed tags · |>.1) (firmAt keeper formed tags (show 2 ^ 48 ≤ 2 ^ 52 by norm_num)).1 (weights, safeguards)
    (fun k m => ⟨fun _ => metAt keeper safeguards weights tags k m _, fun s => ((Keyed.Proof.fits (each formed k) (keeper.staff k) ..).2 (idle k s ⟨m.1, m.2.1⟩ [] (.inl rfl))).met⟩)
    ⟨fun k => Finset.le_sup (f := fun kit => ((keeper.staff kit).planned 0).opens) (Finset.mem_univ k), room 0, room⟩ (show 2 ^ 24 + 2 ^ 24 + 2 ≤ 2 ^ 26 by norm_num) (effort_le keeper)
    ((band_pieces keeper.staff keeper.blank fun kit => (keeper.staff kit).tables.blank).trans (by omega)) fun k => ⟨(keeper.staff k).someTagged⟩
theorem mildAt (few : last < 16) : ((keeper.bandAt tags).real fun _ _ _ => True).Mild (weights, safeguards) (2 ^ 52) (2 ^ 24) (2 ^ 54) :=
  Band.mild (steadyAt keeper formed tags · |>.1) (firmAt keeper formed tags (by norm_num)).1 (show 2 ^ 24 + 2 ^ 24 + 2 ≤ 2 ^ 26 by norm_num) (fun k i c => (Nat.le_mul_of_pos_left _ two_pos).trans (effort_le keeper k i c))
    ((band_pieces keeper.staff keeper.blank fun kit => (keeper.staff kit).tables.blank).trans (by omega)) _
omit keeper safeguards weights tags
theorem cheap (made) : (∀ kit, (indexingOf sets made kit).run.asExperimentStep.QueryBound (2 ^ 53)) ∧ (∀ c w, (modelAnew sets made c w).asExperimentStep.QueryBound (2 ^ 49)) ∧ (∀ c kit first, (bothAnew sets made c kit first).asExperimentStep.QueryBound (2 ^ 49)) ∧
    ∀ kit k m f, ((adder sets made kit).file k m f).asExperimentStep.QueryBound (5 * 2 ^ 47 + 4) :=
  have once kit := (Rooms.cheap (formed.2.1 kit)).2 (made ∘ side kit)
  ⟨fun i => ManyProofsKit.qb_mono (by have := (sets i).few; rw [List.length_finRange]; omega) (Ride.qb_mapM (fun room => (Final.Keyed.Proof.cheapUnder (each formed i room).1 _).1 _) _),
    fun _ _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (once 0 ..), fun _ kit _ => once kit .., fun kit => (Sealing.stamped_asks (Rooms.Keyed.Proof.addsAll _ (each formed kit)) (once kit)).2⟩
theorem stamps (made) : (stamping sets made).Asks ((last + 1) * 2 ^ 53 + (2 ^ 49 + (last + 1) * 2 ^ 49)) (5 * 2 ^ 47 + 4) := by
  have all {a b c d} (k : (∀ kit, (indexingOf sets made kit).run.asExperimentStep.QueryBound a) ∧ (∀ c w, (modelAnew sets made c w).asExperimentStep.QueryBound b) ∧ (∀ x kit first, (bothAnew sets made x kit first).asExperimentStep.QueryBound c) ∧
      ∀ kit k m f, ((adder sets made kit).file k m f).asExperimentStep.QueryBound d) : (stamping sets made).Asks ((last + 1) * a + (b + (last + 1) * c)) d :=
    ⟨fun _ _ => Ride.qb_bind (fun _ => Ride.qb_bind (fun _ => Ride.qb_bind (q := 0) (fun _ => by exact trivial) _ _ (DeterministicOracleAlgorithm.each_asks fun _ => k.2.2.1 ..)) _ _ (k.2.1 ..)) _ _ (DeterministicOracleAlgorithm.each_asks k.1), fun _ _ _ => k.2.2.2 ..⟩
  exact all (cheap formed made)
end Proof
end KL.Final.Sets
