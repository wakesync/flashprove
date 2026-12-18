-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchWrongFiles.lean: zero knowledge of batches whose marked requests may be wrong, for a setup, rooms and any keys, where keys still name places. After KL/ArchBatchSpun, ArchBatchFiles and ArchBatchAnyFiles. -/
import KL.ArchBatchWrongSteps
import KL.ArchBatchAnyFiles
import KL.ArchBatchFiles
noncomputable section
namespace KL.Keyed.InBatches
open KL.Klv hiding turns Asked
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve (BatchOf)
open CommitAndProve.Preprocessing
open Keyed.Once (stamped providerAt)
open AsRun (Begins)
open Lifetime (turns)
open scoped ENNReal Classical
/-- **What a marked client hears**: whether its reply is valid at its score, and the bits that the batch has at its place. -/
def heardAt (files : PublicFiles) (places : files.Places) (w : files.Weights) (s : files.Safeguard) (batch : BatchOf Asked) : Heard := batch.marked.map fun m =>
  (files.ValidOutput w (m.1.score :: m.1.words) m.1.reply, files.shownAt m.2 (files.wholeVerdict places w s (System.texts (batch.requests.map Asked.client)) m.2))
variable [Lifetime]
namespace OneSetup
open Keyed.OneSetup (PublicParameters)
def anyBatch (pp : PublicParameters) : Relation pp.files.Places pp.files.Weights pp.files.Safeguard (BatchOf Asked) Heard := ⟨fun _ _ _ _ => True, fun places b => pp.files.Admitted places (b.requests.map Asked.client), heardAt pp.files⟩
namespace Proof
open Keyed.OneSetup.Proof Final.Proof AsRun.Proof InBatches.Proof InBatches.Proof.Hides
open Keyed.Once.OneSetup (provider)
variable {pp : PublicParameters} {passes : pp.Passes}
theorem hears (P : Final.Provider passes.setup) {w s} {m : pp.files.Places × Tag} {batch : BatchOf Asked} (ok : pp.files.Admitted m.1 (batch.requests.map Asked.client)) :
    Hears (fun batch => pp.files.kernel.tells P.tables (w, s) ⟨batch.mode.1, batch.members⟩) m batch (heardAt pp.files m.1 w s batch) := by
  have lt x (mem : x ∈ batch.marked) : x.2 < pp.files.schedules.slots := (List.getElem?_eq_some_iff.1 (client_at mem)).1.trans_le (AsRun.Proof.short ok)
  refine ⟨fun x => pp.files.ValidOutput w (x.1.score :: x.1.words) x.1.reply, pp.files.kernel.reports P.tables (w, s) m.1 (batch.requests.map Asked.client), ?_, fun x mem => (lt x mem).trans_eq (by simp only [Spun.reports, List.length_map, List.length_range]; rfl),
    List.map_congr_left fun x mem => congrArg (_, ·) ?_⟩
  · simp only [Spun.tells, marked_eq, members_eq]; simp only [List.map_map (l := batch.marked), Function.comp_def]
    exact congrArg (fun l => PMF.pure ((l, _), _)) (List.map_congr_left fun x _ => decide_eq_decide.2 (relation_iff passes.setup w ..))
  · exact Eq.symm ((List.getD_eq_getElem?_getD ..).trans ((congrArg (·.getD 0) (List.getElem?_map.trans (congrArg _ (List.getElem?_range (lt x mem))))).trans (P.verdicts ..)))
variable (formed : pp.files.FormedOnce)
include formed
omit formed in
theorem heardBy {P ζ} {T : _ → _ → Service (slotTurns _)} (X : ∀ w s hash, Mirrors P (budget pp) w s (T w s) hash) (hides : ∀ w s, let stand := passes.setup.standIn pp.plans (served passes w)
      ZeroKnowledgeBy (AsRun.OneSetup.inner passes).perAsk (T w s) (slotLeak (leakWithLinks fun batch => pp.files.kernel.tells stand.tables (w, s) ⟨batch.mode.1, batch.members⟩)) (Limits.withLinks ⟨(pp.files.Admitted ·.1), turns, Indexed.Proof.most, Indexed.Proof.most⟩) ζ) :
    ZeroKnowledge (toldWithTags Tag (anyBatch pp)).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator pp.files.tagged _ _ P (tagged id id) (AsRun.OneSetup.inner passes) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ else 1 :=
  hearingHides (budget := budget pp) X (admits := fun _ _ => (pp.files.Admitted ·.1)) asksFit (fun w s name batch _ b => let stand := passes.setup.standIn pp.plans (served passes w); ⟨⟨b, few stand b⟩, hears stand b⟩) hides
theorem heard (rule : Keyed.OneSetup.Rule passes) : let P := Provider.behind pp.files.outer.make (provider rule)
    ZeroKnowledge (toldWithTags Tag (anyBatch pp)).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator pp.files.tagged _ _ P (tagged id id) (AsRun.OneSetup.inner passes) turns).linked fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine heardBy (Mirrors.plain (modes := pp.files.tagged) (part := pp.files.safeguardPart) (Keyed.Once.Proof.starts (Keyed.Once.OneSetup.Proof.starts rule)) (stillBehind (AsRun.OneSetup.Proof.begins rule)) _) fun w s => ?_
  have some := served passes w
  have k := hidesBy (setup := passes.setup) formed _ some.choose_spec rule.routine (renews some.choose_spec) w s Indexed.Proof.most (AsRun.OneSetup.Proof.begins rule)
  rw [AsRun.OneSetup.inner, dif_pos some]
  exact ZeroKnowledgeBy.mono' k (less (InBatches.Proof.sums passes.links.2.2 (Lifetime.tiers _)))
theorem heardFromKeys {count} (rules : Fin (count + 1) → Keyed.OneSetup.Rule passes) (keys) : let P := Provider.behind pp.files.outer.make (drawn rules keys)
    ZeroKnowledge (toldWithTags Tag (anyBatch pp)).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator pp.files.tagged _ _ P (tagged id id) (AsRun.OneSetup.inner passes) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine heardBy (Mirrors.derived (modes := pp.files.tagged) (part := pp.files.safeguardPart) (first := pp.files.outer.make) (p := fun i => provider (rules i)) (keys := keys) (fun i => AsRun.OneSetup.Proof.begins (rules i)) _) fun w s => ?_
  have some := served passes w
  obtain ⟨a, u, b, v, k⟩ := AsRun.OneSetup.Proof.hidesBy (setup := passes.setup) formed _ some.choose_spec (fun i => (rules i).routine) (renews some.choose_spec) w s keys Indexed.Proof.most fun i => AsRun.OneSetup.Proof.begins (rules i)
  rw [AsRun.OneSetup.inner, dif_pos some]
  exact ZeroKnowledgeBy.mono' k (less (AsRun.Proof.sums passes.links.2.2 (Lifetime.tiers _) u v))
end Proof
variable {pp : PublicParameters}
def heard (passes : pp.Passes) (provider : Serving pp) : Batched 256 pp.files.Places pp.files.Weights pp.files.Safeguard Asked Heard :=
  InBatches.heard (modes := pp.files.tagged) (place := id) pp.files.outer pp.files.safeguardPart (fun _ => pp.files.WellFormed) provider id (index passes) pp.files.extractor pp.files.safeguardExtractor (AsRun.OneSetup.inner passes) turns
theorem hidesAny (passes : Once.OneSetup.Passes pp) {provider : Serving pp} {ζ} (hidden : let P := Provider.behind pp.files.outer.make provider; ZeroKnowledge (toldWithTags Tag (anyBatch pp)).withLinks (directLinked pp.files.tagged pp.files.safeguardPart (fun _ => pp.files.WellFormed) P (tagged id id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator pp.files.tagged _ _ P (tagged id id) (AsRun.OneSetup.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1) (back : ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ) :
    let X := (heard passes.toPasses provider).named; ZeroKnowledge (anyBatch pp).withLinks X.linking.argument (renewing pp.par.links pp.par.requests turns) X.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  have formed := passes.formed; have c := Final.Proof.checked passes.accepted
  refine hidesAhead (modes := pp.files.tagged) (place := id) (Y := pp.files.outer) (Once.Proof.fewOnce formed.2.1 pp.files.onceFrame) (Once.Proof.fewPastesBy (x := pp.files.kernel.ownNames) · c.1.passes c.2.1 formed.2.1) hidden
    ⟨short passes, (Indexed.OneSetup.Proof.counted (passes := passes.toPasses) formed.1).2⟩ fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
end OneSetup
namespace Rooms
open Keyed.Rooms (PublicParameters)
open Indexed.Rooms (Tagged place modes)
def anyBatch {pp : PublicParameters} (passes : pp.Passes) : Relation pp.Mode pp.Weights pp.Safeguard (BatchOf Asked) Heard :=
  ⟨fun _ _ _ _ => True, fun mode b => pp.Admitted mode (b.requests.map Asked.client), fun mode w s => heardAt (pp.room mode.1) mode.2 (Final.Rooms.Weights.at (rooms := passes.rooms) w mode.1) (Final.Rooms.Safeguard.at (rooms := passes.rooms) s mode.1)⟩
namespace Proof
open Keyed.Rooms.Proof (right slots)
open Keyed.Once.Rooms (serving)
open AsRun.Rooms.Proof (own service fit across begins starts inOrder opens)
open AsRun.Proof InBatches.Proof InBatches.Proof.Hides
section
variable {kinds : ℕ → Bool} {rooms : Final.Rooms kinds} {w : rooms.Weights} {s : rooms.Safeguard}
omit [Lifetime] in
theorem hears (C : rooms.Staff) (m : rooms.Places) (tag) {batch : BatchOf Asked} (fits : C.troupe.Fits (w, s) m (batch.requests.map Asked.client)) :
    Hears (C.tagged.best.tells (w, s)) (place rooms (m, tag)) batch (heardAt (rooms.setup m.1) m.2 (w.at m.1) (s.at m.1) batch) := by
  have lt x (mem : x ∈ batch.marked) := (List.getElem?_eq_some_iff.1 (client_at mem)).1.trans_le (fits.met []).1
  refine ⟨fun x => (rooms.setup m.1).ValidOutput (w.at m.1) (x.1.score :: x.1.words) x.1.reply, C.tagged.best.reports (w, s) (place rooms (m, tag)) (batch.requests.map Asked.client), ?_, fun x mem => (lt x mem).trans_eq (by simp only [Troupe.reports, List.length_map, List.length_range]; rfl),
    List.map_congr_left fun x mem => congrArg (_, ·) ?_⟩
  · simp only [Troupe.tells, marked_eq, members_eq]; simp only [List.map_map (l := batch.marked), Function.comp_def]
    exact congrArg (fun l => PMF.pure ((l, _), _)) (List.map_congr_left fun x _ => decide_eq_decide.2 (Final.Rooms.Proof.relation_iff C w m.1 m.2 _ _))
  · exact Eq.symm ((List.getD_eq_getElem?_getD ..).trans (congrArg (·.getD 0) (List.getElem?_map.trans (congrArg _ (List.getElem?_range (lt x mem))))))
end
variable {pp : PublicParameters} {ι : Type} (passes : Keyed.Once.Rooms.Passes pp)
theorem heardBy {rules : ι → passes.toPasses.Rule} (i₀ : ι) {P ζ} {T : _ → _ → Service (slotTurns _)} (X : ∀ w s hash, Mirrors P ⟨pp.par.links, pp.par.requests⟩ w s (T w s) hash)
    (hides : ∀ w s, ZeroKnowledgeBy (AsRun.Rooms.inner passes.toPasses).perAsk (T w s) (slotLeak (leakWithLinks ((passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s))))
      (Limits.withLinks ⟨fun m l => ∀ i, (own (rules i) w s).tagged.Fits (w, s) m l, turns, Indexed.Proof.most, Indexed.Proof.most⟩) ζ) :
    ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) id) (AsRun.Rooms.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ else 1 :=
  hearingHides (budget := ⟨pp.par.links, pp.par.requests⟩) X asksFit (fun w s name batch _ b => have k i := fit (rules i) w s _ _ b
    ⟨⟨fun i => (Final.Keyed.Proof.fits passes.formed.1 ..).2 (k i), few _ _ (k i₀)⟩, hears (own (rules i₀) w s) name.1 name.2 (k i₀)⟩) hides
attribute [local irreducible] ZeroKnowledgeBy in
theorem heard {rule : passes.toPasses.Rule} : let P := Provider.behind passes.rooms.outer.make (serving passes.toPasses rule)
    ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) id) (AsRun.Rooms.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine heardBy passes (rules := fun _ : Unit => rule) () (Mirrors.plain (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (Keyed.Once.Proof.starts (starts · rule)) (stillBehind (begins rule)) _) fun w s => ?_
  let rooms := passes.rooms; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Rooms.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hidesBehind (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made))
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 0).1 (rooms.accepted 0)).1 (fun x => still_within (begins rule x w s).2.1 _) fun x => ?_) (less (InBatches.Proof.sums passes.links.2 (.inr rfl)))
  erw [service]; exact fewerBatches (across formed (own rule w s) B rfl renews x _ _) fun _ _ k => k ()
attribute [local irreducible] ZeroKnowledgeBy in
theorem heardFromKeys {count} {rules : Fin (count + 1) → passes.toPasses.Rule} (keys) : let P := Provider.behind passes.rooms.outer.make (drawn rules keys)
    ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) id) (AsRun.Rooms.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine heardBy passes (rules := rules) 0 (Mirrors.derived (modes := modes passes.rooms) (part := (pp.room 0).safeguardPart) (first := passes.rooms.outer.make) (p := fun i => serving passes.toPasses (rules i)) (keys := keys) (fun i => begins (rules i)) _) fun w s => ?_
  let rooms := passes.rooms; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Rooms.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hides (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made)) keys (a := 2 ^ 48) (b := 2 ^ 54)
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 0).1 (rooms.accepted 0)).1 (fun i x => ?_) (fun i x => still_within (begins (rules i) x w s).2.1 _) fun i x => ?_)
    (less (AsRun.Proof.sums passes.links.2 (.inr rfl) (by norm_num) (by norm_num)))
  · erw [service]; exact AsRun.Rooms.Proof.asks formed ..
  · erw [service]; exact fewerBatches (across formed (own (rules i) w s) B rfl renews x _ _) fun _ _ k => k i
end Proof
variable {pp : PublicParameters}
def heard (passes : pp.Passes) (provider : Serving passes) : Batched 256 pp.Mode pp.Weights pp.Safeguard Asked Heard :=
  InBatches.heard (modes := modes passes.rooms) (place := place _) passes.rooms.outer (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) provider id (Indexed.Rooms.index passes.rooms (·.1))
    passes.rooms.extractor passes.rooms.safeguardExtractor (AsRun.Rooms.inner passes) turns
theorem hidesAny (passes : Once.Rooms.Passes pp) {provider : Serving passes.toPasses} {ζ} (hidden : let P := Provider.behind passes.rooms.outer.make provider; ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.rooms) (pp.room 0).safeguardPart (fun m => (pp.room m.1).WellFormed) P (tagged (place passes.rooms) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.rooms) _ _ P (tagged (place passes.rooms) id) (AsRun.Rooms.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1) (back : ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ) :
    let X := (heard passes.toPasses provider).named; ZeroKnowledge (anyBatch passes.toPasses).withLinks X.linking.argument (renewing pp.par.links pp.par.requests turns) X.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  let rooms := passes.rooms; have formed := passes.formed; let A := rooms.setup 0
  have c := Final.Proof.checked A.accepted; have F := (formed.2 0).1.2.1; let at' (name : pp.Mode) : rooms.Room := name.1
  refine hidesAhead (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (Once.Proof.fewOnce F A.onceFrame) (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := rooms.fronts 0) · c.1.passes c.2.1 F) hidden
    ⟨Once.Rooms.Proof.fewIndex formed at', (Indexed.Rooms.Proof.counted formed.1 at').2⟩ fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
end Rooms
namespace Any
open Keyed.Any (PublicParameters)
open Keyed.Late.Any (Tagged place modes)
def anyBatch {pp : PublicParameters} (passes : pp.Passes) : Relation pp.Mode pp.Weights pp.Safeguard (BatchOf Asked) Heard :=
  ⟨fun _ _ _ _ => True, fun mode b => pp.Admitted mode (b.requests.map Asked.client), fun mode w s => heardAt (pp.publicFiles mode.1) mode.2 (Keys.Weights.at (keys := passes.keys) w mode.1) (Keys.Safeguard.at (keys := passes.keys) s mode.1)⟩
namespace Proof
open Keyed.Any.Proof (right slots)
open Keyed.Once.Any (serving)
open AsRun.Any.Proof (own service fit across begins starts inOrder opens)
open AsRun.Proof InBatches.Proof InBatches.Proof.Hides
section
variable {Name : Type} {rooms : Final.Keys Name} {w : rooms.Weights} {s : rooms.Safeguard}
omit [Lifetime] in
theorem hears (C : rooms.Staff) (m : rooms.Places) (tag) {batch : BatchOf Asked} (fits : C.troupe.Fits (w, s) m (batch.requests.map Asked.client)) :
    Hears (C.tagged.best.tells (w, s)) (place rooms (m, tag)) batch (heardAt (rooms.setup m.1) m.2 (w.at m.1) (s.at m.1) batch) := by
  have lt x (mem : x ∈ batch.marked) := (List.getElem?_eq_some_iff.1 (client_at mem)).1.trans_le (fits.met []).1
  refine ⟨fun x => (rooms.setup m.1).ValidOutput (w.at m.1) (x.1.score :: x.1.words) x.1.reply, C.tagged.best.reports (w, s) (place rooms (m, tag)) (batch.requests.map Asked.client), ?_, fun x mem => (lt x mem).trans_eq (by simp only [Troupe.reports, List.length_map, List.length_range]; rfl),
    List.map_congr_left fun x mem => congrArg (_, ·) ?_⟩
  · simp only [Troupe.tells, marked_eq, members_eq]; simp only [List.map_map (l := batch.marked), Function.comp_def]
    exact congrArg (fun l => PMF.pure ((l, _), _)) (List.map_congr_left fun x _ => decide_eq_decide.2 (Final.Keys.Proof.relation_iff C w m.1 m.2 _ _))
  · exact Eq.symm ((List.getD_eq_getElem?_getD ..).trans (congrArg (·.getD 0) (List.getElem?_map.trans (congrArg _ (List.getElem?_range (lt x mem))))))
end
variable {pp : PublicParameters} {ι : Type} (passes : Keyed.Once.Any.Passes pp)
theorem heardBy {rules : ι → passes.toPasses.Rule} (i₀ : ι) {P ζ} {T : _ → _ → Service (slotTurns _)} (X : ∀ w s hash, Mirrors P ⟨pp.par.links, pp.par.requests⟩ w s (T w s) hash)
    (hides : ∀ w s, ZeroKnowledgeBy (AsRun.Any.inner passes.toPasses).perAsk (T w s) (slotLeak (leakWithLinks ((passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s))))
      (Limits.withLinks ⟨fun m l => ∀ i, (own (rules i) w s).tagged.Fits (w, s) m l, turns, Indexed.Proof.most, Indexed.Proof.most⟩) ζ) :
    ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) id) (AsRun.Any.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ else 1 :=
  hearingHides (budget := ⟨pp.par.links, pp.par.requests⟩) X asksFit (fun w s name batch _ b => have k i := fit (rules i) w s _ _ b
    ⟨⟨fun i => (Final.Keys.Keyed.Proof.fits passes.formed.1 ..).2 (k i), few _ _ (k i₀)⟩, hears (own (rules i₀) w s) name.1 name.2 (k i₀)⟩) hides
attribute [local irreducible] ZeroKnowledgeBy in
theorem heard {rule : passes.toPasses.Rule} : let P := Provider.behind passes.keys.outer.make (serving passes.toPasses rule)
    ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) id) (AsRun.Any.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine heardBy passes (rules := fun _ : Unit => rule) () (Mirrors.plain (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (Keyed.Once.Proof.starts (starts · rule)) (stillBehind (begins rule)) _) fun w s => ?_
  let rooms := passes.keys; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Any.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hidesBehind (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made))
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 rooms.base).1 (rooms.accepted _)).1 (fun x => still_within (begins rule x w s).2.1 _) fun x => ?_) (less (InBatches.Proof.sums passes.links.2 (.inr rfl)))
  erw [service]; exact fewerBatches (across formed (own rule w s) B rfl renews x _ _) fun _ _ k => k ()
attribute [local irreducible] ZeroKnowledgeBy in
theorem heardFromKeys {count} {rules : Fin (count + 1) → passes.toPasses.Rule} (keys) : let P := Provider.behind passes.keys.outer.make (drawn rules keys)
    ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) id) (AsRun.Any.inner passes.toPasses) turns).linked
      fun queries => if queries ≤ Indexed.Proof.most then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1 := by
  refine heardBy passes (rules := rules) 0 (Mirrors.derived (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (first := passes.keys.outer.make) (p := fun i => serving passes.toPasses (rules i)) (keys := keys) (fun i => begins (rules i)) _) fun w s => ?_
  let rooms := passes.keys; let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [AsRun.Any.inner, dif_pos ⟨w⟩]
  refine ZeroKnowledgeBy.mono' (hides (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made)) keys (a := 2 ^ 48) (b := 2 ^ 54)
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 rooms.base).1 (rooms.accepted _)).1 (fun i x => ?_) (fun i x => still_within (begins (rules i) x w s).2.1 _) fun i x => ?_)
    (less (AsRun.Proof.sums passes.links.2 (.inr rfl) (by norm_num) (by norm_num)))
  · erw [service]; exact AsRun.Any.Proof.asks formed ..
  · erw [service]; exact fewerBatches (across formed (own (rules i) w s) B rfl renews x _ _) fun _ _ k => k i
end Proof
variable {pp : PublicParameters}
def heard (passes : pp.Passes) (provider : Serving passes) : Batched 256 pp.Mode pp.Weights pp.Safeguard Asked Heard :=
  Late.heard (modes := modes passes.keys) (place := place _) passes.keys.outer (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) provider id
    passes.keys.extractor passes.keys.safeguardExtractor (AsRun.Any.inner passes) turns
theorem hidesAny (passes : Once.Any.Passes pp) {provider : Serving passes.toPasses} {ζ} (hidden : let P := Provider.behind passes.keys.outer.make provider; ZeroKnowledge (toldWithTags Tag (anyBatch passes.toPasses)).withLinks (directLinked (modes passes.keys) (pp.publicFiles pp.base).safeguardPart (fun m => (pp.publicFiles m.1).WellFormed) P (tagged (place passes.keys) id)).argument (renewing pp.par.links pp.par.requests turns)
      (hearingSimulator (modes passes.keys) _ _ P (tagged (place passes.keys) id) (AsRun.Any.inner passes.toPasses) turns).linked fun queries => if queries ≤ Indexed.Proof.most then ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 else 1) (back : ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250 + 1 / 2 ^ 250 + 1 / 2 ^ 250 ≤ ζ) :
    let X := (heard passes.toPasses provider).named; ZeroKnowledge (anyBatch passes.toPasses).withLinks X.linking.argument (renewing pp.par.links pp.par.requests turns) X.simulator.linked fun queries => if queries ≤ 2 ^ 64 then ζ else 1 := by
  let keys := passes.keys; have formed := passes.formed; let A := keys.setup keys.base
  have c := Final.Proof.checked A.accepted; have F := (formed.2 keys.base).1.2.1
  refine Late.hidesLate (modes := modes keys) (place := place keys) (Y := keys.outer) someTag (Once.Proof.fewOnce F A.onceFrame) (Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := keys.fronts keys.base) · c.1.passes c.2.1 F) hidden
    (Keyed.Late.Any.Proof.counted formed.1) fun q le => ?_
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
end Any
end KL.Keyed.InBatches
