-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGRunAny.lean: KL/KeyedGRunTop with no bound of 32 keys (KL.Final.Top.isPreprocessingArgument_forAnyKeys). The limits of both hold. -/
import KL.KeyedGRunTop
noncomputable section
namespace KL.Keyed.AsRun
open KL.Klv hiding turns
open KL.Final FlashProve FlashProve.Compiler VerifiableInference Counted HashCore.F128
open CommitAndProve.Preprocessing
open Keyed.Once (serving stamped tagged heldLinks)
open Lifetime (turns)
open scoped ENNReal Classical
variable [Lifetime]
namespace Any
open Keyed.Any (Planner PublicParameters)
open Keyed.Any (Par)
open Late.Any (Tagged place modes)
def relation (pp : PublicParameters) : Relation pp.Key pp.Weights pp.Safeguard Request Unit := Keyed.relation pp.key pp.Valid pp.IsVerdict (HasRoom pp.Admitted)
variable {pp : PublicParameters}
structure Run (passes : pp.Passes) (seating : Seating pp.Mode) where
  count : ℕ
  rules : Fin (count + 1) → passes.Rule
  keys : KeyPlan (Turn (Tagged passes.keys) pp.Weights pp.Safeguard)
  dealer : Dealer pp.Admitted seating pp.Weights pp.Safeguard
def flat (passes : pp.Passes) (m : Tagged passes.keys) : pp.Mode := ⟨m.1, m.2.1⟩
def provider {passes : pp.Passes} {seating} (run : Run passes seating) (made : Stamps) : Keyed.Provider (Tagged passes.keys) pp.Weights pp.Safeguard (modes passes.keys).model.Randomness (pp.publicFiles pp.base).safeguardPart.Randomness :=
  .asRun (fun i => Keyed.Once.Any.serving passes (run.rules i) made) run.keys (seating.on (flat passes)) fun w s m => run.dealer.batch w s (flat passes m)
def inner (passes : pp.Passes) : BySlot (Tagged passes.keys) :=
  if some : Nonempty pp.Weights then let staff := passes.staff some; let rooms := passes.keys
    .behind rooms.outer.make.asExperimentStep fun made table => (Cards.Rooms.sideUnder staff.tagged staff.someTagged staff.blank (rooms.namesAt made)).slotsSimulator
      (Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank (rooms.namesAt made)) table ⟨pp.par.links, pp.par.requests⟩
  else idleBySlot
def keyed {passes : pp.Passes} {seating} (run : Run passes seating) : Named 256 pp.Key pp.Weights pp.Safeguard Request Unit :=
  let Y : Paths.Outer (Indexed.paired (modes passes.keys) (place _)) := passes.keys.outer; let part := (pp.publicFiles pp.base).safeguardPart; let Fits (m : Tagged passes.keys) := (pp.publicFiles m.1).WellFormed
  let P := serving Y part (provider run)
  (Keyed.Once.late Y part Fits (provider run) pp.key).named (Late.extractor Y.inner part Fits P pp.key passes.keys.extractor passes.keys.safeguardExtractor)
    (Late.simulator Y.inner part Fits P pp.key (seatedSimulator (modes passes.keys) part Fits P _ (inner passes) (seating.on (flat passes)) turns))
abbrev Seatings : Type := ∀ pp : PublicParameters, Seating pp.Mode
abbrev Runs (seatings : Seatings) : Type 1 := ∀ (pp : PublicParameters) (passes : pp.Passes), Run passes (seatings pp)
end Any
namespace Any.Proof
open Keyed.Any (PublicParameters)
open Late.Any (Tagged place modes)
variable {pp : PublicParameters} {passes : pp.Passes} {seating} (run : Run passes seating) (made : Stamps)
section
variable (rule : passes.Rule)
theorem serving_eq (some) : Keyed.Once.Any.serving passes rule made = Keyed.Once.Any.provider (rule some) made := dif_pos some
theorem starts : Starts (Keyed.Once.Any.serving passes rule made) := fun w => (serving_eq made rule ⟨w⟩ ▸ Keyed.Once.Any.Proof.starts (rule ⟨w⟩) made : Starts (Keyed.Once.Any.serving passes rule made)) w
theorem inOrder : InOrder (Keyed.Once.Any.serving passes rule made) := fun w => (serving_eq made rule ⟨w⟩ ▸ inOrder_ofHonest fun _ _ _ _ _ => rfl : InOrder (Keyed.Once.Any.serving passes rule made)) w
theorem opens : Opens (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (Keyed.Once.Any.serving passes rule made) := fun w =>
  (congrArg (Opens (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart)) (serving_eq made rule ⟨w⟩)).mpr (Keyed.Once.Any.Proof.opens (rule ⟨w⟩) made) w
/-- The staff whose service it is. -/
abbrev own (w : pp.Weights) (s : pp.Safeguard) : passes.keys.Staff := Final.Keys.Proof.adopting ((rule ⟨w⟩).routine w s)
theorem service (budget w s) : ((Keyed.Once.Any.serving passes rule made).service w s).within budget = (own rule w s).bareAt budget made (w, s) := by
  rw [serving_eq made rule ⟨w⟩, ← Final.Keys.Once.Serve.adopted]; rfl
omit made in
theorem fit (w s) (m : pp.Mode) (l) (k : pp.Admitted m l) : (own rule w s).troupe.Fits (w, s) m l := Final.Keys.Proof.fitted (own rule w s) m (w, s) l (absurd · k.1) k.2
omit made in
theorem fitTagged (formed : passes.keys.FormedOnce) (w s) (m : Tagged passes.keys) (l) (k : pp.Admitted (flat passes m) l) : (own rule w s).tagged.Fits (w, s) m l :=
  (Final.Keys.Keyed.Proof.fits formed.1 ..).2 (fit rule w s (flat passes m) l k)
end
theorem opened : Opens (modes := modes passes.keys) (part := (pp.publicFiles pp.base).safeguardPart) (provider run made) := AsRun.opens fun i => opens made (run.rules i)
theorem complete (formed : passes.keys.FormedOnce) : let Y : Paths.Outer (Indexed.paired (modes passes.keys) (place _)) := passes.keys.outer
    CommitAndProve.Preprocessing.Completeness (tagged pp.key (pp.Valid <| flat passes ·) (pp.IsVerdict <| flat passes ·) (HasRoom pp.Admitted <| flat passes ·) (place passes.keys))
    (heldLinks Y (pp.publicFiles pp.base).safeguardPart (fun m : Tagged passes.keys => (pp.publicFiles m.1).WellFormed) (provider run) pp.key (place passes.keys) made).argument (renewing pp.par.links pp.par.requests turns) 0 := by
  have := Lifetime.least; have := Lifetime.most
  intro Y; let rooms := passes.keys; let budget : LinkBudget := ⟨pp.par.links, pp.par.requests⟩
  refine AsRun.completeness (modes := Paths.held (modes rooms) (rooms.outer.direct made)) (part := Paths.Direct.part (rooms.outer.direct made true) (pp.publicFiles pp.base).safeguardPart)
    (p := fun i => Keyed.Once.Any.serving passes (run.rules i) made) (budget := budget) (admits := fun i w s => (own (run.rules i) w s).tagged.Fits (w, s)) rfl (fun i => starts made (run.rules i))
    (fun i => opens made (run.rules i)) (fun i => inOrder made (run.rules i)) ⟨passes.requests.1, by omega⟩
    (fun i w s _ _ _ room r le => (run.dealer.fits w s _ _ room r le).imp_left (fitTagged (run.rules i) formed w s _ _))
    (fun i w s => ⟨place rooms (passes.first, someTag), fitTagged (run.rules i) formed w s _ _ ⟨(Final.Keys.Proof.sizes passes.planned).1, Keyed.OneSetup.Proof.idle _⟩⟩) (fun _ _ _ _ v => v.2.1)
    (fun m w s p o a b v x y => (Final.Proof.oneVerdict (rooms.setup m.1) _ _ v.2.1).unique x.2 y.2) fun i w s => ?_
  rw [running, service]
  exact Keyed.Once.Any.Proof.serves (Valid := (pp.Valid <| flat passes ·)) (IsVerdict := (pp.IsVerdict <| flat passes ·)) formed made (own (run.rules i) w s) (turns + 1) (fun _ _ _ ⟨_, v⟩ => v) fun _ _ _ _ v => ⟨passes.toAreKeys, v⟩
end Any.Proof
namespace Any.Proof
open Keyed.Any (PublicParameters Routines)
open Keyed.Any.Proof (right slots)
open Late.Any (Tagged place modes)
open AsRun.Proof
section
variable {Name : Type} {rooms : Final.Keys Name} {w : rooms.Weights} {s : rooms.Safeguard}
omit [Lifetime] in
theorem beginsBy {staff : rooms.Staff} (routines : Routines staff) (made) : Begins (Keyed.Once.Any.provider routines made) :=
  begins_ofHonest (fun _ _ => rfl) (withSalts_noQuery (program := CodeToy.uniform _) (fun _ => trivial) _ _ _) (fun _ _ => rfl) Nat.one_pos fun w s r => let C := staff.tagged.named (rooms.namesAt made)
    (congrArg (fun t : Witness (rooms.setup rooms.base).kernel.model => Keyed.Once.modelProver C.S C.H { t with } w r) (routines.weightsAlone w s) :)
theorem told (C : rooms.Staff) (m : rooms.Places) (tag) {x bits l slot} (fits : C.troupe.Fits (w, s) m l) (valid : (rooms.setup m.1).ValidOutput (w.at m.1) x.prompt x.output)
    (asked : ∀ b ∈ bits, (rooms.setup m.1).IsVerdict (w.at m.1) (s.at m.1) x.prompt x.output b) (sits : l[slot]? = some x) : Told (C.tagged.best.tells (w, s)) (place rooms (m, tag)) x bits l slot := by
  have lt := (List.getElem?_eq_some_iff.1 sits).1.trans_le (fits.met []).1
  have rel := (Final.Keys.Proof.relation_iff C w m.1 m.2 _ _).2 valid
  refine ⟨sits, C.tagged.best.reports (w, s) (place rooms (m, tag)) l, ?_, fun b is => ?_⟩
  · simp only [Troupe.tells, marked_shown sits, marked_all, List.map_cons, List.map_nil]
    exact congrArg (fun bit => PMF.pure (([bit], [slot]), _)) (decide_eq_true rel)
  have r := (Final.Keys.Proof.steady C).1.1; have k := r.1 [] (w, s); have c := k.each m.1
  have shown := Guarded.verdict_at _ _ _ c.passes c.rights (k.branch m.1 w) (fits.met []) lt
  have e := (r.2 m.1 (C.troupe.S.full s.1 (C.troupe.W.index [] (w, s))) (clip_clip _ _)).2 m.2 w.1
  erw [Guarded.bare_full (S := C.troupe.S) s] at e
  dsimp only at shown; rw [textAt sits] at shown
  have ok : C.troupe.best.right (w, s) m x.prompt x.output (C.troupe.best.verdict m (w, s) (System.texts l) slot) := Eq.mp (congrFun₃ e _ _ _).symm (shown rel)
  exact (List.getElem?_map.trans (congrArg _ (List.getElem?_range lt))).trans (congrArg some ((Final.Proof.oneVerdict _ _ _ valid.1).unique (right C ok) (asked b is)))
omit [Lifetime] in
theorem staffWork (T : rooms.Staff) (i) : let C := T.tagged.best; 37 * (C.room i).slots + effort ((C.room i).online false) + effort ((C.room i).online true) + C.S.index.counts.sum + 9 ≤ 2 ^ 53 := by
  have cost {T X proofs most} (h : Klv.honest T X proofs most) : let S := T.pair; 37 * S.slots + effort (S.online false) + effort (S.online true) + S.index.counts.sum + 9 ≤ 4 * most :=
    le_trans (by unfold Pair.batchEffort; omega) (of_decide_eq_true (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h).1).2).2.2.1
  exact (Nat.add_le_add_right (Nat.add_le_add_left (congrArg (·.counts.sum) (rooms.alike i).programs.2.2 : (rooms.files i).schedules.index.counts.sum = (rooms.files rooms.base).schedules.index.counts.sum).ge _) _).trans
    (cost (Final.Rooms.Proof.parts ((Final.Keys.Proof.sizes T.accepted).2 i).2).2.1)
variable (formed : rooms.FormedOnce)
include formed
theorem across (C standIn : rooms.Staff) (same : standIn.plans = C.plans) {budget} (renews : C.Renews budget) (made q u) :
    Sealed.FromTables (I := turnsAt C.tagged.Mode) (2 ^ 42) (Cards.Rooms.simulatorUnder standIn.tagged standIn.links standIn.someTagged standIn.blank budget (rooms.namesAt made)) (C.bareAt budget made (w, s))
      (leakWithLinks (C.tagged.best.tells (w, s))) (Limits.withLinks ⟨C.tagged.Fits (w, s), turns, q, u⟩) (linkBound budget.links turns (q + 2 ^ 42) (2 ^ 51)) := by
  obtain ⟨-, a, b⟩ := Final.Keys.Proof.steady C; have r := Final.Keys.Keyed.Proof.steady formed.1 C; have r₀ := Final.Keys.Keyed.Proof.steady formed.1 standIn; have e := Final.Keys.Keyed.Proof.idle formed.1 standIn
  generalize standIn.blank = z at e ⊢
  obtain ⟨_, _, _, W, _, t, _, _⟩ := standIn; cases same
  exact Cards.Rooms.acrossUnder (C := C.tagged) (W := W) (t := fun s m => t s ⟨m.1, m.2.1⟩) (v := C.tagged.verdict) r r₀ a b e renews.1 renews.2.2 _ turns q u (w, s) _
omit [Lifetime] in
theorem asks (C : rooms.Staff) (budget made) : (C.bareAt budget made (w, s)).AsksAtMost (2 ^ 48) (2 ^ 54) 0 := by
  have r := Final.Keys.Keyed.Proof.steady formed.1 C; obtain ⟨-, -, a, b⟩ := Final.Keys.Proof.steady C
  exact asks_more (Cards.Rooms.foundUnder (C := C.tagged) (first := C.someTagged) (blank := C.blank) (budget := budget) (rooms.namesAt made) (Final.Proof.facts (rooms.setup rooms.base)).2.1.some r.1 r.2 (staffWork C)
    (fun i => (Final.Keys.Proof.own C i ▸ (Final.Keys.Proof.vouched i).passes : (C.troupe.room i).passes)) 0 0 0 (w, s)).2 a ((add_le_add (add_le_add_left a _) b).trans (by norm_num))
end
variable {pp : PublicParameters}
theorem begins {passes : pp.Passes} (rule : passes.Rule) (made) : Begins (Keyed.Once.Any.serving passes rule made) := fun w =>
  (serving_eq made rule ⟨w⟩ ▸ beginsBy (rule ⟨w⟩) made : Begins (Keyed.Once.Any.serving passes rule made)) w
attribute [local irreducible] ZeroKnowledgeBy in
theorem hidden (passes : Keyed.Once.Any.Passes pp) {seating} (run : Run passes.toPasses seating) (w s) : let rooms := passes.keys; let q := Indexed.Proof.most
    ZeroKnowledgeBy (inner passes.toPasses).perAsk (derived (modes := modes rooms) (part := (pp.publicFiles pp.base).safeguardPart) rooms.outer.make (fun i => Keyed.Once.Any.serving passes.toPasses (run.rules i)) run.keys ⟨pp.par.links, pp.par.requests⟩ w s)
      (slotLeak (leakWithLinks ((passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s)))) (Limits.withLinks ⟨(pp.Admitted <| flat passes.toPasses ·), turns, q, q⟩)
      (linkBound pp.par.links turns (q + 2 ^ 42) (2 ^ 51) + (q + turns * 2 ^ 24 : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) + KeyPlan.price (q + (2 ^ 42 + 2 ^ 48) + turns * 2 ^ 54) turns + 1 / 2 ^ 250) := by
  intro rooms q
  let B := passes.toPasses.staff ⟨w⟩; have formed := passes.formed
  have renews : B.Renews ⟨pp.par.links, pp.par.requests⟩ := ⟨passes.links.1, passes.links.2, (le_min_iff.1 passes.requests.2).1⟩
  rw [inner, dif_pos ⟨w⟩]
  refine hides (T := B.tagged.best.dressedTypes) (G := rooms.Safeguard) (Z := B.troupe.Secrets) (Tape := fun _ => B.troupe.S.Reel B.troupe.H × Salts) (protocol := fun made => (B.tagged.best.named (rooms.namesAt made)).firstAt)
    (fun made => Cards.Rooms.sideUnder B.tagged B.someTagged B.blank (rooms.namesAt made)) (fun made => Cards.Rooms.renewalsUnder B.tagged B.links B.someTagged B.blank (rooms.namesAt made)) run.keys
    (fun _ m => (slots B ⟨m.1, m.2.1⟩).2) (PublicFiles.cheap (formed.2 rooms.base).1 (rooms.accepted _)).1 (fun i x => ?_) (fun i x => still_within (begins (run.rules i) x w s).2.1 _) fun i x => ?_
  · erw [service]; exact asks formed ..
  · erw [service]; exact fewerBatches (across formed (own (run.rules i) w s) B rfl renews x q _) (fitTagged (run.rules i) formed w s)
theorem secure (passes : Keyed.Once.Any.Passes pp) {seating} (run : Run passes.toPasses seating) : (keyed run).Secure (relation pp) pp.par.requests pp.par.links turns 0 (fun a b => indexedError (a + b)) (fun a b => indexedError (a + b))
    fun queries => if queries ≤ 2 ^ 64 then Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195 else 1 := by
  let rooms := passes.keys; have formed := passes.formed; have := Lifetime.least; have := Lifetime.most
  let part := (pp.publicFiles pp.base).safeguardPart; let Fits (m : Tagged rooms) := (pp.publicFiles m.1).WellFormed; let flat := flat passes.toPasses
  let names (name : pp.Key × Tag) : Tagged rooms × ℕ := (place rooms ((pp.key name.1).1, name.2), (pp.key name.1).2)
  let ζ := Lifetime.error (25 * 2 ^ 47) + Lifetime.square / 2 ^ 195
  have hidden := AsRun.zeroKnowledge (modes := modes rooms) (part := part) (Fits := Fits) (key := names) (Valid := (pp.Valid <| flat ·)) (IsVerdict := (pp.IsVerdict <| flat ·)) (Admits := (HasRoom pp.Admitted <| flat ·)) (first := rooms.outer.make)
    (p := fun i => Keyed.Once.Any.serving passes.toPasses (run.rules i)) (keys := run.keys) (seating := seating.on flat) (company := fun w s m => run.dealer.batch w s (flat m)) (fun i => begins (run.rules i))
    (budget := ⟨pp.par.links, pp.par.requests⟩) (turns := turns) (most := Indexed.Proof.most) (by unfold Indexed.Proof.most; omega) (admits := fun _ _ => (pp.Admitted <| flat ·)) (inner := inner passes.toPasses)
    (tells := fun w s => (passes.toPasses.staff ⟨w⟩).tagged.best.tells (w, s)) (error := ζ - 1 / 2 ^ 250 - 1 / 2 ^ 250)
    (fun w s name request v room r le => let k := run.dealer.fits w s _ _ room r le
      ⟨k.1, told (passes.toPasses.staff ⟨w⟩) name.1.1 name.2 (Final.Keys.Proof.fitted _ _ (w, s) _ (absurd · k.1.1) k.1.2) v.1.2 (fun b is => (v.2 b is).2) k.2⟩) fun w s =>
      ZeroKnowledgeBy.mono' (hidden passes run w s) (ENNReal.le_sub_of_add_le_right (by finiteness) (ENNReal.le_sub_of_add_le_right (by finiteness) (AsRun.Proof.sums passes.links.2 (.inr rfl) (by norm_num) (by norm_num))))
  let A := rooms.setup rooms.base
  have once := Final.Keyed.Proof.opensOnce A; have c := Final.Proof.checked A.accepted; have F := (formed.2 rooms.base).1.2.1
  refine Keyed.Once.secureLate (modes := modes rooms) (place := place rooms) (Y := rooms.outer) (part := part) (provider := provider run) (Valid := pp.Valid) (IsVerdict := pp.IsVerdict) (Admits := HasRoom pp.Admitted) (Valid' := (pp.Valid <| flat ·)) (IsVerdict' := (pp.IsVerdict <| flat ·)) (Admits' := (HasRoom pp.Admitted <| flat ·))
    (model := rooms.extractor) (safeguard := rooms.safeguardExtractor) (β := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) rfl (Keyed.Once.Any.Proof.honest formed) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (le_min_iff.1 passes.requests.2).2 (Keyed.Once.Proof.fewOnce F A.onceFrame)
    (Keyed.Once.Proof.fewPastesBy (x := A.kernel.ownNames) (n := rooms.fronts rooms.base) · c.1.passes c.2.1 F) (opened run) (complete run · formed)
    ⟨oneModel (modes := modes rooms) (model := rooms.extractor) (ε := fun q => collisionError (q + 2 ^ 48) + 1 / 2 ^ 250) (sample := .done (fun _ => 0, fun _ => [])) (next := fun _ _ => none) (prove := fun _ _ _ _ => .done (place _ (passes.toPasses.first, someTag), CodeToy.Argument.noFiles, none, none)) (once.1 (.done (fun _ => 0, fun _ => []))),
      oneSafeguard (modes := modes rooms) once.2⟩ hidden someTag (Late.Any.Proof.counted formed.1)
    (fun x => Indexed.Proof.fewPasted (modes := Paths.held (modes rooms) (rooms.outer.direct x)) (place := place rooms) (X := rooms.sealing.held _) (Keyed.Once.Any.Proof.fewHeld formed x)) (Late.Any.Proof.honest formed.1) (Final.Keyed.Proof.opensWithin (by norm_num)) ?_ fun q le => ?_
  · rw [show pp.Valid = _ from funext₂ fun _ _ => funext₂ fun _ _ => propext (exists_prop_of_true passes.toAreKeys), show pp.IsVerdict = _ from funext₃ fun _ _ _ => funext₃ fun _ _ _ => propext (exists_prop_of_true passes.toAreKeys)]
    exact Keyed.Once.Any.Proof.after formed passes.apart
  rw [if_pos (by have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47) + 2 ^ 48) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num); unfold Indexed.Proof.most; omega)]
  exact back
theorem givesKeys {passes : pp.Passes} {seating} {run : Run passes seating} : (keyed run).argument.GivesKeys := CommitKeys.givesKeys fun _ => ⟨_, rfl⟩
end Any.Proof
/-- **For any keys too**, the simulator follows the law of the slot alone, and if rules exist there are runs under a law that reaches each slot with room. -/
theorem oneSimulator_forAnyKeys : (∀ (pp : Keyed.Any.PublicParameters) (passes : pp.Passes) seating (run other : Any.Run passes seating), let S := (Any.keyed run).simulator; let S' := (Any.keyed other).simulator
      S.State = S'.State ∧ S.start ≍ S'.start ∧ S.answer ≍ S'.answer ∧ S.prove ≍ S'.prove ∧ S.renew ≍ S'.renew) ∧
    (Nonempty Keyed.Any.Rule → ∃ seatings, Nonempty (Any.Runs seatings) ∧ ∀ pp mode batch slot x, pp.Admitted mode batch → batch[slot]? = some x → ∃ r ≤ (seatings pp).bound mode x, (seatings pp).slot mode x r = slot) :=
  ⟨fun _ _ _ _ _ => ⟨rfl, .rfl, .rfl, .rfl, .rfl⟩, fun ⟨rule⟩ => ⟨fun pp => Proof.reaching pp.Admitted fun m => (pp.publicFiles m.1).schedules.slots,
    ⟨fun pp passes => ⟨0, fun _ => rule pp passes, .sample _ (fun _ => []) fun _ => [], (Proof.reaching_deals ..).some⟩⟩, fun _ => Proof.reaching_all fun _ _ k => Proof.short k.2⟩⟩
end KL.Keyed.AsRun
