-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedOnceManyBand.lean: the provider of one copy under several safeguards, whose commit proofs hash the tags of their indexes. After KL/KeyedManySealed and KL/KeysOnce. -/
import KL.KeyedManySealed
import KL.KeyedOnceManyWrap
import KL.KeysOnce
import KL.OnceSchemeRooms
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace KL.Keyed.OneCopy.Once
open KL.Klv KL.Final KL.Final.Sets KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open Sealed (tagged untagged taggedRelation)
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit))
/-- The verifiers under keys for batches and one-time files. -/
def outers : (tagged sets).Outers := ⟨fun kit => (sets kit).Places, Tag, fun kit => Indexed.Rooms.place (sets kit), fun kit => (sets kit).outer⟩
variable {sets} (keeper : Keeper sets) (formed : AllFormedOnce sets)
section
variable (tags : Sides (last := last) → Bytes)
abbrev real := (keeper.bandAt tags).real fun _ _ _ => True
abbrev links : (real keeper tags).Links := (keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).real
include formed in
theorem opened (kit) (w : Weights sets) (s : (sets kit).Safeguard) (d e) : let M := Indexed.Rooms.modes (sets kit); ∃ r r', ∀ h,
    (((real keeper tags).model.release w d).evaluate h).commitment = (M.model.commit M.randomString (w.1 kit) r).evaluate h ∧ ((((real keeper tags).guard kit).release s e).evaluate h).commitment = (((sets kit).setup 0).safeguardPart.commit M.randomString s r').evaluate h := by
  let B := keeper.bandAt tags; let C := B.C kit; let m := (keeper.staff kit).someTagged
  obtain ⟨c, -, secret, made⟩ := (Sets.Proof.lendsAt keeper formed tags).1.hands kit (w, s) (d.1, e.1)
  let τ : Salts := fun i => if i.1 < 4 then d.2 i else e.2 (i.1 - 4, i.2)
  let c' : (C.firstAt m).Committers := (Iop.Protocol.Committers.dress (iop := C.strings.at (T := C.kinds (C.S.Both C.H)) m) (C.laidAll m) ⟨c.model, c.safeguard⟩).salted τ
  refine ⟨c'.model.randomness, (c'.safeguard _ rfl).randomness, fun h => ?_⟩
  have k : ((C.firstAt m).release c').evaluate h = ((B.model.store.release w d).evaluate h, ((B.guard kit).store.release s e).evaluate h) :=
    (Ride.release_at (P := C.firstAt m) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
      ((Ride.release_low (N := ℕ) (σ := τ) (σ' := d.2) _ (fun _ lt _ => if_pos lt) _).trans (made _ d.2).1) ((Ride.release_low (N := ℕ) (σ := upper τ) (σ' := e.2) _ (fun n _ _ => by simp [upper, τ]) _).trans (made _ e.2).2))
  have u := (release_commitments (h := h) (c := c')).imp_right (· _ rfl)
  rw [k] at u
  exact ⟨by rw [show w.1 kit = c.model.secret from secret.1.symm]; exact u.1, by rw [show s = (c.safeguard _ rfl).secret from secret.2.symm] at u ⊢; exact u.2⟩
/-- The provider at these tags, ahead of openings, picks and scores. -/
def providerAt : Many.Provider (tagged sets) where
  service weights safeguards := (links keeper tags).linking (weights, safeguards)
  Randomness := (real keeper tags).Drawn
  sample := (real keeper tags).drawAll
  releaseModel weights d := posted ((real keeper tags).model.release weights d.1)
  releaseSafeguard safeguards d kit := posted (((real keeper tags).guard kit).release (safeguards kit) (d.2 kit))
  begin weights safeguards d := do let y ← (real keeper tags).remake (weights, safeguards) d; pure (y, y, [])
  modelCoins weights d := (opened keeper formed tags 0 weights (keeper.staff 0).tables.blank d.1 (d.2 (0 : Fin (last + 1)))).choose
  safeguardCoins safeguards d kit := (opened keeper formed tags kit keeper.blank (safeguards kit) d.1 (d.2 kit)).choose_spec.choose
end
/-- **The provider** first hashes one index for the weights' commit proof and one for each safeguard's. -/
def provider : Many.Provider (tagged sets) := .behind (making sets) fun made => providerAt keeper formed ((indexes sets).tags made)
/-- **The service's simulator.** It knows no secret, draws the tags ahead, and opens the first slot alone. -/
def inner (budget : LinkBudget) : Many.Inner (tagged sets) := ServiceSimulator.unshown (I := (taggedFace sets).withLinks (Posts (last := last))) <|
  (indexes sets).simulator id fun tags => ((keeper.linksAt tags).keys (fun _ _ _ => True) fun k => ((keeper.bandAt tags).C k).shade).firstSlotsSimulator 1 budget
namespace Proof
open Sets.Proof
theorem checks {kinds} {rooms : Final.Rooms kinds} (staff : rooms.Staff) (made) {bytes} (own : bytes = rooms.stamped rooms.own made) (h) : let N := rooms.namesTagged bytes
    ChecksAs (T := (staff.tagged.best.named N).dressedTypes) (Cards.Rooms.renewalsUnder staff.tagged staff.links staff.someTagged staff.blank N) (Paths.held (Indexed.Rooms.modes rooms) (rooms.outer.direct made)) h := by
  have e : rooms.namesTagged bytes = rooms.namesAt made := by
    have one (files : PublicFiles) (a b c d m) : (files.kernel.under (files.names { files.own with frame := a, safeguardFrame := b, oneTime := c, safeguardOneTime := d }) files.schedules.describe.length).describe m = files.taggedKernel.describe m := by
      obtain ⟨_, _, _ | _⟩ := files <;> rfl
    subst own; unfold Final.Rooms.namesTagged Final.Rooms.namesAt; congr 1; exact funext fun m => one (rooms.setup m.1) ..
  rw [e]; intro N
  let B := staff.tagged.best.named N
  have same a b c d (m : Indexed.Rooms.Tagged rooms) : ({ rooms.tagged with model := a, safeguard := b, modelLink := c, safeguardLink := d } : Modes _ rooms.Weights rooms.Safeguard ℕ).linked (rooms.named m) =
    ({ Indexed.Rooms.modes rooms with model := a, safeguard := b, modelLink := c, safeguardLink := d } : Modes _ rooms.Weights rooms.Safeguard ℕ).linked m := rfl
  have back := Keyed.Once.Proof.linked_held (Indexed.Rooms.modes rooms) (rooms.outer.direct made) (Keyed.Once.Rooms.Proof.parts made)
  exact Keyed.Once.Proof.checksBy (T := B.dressedTypes) (protocol := B.firstAt) (fun m => ((Final.Rooms.Once.At.linkedAt staff made staff.blank (2 ^ 26) m).trans (same _ _ _ _ m)).trans (back m)) h
include keeper formed in
/-- The tags of the first step are those of each kit's own indexes. After Sets.Proof.madeOwn. -/
theorem tagsOwn (h kit) : bytesAt sets ((indexes sets).tags ((making sets).evaluate h)) kit = (sets kit).stamped (sets kit).own ((outers sets).make.evaluate h kit) := by
  let made := (making sets).evaluate h
  have a kit := (Final.Proof.checked ((sets kit).accepted 0)).1; have F kit := ((formed.2.1 kit).2 0).1.2.1
  have e : made = fun i => (Guarded.makeOne ((sets (i.getD 0)).setup 0).kernel ((sets (i.getD 0)).setup 0).onceFrame i.isSome).evaluate h := by
    simp only [made, making, evaluate_bind, evaluate_pure, DeterministicOracleAlgorithm.evaluate_each]; funext i; cases i <;> rfl
  have s := Guarded.makes_same (a kit) (a 0) (F kit) (F 0) (keeper.one.sameOnce kit) ((sets kit).setup 0).onceFrame ((sets 0).setup 0).onceFrame (congrArg (·.indexFrame) (keeper.one.half kit)) h
  have own : made ∘ side kit = (sets kit).outer.make.evaluate h := by
    refine .symm ((evaluate_bind ..).trans ((evaluate_bind ..).trans (funext fun g => ?_))); rw [e]; cases g; exacts [s.2, rfl]
  have b : bytesOf sets made kit = (sets kit).stamped (sets kit).own (made ∘ side kit) := congrArg (Rooms.Seal.stamped _) (funext fun g => by cases g; exacts [if_congr (iff_of_eq (congrArg (· = true) s.1.symm)) rfl rfl, rfl])
  exact b.trans (congrArg _ (own.trans (congrFun (Kits.Outers.Proof.make_eq (Y := outers sets)) kit).symm))
variable [Lifetime] {Key : Type} (key : Key → TaggedPlaces sets × ℕ)
section
variable (tags : Sides (last := last) → Bytes)
theorem starts : Many.Starts (providerAt keeper formed tags) := fun w s => OneCopy.Proof.starts_of (links keeper tags) (w, s)
theorem opens : Many.Opens (providerAt keeper formed tags) := fun w s d h => by
  simp only [Many.Provider.idle, providerAt, posted, evaluate_bind, evaluate_pure]
  exact ⟨((opened keeper formed tags 0 w _ d.1 (d.2 (0 : Fin (last + 1)))).choose_spec.choose_spec h).1, fun kit => ((opened keeper formed tags kit _ (s kit) d.1 (d.2 kit)).choose_spec.choose_spec h).2⟩
theorem marked {w h a f} : (((keeper.linksAt tags).model.renewal.relinked w a f).evaluate h).2.weightsFile.head? = .some 1 := by
  simp only [Keys.Store.Renewal.relinked, evaluate_bind, evaluate_pure]; exact Committed.release_mark _ _ fun _ _ _ => by rfl
variable (w : Weights sets) (s : Safeguards sets)
theorem steps (once : (outers sets).Made) (own : ∀ kit, bytesAt sets tags kit = (sets kit).stamped (sets kit).own (once kit)) (f d) (drawn : d ∈ ((providerAt keeper formed tags).sample.run (endRule.on f)).support) :
    Nonempty (Many.Steps (Many.Once.held (outers sets) (providerAt keeper formed tags) once) key (Valid sets <| untagged ·) (IsVerdict sets <| untagged ·) (Admits keeper <| untagged ·) w s (endRule.on f) d) := by
  let g := endRule.on f; let K := real keeper tags; let first := (K.remake (w, s) d).evaluate g; let P := Many.Once.held (outers sets) (providerAt keeper formed tags) once; let H := (outers sets).held once
  have free : K.model.draw.QueryBound 0 ∧ ∀ k, (K.guard k).draw.QueryBound 0 := ⟨fun _ => trivial, fun _ _ => trivial⟩
  have begun : K.Begun (w, s) g first := Keys.begun free (K.begin_eq (w, s) g ▸ (PMF.mem_support_map_iff ..).2 ⟨d, drawn, rfl⟩)
  have a : (P.releaseModel w d).evaluate g = (first.shown.1, first.shown.2.1.2.1) := by simp only [P, Many.Once.held, providerAt, posted, evaluate_bind, evaluate_pure, first, Keys.remake_eq]; rfl
  have b kit : (P.releaseSafeguard s d kit).evaluate g = ((first.shown.2.2 kit).1, (first.shown.2.2 kit).2.1) := by simp only [P, Many.Once.held, providerAt, posted, evaluate_bind, evaluate_pure, first, Keys.remake_eq]; rfl
  let Now (l : Option (Many.Posts H)) (y : K.Kept) := (links keeper tags).Now (w, s) g first y ∧ (l = none ∧ y = first ∨ l = .some y.shown.2 ∧ y.shown.2.1.2.1.head? = .some 1)
  have firm := firmAt keeper formed tags le_rfl; have lends := lendsAt keeper formed tags
  have wrote l y (now : Now l y) kit (m : Indexed.Rooms.Tagged (sets kit)) (t : _ × Salts) (full : t.2.Full 40) requests (ok : taggedFitting keeper s w kit m requests) := And.intro
    (lends.1.wroteLinked (admits := fittingAt keeper s w tags) (steadyAt keeper formed tags · |>.1) firm.1 firm.2 (x := (w, s)) (metAt keeper s w tags) lends.2 (searchesFind_on f) begun now.1 full ok)
    fun verdicts => Many.served (modes := H.modes kit) (part := H.part kit) (Fits := H.Fits kit) (g := g) rfl (c := first.shown.1) (c' := (first.shown.2.2 kit).1) (setup := (first.shown.2.1.2.1, (first.shown.2.2 kit).2.1))
      (later := l.map fun p => (p.1.2.1, (p.2 kit).2.1)) (mode := m) (file := { (K.files (w, s) g y ⟨kit, m⟩ t requests 0).1 with client := [] }) (evidence := (List.range (((keeper.bandAt tags).C kit).firstAt m).slots).map fun i => (K.files (w, s) g y ⟨kit, m⟩ t requests i).2) (verdicts := verdicts) rfl
  have on l y (now : Now l y) kit m t requests : let file := (K.files (w, s) g y ⟨kit, m⟩ t requests 0).1; let later := l.map fun p : Many.Posts H => (p.1.2.1, (p.2 kit).2.1)
      (file.weights, file.safeguardWeights) = later.getD (first.shown.2.1.2.1, (first.shown.2.2 kit).2.1) ∧ ∀ x ∈ later, x.1.head? = .some 1 := by
    obtain ⟨u, v⟩ := Keys.files_on K (w, s) g y ⟨kit, m⟩ t requests
    have e := congrArg₂ Prod.mk (congrArg (·.2.1) u).symm (congrArg (·.2.1) v).symm
    obtain ⟨rfl, rfl⟩ | ⟨rfl, mark⟩ := now.2
    exacts [⟨e, nofun⟩, ⟨e, by rintro _ ⟨⟩; exact mark⟩]
  have check kit := checks (keeper.staff kit) (once kit) (own kit) g
  refine ⟨⟨fun l n st => st.1 = first ∧ Now l st.2.1 ∧ st.2.2.length = n, ?_, ?_, ?_, ?_⟩⟩
  · simp only [Many.Once.held, providerAt, evaluate_bind, evaluate_pure]; exact ⟨rfl, ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩, rfl⟩
  · rintro l n ⟨_, y, bitChecks⟩ i ⟨rfl, -, len⟩ made m
    obtain ⟨z, u, rfl⟩ := Ride.mem_map_run m
    refine ⟨rfl, ⟨Keys.Links.now free u, .inr ⟨rfl, ?_⟩⟩, len⟩
    obtain ⟨p, v, m⟩ := Ride.mem_bind u; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run m; obtain ⟨e, -, v⟩ := Ride.mem_bind v
    rw [Ride.run_step, PMF.mem_support_pure_iff] at v; subst v; exact marked keeper tags
  · rintro l n ⟨_, y, bitChecks⟩ ⟨rfl, now, -⟩ kit
    let m : Indexed.Rooms.Tagged (sets kit) := ⟨0, (Final.Proof.facts ((sets kit).setup 0)).2.1.some, someTag⟩
    obtain ⟨t, drawn⟩ := ((K.reel ⟨kit, m⟩).run g).support_nonempty
    obtain ⟨⟨same, v, read, -⟩, k⟩ := wrote l y now kit m t (salts_full (by exact fun _ => trivial) drawn) [] ((Final.Keyed.Proof.fits (each formed kit) ..).2 (Final.Rooms.Proof.fitted (keeper.staff kit) ⟨m.1, m.2.1⟩ (w.1 kit, s kit) [] (absurd · (Final.Rooms.Proof.sizes (keeper.staff kit).accepted).1) (OneSetup.Proof.idle _)))
    have c := check kit
    have := k v same (on l y now kit m t []).1 (on l y now kit m t []).2 (c.slots m ▸ c.bitCheck m _ _ _ _ _ read)
    rw [a, b]; cases l <;> exact ⟨this.1, this.2.1⟩
  rintro l n ⟨_, y, bitChecks⟩ name request ⟨rfl, now, rfl⟩ holds takes made got bitCheck m'
  obtain ⟨z, u, rfl⟩ := Ride.mem_map_run got; clear got; obtain ⟨t, drawn, u⟩ := Ride.mem_bind u; obtain ⟨files, v, rfl⟩ := Ride.mem_map_run u
  rw [Ride.run_step, PMF.mem_support_pure_iff] at v
  have ok := Sealed.Proof.fits keeper (each formed) key w s takes
  revert holds; unfold Keyed.relation; dsimp only at *; generalize key name = named at *; obtain ⟨⟨kit, m⟩, n⟩ := named; rintro ⟨valid, bits⟩
  obtain ⟨⟨same, verdicts, read, all⟩, k⟩ := wrote l y now kit m t (salts_full (by exact fun _ => trivial) drawn) _ ok
  have c := check kit
  have rel := (Final.Rooms.Proof.relation_iff (keeper.staff kit) (w.1 kit) m.1 m.2.1 _ _).2 valid
  obtain ⟨⟨lt, -⟩, right, slot, yes⟩ := all 0 _ rfl rel
  have this := (k verdicts same (on l y now kit m t [alone n request]).1 (on l y now kit m t [alone n request]).2 ((c.bitCheck m _ _ _ _ _ read).trans (congrArg (fun n => Option.some ((List.range n).map _)) (c.slots m)))).2.2 n request _ bitCheck.1 (lt.trans_eq (c.slots m)) slot (c.client m _ _ _ _ _ yes) valid.1 fun x hx =>
    ⟨(Final.Proof.oneVerdict _ _ _ valid.1).unique (Rooms.Proof.right (keeper.staff kit) (i := m.1) (y := m.2.1) right) (bits x hx), by
      rw [if_pos (Option.isSome_of_mem hx)] at m'; obtain ⟨_, e, rfl⟩ := Ride.mem_map_run m'; obtain rfl := Compiler.Proof.mem_done e; subst v; exact ⟨_, List.getElem?_concat_length⟩⟩
  subst v
  refine ⟨?_, ?_⟩
  · split at m'
    · obtain ⟨_, e, rfl⟩ := Ride.mem_map_run m'; obtain rfl := Compiler.Proof.mem_done e; exact ⟨rfl, now, List.length_append⟩
    · obtain rfl := Compiler.Proof.mem_done m'; exact ⟨rfl, now, List.length_append⟩
  rw [show (P.releaseModel w d).evaluate (endRule.on f) = _ from a, show (fun kit => (P.releaseSafeguard s d kit).evaluate (endRule.on f)) = _ from funext b]
  erw [if_pos ⟨_, rfl, rel⟩]; cases l <;> exact this
end
/-- Completeness at the indexes of one hash function, beside verifiers that hold them. -/
theorem complete (h budget) : let once := (outers sets).make.evaluate h
    Completeness (taggedRelation keeper key).withLinks (Many.linking (Many.Once.held (outers sets) (providerAt keeper formed ((indexes sets).tags ((making sets).evaluate h))) once) key).argument budget 0 :=
  Many.completeness (K := (outers sets).held _) (fun _ => rfl) (fun w s d g => opens keeper formed _ w s d g) fun w s => steps keeper formed key _ w s _ (tagsOwn keeper formed h)
end Proof
end KL.Keyed.OneCopy.Once
