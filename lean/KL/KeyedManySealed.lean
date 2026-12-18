-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedManySealed.lean: the single theorem for one copy of the weights under several safeguards, with an indexer that commits to the index of each room. Inputs, planner, rules and relation are those of KL/KeyedManyTop. -/
import KL.KeyedManyTop
import KL.KeyedManyWrap
import KL.KeyedKitsSealed
import KL.KeysTaggedProof
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
noncomputable section
namespace KL.Keyed.OneCopy.Sealed
open KL.Klv KL.Final KL.Final.Sets KL.Paths FlashProve FlashProve.Compiler VerifiableInference CommitAndProve.Preprocessing Counted
open scoped ENNReal Classical
variable {last : ℕ} {kinds : Fin (last + 1) → ℕ → Bool} (sets : ∀ kit, Final.Rooms (kinds kit))
/-- The same kits, whose batches hash the tag of an index. -/
def tagged : Kits := { kits sets with
  Mode kit := Indexed.Rooms.Tagged (sets kit), modes kit := Indexed.Rooms.modes (sets kit), part kit := ((sets kit).setup 0).safeguardPart, Fits kit mode := ((sets kit).setup mode.1).WellFormed }
def seals : (tagged sets).Seals := ⟨fun kit => (sets kit).Places, Tag, fun kit => Indexed.Rooms.place (sets kit), fun kit => (sets kit).sealing⟩
variable {sets} (keeper : Keeper sets)
def untagged (place : TaggedPlaces sets) : Places sets := ⟨place.1, place.2.1, place.2.2.1⟩
def taggedRelation {Key : Type} (key : Key → TaggedPlaces sets × ℕ) : Relation Key (Weights sets) (Safeguards sets) Request Unit :=
  Keyed.relation key (Valid sets <| untagged ·) (IsVerdict sets <| untagged ·) (Admits keeper <| untagged ·)
abbrev real := keeper.tagged.real fun _ _ _ => True
abbrev links : (real keeper).Links := keeper.taggedLinks.keys (fun _ _ _ => True) fun k => (keeper.tagged.C k).real
theorem opened (formed : ∀ kit, (sets kit).Formed) (kit) (w : Weights sets) (s : (sets kit).Safeguard) (d e) : let M := Indexed.Rooms.modes (sets kit); ∃ r r', ∀ h,
    (((real keeper).model.release w d).evaluate h).commitment = (M.model.commit M.randomString (w.1 kit) r).evaluate h ∧ ((((real keeper).guard kit).release s e).evaluate h).commitment = (((sets kit).setup 0).safeguardPart.commit M.randomString s r').evaluate h := by
  let B := keeper.tagged; let C := B.C kit; let m := (keeper.staff kit).someTagged
  obtain ⟨c, -, secret, made⟩ := (Sets.Proof.taggedLends keeper formed).hands kit (w, s) (d.1, e.1)
  let τ : Salts := fun i => if i.1 < 4 then d.2 i else e.2 (i.1 - 4, i.2)
  let c' : (C.firstAt m).Committers := (Iop.Protocol.Committers.dress (iop := C.strings.at (T := C.kinds (C.S.Both C.H)) m) (C.laidAll m) ⟨c.model, c.safeguard⟩).salted τ
  refine ⟨c'.model.randomness, (c'.safeguard _ rfl).randomness, fun h => ?_⟩
  have k : ((C.firstAt m).release c').evaluate h = ((B.model.store.release w d).evaluate h, ((B.guard kit).store.release s e).evaluate h) :=
    (Ride.release_at (P := C.firstAt m) rfl _ h).trans (congrArg₂ (fun u v : DeterministicOracleAlgorithm (Release ℕ) => (u.evaluate h, v.evaluate h))
      ((Ride.release_low (N := ℕ) (σ := τ) (σ' := d.2) _ (fun _ lt _ => if_pos lt) _).trans (made _ d.2).1) ((Ride.release_low (N := ℕ) (σ := upper τ) (σ' := e.2) _ (fun n _ _ => by simp [upper, τ]) _).trans (made _ e.2).2))
  have u := (release_commitments (h := h) (c := c')).imp_right (· _ rfl)
  rw [k] at u
  exact ⟨by rw [show w.1 kit = c.model.secret from secret.1.symm]; exact u.1, by rw [show s = (c.safeguard _ rfl).secret from secret.2.symm] at u ⊢; exact u.2⟩
/-- **The provider**: the service of KL/KeysTagged ahead of openings, picks and scores. -/
def provider (formed : ∀ kit, (sets kit).Formed) : Many.Provider (tagged sets) where
  service weights safeguards := (links keeper).linking (weights, safeguards)
  Randomness := (real keeper).Drawn
  sample := (real keeper).drawAll
  releaseModel weights d := posted ((real keeper).model.release weights d.1)
  releaseSafeguard safeguards d kit := posted (((real keeper).guard kit).release (safeguards kit) (d.2 kit))
  begin weights safeguards d := do let y ← (real keeper).remake (weights, safeguards) d; pure (y, y, [])
  modelCoins weights d := (opened keeper formed 0 weights (keeper.staff 0).tables.blank d.1 (d.2 (0 : Fin (last + 1)))).choose
  safeguardCoins safeguards d kit := (opened keeper formed kit keeper.blank (safeguards kit) d.1 (d.2 kit)).choose_spec.choose
/-- **The service's simulator.** It knows no secret and opens the first slot alone. -/
def inner (budget : LinkBudget) : Many.Inner (tagged sets) := (keeper.taggedLinks.keys (fun _ _ _ => True) fun k => (keeper.tagged.C k).shade).firstSlotsSimulator 1 budget
variable (formed : ∀ kit, (sets kit).Formed)
/-- **The indexer** makes one index for each room of each kit. -/
def index {Key : Type} (key : Key → Places sets × ℕ) := Beside.index (OneCopy.Proof.beside keeper) fun name => ⟨(key name).1.1, (key name).1.2.1⟩
def named {Key : Type} (key : Key → Places sets × ℕ) (budget : LinkBudget) (turns : ℕ) : Named 256 Key (Weights sets) (Safeguards sets) Request Unit := let X := seals sets; let P := provider keeper formed; let I := index keeper key
  ⟨Many.Seals.argument X P key I, Many.Seals.linking X P key I, Many.Seals.extractor X P key I (Sets.extractor sets) (safeguardsExtractor sets), Many.Seals.simulator X P key I (Many.simulator P _ (inner keeper budget) turns)⟩
namespace Proof
open Sets.Proof
variable [Lifetime]
section
variable {Key : Type} (key : Key → TaggedPlaces sets × ℕ)
include formed
theorem starts : Many.Starts (provider keeper formed) := fun w s => OneCopy.Proof.starts_of (links keeper) (w, s)
theorem opens : Many.Opens (provider keeper formed) := fun w s d h => by
  simp only [Many.Provider.idle, provider, posted, evaluate_bind, evaluate_pure]
  exact ⟨((opened keeper formed 0 w _ d.1 (d.2 (0 : Fin (last + 1)))).choose_spec.choose_spec h).1, fun kit => ((opened keeper formed kit _ (s kit) d.1 (d.2 kit)).choose_spec.choose_spec h).2⟩
theorem marked {w h a f} : ((keeper.taggedLinks.model.renewal.relinked w a f).evaluate h).2.weightsFile.head? = .some 1 := by
  simp only [Keys.Store.Renewal.relinked, evaluate_bind, evaluate_pure]; exact Committed.release_mark _ _ fun _ _ _ => by rfl
variable (w : Weights sets) (s : Safeguards sets)
theorem fits {name} {request : Request} (ok : (taggedRelation keeper key).takes name request) : taggedFitting keeper s w (key name).1.1 (key name).1.2 [alone (key name).2 request] :=
  (Final.Keyed.Proof.fits (formed _) ..).2 (Final.Rooms.Proof.fitted (keeper.staff _) (untagged (key name).1).2 (w.1 _, s _) _ (absurd · ok.1) ok.2)
theorem steps (f d) (drawn : d ∈ ((provider keeper formed).sample.run (endRule.on f)).support) : Nonempty (Many.Steps (provider keeper formed) key (Valid sets <| untagged ·) (IsVerdict sets <| untagged ·) (Admits keeper <| untagged ·) w s (endRule.on f) d) := by
  let g := endRule.on f; let K := real keeper; let first := (K.remake (w, s) d).evaluate g
  have free : K.model.draw.QueryBound 0 ∧ ∀ k, (K.guard k).draw.QueryBound 0 := ⟨fun _ => trivial, fun _ _ => trivial⟩
  have begun : K.Begun (w, s) g first := Keys.begun free (K.begin_eq (w, s) g ▸ (PMF.mem_support_map_iff ..).2 ⟨d, drawn, rfl⟩)
  have a : ((provider keeper formed).releaseModel w d).evaluate g = (first.shown.1, first.shown.2.1.2.1) := by simp only [provider, posted, evaluate_bind, evaluate_pure, first, Keys.remake_eq]; rfl
  have b kit : ((provider keeper formed).releaseSafeguard s d kit).evaluate g = ((first.shown.2.2 kit).1, (first.shown.2.2 kit).2.1) := by simp only [provider, posted, evaluate_bind, evaluate_pure, first, Keys.remake_eq]; rfl
  let Now (l : Option (Many.Posts (tagged sets))) (y : K.Kept) := (links keeper).Now (w, s) g first y ∧ (l = none ∧ y = first ∨ l = .some y.shown.2 ∧ y.shown.2.1.2.1.head? = .some 1)
  have wrote l y (now : Now l y) kit (m : Indexed.Rooms.Tagged (sets kit)) (t : _ × Salts) (full : t.2.Full 40) requests (ok : taggedFitting keeper s w kit m requests) := And.intro
    ((taggedLends keeper formed).wroteLinked (admits := taggedFitting keeper s w) (taggedSteady keeper formed) (firmTagged keeper formed le_rfl).1 (firmTagged keeper formed le_rfl).2 (x := (w, s)) (fun _ _ _ => Troupe.Fits.met) (lendTagged keeper formed) (searchesFind_on f) begun now.1 full ok)
    fun verdicts => Many.served (modes := Indexed.Rooms.modes (sets kit)) (part := ((sets kit).setup 0).safeguardPart) (Fits := (tagged sets).Fits kit) (g := g) rfl (c := first.shown.1) (c' := (first.shown.2.2 kit).1) (setup := (first.shown.2.1.2.1, (first.shown.2.2 kit).2.1))
      (later := l.map fun p => (p.1.2.1, (p.2 kit).2.1)) (mode := m) (file := { (K.files (w, s) g y ⟨kit, m⟩ t requests 0).1 with client := [] }) (evidence := (List.range ((keeper.tagged.C kit).firstAt m).slots).map fun i => (K.files (w, s) g y ⟨kit, m⟩ t requests i).2) (verdicts := verdicts) rfl
  have on l y (now : Now l y) kit m t requests : let file := (K.files (w, s) g y ⟨kit, m⟩ t requests 0).1; let later := l.map fun p : Many.Posts (tagged sets) => (p.1.2.1, (p.2 kit).2.1)
      (file.weights, file.safeguardWeights) = later.getD (first.shown.2.1.2.1, (first.shown.2.2 kit).2.1) ∧ ∀ x ∈ later, x.1.head? = .some 1 := by
    obtain ⟨u, v⟩ := Keys.files_on K (w, s) g y ⟨kit, m⟩ t requests
    have e := congrArg₂ Prod.mk (congrArg (·.2.1) u).symm (congrArg (·.2.1) v).symm
    obtain ⟨rfl, rfl⟩ | ⟨rfl, mark⟩ := now.2
    exacts [⟨e, nofun⟩, ⟨e, by rintro _ ⟨⟩; exact mark⟩]
  refine ⟨⟨fun l n st => st.1 = first ∧ Now l st.2.1 ∧ st.2.2.length = n, ?_, ?_, ?_, ?_⟩⟩
  · simp only [provider, evaluate_bind, evaluate_pure]; exact ⟨rfl, ⟨.inl rfl, .inl ⟨rfl, rfl⟩⟩, rfl⟩
  · rintro l n ⟨_, y, bitChecks⟩ i ⟨rfl, -, len⟩ made m
    obtain ⟨z, u, rfl⟩ := Ride.mem_map_run m
    refine ⟨rfl, ⟨Keys.Links.now free u, .inr ⟨rfl, ?_⟩⟩, len⟩
    obtain ⟨p, v, m⟩ := Ride.mem_bind u; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run m; obtain ⟨e, -, v⟩ := Ride.mem_bind v
    rw [Ride.run_step, PMF.mem_support_pure_iff] at v; subst v; exact marked keeper formed
  · rintro l n ⟨_, y, bitChecks⟩ ⟨rfl, now, -⟩ kit
    let m : Indexed.Rooms.Tagged (sets kit) := ⟨0, (Final.Proof.facts ((sets kit).setup 0)).2.1.some, someTag⟩
    obtain ⟨t, drawn⟩ := ((K.reel ⟨kit, m⟩).run g).support_nonempty
    obtain ⟨⟨same, v, read, -⟩, k⟩ := wrote l y now kit m t (salts_full (by exact fun _ => trivial) drawn) [] ((Final.Keyed.Proof.fits (formed kit) ..).2 (Final.Rooms.Proof.fitted (keeper.staff kit) ⟨m.1, m.2.1⟩ (w.1 kit, s kit) [] (absurd · (Final.Rooms.Proof.sizes (keeper.staff kit).accepted).1) (OneSetup.Proof.idle _)))
    have c := Indexed.Rooms.Proof.checks (keeper.staff kit) g
    have := k v same (on l y now kit m t []).1 (on l y now kit m t []).2 (c.slots m ▸ c.bitCheck m _ _ _ _ _ read)
    rw [a, b]; cases l <;> exact ⟨this.1, this.2.1⟩
  rintro l n ⟨_, y, bitChecks⟩ name request ⟨rfl, now, rfl⟩ holds takes made got bitCheck m'
  obtain ⟨z, u, rfl⟩ := Ride.mem_map_run got; clear got; obtain ⟨t, drawn, u⟩ := Ride.mem_bind u; obtain ⟨files, v, rfl⟩ := Ride.mem_map_run u
  rw [Ride.run_step, PMF.mem_support_pure_iff] at v
  have ok := fits keeper formed key w s takes
  revert holds; unfold Keyed.relation; dsimp only at *; generalize key name = named at *; obtain ⟨⟨kit, m⟩, n⟩ := named; rintro ⟨valid, bits⟩
  obtain ⟨⟨same, verdicts, read, all⟩, k⟩ := wrote l y now kit m t (salts_full (by exact fun _ => trivial) drawn) _ ok
  have c := Indexed.Rooms.Proof.checks (keeper.staff kit) g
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
  rw [show ((provider keeper formed).releaseModel w d).evaluate (endRule.on f) = _ from a, show (fun kit => ((provider keeper formed).releaseSafeguard s d kit).evaluate (endRule.on f)) = _ from funext b]
  erw [if_pos ⟨_, rfl, rel⟩]; cases l <;> exact this
theorem hides {budget} (renews : keeper.Renews budget) (turns q) {ε} (small : (keeper.tagged.shade (taggedFitting keeper s w)).errorLinked budget ⟨keeper.opens, budget.batches, budget.links * keeper.reads, 1 / 2 ^ 180, 1 / 2 ^ 381⟩
      ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 52, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 52, 0⟩ (2 ^ 54) turns q + 1 / 2 ^ 250 ≤ ε) :
    ZeroKnowledgeBy (inner keeper budget) ((Many.running (provider keeper formed) budget w s).trimming (firstSlots 1)) (trimmedLeak (Option.map (·.take 1)) (leakWithLinks fun b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b)))
      (Limits.withLinks ⟨fun m : TaggedPlaces sets => taggedFitting keeper s w m.1 m.2, turns, q, q⟩) (ε + (q : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32))) := by
  have near := (taggedLends keeper formed).hidesLinked (taggedSteady keeper formed) (firmTagged keeper formed le_rfl).1 (firmTagged keeper formed le_rfl).2 (x := (w, s)) (admits := taggedFitting keeper s w) (fun _ _ _ => Troupe.Fits.met)
    (goodTagged keeper budget s w formed renews) ⟨(0 : Fin (last + 1))⟩ turns q q
  have k := Keys.Links.hidesFirst 1 (most := 2 ^ 24) (fun m : TaggedPlaces sets => (Rooms.Proof.slots (keeper.staff m.1) ⟨m.2.1, m.2.2.1⟩).2) _ budget ((Star.remembered near).underRule endRule_rare)
  have e : (leakWithLinks fun b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b)) = fun y => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).tells (w, s) y) := by
    funext ⟨m, _⟩; cases m; exacts [rfl, PMF.pure_map ..]
  erw [e]; exact fun run => (k run).imp_left (·.trans (add_le_add small le_rfl))
omit w s
theorem hidden {N links turns q} (renews : keeper.Renews ⟨links, N⟩) (few : turns ≤ q ∧ q ≤ 2 ^ 64 + turns * 2 ^ 50 + 2 ^ 57) :
    ZeroKnowledge (taggedRelation keeper key).withLinks (Many.linking (provider keeper formed) key).argument (renewing links N turns) (Many.simulator (provider keeper formed) key (inner keeper ⟨links, N⟩) turns).linked
      fun queries => if queries ≤ q then Sets.linkedError turns links + (q : ℕ) * ((turns * 2 ^ 24 : ℕ) * (1 / 256 ^ 32)) else 1 := by
  refine Many.zeroKnowledgeTo (K := tagged sets) (key := key) (Valid := (Valid sets <| untagged ·)) (IsVerdict := (IsVerdict sets <| untagged ·)) (Admits := (Admits keeper <| untagged ·)) (budget := ⟨links, N⟩) (admits := fun w s m => taggedFitting keeper s w m.1 m.2)
    (tells := fun w s b => PMF.pure ((keeper.tagged.shade (taggedFitting keeper s w)).told (w, s) b)) (starts keeper formed) few.1 (by intro w s name request _ ok; exact fits keeper formed key w s ok) (fun w s name request v ok => ?_)
    fun w s => hides keeper formed w s renews turns q (smallLinked (K := keeper.tagged.shade (taggedFitting keeper s w)) (budget := ⟨links, N⟩) renews.1 rfl (few.2.trans (by omega)))
  exact (Indexed.Rooms.Proof.told (keeper.staff _) _ (key name).1.2.2.2 (Final.Rooms.Proof.fitted (keeper.staff _) (untagged (key name).1).2 (w.1 _, s _) _ (absurd · ok.1) ok.2) v.1).imp fun _ => .imp_right fun k bits asked => k bits (v.2 bits asked)
end
variable {Key : Type} (key : Key → Places sets × ℕ) (few : last < 16) (rooms : ∑ kit, ((sets kit).last + 1) ≤ 32) (kept : Kept sets) (all : AllFormed sets)
include few rooms kept all
theorem game : (tagged sets).OneGame (sets · |>.extractor) (sets · |>.safeguardExtractor) (fun kit => Indexed.Proof.reply ((seals sets).sealing kit))
    (fun kit m w => ((sets kit).setup m.1.1.1).ValidOutput (Rooms.Weights.at w m.1.1.1)) (fun kit m w s => ((sets kit).setup m.1.1.1).IsVerdict (Rooms.Weights.at w m.1.1.1) (Rooms.Safeguard.at s m.1.1.1))
    ((index keeper key).underRule endRule) indexedError := by
  have k := Beside.sealedGame (J := OneCopy.Proof.beside keeper) few rooms kept all fun name => ⟨(key name).1.1, (key name).1.2.1⟩
  unfold Kits.OneGame at k ⊢; exact k
theorem digests : (tagged sets).Opened (sets · |>.extractor) (sets · |>.safeguardExtractor) ((index keeper key).underRule endRule) indexedError := by
  have k := (Keyed.Beside.Proof.indexing (J := OneCopy.Proof.beside keeper) rooms all fun name => ⟨(key name).1.1, (key name).1.2.1⟩).1
  have small q : _ ≤ indexedError q := (Keyed.Beside.Proof.collide (J := OneCopy.Proof.beside keeper) (k := 1) few (q := q) (n := 2 ^ 54 + q + 2 ^ 48) (m := q + 2 ^ 55) (by omega)).trans_eq (by rw [Nat.cast_one, one_mul, indexedError])
  have o := (Beside.opened (J := OneCopy.Proof.beside keeper) k.1).imp (·.more small) (·.more small)
  rw [index, k.2]; unfold Kits.Opened; exact o
theorem sound (P : (tagged sets).Provider) : let L := (seals sets).linking P key (index keeper key); let E := L.extractor ((seals sets).extractor P key (index keeper key) (Sets.extractor sets) (safeguardsExtractor sets))
    Binding L.argument E (fun a b => indexedError (a + b)) ∧ Soundness (relation keeper key).withLinks L.argument E fun a b => indexedError (a + b) :=
  have k := OneCopy.Proof.joins keeper.one.one.toOneFrame
  have j : (tagged sets).Joins (sets · |>.extractor) (sets · |>.safeguardExtractor) (Sets.extractor sets) (safeguardsExtractor sets) := ⟨k.1, k.2, k.3, k.4⟩
  ⟨Kits.Seals.bound (X := seals sets) j (game keeper key few rooms kept all) (digests keeper key few rooms kept all),
    Kits.Seals.soundness (X := seals sets) (index := index keeper key) j (game keeper key few rooms kept all) (fun _ => rfl)
      (fun h name => (Beside.index_honest (J := OneCopy.Proof.beside keeper) (Keyed.Beside.Proof.eachFormed kept all) (fun name => ⟨(key name).1.1, (key name).1.2.1⟩) h name (key name).1.2.2).taken) (Holds := Valid sets) (Tells := IsVerdict sets) (Admits := Admits keeper)
      (fun _ _ _ _ _ => id) fun _ _ _ _ _ _ _ => id⟩
end Proof
set_option exponentiation.threshold 300 in
/-- **All four under keys.** -/
theorem secure [Lifetime] {Key : Type} (key : Key → Places sets × ℕ) (rooms : ∑ kit, ((sets kit).last + 1) ≤ 32) (kept : Kept sets) (all : AllFormed sets) {N links turns} (renews : keeper.Renews ⟨links, N⟩)
    (few : N ≤ turns ∧ turns + 8 * links ≤ 2 ^ 18) : let ε a b := indexedError (a + b)
    (named keeper formed key ⟨links, N⟩ turns).Secure (relation keeper key) N links turns 0 ε ε fun queries => if queries ≤ 2 ^ 64 then 1 / 2 ^ 128 + 1 / 2 ^ 144 else 1 := by
  let J := OneCopy.Proof.beside keeper; let P := provider keeper formed; let room name : Σ kit, (J.sets kit).Room := ⟨(key name).1.1, (key name).1.2.1⟩
  have short := Beside.index_counted (J := J) formed room rooms
  have same (name : Key) (tag : Tag) : (taggedRelation keeper ((seals sets).names key)).holds (name, tag) = (relation keeper key).holds name ∧ (taggedRelation keeper ((seals sets).names key)).takes (name, tag) = (relation keeper key).takes name := ⟨rfl, rfl⟩
  have k := Proof.sound keeper key renews.1 rooms kept all P.idle
  refine .of_linked few.1 ⟨Many.Seals.completeness (X := seals sets) (key := key) (provider := P) same short (fun h name => Beside.index_honest (J := J) formed room h name (key name).1.2.2)
    (Many.completeness (K := tagged sets) (fun _ => rfl) (Proof.opens keeper formed) (Proof.steps keeper formed _)), Many.Seals.bound (X := seals sets) k.1, Many.Seals.sound (X := seals sets) k.2, fun w s t V Z fair bound => ?_⟩
  refine (Many.Seals.zeroKnowledge (X := seals sets) (key := key) (provider := P) same short (Proof.hidden keeper formed _ (q := 2 ^ 64 + turns * 2 ^ 50 + 2 ^ 57) renews ⟨by omega, le_rfl⟩) w s t V Z fair bound).imp_left fun near => ?_
  split; swap; · exact iSup_le fun T => max_le (tsub_le_self.trans (CommitAndProve.Pr_le_one ..)) (tsub_le_self.trans (CommitAndProve.prob_le_one ..))
  have : turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) ≤ turns * 2 ^ 50 := Nat.mul_le_mul_left _ (by norm_num)
  have le : t + turns * (4 + (2 ^ 49 + 4 + 2 ^ 47)) + 2 ^ 54 ≤ 2 ^ 64 + turns * 2 ^ 50 + 2 ^ 57 := add_le_add (add_le_add ‹_› this) (by norm_num)
  dsimp only at near; rw [if_pos le] at near; refine near.trans ?_
  rw [add_assoc]; refine add_le_add (Sets.linkedError_le few.2) ?_
  have fewer : turns ≤ 2 ^ 18 := by omega
  clear * - fewer; grw [fewer]
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_natCast]
  norm_num
end KL.Keyed.OneCopy.Sealed
namespace KL.Keyed.Indexed.ManySafeguards
open KL.Klv KL.Final FlashProve FlashProve.Compiler VerifiableInference
open CommitAndProve.Preprocessing (Named Scheme)
open Keyed.ManySafeguards (Planner PublicParameters claims)
open scoped ENNReal Classical
variable [Lifetime]
/-- **The indexer's check**: that of KL/KeyedManyTop, the form that keys ask, and up to 32 rooms in all. -/
structure Passes (pp : PublicParameters) : Prop extends pp.Passes where
  formed : Sets.AllFormed each.sets
  rooms : ∑ kit, ((pp.kit kit).last + 1) ≤ 32
end KL.Keyed.Indexed.ManySafeguards
