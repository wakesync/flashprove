-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalSixGrove.lean: statement 6 on requests with bits, for kits under one root. The key is the root with each kit's commitment to its safeguard. After KL/FinalRootWholeOnceKits. -/
import KL.FinalSixSealed
import KL.FinalRequestRoot
import KL.FinalRootWholeOnceKits
noncomputable section
open scoped ENNReal Classical
namespace VerifiableInference.Recast
open FlashProve FlashProve.Compiler
variable {I : Interface} {M P F X E U : Type} {R : X → Recast I M P F} {back : I.Mode → M} {part : F → I.Part → I.Part} {same : ∀ x, (R x).back = back} {note : X → U}
theorem holdsRooted {first : RandomizedOracleAlgorithm X} {s : X → Service (I.also E)} {limits : Limits I.Mode} {admits : M → List ClientRequest → Prop} (keeps : ∀ x k m l, admits m l → limits.admits ((R x).mode k m) l) (parts : ∀ x, (R x).part = part)
    {Q : X → Hash → ServiceView (I.also E) → Prop} {G : X → Hash → I.Mode → Prop} (named : ∀ x h c p m, G x h ((R x).mode (((R x).start c p).evaluate h) m)) (k : ∀ x, HoldsInEveryRun (s x) limits (Q x)) :
    HoldsInEveryRun ((Service.after first s).recast (rootedBehind R back part same note E)) { limits with admits } fun h v => ∃ x ∈ (first.run h).support, ∃ u, (Q x h u ∧ ∀ y ∈ u.batches, G x h y.1) ∧
      v = let w := (R x).view h u.without; { w with published := (((w.published, u.published.2, note x), u.commitment), x) } := fun run h v seen => by
  obtain ⟨u, ⟨⟨a, b⟩, c⟩, rfl⟩ := holdsAt (I := (I.also E).also X) (R := rootedBehind R back part same note E) (limits := limits) (admits := admits) (fun k => keeps k.1 k.2.1) (Sealed.holds k) run h v seen
  have e : ((rootedBehind R back part same note E).start u.commitment u.published).evaluate h = ⟨u.published.2, ((R u.published.2).start u.commitment u.published.1.1).evaluate h, u.commitment⟩ := evaluate_bind ..
  refine ⟨_, a, _, ⟨b, fun y m => ?_⟩, ?_⟩
  · obtain ⟨n, e'⟩ := c y m
    rw [e', e]; exact named ..
  simp only [view, e, ServiceView.without, parts]
  have s (k : (R u.published.2).Known) c : (rootedBehind R back part same note E).shown h ⟨_, k, c⟩ = (R u.published.2).shown h k := funext fun y => by simp only [shown, rootedBehind, same]
  simp only [s]; rfl
end VerifiableInference.Recast
namespace KL.Final
open KL.Klv KL.Paths FlashProve FlashProve.Compiler VerifiableInference VerifiableInference.WithLinks CommitAndProve Bits
open OnRequest (Request Verifier)
namespace Grove
variable {G : Grove}
variable (G) in
abbrev Index : Type := G.Weights × ∀ kit, Option (G.sets kit).Safeguard
/-- Who works at an index. Where no crew holds just these secrets, any crew. -/
abbrev Crews (G : Grove) : Type := G.Index → Σ weights, G.Crew weights
abbrev Shown (G : Grove) : Type := G.OnceFiles × G.ring.Made
abbrev face (G : Grove) : Interface := Kits.showing (fun kit => (G.sets kit).Places) Tag G.Shown
/-- The service of 4 and 5 under roots, for clients that name score, kit and room themselves. -/
def Crew.asAsked {weights} (crew : G.Crew weights) : Service G.face := (Service.recast G.addingOnce (.after (I := G.ring.taggedFace) G.ring.making.asExperimentStep fun made =>
  Ring.taggedBesides (J := G.ring.runBy crew.other) crew.secrets (crew.rules.proversAt (Ring.tagsOf made)) (crew.rules.filesAt (Ring.tagsOf made))) :)
variable (under : Sets.UnderRoot G.sets) {X : Type} (P : Placing (Sets.Places G.sets) X Unit)
/-- With a proof go the kit's own commitment and its twin. -/
abbrev rootAndSafeguards : Dress G.Shown (Fin (G.last + 1) → Commitment × List ProofFiles) (Commitment × (Fin (G.last + 1) → Commitment)) X (Σ kit, (G.sets kit).KeyedProof × Bytes) under.requestVerifier.Proof :=
  ⟨(·.1.1.1), fun y => (toldOnce y.2.1, fun kit => (bothOf default (y.2.1.1.1 kit).2).2), fun y _ proof => ⟨proof.1, carriedOnce y.2.1 proof.1, proof.2⟩⟩
abbrev InItsRoom (x : X) (key : Sets.Places G.sets) : Prop := (⟨key.1, key.2.1⟩ : Σ kit, (G.sets kit).Room) = ⟨(P.key x).1, (P.key x).2.1⟩
def requestRelation (key : X → Sets.Places G.sets) (request : X → Request) : IndexedRelation G.Index X Unit Unit := ⟨fun secrets x _ => Sets.Holds G.sets (key x) secrets.1 secrets.2 (request x), fun _ => ()⟩
/-- **The argument**, **the simulator** and **the extractor.** -/
def Crews.argumentOn (crews : G.Crews) := Kits.withBits someTag (G.sets · |>.sealing) P (rootAndSafeguards under) (G.site · |>.budget.links) (testing under.requestVerifier P.request (InItsRoom P)) fun secrets => (crews secrets).2.asAsked.underRule endRule
theorem leaves (formed : G.ring.FormedOnce) : G.addingOnce.Leaves openingAt seatInTurn :=
  have blind : Keyed.Proof.Blind G.addingOnce := fun k m f => Ring.Once.blind formed k.1 k.2.1 m f
  have spare : Bits.Proof.Spare G.addingOnce := fun k m f => Ring.spare k.1 k.2.1 m f
  Bits.Proof.leaves blind spare Bits.Proof.partKept
def opensUnderRoot (formed : G.ring.FormedOnce) (standIn : G.ring.circle.Secrets) : SealedInTurns (G.addingOnce.simulator (G.ring.indexes.simulator (I := G.ring.taggedFace) Function.curry
    fun t => (Ring.programAt t standIn (Ring.ownFiles t standIn)).simulator.extend (Star.same _).remembering)) id :=
  have g (t : G.ring.Tags) : SealedInTurns (Ring.programAt t standIn (Ring.ownFiles t standIn)).simulator id := (Ring.laidAt t standIn _).sealed (Ring.laidAt_starts ..)
  (Sealed.ahead (I := G.ring.taggedFace) fun _ => (g _).kept).recast (R := G.addingOnce) (leaves formed)
def simulatorOn (formed : G.ring.FormedOnce) (standIn : G.ring.circle.Secrets) := Kits.simulator someTag (G.sets · |>.sealing) P (rootAndSafeguards under) (G.site · |>.budget.links) (opensUnderRoot formed standIn)
def weightsUnder (told : Commitment) (log : QueryLog) : Option G.Weights := (under.rows told log).bind fun rows =>
  if found : ∃ weights : G.Weights, ∀ kit, under.Of kit rows (weights.1 kit) then some found.choose else none
/-- The crew holds these secrets, and its tables can prove the request at the key. -/
def Crews.Takes (crews : G.Crews) (secrets : G.Index) (x : X) (_ : Unit) : Prop := let crew := (crews secrets).2; let key := P.key x; let request := P.request x
  secrets = ((crews secrets).1, fun kit => some (crew.secrets.own kit).2) ∧ ((G.sets key.1).setup key.2.1).WellFormed request.prompt request.reply ∧ (crew.rules.routine key.1).troupe.Fits (crew.secrets.own key.1) key.2 [sent request]
def onFirstCopies [Lifetime] (G : Grove) (queries proofs : ℕ) : ℝ≥0∞ := if queries ≤ 2 ^ 64 ∧ ∀ kit, proofs ≤ (G.site kit).budget.batches then G.ring.error + Lifetime.turns / 2 ^ 166 else 1
end Grove

/-! ## Proofs -/

namespace Six
theorem sameVerdict {setup : Setup} {w w' : setup.Weights} (same : setup.layout.branch w.1 = setup.layout.branch w'.1 ∧ setup.layout.at .weight w.1 w.1 = setup.layout.at .weight w'.1 w'.1) : setup.IsVerdict w = setup.IsVerdict w' := by
  unfold PublicFiles.IsVerdict PublicFiles.IsFullVerdict PublicFiles.Safeguard.tensors PublicFiles.Weights.function PublicFiles.Weights.tensors
  rw [same.2]; simp only [Bridge.Layout.at, same.1]
theorem sameHoldsIn {kinds} {rooms : Rooms kinds} {room root} (all : ListsAll (rooms.setup room) root) {rows} {w w' : rooms.Weights} (a : OfTheRoot (rooms.setup room) root rows (w.at room)) (b : OfTheRoot (rooms.setup room) root rows (w'.at room)) (key) :
    rooms.Holds key w = rooms.Holds key w' := by
  have k := sameVerdict (w := w.at key.1) (w' := w'.at key.1) <| (congrArg (fun L : Bridge.Layout => L.branch w.1 = L.branch w'.1 ∧ L.at .weight w.1 w.1 = L.at .weight w'.1 w'.1) ((rooms.alike room).layout.trans (rooms.alike key.1).layout.symm)).mp (Twinned.tensorsOfRoot all a b)
  unfold Rooms.Holds; simp only [k, Rooms.Twinned.sameUnder all a b]
/-- A sound verifier is sound for what is read off its extractor. -/
theorem soundRead {A W W' S} {V : Verifier A} {e : Commitment → QueryLog → Option W} {e' : A → QueryLog → Option S} {H ε} (k : V.Sound e e' H ε) (read : W → Option W') {H'} (gives : ∀ key x s r, H key x s r → ∃ w ∈ read x, H' key w s r) :
    V.Sound (fun c log => (e c log).bind read) e' H' ε := soundSealing k (sealer := .done ()) (n := 0) trivial (fun _ => id) fun _ _ _ _ yes => ⟨yes, fun _ x a s b u => let ⟨w, m, v⟩ := gives _ x s _ u; ⟨w, Option.mem_bind_iff.2 ⟨x, a, m⟩, s, b, v⟩⟩
end Six
namespace Grove.Six
open Final.Six Ring.Proof
variable {G : Grove} {under : Sets.UnderRoot G.sets} {X : Type} {key : X → Sets.Places G.sets} {request : X → Request} {copy : X → ℕ} {crews : G.Crews} {w : G.Weights} (formed : G.ring.FormedOnce) (crew : G.Crew w) (checks : Checks under)
abbrev staffOf (kit) := Rooms.Proof.adopting (crew.rules.routine kit)
theorem even : (crew.asAsked.underRule endRule).Even () (·.1) (·.2.isNone) (G.site · |>.budget) := by
  unfold Crew.asAsked Ring.taggedBesides
  refine Service.EvenFrom.underRule (Service.EvenFrom.recast (I := G.ring.taggedFace.also G.ring.Made) (who := (·.1)) (renews := (·.2.isNone)) (Service.EvenFrom.after (fun _ => Service.EvenFrom.also ?_ _) _) G.addingOnce fun _ ⟨_, m⟩ => by cases m <;> exact ⟨rfl, rfl⟩) _
  exact evenBeside _ _ _ _
theorem inRoom {i : G.Index} {x} (k : (requestRelation key request).rel i x ()) (takes : crews.Takes (.alone key request copy) i x ()) :
    InRoom (.alone (fun _ : Unit => (key x).2) (fun _ => request x) fun _ => 0) (staffOf (crews i).2 (key x).1) ((crews i).2.secrets.own (key x).1) () () := by
  obtain ⟨same, a, b⟩ := takes; obtain ⟨-, s, e, k⟩ := k
  generalize crews i = t at *; subst same; cases e
  exact ⟨t.2.holds _ ▸ k, a, rfl, fitsOwn' _ b⟩
theorem sameRoom {a b : Sets.Places G.sets} (e : (⟨a.1, a.2.1⟩ : Σ kit, (G.sets kit).Room) = ⟨b.1, b.2.1⟩) : Sets.Holds G.sets a = Sets.Holds G.sets b := by obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b; cases e; rfl
include formed checks
theorem sound (twins : under.TwinsFormed) (one : Sets.OneFrame G.sets) : under.requestVerifier.Sound (weightsUnder under) (Sets.safeguardExtractor G.sets) (Sets.Holds G.sets) fun q => (G.last + 1) * withTwinOnce keyedErrorForMany q 1 := by
  refine soundRead (under.soundnessOnRequests formed.1 twins) _ fun ⟨kit, places⟩ y s r ⟨g, m, w, a, v⟩ => ?_
  obtain ⟨all, rfl⟩ := Sets.spread one kit w
  have found : ∃ weights : G.Weights, ∀ kit, under.Of kit y (weights.1 kit) := ⟨all, fun j => (under.oneRoot kit j).carries (under.taken j)
    (((G.sets kit).alike _).reading.trans ((Sets.Proof.reading one.frame one.noCollision kit j).trans ((G.sets j).alike _).reading.symm)) ((all.2 kit).trans (all.2 j).symm) a⟩
  replace v := (congrFun₂ (sameHoldsIn (checks kit).2 a (found.choose_spec kit) places) ..).mp v
  obtain ⟨⟨j, fit⟩, valid⟩ := v.2.1
  exact ⟨_, dif_pos found, Sets.Proof.validAs one rfl (Rooms.Proof.valid (valid j fit)), g, m, v⟩
set_option maxHeartbeats 1600000 in
theorem served [Lifetime] : HoldsInEveryRun (crew.asAsked.underRule endRule) (.all (fun kit move l => move.elim (l = []) ((staffOf crew kit).troupe.Fits (crew.secrets.own kit) · l)) Lifetime.turns (2 ^ 64) (2 ^ 64)) fun h v =>
    ∃ _ : Unit, ((∀ kit π, (checksTwinOnce under (toldOnce v.published.1) (carriedOnce v.published.1 kit, ⟨kit, π⟩)).evaluate h = true) ∧ Ring.OneId (J := G.ring) (v.published.1.1.1, v.published.1.1.2.1)) ∧ ∀ kit, let S := staffOf crew kit; let x := crew.secrets.own kit
      (G.sets kit).outer.Serves (S.troupe.relation x.1) (S.troupe.right x) (fun m => (S.troupe.room m.1).slots) (endRule.on h) (G.site kit).budget (fun _ _ => True)
        (ServiceView.only (I := keyedTurns Unit) { v with published := v.published.1.1.1 } kit) := by
  obtain ⟨k, hands, e⟩ := Ring.Once.filed crew.rules
  let T := adopting crew.rules; let K := G.runBy crew.other; let J := K.ring.taking T; let y : J.circle.Secrets := crew.secrets.taking _; have f : J.Formed := Ring.Once.formed' formed
  have added := Recast.holdsRooted (R := stamping (G := G)) (back := fun m => ⟨m.1, m.2.map fun z => ((G.sets m.1).named z).1⟩) (part := Beside.keyedPart) (same := fun _ => rfl) (note := stampsFor) (first := G.ring.making.asExperimentStep) (limits := Ring.Keyed.tags y (2 ^ 64))
    (admits := (Limits.all (fun kit move l => move.elim (l = []) ((staffOf crew kit).troupe.Fits (crew.secrets.own kit) · l)) Lifetime.turns (2 ^ 64) (2 ^ 64)).admits)
    (by rintro _ _ ⟨i, _ | _⟩ _ a; exacts [a, (Final.Keyed.Proof.fits (f i) (J.staff i) ..).2 a]) (fun _ => rfl) (G := fun made => Ring.Once.TagsAt (J := J) (Ring.tagsOf made)) (by
      rintro made h c p ⟨i, _ | m⟩ _ ⟨⟩
      simp only [stamping, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
      exact Outer.tagged_mode ..)
    fun made => Ring.Once.found (J := J) (Ring.tagsOf made) f k _ (Ring.Once.pass (J := J) (Ring.tagsOf made) hands)
  unfold Crew.asAsked; simp only [(e _ _).1, fun t => (e t (crew.rules.filesAt t)).2]
  refine fun run hash view seen => Compiler.Proof.underRule_of_found (property := fun h (v : ServiceView G.face) => ∀ hash, endRule.on hash = h → ∃ _ : Unit, ((∀ kit π, (checksTwinOnce under (toldOnce v.published.1) (carriedOnce v.published.1 kit, ⟨kit, π⟩)).evaluate hash = true) ∧ Ring.OneId (J := G.ring) (v.published.1.1.1, v.published.1.1.2.1)) ∧
    ∀ kit, let S := staffOf crew kit; let x := crew.secrets.own kit; (G.sets kit).outer.Serves (S.troupe.relation x.1) (S.troupe.right x) (fun m => (S.troupe.room m.1).slots) h (G.site kit).budget (fun _ _ => True)
      (ServiceView.only (I := keyedTurns Unit) { v with published := v.published.1.1.1 } kit)) (fun run h view seen finds hash is => ?_) (fun _ _ _ => id) run hash view seen hash rfl
  obtain ⟨made, m, u, ⟨⟨⟨shows, id, ids⟩, bonds⟩, tags⟩, rfl⟩ := added run h view seen
  subst is
  have own i : made i = (G.sets i).outer.make.evaluate (endRule.on hash) := ((PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m) :) ▸ congrFun (DeterministicOracleAlgorithm.evaluate_each ..) i
  refine ⟨(), ⟨fun kit π => ?_, id, fun i => ⟨(ids i).1, Eq.trans ?_ (ids i).2⟩⟩, fun i => ?_⟩
  · obtain ⟨f, one, zero, yes⟩ := bonds hash rfl (G.twinOf kit)
    obtain ⟨member, root, guard⟩ := G.twins kit
    refine Twinned.twinOnce (G := K) formed T checks (made := made) own (e := G.twinOf kit) rfl member root guard one zero yes ?_ rfl
    simp only [Recast.view, stamping, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
    exact congrArg (fun k => (_, List.map (newly (Prod.snd k)) _)) (Outer.started ..)
  · simp only [Recast.view, stamping, Recast.all, DeterministicOracleAlgorithm.evaluate_each]
    refine List.map_map.trans (List.map_congr_left fun f _ => ?_)
    dsimp only [Function.comp]; unfold newly; split <;> rfl
  intro S x
  erw [Recast.only_view (I := Ride.Linked Unit ℕ) (T := fun i => Option (G.ring.Tagged i)) (R := fun i => (Ring.stampingAt (J := G.ring) made i).withLinks (List ProofFiles)) (part := Beside.keyedPart) (fun _ => funext fun | none | some (.inl _) | some (.inr _) => rfl) _ u.without i]
  let N := Ring.namesAt (J := J) (Ring.tagsOf made) i; let bytes := Ring.bytesAt (J := J) (Ring.tagsOf made) i; let S := J.staff i
  have k := Sealing.serves (T := S.tagged.dressedTypes) (honest := Cards.Rooms.sideUnder S.tagged S.someTagged S.blank N) (later := Cards.Rooms.renewalsUnder S.tagged S.links S.someTagged S.blank N) (x := y.own i)
    (relation := S.troupe.relation (y.own i).1) (right := S.troupe.right (y.own i)) (slots := fun m => (S.troupe.room m.1).slots) (Rooms.Keyed.Proof.linkedUnder bytes S _ _) (Rooms.Keyed.Proof.honestAll bytes (formed.1 i).1 _) (fun _ => ⟨rfl, rfl, rfl⟩) (fun y m => by
      obtain ⟨b, n, c⟩ := List.mem_filterMap.1 m
      split at c <;> cases c
      obtain ⟨⟨_, _⟩, _⟩ := b; cases ‹_ = i›; exact tags _ n) ((shows i).1 finds)
  obtain ⟨one, a, -, b⟩ := Outer.serves (Eq.mpr (congrArg (fun z => let R := G.sets i; R.outer.Bridges (R.sealingUnder (R.stamped R.own z)) (R.outer.stamp z) (endRule.on hash)) (own i)) (Rooms.bridged (formed.1 i) _)) ((shows i).1 finds).choose_spec.2.2.1 (shows i).2 k
  exact ⟨one, a, trivial, b⟩
attribute [local irreducible] HasCompletenessError HasIndexBindingWith PrivacyFor ZeroKnowledgeBy HoldsInEveryRun Rooms.outer in
theorem argues [Lifetime] (twins : under.TwinsFormed) (one : Sets.OneFrame G.sets) (room : G.ring.HasRoom) (serves : ∀ kit, 0 < (G.site kit).budget.batches) {standIn : G.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) :
    let P := Placing.alone key request copy; let ε a b := (G.last + 1) * withTwinOnce keyedErrorForMany (a + b) 1
    let With := IsZKCPArgWhereTaken (requestRelation key request) (crews.Takes P) (crews.argumentOn under P) (bothExtracted (weightsUnder under) (Sets.safeguardExtractor G.sets) fun _ => ()) (simulatorOn under P formed standIn)
    ((copy = fun _ => 0) → With (fun _ _ => True) 0 ε G.onFirstCopies) ∧ With (InTurns (key · |>.1) copy (G.site · |>.budget)) 0 ε (withOpeningsOnCopies G.ring.error G.links) := by
  intro P ε With
  have few : G.links ≤ 2 ^ 16 := (Finset.sum_le_sum fun _ _ => Nat.le_succ _).trans room.few
  have := Lifetime.least; have most := Lifetime.most
  have a : HasCompletenessError ⟨fun i x y => (requestRelation key request).rel i x y ∧ crews.Takes P i x y, fun _ => ()⟩ (crews.argumentOn under P) 0 := by
    refine Kits.complete (Y := fun (_ : Unit) kit => (G.sets kit).outer) (G := fun h _ c => (∀ kit π, (checksTwinOnce under (toldOnce c.2.1) (carriedOnce c.2.1 kit, ⟨kit, π⟩)).evaluate h = true) ∧ Ring.OneId (J := G.ring) (c.2.1.1.1, c.2.1.1.2.1)) (budget := (G.site · |>.budget)) (rule := endRule)
      (slots := fun kit m => ((G.site kit).provider.troupe.room m.1).slots) (relation := fun i kit => (staffOf (crews i).2 kit).troupe.relation ((crews i).2.secrets.own kit).1) (right := fun i kit => (staffOf (crews i).2 kit).troupe.right ((crews i).2.secrets.own kit))
      (admits := fun i kit => (staffOf (crews i).2 kit).troupe.Fits ((crews i).2.secrets.own kit)) (allows := fun kit m => ((G.sets kit).setup m.1).allows) (fun i x _ ok => ?_) (fun h _ c g x π _ e yes => ?_)
      (fun kit => ⟨serves kit, (Finset.single_le_sum (f := fun kit => (G.site kit).budget.links) (fun _ _ => Nat.zero_le _) (Finset.mem_univ kit)).trans_lt (by unfold links at *; omega)⟩) (by omega) fun i _ => served formed (crews i).2 checks
    · have k := inRoom ok.1 ok.2
      have := InRoom.fits (T := fun _ => staffOf (crews i).2 (key x).1) (i := (crews i).2.secrets.own (key x).1) k
      exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2⟩
    exact (Final.Six.runs ..).trans (congrArg _ (Bool.and_eq_true_iff.2 ⟨@decide_eq_true _ (_) (congrArg (fun m : (G.sets (key x).1).Places => (⟨_, m.1⟩ : Σ kit, (G.sets kit).Room)) e),
      (Verifier.underRoot_eq ..).trans (Bool.and_eq_true_iff.2 ⟨g.1 _ π.1, (evaluate_underRule ..).trans ((Outer.verifier_iff ..).2 yes)⟩)⟩))
  have b := binds (R := requestRelation key request) (B := crews.argumentOn under P) (filler := fun _ => ()) (sound formed checks twins one) (InItsRoom P) rfl fun w s x k u e => (congrFun₃ (sameRoom e) ..).mp u
  have d i (E : ViewEnv 256 _ X Unit under.requestVerifier.Proof) (valid : ∀ v x y, E v = some (x, y) → (requestRelation key request).rel i x y ∧ crews.Takes P i x y) {ζ} := let t := (crews i).2
    Kits.hides (blank := someTag) (K := (G.sets · |>.sealing)) (P := P) (D := rootAndSafeguards under) (V := testing under.requestVerifier request (InItsRoom P)) (R := requestRelation key request) (s := fun i => (crews i).2.asAsked.underRule endRule)
      (budget := (G.site · |>.budget)) (i := i) (ζ := ζ) (admits := fun _ kit => (staffOf t kit).troupe.Fits (t.secrets.own kit)) (leak := fun kit => (staffOf t kit).troupe.best.tells (t.secrets.own kit)) (turns := Lifetime.turns) (queries := 2 ^ 64) (parts := 2 ^ 64)
      (fun kit => troupeInOrder (staffOf t kit).troupe.best _) (fun v x y e => (inRoom (valid v x y e).1 (valid v x y e).2).told) (opensUnderRoot formed standIn) (even t) (by omega)
      (((Twinned.hidesOnce formed t.rules room quiet stands).underRule endRule_rare).mono' (Ring.Once.ruled (J := G.ring)))
  refine ⟨fun first => ⟨a, b, fun i E valid k => d i E (fun v x y u => ⟨valid v x y u, (k v x y u).1⟩) (.inl first) fun q N => ?_⟩, a, b, fun i E valid k => d i E (fun v x y u => ⟨valid v x y u, (k v x y u).1⟩) (.inr fun v x y u => (k v x y u).2) fun q N => ?_⟩
  · unfold onFirstCopies; split_ifs with y; swap; · exact .inl rfl
    have := (y.2 0).trans (room.renews 0).2
    exact .inr ⟨⟨by unfold links at *; omega, y.1⟩, .inl y.2, add_le_add le_rfl (price most)⟩
  unfold withOpeningsOnCopies; split_ifs with y; exacts [.inr ⟨y.symm, .inr fun v x y u => (k v x y u).2, add_le_add le_rfl (price most)⟩, .inl rfl]
end Grove.Six

/-! ## The statement -/

/-- **6 for kits under one root**, on first and on renewed copies. A proof names the kit's own commitment to the weights and brings its twin. -/
theorem Grove.isCommitAndProveArgumentOnRequests [Lifetime] {G : Grove} {under : Sets.UnderRoot G.sets} (formed : G.ring.FormedOnce) (checks : Checks under) (twins : under.TwinsFormed) (one : Sets.OneFrame G.sets) (room : G.ring.HasRoom)
    (serves : ∀ kit, 0 < (G.site kit).budget.batches) {standIn : G.ring.circle.Secrets} (quiet : standIn.Quiet) (stands : Ring.Tied standIn) (crews : G.Crews) :
    let With {X : Type} (P : Placing (Sets.Places G.sets) X Unit) := IsZKCPArgWhereTaken (requestRelation P.key P.request) (crews.Takes P) (crews.argumentOn under P)
      (bothExtracted (weightsUnder under) (Sets.safeguardExtractor G.sets) fun _ => ()) (simulatorOn under P formed standIn)
    let error committerQueries proverQueries := (G.last + 1) * withTwinOnce keyedErrorForMany (committerQueries + proverQueries) 1
    With (X := Sets.Places G.sets × Request) (.alone (·.1) (·.2) fun _ => 0) (fun _ _ => True) 0 error G.onFirstCopies ∧
    With (X := (Sets.Places G.sets × Request) × ℕ) (.alone (·.1.1) (·.1.2) (·.2)) (InTurns (·.1.1.1) (·.2) (G.site · |>.budget)) 0 error (withOpeningsOnCopies G.ring.error G.links) :=
  ⟨(Six.argues formed checks twins one room serves quiet stands).1 rfl, (Six.argues formed checks twins one room serves quiet stands).2⟩
/-- **A total room takes each request that it admits.** -/
theorem Grove.Crews.takes_total {G : Grove} (crews : G.Crews) {X} (P : Placing (Sets.Places G.sets) X Unit) {secrets x} (served : secrets = ((crews secrets).1, fun kit => some ((crews secrets).2.secrets.own kit).2)) :
    let key := P.key x; let room := (G.sets key.1).setup key.2.1; let request := P.request x
    ¬((G.runBy (crews secrets).2.other).site key.1).provider.first key.2.1 → room.WellFormed request.prompt request.reply → room.Admitted key.2.2 [sent request] → crews.Takes P secrets x () := fun total fit takes =>
  ⟨served, fit, Final.Six.fitsTotal _ total takes⟩
end KL.Final
