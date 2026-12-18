-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinRoutine.lean: sites that join on the way, with tables that meet the plans at the provider's own secrets alone. After KL/GlueAdopt. -/
import KL.FinalJoinAcross
import KL.FinalOwnRoomsRoutine
noncomputable section
namespace KL
open FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
section
variable {p : ℕ} [Big p]
abbrev Stack.Acts (D : Stack p) (N : ℕ) : Type := (Slot p N → ℕ → Bytes) × (Slot p N → Bytes → Bytes) × (D.Drawn → ℕ → Bytes) × (Bool → Slot p N → D.Drawn → Bytes → Attempts ℕ (Bytes × (ℕ → Bytes)))
def Stack.Link.acts {D : Stack p} (L : D.Link) (N : ℕ) (y : L.Own) : D.Acts N := let A := (L.member y).lode N; (A.word (), A.answer (), A.copy (), (A.tries · ()))
def Stack.Link.acting {D : Stack p} (L : D.Link) (N : ℕ) (z : D.Acts N) : Lode (Slot p N) := { L.lode N with word _ := z.1, answer _ := z.2.1, copy _ := z.2.2.1, tries link _ := z.2.2.2 link }
theorem Stack.Link.acts_eq {D : Stack p} (L : D.Link) (N) {y y' : L.Own} (e : y.2.2 = y'.2.2) (first : y.1.branch y'.2.2 = y'.1.branch y'.2.2 ∧ y.1.once y'.2.2 = y'.1.once y'.2.2) (later : y.2.1.branch y'.2.2 = y'.2.1.branch y'.2.2 ∧ y.2.1.once y'.2.2 = y'.2.1.once y'.2.2) :
    L.acts N y = L.acts N y' := by
  obtain ⟨W, V, w⟩ := y; obtain ⟨W', V', _⟩ := y'; cases e
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun link => ?_)))
  have a H : D.A.attemptOnce H W false w = D.A.attemptOnce H W' false w := by unfold System.attemptOnce; erw [first.1, first.2]
  have b H : (D.A.onto L.Q).attemptOnce H V false w = (D.A.onto L.Q).attemptOnce H V' false w := by unfold System.attemptOnce; erw [later.1, later.2]
  funext t o z c; cases link
  · exact congrArg (fun f : _ → _ → _ → Iop.Prover ℕ _ => (([0, c.toUInt8] : Bytes), Strategy.answer [dom] [0] false ((f (renew t.tape o) c z).dress (D.A.layoutOf false (D.A.offline c).moves) 0 0 0 true))) (a D.H)
  exact congrArg (fun f : _ → _ → _ → Iop.Prover ℕ _ => (([1, c.toUInt8] : Bytes), Strategy.answer [dom] [0] false ((f (renew t.tape o) c z).dress (L.stack.A.layoutOf false (L.stack.A.offline c).moves) 0 0 0 true))) (b L.stack.H)
namespace Troupe
variable {I : Type} (C : Troupe p I)
abbrev Does : Type := (C.Mode → C.S.Reel C.H → Texts → ℕ → Seat) × (C.Mode → C.S.Both C.H → C.S.Reel C.H → Texts → List Bytes → Bytes → Bytes → Bool → Iop.Prover ℕ (System.Outcome p)) × (C.Mode → List Token → List Token → Prop) × (C.Mode → List ClientRequest → List ℕ)
/-- What the provers of batches do at x. -/
def does (W : Spun.Witnesses C.S) (t : List Bytes → C.Mode → C.Secrets → Texts → Leaves (ZMod p)) (v : C.Mode → C.Secrets → Texts → ℕ → ℕ) (x : C.Secrets) : C.Does := let T := C.taking W t v
  (fun m k l slot => let e := T.entry m x k l slot; ⟨e.prompt, e.output, [], e.masks, [], e.replyMask, [], e.verdictMasks, []⟩, (T.real · x), T.relation x.1, T.reports x)
def doing {X D : Type} (mix : X → C.Secrets) (join : D → C.S.Both C.H) (admits : C.Mode → List ClientRequest → Prop) (z : C.Does) : Keys.Desk X D ℕ ℕ := { C.desk mix join id admits C.real with
  seat m _ := z.1 m, attempts m _ d t l s a b second := ([0, second.toUInt8], (z.2.1 m (join d) t l s a.1 b.1 second).dress ((C.room m.1).batchLayout second) 0 0 0 true), relation _ := z.2.2.1, reports _ := z.2.2.2 }
theorem does_eq {W W' t t' v v' x} (load : ∀ s, W'.load s x = W.load s x) (branch : W'.model.branch x.1 = W.model.branch x.1) (tables : ∀ s m, t' s m x = t s m x) (verdict : ∀ m, v' m x = v m x) : C.does W' t' v' x = C.does W t v x := by
  let D := C.taking W t v; let D' := C.taking W' t' v'
  have same s (m : C.Mode) := (Guarded.same (C.plan m.1) (W := (D.crew s x).wit m.1) (W' := (D'.crew s x).wit m.1) (x := W.load s x) branch (funext₂ fun u _ => tables s ⟨m.1, u⟩) (funext₂ fun u _ => verdict ⟨m.1, u⟩)).2 m.2
  refine Prod.ext (funext₂ fun m k => funext₂ fun l slot => ?_) (Prod.ext (funext₂ fun m d => funext₃ fun k l s => ?_) (Prod.ext rfl (funext₂ fun m l => ?_)))
  · have : D'.entry m x k l slot = D.entry m x k l slot := by unfold entry; erw [load]; exact congrFun₃ (same [] m).1 _ _ _
    simp only [does]; erw [this]
  · show D'.real m x d k l s = D.real m x d k l s; unfold real; erw [load]; exact congrFun₃ ((same s m).2 false) _ _ _
  exact congrArg (fun f : Texts → ℕ → ℕ => List.map (f _) _) (verdict m)
theorem best_adopt (x W W₀ t v s m) : (C.taking (W.adopt W₀ x) t v).best.tables s m x = (C.taking W t v).best.tables s m x :=
  have load s : (W.adopt W₀ x).load s x = W.load s x := by rw [Spun.adopt_load, if_pos rfl]
  funext fun q => congrArg (prefer · (t · m x q) s) (funext fun ω => forall_congr fun l => congrArg (_ → ·) (congrFun₂ (met_eq load (if_pos rfl) fun s _ _ _ => ω s) m l))
end Troupe
namespace Camp
variable {B : Camp p} (a : B.Admits)
def doing (u : B.model.Acts B.size) (v : ∀ g, (B.guard g).Acts B.size) (z : ∀ i, (B.C i).Does) : Yard ℕ ℕ (Slot p B.size) :=
  ⟨B.Site, B.Guard, B.link.acting B.size u, fun g => (B.relink g).acting B.size (v g), B.ward, fun i => (B.C i).doing (B.mix i) (B.join i) (a i) (z i), fun i => (B.C i).S.index.pieces, B.budget, B.firsts, B.links, B.masters, B.copies, some, guardWord, B.trees, 2 ^ 35⟩
variable (B) in
abbrev face : Interface := { Ride.Linked Unit ℕ with Mode := (Σ i, Option (B.C i).Mode) ⊕ B.Site, Published := Unit, BatchFile := (Ride.Linked Unit ℕ).BatchFile ⊕ Option (Commitment × List ProofFiles) }
def done (y : B.model.Root × ∀ g, (B.guard g).Root) (u : B.model.Acts B.size) (v : ∀ g, (B.guard g).Acts B.size) (z : ∀ i, (B.C i).Does) : Service B.face := (doing a u v z).service y
theorem byActs (O : B.Other) (x y) : @Eq (Service B.face) (((taking O).real a).service x) <| done a y (B.link.acts B.size (O.first.1, O.first.2, O.root x.1)) (fun g => (B.relink g).acts B.size ((O.ward g).1, (O.ward g).2, O.safe g (x.2 g)))
    fun i => (B.C i).does (O.W i) (O.tables i) (O.verdict i) (O.mix i (x.1, x.2 _)) := by
  delta done; delta Yard.service Yard.Ground.turn Yard.Ground.turn.match_1 Yard.Ground.turn.match_3 Yard.Ground.turn.match_6 Yard.Ground.turn._sparseCasesOn_3; rfl
theorem sameActs (O O' : B.Other) (x x') (u : B.link.acts B.size (O.first.1, O.first.2, O.root x.1) = B.link.acts B.size (O'.first.1, O'.first.2, O'.root x'.1))
    (v : ∀ g, (B.relink g).acts B.size ((O.ward g).1, (O.ward g).2, O.safe g (x.2 g)) = (B.relink g).acts B.size ((O'.ward g).1, (O'.ward g).2, O'.safe g (x'.2 g)))
    (z : ∀ i, (B.C i).does (O.W i) (O.tables i) (O.verdict i) (O.mix i (x.1, x.2 _)) = (B.C i).does (O'.W i) (O'.tables i) (O'.verdict i) (O'.mix i (x'.1, x'.2 _))) : @Eq (Service B.face) (((taking O).real a).service x) (((taking O').real a).service x') :=
  let y := (B.model.blank, fun g => (B.guard g).blank); (byActs a O x y).trans ((congr (congr (congrArg (done a y) u) (funext v)) (funext z)).trans (byActs a O' x' y).symm)
end Camp
end
namespace Final.Joining
open KL.Klv KL.Bridge KL.Ends KL.Paths
variable {J : Joining} (x : J.Secrets)
/-- **Routines**: each site's tables meet its plans at its own secrets. -/
abbrev Routines : Type := ∀ i, Rooms.Routine (J.site i).provider.toStaff (x.at i).2 (x.at i).1
namespace Routines
variable {x} (routines : Routines x)
def Fit : Prop := ∀ i, (J.site i).provider.PicksBy (routines i)
abbrev troupe (tag : Bytes) (i : J.Name × Bytes) := (routines i.1).tagged.best.named ((J.sets i.1).namesTagged (bytes i.1 tag i.2))
def other (tag : Bytes) : (campAt x tag).Other := let C := routines.troupe tag; let K (g : J.Ward × Bytes) := C (J.keeper g.1, g.2); let F := C (J.first, [])
  ⟨fun i => (C i).W, fun i => (C i).tables, fun i => (C i).verdict, Unit, fun _ => Unit, fun _ => x.1.1 J.first, fun g _ => ((K g).W.load [] (x.at _)).2, ((), fun _ => ()),
    (F.W.model, (F.W.atLink F.S).model), fun g => ((K g).W.safe [], ((K g).W.atLink (K g).S).safe []), fun i _ => x.at i.1⟩
def provers (tag : Bytes) : Service J.taggedFace := ((Camp.taking (routines.other tag)).real fun _ _ _ => True).service ((), fun _ => ())
def unruled : Service J.interface := routed (I := J.interfaceAsRun) (route x) (Service.grading (I := J.interfaceAsRun)
  (Service.fronted J.front (.after J.making.asExperimentStep fun model => routines.provers (J.indexes.tags model ())) :) (scores x))
/-- **The service with routines.** -/
def service : Service J.interface := routines.unruled.underRule endRule
end Routines
namespace Proof
variable {others : J.Others} {x : (J.runBy others).Secrets} (routines : Routines x) (fit : routines.Fit)
def adopting : J.Others := fun i => ⟨((J.runBy others).site i).provider.taking ⟨((Rooms.Proof.adopting (routines i)).tables, (routines i).fill), (Rooms.Proof.adopting (routines i)).meets, fun w s a l h => by
    have := Rooms.Proof.fits_adopting (routines i) (w, s); by_cases e : (w, s) = ((x.at i).1, (x.at i).2) <;> [erw [if_pos e] at this; erw [if_neg e] at this]
    · cases e; exact (fit i a l h).imp_right (congrFun₂ this ..).mpr
    · exact (((J.runBy others).site i).provider.picks w s a l h).2.imp_right (congrFun₂ this ..).mpr⟩, rfl, rfl⟩
def based (tag : Bytes) : (campAt (J := J) x tag).Other := let O := routines.other tag; ⟨O.W, O.tables, O.verdict, O.Root, O.Safe, O.root, O.safe, O.blank, O.first, O.ward, O.mix⟩
set_option maxHeartbeats 400000 in
theorem provers_taking (o : J.Others) (z : J.Secrets) (y : (J.runBy o).Secrets) (tag) : provers (J := J.runBy o) y tag = ((Camp.taking (other o z y tag)).real fun _ _ _ => True).service (y.1, fun g => y.2 g.1) := by delta provers; delta other; rfl
set_option maxHeartbeats 400000 in
theorem sameProvers (formed : J.Formed) (tag) : routines.provers tag = provers (J := J.runBy (adopting routines fit)) x tag := by
  let O := based routines tag; let O' := other (adopting routines fit) x x tag; let y : O'.Root × ∀ g, O'.Safe g := (x.1, fun g => x.2 g.1)
  have a : routines.provers tag = ((Camp.taking O).real fun _ _ _ => True).service ((), fun _ => ()) := by unfold Routines.provers; rfl
  have b : provers (J := J.runBy (adopting routines fit)) x tag = ((Camp.taking O').real fun _ _ _ => True).service y := provers_taking (adopting routines fit) x x tag
  suffices k : @Eq (Service (campAt (J := J) x tag).face) (((Camp.taking O).real fun _ _ _ => True).service ((), fun _ => ())) (((Camp.taking O').real fun _ _ _ => True).service y) from a.trans (k.trans b.symm)
  clear a b
  have load i s : (O'.W i).load s (x.at i.1) = (O.W i).load s (x.at i.1) := Prod.ext rfl (Subtype.ext (Spun.load_same (S := ((campAt (J := J) x tag).C i).S) (S' := ((campAt (J := J) x tag).C i).S) (formed i.1).2.2.1 (formed i.1).2.2.1 rfl s s))
  have branch i : (O'.W i).model.branch (x.at i.1).1 = (O.W i).model.branch (x.at i.1).1 := if_pos rfl
  have kept g i (e : J.ward i = g) : (x.2 g).1 i e = (x.at i).2 := by subst e; rfl
  refine Camp.sameActs _ O O' _ y (Stack.Link.acts_eq _ _ rfl ⟨Eq.symm (if_pos rfl), Eq.symm (if_pos rfl)⟩ ⟨Eq.symm (if_pos rfl), Eq.symm (if_pos rfl)⟩) (fun g => ?_) fun i => Eq.symm ?_
  · have e : O'.safe g (y.2 g) = O.safe g () := let S := ((campAt (J := J) x tag).C (J.keeper g.1, g.2)).S; Subtype.ext (Spun.load_same (S := S) (S' := S) (formed _).2.2.1 (formed _).2.2.1 (congrArg Subtype.val (kept g.1 _ (J.keeps _))) [] [])
    exact Stack.Link.acts_eq _ _ e.symm ⟨Eq.symm (if_pos e), Eq.symm (if_pos e)⟩ ⟨Eq.symm (if_pos e), Eq.symm (if_pos e)⟩
  refine (campAt (J := J) x tag).C i |>.does_eq (load i) (branch i) (fun s m => ?_) fun _ => rfl
  let S := staff (J := J.runBy others) i.1
  exact S.tagged.best_adopt (x.at i.1) (routines i.1).tables S.tables (fun s m => (routines i.1).fill s ⟨m.1, m.2.1⟩) S.tagged.verdict s m
/-- **A service with routines is that of providers with total tables**, with the same leak and the same claims. -/
theorem adopted (formed : J.Formed) : let K := J.runBy (adopting routines fit)
    routines.unruled = unruled (J := K) x ∧ leak (J := K) x = leak x ∧ Served (J := K) x = Served x := by
  intro K
  have a : K.front = (J.runBy others).front := by delta front front.match_1 front.match_3; rfl
  have b : route (J := K) x = route x := funext fun | .inl _ | .inr _ => rfl
  have c : @joined K = @joined (J.runBy others) := by delta joined joined.match_1; rfl
  have d : @ownTurn K = @ownTurn (J.runBy others) := by funext i b; obtain ⟨⟨_, _⟩ | _, _ | _, _⟩ := b <;> rfl
  refine ⟨?_, funext fun | ⟨.inl _, _⟩ | ⟨.inr _, _⟩ => rfl, ?_⟩
  · unfold Routines.unruled unruled; simp only [sameProvers routines fit formed]; erw [a, b]; rfl
  unfold Served own ownTurns; erw [c, d]; rfl
end Proof
end Final.Joining
end KL
