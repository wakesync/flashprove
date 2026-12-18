-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FinalOnceBench
import Proofs.Own.Total
import Proofs.Sites.Asks
import Proofs.Sites.Below
import Proofs.Sites.Room
import Proofs.Sites.Runs
import Proofs.Sites.Staff

open scoped Proofs.Conditions

/-! Sites with shared commitments are a fleet of the implementation. -/

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Classical ENNReal
namespace Proofs.Sites
open Statements Proofs.Prover Proofs.Iop HashCore.F128
open Proofs.Witnesses (src)
open FlashProve.Compiler (Kits.outset Kits.master endRule)

variable (J : CoServices)

abbrev inner (secrets : J.Secrets) (c : Fin (J.last + 1)) : Service (jointInterface J.iop) :=
  Service.together (J.each secrets c) (J.draw >>= fun shared => inOrder (J.start secrets c shared))

def size : ℕ := Finset.univ.sup fun i => max ((J.member i).offline false).cells ((J.member i).offline true).cells

@[irreducible] def owner (k : Fin J.commitments) : Fin J.count × Bool := ((J.named k).choose, (J.named k).choose_spec.choose)

theorem owns (k) : J.commitmentOf (owner J k).1 (owner J k).2 = k := by unfold owner; exact (J.named k).choose_spec.choose_spec

theorem owner_side (i g) : (owner J (J.commitmentOf i g)).2 = g := (J.alike _ _ _ _ (owns J _)).1

theorem owner_shares (i g) : J.commitmentOf i g = J.commitmentOf (owner J (J.commitmentOf i g)).1 g :=
  ((congrArg (J.commitmentOf _) (owner_side J i g)).symm.trans (owns J _)).symm

theorem Staffed.stamp {S T} (s : Staffed S T) (g) : s.staff.tagged.best.stamp g =
    let f := (S.form g).1; ⟨f.1.n, f.1.len, f.2.1, f.2.2.1, f.2.2.2, KL.clip [2 ^ 35 - 1] fun l => KL.Word.point (l.headD 0), f.1.skip⟩ := by
  cases g <;> rfl

abbrev Staffed.seat {S T} (s : Staffed S T) : KL.Final.Seat := .kit (srcSite S s.staff)

def Staffed.tables {S T} (s : Staffed S T) : (srcSite S s.staff).member.Tables := ⟨(s.staff.tables, s.staff.fill), s.staff.meets, fun _ _ _ _ _ => .inl rfl⟩

theorem symbols_eq (S : CoService) (g) : (S.verifierDescription.format g).symbols = (S.form g).1.1.n := by cases g <;> rfl

variable {J} {c : Fin (J.last + 1)} (s : ∀ i, Staffed (J.member i) (J.tables c i))

@[reducible] def fleet : KL.Fleet p128 := ⟨J.count, J.commitments, size J, _, fun i => (s i).staff.tagged.best, fun i => (s i).staff.links,
  fun i room => ((s i).staff.plans room).links ((J.member i).verifierDescription.rooms.files room).schedules.pair, fun i => (s i).staff.someTagged,
  fun i => srcBudget (J.member i).bound, J.commitmentOf, owner J⟩

theorem ready : (fleet s).Ready := ⟨fun i => KL.Final.Seat.steadyTagged (s := (s i).seat) (s i).tables (J.member i).verifierDescription.roomsFormed, owns J, fun i g =>
  have e := (J.alike _ _ _ _ (owner_shares J i g)).2
  ⟨owner_side J i g, ((s i).stamp g).trans (Eq.trans (by rw [e]) ((s _).stamp g).symm), by
    rintro rfl; exact (congrArg KL.Index.pieces (onWord_eq (congrArg (·.2) e)) :)⟩⟩

theorem tied (secrets : J.Secrets) : (fleet s).Tied fun i => src (secrets.own i) := fun i g string =>
  ((s i).rows _ g string).trans ((congrFun (secrets.tied c _ _ g (owner_shares J i g)) string).trans ((s _).rows _ g string).symm)

/-- The shared randomness is the implementation's masters. -/
theorem draws (blank h h') : Coupled (fun shared ν => ∀ i g, Shares ((J.member i).verifierDescription.format g).symbols (shared (J.commitmentOf i g)) (ν (J.commitmentOf i g)))
    (J.draw.run h) (((fleet s).sites blank).masters.run h') := by
  rw [KL.Fleet.masters_eq _ (ready s)]
  have n i g : ((s i).staff.tagged.best.stamp g).n = ((J.member i).verifierDescription.format g).symbols := by rw [(s i).stamp, symbols_eq]
  refine (inOrder_coupled fun k => shared_coupled ((n (owner J k).1 (owner J k).2).trans_le (symbols_le _ _)) (size J) h h').mono fun _ _ _ _ k i g => ?_
  have := k (J.commitmentOf i g)
  rwa [n, owner_side, symbols_eq, ← (J.alike _ _ _ _ (owner_shares J i g)).2, ← symbols_eq] at this

omit s in
theorem starts_named {I : Type} {C : KL.Troupe p128 I} (y : KL.Names C.Mode) {x : (C.named y).Secrets} {P : HolographicProtocol} {HP : HonestProvers P} {secrets L first blank trees b h N write}
    {ν : Bool → FlashProve.Compiler.Kits.Master (KL.Slot p128 N)} {X : HP.Tape × Salts → C.S.Both C.H × Salts → Prop} : let A := (C.named y).node L first blank trees b
    Coupled (fun a (r : C.S.Both C.H × Salts) => X (write a) (C.written N ν r)) (salted HP.sampleTape 32 h) (A.honest.sample.run (ruledHash h)) →
    Coupled (fun a b => ∃ u r, X u r ∧ a = started HP secrets h u ∧ b = srcStarted A x (ruledHash h) r)
      ((HP.startWith secrets write).run h) ((Kits.outset A x ((C.named y).written N ν)).run (ruledHash h)) := fun k =>
  byKernel% (startWith_coupled (H := HP) (A := (C.named y).node L first blank trees b) (X := X) (f := write) (write := (C.named y).written N ν) (h := h) (secrets := secrets) (x := x) (byKernel% k))

/-- One site starts as its node does, for any size of the masters' tails. -/
theorem Staffed.starts {S T} (s : Staffed S T) (classes secrets) (v : Under.Variant S.verifierDescription) (blank b h) {N shared} {ν : Bool → FlashProve.Compiler.Kits.Master (KL.Slot p128 N)}
    (k : ∀ g, Shares (S.verifierDescription.format g).symbols (shared g) (ν g)) :
    let A := staffNode s.staff blank (srcBudget S.bound) b; let H := v.provers (proversOf S T classes)
    Coupled (fun a y => ∃ d, ∃ r : s.staff.troupe.S.Both s.staff.troupe.H × Salts, Drawn d r ∧ a = started H secrets h d ∧ y = srcStarted A (src secrets) (ruledHash h) r)
      ((H.startWith secrets (withShared S.offline S.verifierDescription.format shared)).run h)
      ((Kits.outset A (src secrets) ((s.staff.tagged.best.named (S.verifierDescription.rooms.namesTagged b)).written N ν)).run (ruledHash h)) :=
  starts_named (C := s.staff.tagged.best) (HP := v.provers (proversOf S T classes)) _ (X := fun d r => Drawn d r)
    ((s.drawn classes blank b h).mono fun _ _ _ _ d => d.written (sized S s.of.plans) k)

omit s in
variable (J) in
/-- Frames for all sites. Sites that share a commitment have one frame for it. -/
structure Frames where
  own : ∀ i, Under.Variant (J.member i).verifierDescription
  same : ∀ i j g, J.commitmentOf i g = J.commitmentOf j g → (bif g then (own i).b.safeguardFrame else (own i).b.frame) = bif g then (own j).b.safeguardFrame else (own j).b.frame

variable (v : Frames J)

omit s v in
abbrev Frames.Made (_ : Frames J) : Type := Fin J.count → KL.Stamps
omit s in
abbrev Frames.bytes (made : v.Made) (i) := (J.member i).verifierDescription.rooms.stamped (v.own i).b (made i)
omit s in
/-- The indexers of all commit proofs. -/
def Frames.making : VerifiableInference.DeterministicOracleAlgorithm v.Made := .each fun i => ((J.member i).verifierDescription.rooms.outerUnder (v.own i).b).make
omit s in
theorem Frames.making_eq (h) : v.making.evaluate (ruledHash h) = fun i => (v.own i).made h := VerifiableInference.DeterministicOracleAlgorithm.evaluate_each ..

abbrev namesAt (made : v.Made) (i : Fin J.count) : KL.Names ((fleet s).C i).Mode := (J.member i).verifierDescription.rooms.namesTagged (v.bytes made i)

theorem framed (made) : (fleet s).Framed (namesAt s v made) := fun i g => by
  have := v.same _ _ g (owner_shares J i g)
  cases g <;> exact this

abbrev fleetAt (made : v.Made) : KL.Fleet p128 := (fleet s).named (namesAt s v made)

section
omit s
variable (secrets : J.Secrets) (c)
abbrev proversBy (i) := (v.own i).provers (J.provers secrets c i)
abbrev startBy (shared : Fin J.commitments → RandomTape × Salts) (i) :=
  (proversBy c v secrets i).startWith (secrets.own i) (withShared (J.member i).offline (J.member i).verifierDescription.format (shared ∘ J.commitmentOf i))
abbrev eachBy (i) := (proversBy c v secrets i).renewingService (J.member i).bound (secrets.own i)
abbrev innerBy : Service (jointInterface J.iop) :=
  Service.together (P := fun i => (v.own i).iop) (eachBy c v secrets) (J.draw >>= fun shared => inOrder (startBy c v secrets shared))
end

omit s v in
theorem begun_of {P : HolographicProtocol} {H : HonestProvers P} {secrets} {A : FlashProve.Compiler.Star.Node ℕ} {M μ Good x Y} {D : @Adder P A M μ Y} {h u w}
    {X : H.Tape × Salts → A.T.Randomness → Prop} (k : Coupled (fun a b => ∃ d r, X d r ∧ a = started H secrets h d ∧ b = srcStarted A x (ruledHash h) r) u w)
    (m : ∀ d r, X d r → Matched H secrets Good x D h d r) : Coupled (Begun H secrets Good x D h) u w :=
  k.mono <| by
    rintro _ - _ - ⟨d, r, drawn, rfl, rfl⟩
    exact (m d r drawn).begun

omit s v in
theorem Staffed.begun {S T} (s : Staffed S T) (classes secrets) (v : Under.Variant S.verifierDescription) (blank h) {N shared} {ν : Bool → FlashProve.Compiler.Kits.Master (KL.Slot p128 N)}
    (k : ∀ g, Shares (S.verifierDescription.format g).symbols (shared g) (ν g)) : type_of% (begun_of (A := staffNode s.staff blank (srcBudget S.bound) (v.bytes h)) (x := src secrets) (h := h)
      (X := fun d (r : s.staff.troupe.S.Both s.staff.troupe.H × Salts) => Drawn d r) (byKernel% (s.starts classes secrets v blank (v.bytes h) h k)) (H := v.provers (proversOf S T classes)) (secrets := secrets)
      (u := ((v.provers (proversOf S T classes)).startWith secrets (withShared S.offline S.verifierDescription.format shared)).run h)
      (w := (Kits.outset (staffNode s.staff blank (srcBudget S.bound) (v.bytes h)) (src secrets) ((s.staff.tagged.best.named (S.verifierDescription.rooms.namesTagged (v.bytes h))).written N ν)).run (ruledHash h))
      fun _ _ d => s.matched classes secrets v blank h d) :=
  begun_of (X := fun d (r : s.staff.troupe.S.Both s.staff.troupe.H × Salts) => Drawn d r) (byKernel% (s.starts classes secrets v blank (v.bytes h) h k)) fun _ _ d => s.matched classes secrets v blank h d

omit s v in
abbrev ownOf (secrets : J.Secrets) (i) := @src _ _ (J.member i).faithful (secrets.own i)

/-- The sites' secrets, for the fleet under these names. -/
def heldAt (made : v.Made) (secrets : J.Secrets) : (fleetAt s v made).Secrets := fun i => ownOf secrets i

abbrev nodeAt (secrets : J.Secrets) (made : v.Made) (i) := staffNode (s i).staff (ownOf secrets i) (srcBudget (J.member i).bound) (v.bytes made i)

abbrev adderAt (secrets : J.Secrets) (made : v.Made) (i) := roomsAdder (v.own i) (A := nodeAt s v secrets made i) (J.member i).verifierDescription.rooms.named (v.bytes made i) (made i)

def outsetAt (secrets : J.Secrets) (made : v.Made) (i) (ν : Fin J.commitments → FlashProve.Compiler.Kits.Master (KL.Slot p128 (size J))) :
    VerifiableInference.RandomizedOracleAlgorithm (Commitment × List SrcFiles × ((nodeAt s v secrets made i).service (ownOf secrets i)).State) :=
  Kits.outset (nodeAt s v secrets made i) (ownOf secrets i) (((s i).staff.tagged.best.named ((J.member i).verifierDescription.rooms.namesTagged (v.bytes made i))).written (size J) (ν ∘ J.commitmentOf i))

def mastersAt (secrets : J.Secrets) : VerifiableInference.RandomizedOracleAlgorithm (Fin J.commitments → FlashProve.Compiler.Kits.Master (KL.Slot p128 (size J))) :=
  ((fleet s).sites fun i => ownOf secrets i).masters

theorem masters_at (secrets : J.Secrets) (made) : ((fleetAt s v made).sites (heldAt s v made secrets)).masters = mastersAt s secrets :=
  KL.Fleet.masters_named (F := fleet s) (ready s) (framed s v made) _

set_option maxHeartbeats 1000000 in
theorem starts (secrets : J.Secrets) (h) : let made i := (v.own i).made h
    Coupled (fun shared ν => ∀ i, Coupled (Begun (A := nodeAt s v secrets made i) (proversBy c v secrets i) (secrets.own i) ((J.member i).proverDescription.Fits (secrets.own i)) (ownOf secrets i) (adderAt s v secrets made i) h)
      ((startBy c v secrets shared i).run h) ((outsetAt s v secrets made i ν).run (ruledHash h))) (J.draw.run h) ((mastersAt s secrets).run (ruledHash h)) :=
  (draws s (fun i => ownOf secrets i) h (ruledHash h)).mono fun _ _ _ _ k i => byKernel% ((s i).begun (secrets.scoresToTry i) (secrets.own i) (v.own i) (ownOf secrets i) h (k i))

theorem begins (secrets : J.Secrets) (made h) : ∀ ν ∈ ((mastersAt s secrets).run h).support, ∀ y : ∀ i, _, (∀ i, y i ∈ ((outsetAt s v secrets made i ν).run h).support) →
    ∃ id : Fin J.commitments → Commitment, ∀ i, (y i).1 = id (J.commitmentOf i false) ∧ (y i).2.1.map (·.safeguardCommitment) = [id (J.commitmentOf i true)] := by
  have k := KL.Fleet.begins (F := fleetAt s v made) (heldAt s v made secrets) ((ready s).named (framed s v made)) (x := heldAt s v made secrets)
    (byKernel% (KL.Fleet.Tied.named (y := namesAt s v made) (tied s secrets))) h
  dsimp only at k
  rw [masters_at] at k
  exact fun ν m y my => byKernel% (k ν m y (byKernel% my)).2

omit s

def staffs [J.Total] (secrets : J.Secrets) (c i) : Staffed (J.member i) (J.tables c i) := (staffed _ _ (J.areWitnesses c i) ⟨(secrets.own i).1⟩).some

omit v in
theorem startWith_usual {P : HolographicProtocol} (H : HonestProvers P) (secrets budget) {f h y} (keeps : ∀ a ∈ (salted H.sampleTape 32 h).support, f a ∈ (salted H.sampleTape 32 h).support)
    (m : y ∈ ((H.startWith secrets f).run h).support) : y ∈ ((H.renewingService budget secrets).start.run h).support := by
  rw [run_startWith] at m
  obtain ⟨a, ma, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  rw [run_renewing_start]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, keeps a ma, rfl⟩

set_option maxHeartbeats 1000000 in
theorem serves_by [J.Total] (secrets c t asks) : HoldsInEveryRun (innerBy c v secrets) { J.limits secrets t with asks } fun h u =>
    (∀ i, (proversBy 0 v secrets i).ServesTurns (J.member i).bound (secrets.own i) h (ServiceView.partBelow (P := fun i => (v.own i).iop) u i)) ∧ ∃ C : Fin J.commitments → Commitment, ∀ i,
      (u.published i).1 = C (J.commitmentOf i false) ∧ (u.published i).2.safeguardCommitment = C (J.commitmentOf i true) := by
  let s := staffs secrets c
  have split {h y} (m : y ∈ ((J.draw >>= fun shared => inOrder (startBy c v secrets shared)).run h).support) :
      ∃ shared ∈ (J.draw.run h).support, ∀ i, y i ∈ ((startBy c v secrets shared i).run h).support := by
    rw [RandomizedAlgorithm.run_bind] at m
    obtain ⟨shared, a, b⟩ := (PMF.mem_support_bind_iff ..).1 m
    exact ⟨shared, a, mem_inOrder b⟩
  intro run h u m
  obtain ⟨each, y, my, e⟩ := holds_together (eachBy c v secrets) _ (limits := { J.limits secrets t with asks })
    (fun i => (s i).serves (secrets.scoresToTry i) (secrets.own i) (v.own i) (J.member i).bound fun _ _ => id)
    (fun h y m i => by
      obtain ⟨shared, a, b⟩ := split m
      exact startWith_usual (proversBy c v secrets i) _ _
        (fun _ md => withShared_mem (plan := (J.member i).offline) _ (fun g => mem_inOrder a (J.commitmentOf i g)) md) (b i)) run h u m
  obtain ⟨shared, a, b⟩ := split my
  refine ⟨fun i => (congrFun₃ (congrFun (Keys.same_classes (H := proversBy c v secrets i) (H' := proversBy 0 v secrets i) rfl).2.2.1 _) ..).mp (each i), ?_⟩
  obtain ⟨ν, mν, k⟩ := (starts s v secrets h).left a
  choose z mz begun using fun i => (k i).left (b i)
  obtain ⟨C, same⟩ := begins s v secrets (fun i => (v.own i).made h) (ruledHash h) ν mν z mz
  rw [show u.published = _ from e]
  exact ⟨C, fun i => ⟨(begun i).commitment.trans (same i).1, List.singleton_injective ((begun i).guard.symm.trans (same i).2)⟩⟩

omit v
variable (J) in
/-- The sites' own frames. -/
def Frames.plain : Frames J := ⟨fun _ => .own _, fun i j g e => by
  have := (J.alike _ _ _ _ e).2
  cases g <;> exact congrArg (·.1.2.2.2) this⟩

theorem same_provers (secrets : J.Secrets) (c i) : (J.provers secrets c i).ServesTurns = (J.provers secrets 0 i).ServesTurns ∧
    (J.provers secrets c i).renewingLeak = (J.provers secrets 0 i).renewingLeak :=
  have k := Keys.same_classes (H := J.provers secrets c i) (H' := J.provers secrets 0 i) rfl
  ⟨k.2.2.1, k.2.2.2.2.2⟩

variable (J) in
theorem inner_serves [J.Total] (t asks secrets c) : HoldsInEveryRun (inner J secrets c) { J.limits secrets t with asks } (J.ServesBelow secrets) :=
  byKernel% (serves_by (.plain J) secrets c t asks)

/-- The implementation's condition on tails. -/
theorem tails (fit : J.Fit) (k) : ∑ i, ∑ g with J.commitmentOf i g = k, opens (J.member i) g + 2 ≤
    let f := ((J.member (owner J k).1).form (owner J k).2).1; f.1.reach f.2.2.1 := by
  have := ((fit.2 (owner J k).1).2 (owner J k).2).2
  rw [owns] at this
  refine le_trans (Nat.add_le_add_right (le_of_eq ?_) 2) this
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_eq_single (owner J k).2 (fun g _ ne => if_neg fun e => ne (J.alike _ _ _ _ (e.trans (owns J k).symm)).1) (by simp)

open KL KL.Final KL.Klv KL.Bridge KL.Cards in
theorem idle {f : KL.Final.PublicFiles} (m : f.Places) : f.Admitted m [] := by
  obtain ⟨_, _, _ | _⟩ := f <;> refine ⟨Nat.zero_le _, ?_⟩; exact nofun
  unfold KL.Says.Further.placed roomy; split; exacts [⟨Nat.zero_le _, nofun⟩, fun _ => nofun]

attribute [local irreducible] RandomizedAlgorithm.QueryBound drawSalts withWorkFallback in
theorem inner_asks (fit : J.Fit) (secrets c) : Keys.Asks (inner J secrets c) (2 ^ 70) (5 * 2 ^ 53) :=
  asks_together (Z := J.each secrets c) (a' := 2 ^ 50) (Keys.bound_after (bound_draw J) fun shared => Keys.bound_mono
    (bound_inOrder (f := J.start secrets c shared) fun i => bound_startWith (cheap J secrets c i) (secrets.own i) _)
    ((Nat.mul_le_mul_right _ (count_le fit)).trans (by norm_num))) fun i => (cheap J secrets c i).renewing (J.member i).renews.1 (J.member i).bound (secrets.own i)

end Proofs.Sites
