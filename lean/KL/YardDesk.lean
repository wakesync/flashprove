-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardDesk.lean: the batches of all sites, seen from the weights or from one safeguard, with the other word and the string in the mode. -/
import KL.YardAhead
import KL.KeysFirm
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function
variable {V Report Tail : Type}
namespace Keys.Desk
variable {X D : Type}
/-- The mode holds the string. -/
def strung (B : Desk X D V Report) (n : ℕ) : Desk X D V Report where
  Mode := B.Mode × {s // Coins n s}
  Tape m := B.Tape m.1
  Q m := B.Q m.1
  rounds _ _ _ _ _ := .reject
  tape m := B.tape m.1
  seat m := B.seat m.1
  attempts m x d t l _ := B.attempts m.1 x d t l m.2.1
  slot m := B.slot m.1
  relation x m := B.relation x m.1
  reports x m := B.reports x m.1
  masks m := B.masks m.1
  verdictMasks m := B.verdictMasks m.1
  admits m := B.admits m.1
def Before.loose {B : Desk X D V Report} {n} (v : (B.strung n).Before) : B.Before := ⟨v.x, v.d, v.batch.mode.2.1, v.a, v.b, ⟨v.batch.mode.1, v.batch.members⟩⟩
def Good.strung {B : Desk X D V Report} {verdictOf copies Runs opens abort guess sizes trees leaves asks} (good : B.Good verdictOf copies Runs opens abort guess sizes trees leaves asks) {n Runs'} (runs : ∀ v, Runs' v → Runs v.loose) :
    (B.strung n).Good verdictOf copies Runs' opens abort guess sizes trees leaves asks :=
  ⟨fun m _ => good.places m.1 m.2.1, fun m _ => good.online m.1 m.2.1, fun m _ => good.few m.1 _, fun v τ r => good.hides v.loose τ (runs v r), fun v r => good.drops v.loose (runs v r), fun m => good.quiet m.1, fun m => good.plain m.1,
    fun v => good.small v.loose, fun m => (good.sends m.1).imp fun _ => .imp_right fun k _ _ _ _ _ => k _ _ _ _ _, fun m _ _ _ _ _ => good.turn m.1 _ _ _ _ _, good.quick⟩
end Keys.Desk
theorem Lode.Good.copies {A : Lode Tail} {trees leaves room abort once moves} (good : A.Good trees leaves room abort once moves) (link name) {B : Desk _ _ V Report} {vo pieces} :
    (lone (A.store link) name B vo pieces trees leaves).copies 0 = (lone (A.store false) name B vo pieces trees leaves).copies 0 := funext₂ fun x d => by
  simp only [Keys.copies, Store.copy, (good.copied _).1.1, (good.copied _).2]
namespace Yard
variable {Y : Yard V Report Tail} (x : Y.Secrets)
/-- All batches, seen from the weights. -/
abbrev modelDesk : Desk (Y.model.Root × Unit) (Y.model.Drawn × Unit) V Report := Desk.all fun i => ((Y.keys i).deskAt (Y.at' x i)).strung (Y.pieces i).length
variable (Y) in
/-- The batches of the sites of one safeguard, seen from it, at blank weights. -/
abbrev guardDesk (g : Y.Guard) : Desk ((Y.guard g).Root × Unit) ((Y.guard g).Drawn × Unit) V Report := Desk.all fun i : {i // Y.ward i = g} =>
  (i.2 ▸ (Guard.desk (Y.keys i.1) 0).strung (Y.pieces i.1).length : Desk ((Y.guard g).Root × Unit) ((Y.guard g).Drawn × Unit) V Report)
variable {x} {bounds sizes once moves asks} (good : Y.Good x bounds sizes once moves asks)
/-- Each site alone is good as keys. -/
def Good.keys (i) : (Y.keys i).Good (Y.at' x i) bounds sizes once asks :=
  ⟨good.model.store false, fun _ => (good.guard _).store false, ⟨(good.model.copied false).1.1 ▸ good.names.1, fun _ => (congrArg (·.1) ((good.guard _).copied false).1.1).trans (good.names.2 _)⟩,
    fun _ => good.desk i, fun _ => good.formed i, good.pieces i, fun _ => good.some.2 i⟩
include good
theorem Good.pub {A : Store} {room abort} (g : A.Good Y.trees Y.leaves room abort once) (y) : Nonempty (Pub A y) :=
  let a := ((withSalts A.draw Y.trees Y.leaves 32).run fun _ => default).support_nonempty.some; ⟨⟨(a.1, _, List.replicate 96 0), (g.made (h := fun _ => default) _ a).1, List.length_replicate⟩⟩
omit good in
theorem coins (n) : Coins n (List.replicate n (List.replicate 32 0)) := ⟨List.length_replicate, fun _ m => (List.eq_of_mem_replicate m).symm ▸ List.length_replicate⟩
theorem Good.modelLone (link) : Nonempty (LoneGood (Y.model.store link) Y.second (modelDesk x) Y.verdictOf [] Y.trees Y.leaves x.1 Y.model.blank bounds sizes once asks) := by
  have each i : Nonempty ((((Y.keys i).deskAt (Y.at' x i)).strung (Y.pieces i).length).Good Y.verdictOf (((Y.keys i).toy (Y.at' x i)).copies 0)
      (fun v => (v.x.1 = x.1 ∧ ((Y.keys i).deskAt (Y.at' x i)).admits v.batch.mode.1 (v.batch.members.map Prod.fst) ∨ v.x.1 = Y.model.blank ∧ v.batch.members = []) ∧ Y.model.Fit v.x.1 v.d.1 v.a) bounds.opens bounds.abort bounds.guess sizes Y.trees Y.leaves asks) := by
    let K := Y.keys i; let y := Y.at' x i; let k := good.keys i; have ne := k.names.1; have name := k.names.2
    obtain ⟨d⟩ := Desk.Good.all (B := fun j => (K.desk j).fixing (P := Pub (K.guard j) (y.2 j)) K.second (fun _ (a : _ × Unit) => (a.1, y.2 j)) (fun π (d : _ × Unit) => (d.1, π.1.1)) (fun π a => (a, π.1.2.1)) (·.1.2.2) (K.desk j).admits)
      (copies := (K.toy y).copies 0) (fun j => (k.desk j).fixing (Runs' := fun v => K.Runs y j v.back) (fun π => ((K.guard j).copy (y.2 j) π.1.1).2)
        (fun _ _ _ => by simp [K, Keys.copies, Keys.toy, Store.copy, List.lookup_cons, show ((Y.guard (Y.ward i)).whole false).copy.1 = Y.second from name 0, beq_false_of_ne ne]) (fun _ _ _ n c => by simp [K, Keys.copies, Keys.toy, Store.copy, List.lookup_cons, show ((Y.guard (Y.ward i)).whole false).copy.1 = Y.second from name 0, beq_false_of_ne c]) fun _ => id) (k.desk 0).quick
      (Runs' := fun v => (v.x.1 = y.1 ∧ (K.deskAt y).admits v.batch.mode (v.batch.members.map Prod.fst) ∨ v.x.1 = K.model.blank ∧ v.batch.members = []) ∧ Coins K.pieces.length v.string ∧ K.model.Fit v.x.1 v.d.1 v.a)
      fun v ⟨r, c, f⟩ => ⟨r.elim (fun r => .inl ⟨Prod.ext r.1 rfl, r.2⟩) fun r => .inr ⟨.inl (Prod.ext r.1 rfl), r.2⟩, c, f, v.batch.mode.2.2.2.1⟩
    exact ⟨d.strung fun v r => ⟨r.1, v.batch.mode.2.2, r.2⟩⟩
  obtain ⟨i⟩ := good.some.1; obtain ⟨m⟩ := good.some.2 i; obtain ⟨π⟩ := good.pub ((good.guard (Y.ward i)).store false) (x.2 _)
  obtain ⟨d⟩ := Desk.Good.all (copies := (lone (Y.model.store false) Y.second (modelDesk x) Y.verdictOf [] Y.trees Y.leaves).copies 0) each (good.desk i).quick
    (Runs' := fun v => (v.x.1 = x.1 ∧ (modelDesk x).admits v.batch.mode (v.batch.members.map Prod.fst) ∨ v.x.1 = Y.model.blank ∧ v.batch.members = []) ∧ Coins ([] : List Bytes).length v.string ∧ Y.model.Fit v.x.1 v.d.1 v.a ∧ v.b = ([], [])) fun v r => ⟨r.1, r.2.2.1⟩
  exact ⟨good.model.store link, good.model.copies link _ ▸ d, (good.model.copied link).1.1 ▸ good.names.1, Nat.zero_le _, ⟨⟨i, ⟨0, m, π⟩, _, coins _⟩⟩⟩
theorem Good.modelBlind (m y d t) : (modelDesk x).attempts m y (Y.model.put t d, ()) = (modelDesk x).attempts m y (d, ()) := by
  funext u l s a b second
  exact congrArg (fun F : _ → _ → _ → _ → _ → Attempts ℕ _ => (F u l m.2.2.1 a m.2.1.2.2.1.2.1 second).map id (erase Y.second)) (good.blind m.1 m.2.1.2.1 (y.1, x.2 _) (d, m.2.1.2.2.1.1) t).1
theorem Good.guardLone {g} (born : ∃ i, Y.ward i = g) (y) (is : y = x.2 g ∨ y = (Y.guard g).blank) (link) :
    Nonempty (LoneGood ((Y.guard g).store link) (Y.model.whole false).copy.1 (Y.guardDesk g) Y.verdictOf [] Y.trees Y.leaves (x.2 g) y bounds sizes once asks) := by
  let L := lone ((Y.guard g).store false) (Y.model.whole false).copy.1 (Y.guardDesk g) Y.verdictOf [] Y.trees Y.leaves
  have each (i : {i // Y.ward i = g}) : let B : Desk ((Y.guard g).Root × Unit) ((Y.guard g).Drawn × Unit) V Report := i.2 ▸ (Guard.desk (Y.keys i.1) 0).strung (Y.pieces i.1).length
      Nonempty (B.Good Y.verdictOf (L.copies 0) (fun v => (v.x.1 = x.2 g ∧ B.admits v.batch.mode (v.batch.members.map Prod.fst) ∨ v.x.1 = y ∧ v.batch.members = []) ∧ (Y.guard g).Fit v.x.1 v.d.1 v.a) bounds.opens bounds.abort bounds.guess sizes Y.trees Y.leaves asks) ∧ Nonempty B.Mode := by
    obtain ⟨i, rfl⟩ := i
    let K := Y.keys i; let k := good.keys i; have ne := k.names.1; have name := k.names.2 0
    obtain ⟨d⟩ := (k.desk 0).fixing (g := K.model.part.copy.1) (copies' := (Guard.toy K 0).copies 0) (join := fun (_ : Pub K.model K.model.blank) y => (K.model.blank, y.1)) (draw := fun π e => (π.1.1, e.1)) (data := fun π a => (π.1.2.1, a))
      (head := (·.1.2.2)) (admits := fun _ l => l = []) (Runs' := fun v => (v.x.1 = x.2 _ ∧ (Guard.desk K 0).admits v.batch.mode (v.batch.members.map Prod.fst) ∨ v.x.1 = y ∧ v.batch.members = []) ∧
        Coins K.pieces.length v.string ∧ (K.guard 0).Fit v.x.1 v.d.1 v.a) (fun π => (K.model.copy K.model.blank π.1.1).2)
      (fun _ _ _ => by simp [K, Keys.copies, Guard.toy, Store.copy, List.lookup_cons, show ((Y.guard (Y.ward i)).whole false).copy.1 = Y.second from name, beq_false_of_ne ne.symm]) (fun _ _ _ n c => by simp [K, Keys.copies, Guard.toy, Store.copy, List.lookup_cons, beq_false_of_ne c])
      fun v ⟨r, c, f⟩ => ⟨.inr ⟨r.elim (fun r => .inl (Prod.ext rfl r.1)) fun r => is.imp (fun e => Prod.ext rfl (r.1.trans e)) fun e => Prod.ext rfl (r.1.trans e), r.elim (fun r => List.map_eq_nil_iff.1 r.2) (·.2)⟩, c, v.batch.mode.2.2.1, f⟩
    obtain ⟨m⟩ := good.some.2 i; obtain ⟨π⟩ := good.pub (good.model.store false) Y.model.blank
    exact ⟨⟨d.strung fun v r => ⟨r.1, v.batch.mode.2.2, r.2⟩⟩, ⟨(m, π), _, coins _⟩⟩
  obtain ⟨i, e⟩ := born
  obtain ⟨d⟩ := Desk.Good.all (copies := L.copies 0) (fun i => (each i).1) (good.desk i).quick
    (Runs' := fun v => (v.x.1 = x.2 g ∧ (Y.guardDesk g).admits v.batch.mode (v.batch.members.map Prod.fst) ∨ v.x.1 = y ∧ v.batch.members = []) ∧ Coins ([] : List Bytes).length v.string ∧ (Y.guard g).Fit v.x.1 v.d.1 v.a ∧ v.b = ([], [])) fun v r => ⟨r.1, r.2.2.1⟩
  refine ⟨(good.guard g).store link, (good.guard g).copies link _ ▸ d, ?_, Nat.zero_le _, (each ⟨i, e⟩).2.map fun m => ⟨⟨i, e⟩, m⟩⟩
  show (Y.model.whole false).copy.1 ≠ ((Y.guard g).whole link).copy.1
  rw [((good.guard g).copied link).1.1, good.names.2, (good.model.copied false).1.1]; exact good.names.1.symm
theorem Good.guardBlind (g m y d t) : (Y.guardDesk g).attempts m y ((Y.guard g).put t d, ()) = (Y.guardDesk g).attempts m y (d, ()) := by
  obtain ⟨⟨i, rfl⟩, m⟩ := m
  funext u l s a b second
  exact congrArg (fun F : _ → _ → _ → _ → _ → Attempts ℕ _ => (F u l m.2.1 m.1.2.1.2.1 a second).map id (erase (Y.model.whole false).copy.1)) (good.blind i m.1.1 (Y.model.blank, y.1) (m.1.2.1.1, d) t).2
end Yard
end FlashProve.Compiler
