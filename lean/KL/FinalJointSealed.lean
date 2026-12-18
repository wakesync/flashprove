-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJointSealed.lean: a hall that has passed its checks once is a pick, under frames and first bytes that follow the IDs. -/
import KL.FinalJointPicked
noncomputable section
namespace KL.Final
open KL.Klv FlashProve FlashProve.Compiler VerifiableInference
namespace Seat
/-- Other bytes for a kit, or none. -/
def Seal : Seat → Type | kit s => Option s.rooms.Seal | _ => Unit
def under : (s : Seat) → s.Seal → Seat | kit s, some b => sealed s b | s, _ => s
def tablesUnder : (s : Seat) → (b : s.Seal) → s.Tables → (s.under b).Tables | kit _, some _ | kit _, none | sealed .., _ | judge .., _ => id
def secretsUnder : (s : Seat) → (b : s.Seal) → s.Secrets → (s.under b).Secrets | kit _, some _ | kit _, none | sealed .., _ | judge .., _ => id
def Tie.under : ∀ {s : Seat} {T g} (_ : s.Tie T g) (b : s.Seal), s.under b = s → (s.under b).Tie (s.tablesUnder b T) g | _, _, _, .mk s T g t, none, _ => .mk s T g t
theorem Tie.under_eq {s : Seat} {T g} (t : s.Tie T g) (b e) : let u := (t.under b e).joined; (u.root = t.joined.root ∧ u.told = t.joined.told ∧ u.places = t.joined.places ∧ u.plansOf = t.joined.plansOf) ∧
    ∀ x y, u.Matches ((t.under b e).own (s.secretsUnder b x)) y = t.joined.Matches (t.own x) y := by cases t; cases b; exacts [⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩, nomatch e]
theorem under_eq (s : Seat) (b) : let s' := s.under b; (s'.papers = s.papers ∧ s'.plans = s.plans ∧ s'.budget = s.budget ∧ s'.Renews = s.Renews) ∧ ∀ T x, let x' := s.secretsUnder b x; let C' := s'.troupe (s.tablesUnder b T)
    (s'.Quiet x' = s.Quiet x ∧ x'.1.1 = x.1.1) ∧ (fun a => (C'.W.load a x').2.1) = fun a => ((s.troupe T).W.load a x).2.1 := by
  obtain s | _ | _ := s; cases b; all_goals exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨⟨rfl, rfl⟩, rfl⟩⟩
end Seat
namespace Hall
variable {G : Floor} (H : Hall G)
/-- Bytes for kits without twin or bond, with one frame a master; no twin or bond begins as they do. -/
structure Seal where
  bytes : ∀ i, (H.seat i).Seal
  untied : ∀ e, (H.seat (H.memberOf e)).under (bytes _) = H.seat (H.memberOf e)
  framed : ∀ i guard, let o := (H.owner (H.master i guard)).1; ((H.seat i).under (bytes i)).frame guard = ((H.seat o).under (bytes o)).frame guard
  apart : ∀ e i, ((H.seat i).under (bytes i)).Apart (H.joined e).root.papers.describe
variable {H} (b : H.Seal)
/-- The same programs, plans and budgets under these bytes. -/
def under : Hall G := { H with
  seat i := (H.seat i).under (b.bytes i), tables i := (H.seat i).tablesUnder _ (H.tables i), tie e := (H.tie e).under _ (b.untied e)
  owns j := by simp only [Seat.half, Seat.under_eq]; exact H.owns j
  alike i g := by have k := H.alike i g; have f := b.framed i g; simp only [Seat.stamp, Seat.half, Seat.under_eq, Prod.mk.injEq] at k f ⊢; exact ⟨k.1, ⟨k.2.1.1, k.2.1.2.1, k.2.1.2.2.1, f⟩, k.2.2⟩
  same e := by simp only [Seat.Tie.under_eq]; exact H.same e }
def Secrets.under (x : H.Secrets) : (under b).Secrets := ⟨fun i => (H.seat i).secretsUnder _ (x.own i), x.rows, fun e => (((H.tie e).under_eq ..).2 ..).mpr (x.tied e)⟩
def Seal.Keeps (j : Fin G.masters) : Prop := let o := H.owner j; ((H.seat o.1).under (b.bytes _)).frame o.2 = (H.seat o.1).frame o.2
theorem under_eq : (H.HasRoom → (under b).HasRoom ∧ (under b).copies = H.copies) ∧ ∀ x : H.Secrets, (Tied x → Tied (x.under b)) ∧ (x.Quiet → (x.under b).Quiet) ∧ ∀ j, b.Keeps j → held (x.under b) j = held x j := by
  have s i := (H.seat i).under_eq (b.bytes i); have t e := (H.tie e).under_eq _ (b.untied e)
  have copies : (under b).copies = H.copies := by simp only [Hall.copies, under, s]; rfl
  refine ⟨fun k => ⟨⟨fun i => (s i).1.2.2.2.mpr (k.renews i), ⟨k.few.1, copies ▸ k.few.2.1, ?_⟩, ?_, ?_, fun e => (congrArg (fun r : Bond.Root => ∀ i, ((under b).seat i).Apart r.papers.describe) (t e).1.1).mpr (b.apart e), ?_, ?_⟩, copies⟩,
    fun x => ⟨fun k i => ⟨((s _).2 (H.tables _) _).1.2.trans ((k i).1.trans ((s _).2 (H.tables _) _).1.2.symm), ((s _).2 ..).2.trans ((k i).2.trans ((s _).2 ..).2.symm)⟩, fun k i => ((s i).2 (H.tables i) _).1.1.mpr (k i), fun j k => ?_⟩⟩; rotate_right
  · have f (s : Seat) T := s.forms T (H.owner j).2; have u := (s (H.owner j).1).2 (H.tables _) (x.own _)
    refine Prod.ext rfl (Prod.ext ((f ..).1.trans (Eq.trans ?_ (f ..).1.symm)) (Prod.ext (congrArg (bif (H.owner j).2 then Index.pieces · else []) ((f ..).2.1.trans ((congrArg (·.index) (s _).1.1).trans (f ..).2.1.symm))) ?_))
    · simp only [Seal.Keeps] at k; simp only [Seat.stamp, Seat.half, under, s, k]
    show Troupe.rows _ (H.owner j).2 _ = Troupe.rows _ (H.owner j).2 _
    cases (H.owner j).2; exacts [funext fun _ => u.1.2, u.2]
  all_goals simp only [joined, under, Seat.planned, Seat.Spares, Seat.points, Seat.half, s, t]
  exacts [k.few.2.2, k.spares, k.tails, k.members, k.roots]
end Hall
/-- **One check serves all IDs.** A hall with room, under any bytes that follow the named IDs and keep the frames of the named masters, is a pick with room, at the same secrets and stand-ins. -/
theorem Halls.ofSeals {G : Floor} {H : Hall G} (room : H.HasRoom) {k} (few : k ≤ 64) (named usual) (bytes : (Fin k → Commitment) → H.Seal) (keeps : ∀ ids i, (bytes ids).Keeps (named i)) :
    let J : Halls G := ⟨k, H.copies, named, fun ids => Hall.under (bytes ids), usual⟩
    J.HasRoom ∧ ∀ x : H.Secrets, (Hall.Tied x → Tied (J := J) fun ids => x.under (bytes ids)) ∧ (x.Quiet → ∀ ids, (x.under (bytes ids)).Quiet) := by
  have u ids := Hall.under_eq (bytes ids)
  refine ⟨⟨few, fun ids => ((u ids).1 room).imp_right le_of_eq⟩, fun x => ⟨fun t ids => ⟨((u ids).2 x).1 t, fun i => ?_⟩, fun q ids => ((u ids).2 x).2.1 q⟩⟩
  exact (((u ids).2 x).2.2 _ (keeps ..)).trans (((u usual).2 x).2.2 _ (keeps ..)).symm
/-- Without twins and bonds, a kit on a safeguard's master of its own may take any frame there and any first bytes. -/
theorem Hall.someSeal {G : Floor} (H : Hall G) (none : H.k = 0) (bytes : ∀ i, (H.seat i).Seal) (weights : ∀ i, ((H.seat i).under (bytes i)).frame false = (H.seat i).frame false) (own : ∀ i, (H.owner (H.master i true)).1 = i) :
    ∃ b : H.Seal, b.bytes = bytes ∧ ∀ j, (H.owner j).2 = false ∨ (H.seat (H.owner j).1).under (bytes _) = H.seat (H.owner j).1 → b.Keeps j :=
  have no (e : Fin H.k) : False := by have := e.2; omega
  ⟨⟨bytes, fun e => (no e).elim, fun | i, false => (weights i).trans ((congrArg (·.2.2.2) (H.alike i false).2.1).trans (weights _).symm) | i, true => congrArg (fun o => ((H.seat o).under (bytes o)).frame true) (own i).symm, fun e => (no e).elim⟩, rfl,
    fun j => Or.rec (fun e => by simp only [Hall.Seal.Keeps, e, weights]) fun e => congrArg (Seat.frame · _) e⟩
end KL.Final
