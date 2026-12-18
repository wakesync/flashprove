-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinGood.lean: what is asked of sites that join on the way, site by site; their provers meet what KL/Yard asks. -/
import KL.FinalJoinWrap
import KL.YardLend
import KL.FinalOneTable
noncomputable section
namespace KL.Final.Joining
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable (J : Joining)
/-- The site that a word's one-time program is taken from. -/
def owner (side : Option J.Ward) : J.Name := side.elim J.first J.keeper
/-- **Site by site**: its one-time texts are those of the first site and of its safeguard's keeper, with the same matrices. Its safeguard's stack holds the safeguard alone and reads no string. -/
def Formed : Prop := ∀ i, (J.sets i).FormedOnce ∧ (∀ guard, let own := J.site i; let other := J.site (J.owner (bif guard then some (J.ward i) else none)); let moves := Bridge.movesOf (other.half guard)
    own.half guard = other.half guard ∧ drawnKinds own.papers.kinds moves = drawnKinds other.papers.kinds moves) ∧
  let T := (J.site i).papers; T.index.spare = 0 ∧ T.index.reads = [] ∧ CommitKey.Unfed T
/-- The places of a master that a first proof or a link opens. -/
def points (side : Option J.Ward) (link : Bool) : ℕ := let half := (J.site (J.owner side)).papers.pair.side side.isSome; asked (bif link then half.link false else half.offline false).moves given
/-- A batch reads a copy at so many places, and a copy serves so many batches. The tail of a master covers all copies that it has room for. -/
structure HasRoom (opens serves : ℕ) : Prop where
  batches : ∀ i, let H := (J.site i).provider.planned 0; H.opens ≤ opens ∧ (J.site i).budget.batches ≤ serves ∧ opens * serves ≤ H.opens * H.serves ∧ max H.size H.guard.size ≤ J.size
  spares : ∀ i guard, (J.site i).Spares guard
  tails : ∀ side, 0 < J.firsts side ∧ J.firsts side * J.points side false + J.links side * J.points side true + 2 ≤ ((J.site (J.owner side)).half side.isSome).reach
  few : serves ≤ 2 ^ 15 ∧ J.firsts none + J.links none ≤ 2 ^ 16 ∧ J.masters ≤ J.copies ∧ J.copies ≤ 2 ^ 16
/-- The simulator's own secrets. -/
def Quiet (x : J.Secrets) : Prop := ∀ i, (J.member i).Quiet (x.at i)
namespace Proof
variable {J} (formed : J.Formed) (blank : J.Secrets) (tag : Bytes)
include formed
theorem steadyAt (i) : let C := (campAt blank tag).C i; let links r := ((staff i.1).plans r).links ((J.sets i.1).files r).schedules.pair
    C.Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) ∧ (C.atLink (links 0) links).Steady (2 ^ 24) (2 ^ 51) (2 ^ 24) (1 / 2 ^ 381) (1 / 2 ^ 180) :=
  have r := Keyed.Proof.steady (formed i.1).1.1 (staff i.1); ⟨r.1.named (C := (staff i.1).tagged.best) _, r.2.namedLink (C := (staff i.1).tagged.best) _⟩
theorem firmAt {once} (le : 2 ^ 48 ≤ once) : (campAt blank tag).Firm (2 ^ 24) once (1 / 2 ^ 180) :=
  Camp.of_firm (steadyAt formed blank tag · |>.1) (steadyAt formed blank tag · |>.2) fun i => (Rooms.Proof.steady (staff i.1)).2.2.imp (·.trans le) (·.trans le)
omit blank tag in
theorem sameModel (i) : ((J.sets i).setup 0).kernel.model.SameOnce ((J.sets J.first).setup 0).kernel.model := by
  let S := ((J.sets J.first).setup 0).kernel; obtain ⟨half, e⟩ := (formed i).2.1 false
  replace half : (J.site i).papers.model = (J.site J.first).papers.model := half
  refine ⟨congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, S.model.maskShape)) half, congrArg (fun h : Half => (({ S.toPrograms with once := h.part }).alone.once, h.ties.at, (h.tries true).at, h.bound, h.frame)) half,
    rfl, congrArg (fun h : Half => h.data.leaves h.part) half, fun l s => ?_⟩
  replace e : drawnKinds (J.site i).papers.kinds (Bridge.movesOf (J.site J.first).papers.model) = drawnKinds (J.site J.first).papers.kinds (Bridge.movesOf (J.site J.first).papers.model) := e
  rw [← half] at e
  have := @draws_eq _ _ _ _ e (tries_mem (J.site i).papers.model l s) ((J.sets i).setup 0).kernel.toGround S.toGround rfl rfl
  cases l <;> exact @this
omit formed blank tag in
theorem sameSafe {T T' : Papers} (M M') (half : T.guard = T'.guard) (e : drawnKinds T.kinds (Bridge.movesOf T'.guard) = drawnKinds T'.kinds (Bridge.movesOf T'.guard)) : (T.guarded M).safe.SameOnce (T'.guarded M').safe := by
  refine ⟨congrArg (fun h : Half => (h.code, h.longer, h.rows, h.tail, (T'.guarded M').safe.maskShape)) half, congrArg (fun h : Half => let P := ({ T' with guard := h }.guarded M').safe; (P.once, P.offline, P.link, P.bound, P.frame)) half,
    rfl, congrArg (fun h : Half => h.data.leaves h.part) half, fun l s => ?_⟩
  rw [← half] at e
  have := @draws_eq _ _ _ _ e (tries_mem T.guard l s) (T.guarded M).toGround (T'.guarded M').toGround rfl rfl
  cases l <;> exact @this
omit blank tag in
theorem sameGuard (i) : ((J.sets i).setup 0).kernel.safe.SameOnce ((J.sets (J.keeper (J.ward i))).setup 0).kernel.safe := sameSafe _ _ ((formed i).2.1 true).1 ((formed i).2.1 true).2
omit formed blank tag in
theorem sameWord {S G : Spun p128} (same : S.safe.SameOnce G.safe) (s) : (S.at s).safe.SameWord (G.at []).safe :=
  ⟨same.word.1, same.word.2.1, fun ⟨_, _⟩ w' τ i e h => by obtain ⟨⟨c, r, t⟩, -⟩ := same.word; have z := same.sizes; simp only [Prod.mk.injEq] at z; obtain ⟨y, h⟩ := h; refine ⟨y, h.trans ?_⟩; dsimp only at e; subst e; unfold System.rowsOf; erw [← r, ← z.1, ← t]; rfl⟩
theorem lendsAt : (campAt blank tag).Lends :=
  Camp.of_lends (steadyAt formed blank tag · |>.1) (fun i => ⟨((sameModel formed i.1).tagged tag).word, fun w => w.2 i.1⟩) fun i s => ⟨sameWord ((sameGuard formed i.1).tagged i.2) s, fun w y => Spun.load_same (formed i.1).2.2.1 (formed _).2.2.1 (y.2 i.1 rfl) s []⟩
variable {opens serves : ℕ} (room : J.HasRoom opens serves) (quiet : J.Quiet blank) (x : J.Secrets)
omit formed in
abbrev fittingAt : (campAt blank tag).Admits := fun i => (staff i.1).tagged.Fits (x.at i.1)
include room
theorem lightAt (i) : let C := (campAt blank tag).C i; let L := (staff i.1).links
    (C.modelLink L (fun w : J.Weights => w.1 i.1) blank.1).Light ∧ ∀ {Safe} (kept : Safe → _) b, (C.wardLink L kept b).Light := by
  intro C L
  obtain ⟨u, v⟩ := steadyAt formed blank tag i; have q := of_decide_eq_true (Rooms.Proof.steady (staff i.1)).2.1
  have a : C.S.toils false 32 := let ⟨_, _, h, _⟩ := u.one.base.2; h.light false
  have b : (Spun.atLink C.S).toils false 32 := let ⟨_, _, h, _⟩ := v.one.base.2; h.light false
  replace a := (of_decide_eq_true a).1; replace b := (of_decide_eq_true b).1
  exact ⟨fun | false => ⟨a false, room.spares i.1 false⟩ | true => ⟨b false, (q.2 false).2⟩, fun _ _ => fun | false => ⟨a true, room.spares i.1 true⟩ | true => ⟨b true, (q.2 true).2⟩⟩
end Proof
end KL.Final.Joining
