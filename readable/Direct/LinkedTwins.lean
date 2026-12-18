-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Twins of several sets under one root, beside their batches. -/
import Direct.KinRooms
import Emit.Closes
noncomputable section
set_option backward.isDefEq.respectTransparency.types false
namespace Readable
open KL KL.Klv KL.Bond Statements
theorem Twinned.root_eq {t t' : Twinned} {K K' N N' H H' A A'} (a : (t.key K).safeguard = (t'.key K').safeguard) (none : t.root.index = none)
    (l : t.front ++ t.ending = t'.front ++ t'.ending ∧ t.proofLabel = t'.proofLabel ∧ N.files = N'.files) : (t.papers K N H A).guard = (t'.papers K' N' H' A').guard ∧ pairs K = pairs K' := by
  obtain ⟨⟨⟩, _⟩ := K; obtain ⟨⟨⟩, _⟩ := K'; cases t; cases t'; cases a; cases N; cases N'; obtain ⟨l, ⟨⟩, ⟨⟩⟩ := l
  dsimp only at none l; exact ⟨by simp only [Key.papers, Committed.half, key, labels, cond, l, none]; rfl, rfl⟩
/-- The same root. -/
def Room.RootedLike (r r' : Room) : Prop := r.LaidLike r' ∧ ∀ a ∈ ["root", "root-link"], r.inputs.choices a = r'.inputs.choices a
namespace Room.Beside
variable {r : Room} {R files K J V H A} (b : r.Beside R files K J V H A) (x : ByteArray)
theorem places : let p := batchOpens (b.closed x).E.joint.schedules; 0 < p ∧ J.proofs * p ≤ K.weights.skipped := by
  have c := b.valid.2.1; have k := (of_decide_eq_true c.small).2.2.2.2.2.2.2
  have m := (c.measured (N := (r.twinned R files J).labels (r.labels files K)) (A := (r.twinned R files J).asides K (r.labels files K) A)).2.2.sums.2.2.2
  erw [b.passes.joint b.is.1 x, _root_.Counts.opens_eq]
  have := max_le_max m.1.le (max_le ((Nat.le_add_left ..).trans_eq m.2) (Nat.zero_le _))
  exact ⟨(k.1.trans_eq m.1.symm).trans_le (le_max_left ..), by
    rw [← congrArg Key.proofs b.expanded.2.1]; exact (Nat.mul_le_mul_left _ (this.trans (by omega))).trans ((Nat.div_mul_le_self ..).trans ((Nat.sub_le ..).trans (min_le_left ..)))⟩
attribute [local irreducible] Room.labels Room.setup Room.laidAs in
theorem oneRoot {r' : Room} {R' K' J' V' H' A'} (b' : r'.Beside R' files K' J' V' H' A') (h : R = R' ∧ r.RootedLike r') (y) : let u := (b.closed x).contents; let u' := (b'.closed y).contents
    u.papers.guard = u'.papers.guard ∧ u.pairs = u'.pairs := by
  obtain ⟨rfl, ⟨u, -, z⟩, c⟩ := h; obtain ⟨⟨_, t, e⟩, is, -⟩ := b.expanded; obtain ⟨⟨_, t', e'⟩, is', -⟩ := b'.expanded
  cases t.symm.trans (u.trans t'); simp only [List.forall_mem_cons] at c
  have a : ((r.twinned R files J).key K).safeguard = ((r'.twinned R files J').key K').safeguard := by
    have p := Except.ok.inj (e.root.1.symm.trans (c.1 ▸ e'.root.1)); have q := Except.ok.inj (e.root.2.symm.trans (c.2.1 ▸ e'.root.2))
    rw [Twinned.key, Twinned.key, e.framed, e'.framed, p, q]; rfl
  have f (r : Room) K : (r.labels files K).files = files := by unfold Room.labels; rfl
  have k := Twinned.root_eq (H := H) (A := A) (H' := H') (A' := A') a b.passes.index.1 ⟨congrArg (_ ++ ·) ((z _).trans (by rw [is, is'] at a; exact congrArg (r'.laidAs · false) a)),
    by rw [is, is'] at a; exact congrArg (fun C : Committed => proofNamed files R.number (C.alone.digest files)) a, (f r K).trans (f r' K').symm⟩
  exact ⟨k.1, congrArg (fun p : Pairs => pairsOf ⟨p.map stated, []⟩) k.2⟩
end Room.Beside
theorem Suite.Numbered.opens {s : Suite} {most places} (h : s.Numbered most places) : Scrolls.opens s.first.files.schedules.pair = most :=
  have m := (h.budget.measured (N := s.first.labels) (A := s.first.asides)).2.2.sums.2.2.2; have k := h.most
  (max_eq_left (max_le (((Nat.le_add_left ..).trans_eq m.2).trans (k.2.trans_eq (m.1.trans k.1).symm)) (Nat.zero_le _))).trans (m.1.trans k.1)
/-- **Closed tests** on sets under one root. -/
structure UnderRoot {ι : Type} (S : ι → Roster) (R : ι → Rooted) (proofs : ι → ℕ) : Prop where
  root : ∀ n, (S n).HasRoot (R n) (proofs n) ∧ ∀ n', R n = R n' ∧ ((S n).room 0).RootedLike ((S n').room 0)
  room : ∀ n, ((S n).places false).1 < proofs n * min (3 * (S n).most) (2 ^ 8)
namespace UnderRoot
variable {ι : Type} {S : ι → Roster} {R files proofs} (h : UnderRoot S R proofs) (b : ∀ n, (S n).Built files)
abbrev tie (n) := (b n).closedTwin (h.root n).1
theorem far (n n' i) : let x := (h.tie b n).contents.papers.describe; let y := ((b n').closed.V.contents i).schedules.describe; ¬x <+: y ∧ ¬y <+: x := by
  have k {J : Key} {a c} : let x := J.digest files ++ freePart files a 1; let y := proofNamed files c []; ¬x <+: y ∧ ¬y <+: x :=
    ⟨fun k => digest_ne (k.eq_of_length (by simp [proofNamed])), fun k => digest_ne (k.eq_of_length (by simp [proofNamed])).symm⟩
  exact k
theorem oneRoot (n n') : let u n := (h.tie b n).contents; (u n).papers.guard = (u n').papers.guard ∧ (u n).pairs = (u n').pairs :=
  ((h.root n).1.beside (b n)).choose_spec.oneRoot _ ((h.root n').1.beside (b n')).choose_spec ((h.root n).2 n') _
/-- **A twin reads no more than three batches**, and the root has room for 16. -/
theorem places (n n') : let J n := (h.tie b n).E.joint.schedules; batchOpens (J n) ≤ 3 * batchOpens ((b n).closed.V.contents 0).schedules ∧ 16 * batchOpens (J n) ≤ batchOpens (J n') * 2 ^ 12 := by
  have p n := ((h.root n).1.beside (b n)).choose_spec.places .empty; have r := h.room n; have := p n; have := p n'
  have s : ((b n).variant files 0).key.weights.skipped = _ := congrArg (·.1) (((b n).counts 0).2.2 false)
  have o : batchOpens ((b n).closed.V.contents 0).schedules = _ := (_root_.Counts.opens_eq _).trans (b n).numbered.opens
  have := Nat.lt_of_mul_lt_mul_left (((Nat.mul_le_mul_right _ ((h.root n).1.counted (b n))).trans ((p n).2.trans_eq s)).trans_lt r)
  simp only [tie, Roster.Built.closedTwin]; omega
end UnderRoot
end Readable
