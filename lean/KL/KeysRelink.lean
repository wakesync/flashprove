-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeysRelink.lean: a link renews the copy of a stack; what KL/KeysLinked asks of it. After KL/LinkZk. -/
import KL.KeysStack
import KL.KeysLinked
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Finset Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
variable {p : ℕ} [Big p]
theorem dominated_along {Ω A V : Type} {law : PMF Ω} {law' : PMF A} {g : Ω → A} (e : law.map g = law') {kept : A → Prop} {view : A → V} {sim} (h : Dominated law' kept view sim) {kept' view'}
    (k : ∀ ω, kept' ω → kept (g ω) ∧ view' ω = view (g ω)) : Dominated law kept' view' sim := fun seen => by
  refine le_trans ?_ (h seen)
  rw [← e, eventProbability, eventProbability, PMF.toOuterMeasure_map_apply]
  exact (PMF.toOuterMeasure law).mono fun ω m => ⟨(k ω m.1).1, (k ω m.1).2.symm.trans m.2⟩
theorem tsum_push {Ω A : Type} (law : PMF Ω) (g : Ω → A) (f : A → ℝ≥0∞) : ∑' a, law.map g a * f a = ∑' ω, law ω * f (g ω) := by
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_comm.trans (tsum_congr fun ω => (tsum_eq_single (g ω) fun a ne => by simp [ne]).trans (by simp))
/-- Other programs on the same words. -/
def System.onto (A : System p) (Q : Programs) : System p := { A with toPrograms := { Q with modulus := A.modulus, code := A.code, rows := A.rows, tail := A.tail, maskShape := A.maskShape, longer := A.longer, bound := A.bound } }
namespace Stack
variable (D : Stack p)
/-- The programs, plans and tables of a stack's links, in the place of the one-time proof. -/
structure Link where
  Q : Programs
  H : Plans
  W : Witness (D.A.onto Q)
variable {D} (L : D.Link)
abbrev Link.stack : Stack p := ⟨D.Root, D.A.onto L.Q, { L.H with slots := D.H.slots, size := D.H.size }, L.W, D.root, D.blank, D.guard⟩
def Link.renewal : D.store.Renewal := ⟨⟨D.layout.linkLabel, (D.A.renamed D.name).rounds D.layout true⟩, renew, fun x t a b second => ([1, second.toUInt8], ((L.stack.store.committer x t).attempts [] a b second).2)⟩
theorem tail_renew (d f : D.Drawn) : D.A.tailOf D.H (renew d f) 0 = D.A.tailOf D.H d 0 := congrFun (tapeLeaf_congr fun _ => if_pos rfl) _
theorem Link.held (x d f c) : (L.renewal.store.committer x (d, f)).held [] c = markHeld ((L.stack.store.committer x (renew d f)).held [] c) :=
  congrArg (fun τ => (⟨D.root x, τ, (L.stack.store.committer x (renew d f)).copy, fun _ => L.renewal.attempts x (renew d f)⟩ : L.renewal.store.part.Prover).held [] c) (tail_renew d f).symm
theorem Link.even : (lawOf L.renewal.store.draw).map (fun d => renew d.1 d.2) = lawOf L.stack.store.draw := by
  show (lawOf (do pure (← CodeToy.uniform D.Drawn, ← CodeToy.uniform D.Drawn))).map _ = lawOf (CodeToy.uniform D.Drawn)
  simp only [drawn_bind, drawn_pure, law_uniform]
  conv_rhs => rw [← renew_uniform]
  simp only [PMF.map, PMF.bind_bind, comp_def, PMF.pure_bind]
variable {L} {moves once trees room spare opens : ℕ} {ε : ℝ≥0∞}
def Firm.later (f : L.stack.Firm moves once ε) (wide : moves + 2 ≤ trees) (few : room ≤ L.H.opens * L.H.serves) : L.renewal.store.Good trees (2 ^ 35) room ε ⟨2 * moves + 1, 4 * moves + 2, moves, 1, once, 0⟩ :=
  let g := f.good wide few
  { stock :=
    { draw := noQuery_bind (fun _ => noQuery_bind (fun _ => by trivial) _ g.stock.draw) _ g.stock.draw
      plain := g.stock.plain
      table := g.stock.table
      small x d c := by erw [L.held x d.1 d.2 c]; have := g.stock.small x (renew d.1 d.2) c; exact ⟨⟨rfl, this.1.2⟩, this.2⟩
      even x d := g.stock.even x (renew d.1 d.2)
      asks x d σ := have k := Counted.mono (Spun.few_release L.renewal.store.part.salted (small_salted (L.stack.A.sizes f.yes).1) (small_salted (L.stack.A.sizes f.yes true).1) ⟨rfl, rfl, rfl, rfl⟩ [] ((L.renewal.store.committer x d).salted σ)
          fun _ point => ⟨Spun.runs_once L.stack.A L.stack.H L.W f.yes (D.root x) (renew d.1 d.2) point false _, Spun.runs_once L.stack.A L.stack.H L.W f.yes (D.root x) (renew d.1 d.2) point true _⟩) (fun _ => id) f.cheap
        ⟨Counted.mono k (fun _ _ => trivial) le_rfl, Counted.step k (fun _ u => Counted.step (a := 2) (P := Any) (Counted.step (u 1) (fun _ _ => done trivial) le_rfl) (fun _ _ => done trivial) (by simp)) (Nat.le_add_right ..)⟩
      offline c := (g.stock.offline c).map markOffline
      hides x c places small := by
        have k := Iop.Proof.dominated_map markOffline (g.stock.hides x c places small) (fun _ => id) fun _ => rfl
        rw [PMF.map_comp] at k; erw [PMF.map_comp]
        exact dominated_along L.even k fun d kept => by dsimp only at kept ⊢; erw [L.held x d.1 d.2 c] at kept ⊢; exact ⟨kept, rfl⟩
      salted x d c i := by erw [L.held x d.1 d.2 c]; exact g.stock.salted x (renew d.1 d.2) c i
      drops x c := by
        refine le_of_eq_of_le ?_ (g.stock.drops x c)
        erw [← L.even]
        exact (tsum_congr fun d => by erw [L.held x d.1 d.2 c]; rfl).trans (tsum_push ..).symm }
    labels := by
      show ∀ l ∈ [bif D.guard then "link2" else "link", bif D.guard then "sample2" else "sample"], _
      cases D.guard <;> simp [Ride.Fit] <;> decide
    off := ⟨g.off.1, g.off.2.1, rfl, fun x d => g.off.2.2.2 x (renew d.1 d.2)⟩
    fits x d a b second := ⟨rfl, (g.fits x (renew d.1 d.2) a b second).2⟩ }
def Firm.renewal (f : D.Firm moves once ε) (f' : L.stack.Firm moves once ε) (wide : moves + 2 ≤ trees) (few : room ≤ D.H.opens * D.H.serves ∧ room ≤ L.H.opens * L.H.serves) (left : spare ≤ D.H.spare)
    (reads : asked (L.Q.offline false).moves given ≤ opens) (only : ∀ q ∈ L.H.viewOnce.answers, q.2.1 = given → q.1 = givenAns) : L.renewal.Good trees (2 ^ 35) room spare opens ε ⟨2 * moves + 1, 4 * moves + 2, moves, 1, once, 0⟩ where
  first := f.good wide few.1
  later := f'.later wide few.2
  offline := (f.good wide few.1).stock.offline
  hides x c places small := by
    have dressed d := System.dressedOnce (H := D.H) D.W f.yes D.name D.layout.label D.layout.linkLabel D.layout.sampleLabel (D.root x) d [] c
    obtain ⟨sim, e, k⟩ := System.once_view D.W f.yes f.plans (D.root x) (f.total _).1 D.name [] (c.point, c.tosses) places fun n => (small n).trans (by split; exacts [left, few.1])
    show Dominated _ _ _ (((D.A.simulateOnce D.H.viewOnce D.H.size (c.point, c.tosses)).map _).map _)
    erw [e, PMF.map_comp, PMF.map_comp]
    refine dominated_seeds ((PMF.map_id _).trans (law_uniform D.Drawn)) fun t kept => ?_
    erw [(dressed t).offline]
    exact congrArg (Iop.Proof.dressOffline _ c) (k t ((congrArg (·.2) ((dressed t).play _).2.1).symm.trans kept))
  places c := L.stack.A.openedOnce c.tosses
  few c := (L.stack.A.openedOnce_le _).trans reads
  law c known := (L.stack.A.simulateLink L.H.viewOnce D.H.size (c.point, c.tosses) (System.answerIn [known]) (known.table 0)).map fun l => markOffline (Iop.Proof.dressOffline L.stack.layout c (l.headD ⟨[], [], [], [], fun _ _ => []⟩))
  ties x d setup c shown _ _ _ point small := by
    have first := (System.dressedOnce (H := D.H) D.W f.yes D.name D.layout.label D.layout.linkLabel D.layout.sampleLabel (D.root x) d [] setup).offline
    have dressed t := System.dressedOnce (H := L.stack.H) L.W f'.yes D.name D.layout.label D.layout.linkLabel D.layout.sampleLabel (D.root x) t [] c
    intro held
    generalize e : Offline.at _ _ = known
    erw [first] at e
    have answer : System.answerIn [known] = L.stack.A.scheme.answer [] (D.root x) (L.stack.A.tailOf L.stack.H d 0) (digestBytes c.point) := by
      rw [← e, point]
      exact (congrArg (List.drop 64) (by simp; rfl)).trans (Iop.Proof.seal_point (length_digestBytes setup.root) (length_digestBytes setup.point)).2
    obtain ⟨sim, law, k⟩ := L.stack.A.link_view L.stack.H L.W f'.yes f'.plans only (D.root x) (f'.total _).1 D.name [] (c.point, c.tosses) d (known.table 0) (Rider.only shown)
      (fun n => by unfold Rider.only; split; exacts [by simp, small.trans few.2]) fun place mem => by
        rw [← e]; exact (if_pos mem).trans (ite_congr (by simp; rfl) (fun _ => rfl) fun _ => rfl)
    rw [answer]; erw [law, PMF.map_comp, PMF.map_comp]
    refine dominated_seeds ((PMF.map_id _).trans (law_uniform D.Drawn)) fun t kept => ?_
    simp only [held] at kept ⊢; erw [L.held x d t c] at kept ⊢
    have := (dressed (renew d t)).offline c.tosses
    exact (congrArg (fun o => markOffline (Iop.Proof.dressOffline _ c o)) (k t ((congrArg (·.2) ((dressed _).play _).2.1).symm.trans kept))).trans (congrArg (fun o => (markOffline o).at (Rider.only shown)) this).symm
end Stack
end KL
