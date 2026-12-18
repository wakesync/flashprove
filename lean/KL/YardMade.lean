-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardMade.lean: what copies on a master hold, ask and avoid; the law of a row of them. -/
import KL.YardDesk
import KL.YardNames
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "Seal" => HasUse [6, 23, 24, 26]
variable {V Report Tail : Type} {h : Hash}
theorem Keys.shape_of {S} {P : Committed ℕ S} (one : P.copies = 1) (q : P.Prover) (σ : Salts) {F : Data → Prop} {X : (Bytes × (ℕ → Bytes)) × Bool → Prop} (fits : ∀ u v c, (q.attempts [] u v c).1.length = 2 ∧ (q.attempts [] u v c).2.Always fun r => F (r.1.1, r.1.2 1) ∧ r.1.1.length = P.indexLength ∧ X r) :
    let a := (P.salted.release [] (q.salted σ)).evaluate h
    F (a.data 1) ∧ dataIn P.indexLength (posted a) = a.data 1 ∧ a.trees 1 = [(P.copy.1, (P.copy.2.build (P.copy.2.salted (q.copy [] 1) (σ ⟨1, 1, ·⟩))).evaluate h)] := by
  have write u v label statement trees : let w := (((q.attempts [] u v).salted σ).write true label statement trees).evaluate h
      w.1.length = 2 ∧ F (w.2.2.1.1, w.2.2.1.2 1) ∧ w.2.2.1.1.length = P.indexLength := by
    have each c t := And.intro (fits u v c).1 (((Strategy.always_salted _ (σ ⟨2 + c.toNat, ·⟩)).2 (fits u v c).2).run h t trees [])
    simp only [Attempts.write, evaluate_bind, evaluate_pure]; split
    · simp only [evaluate_bind, evaluate_pure]; exact ⟨(fits u v true).1, (each true _).2.imp_right And.left⟩
    · exact ⟨(fits u v false).1, (each false _).2.imp_right And.left⟩
  have : ∃ (head proof root : Bytes) (u : Bytes × (ℕ → Bytes)), head.length = 66 ∧ root.length = 32 ∧ (F (u.1, u.2 1) ∧ u.1.length = P.indexLength) ∧ let a := (P.salted.release [] (q.salted σ)).evaluate h
      a.weightsFile = head ++ u.1 ++ proof ∧ a.namesFile 1 = littleEndian 4 1 ++ root ++ u.2 1 ∧ a.data 1 = (u.1, u.2 1) ∧ a.trees 1 = [(P.copy.1, (P.copy.2.build (P.copy.2.salted (q.copy [] 1) (σ ⟨1, 1, ·⟩))).evaluate h)] := by
    simp only [Committed.release, one, List.range_one, List.mapM_cons, List.mapM_nil, evaluate_bind, evaluate_pure, levels_one, neighbours, List.append_nil]
    refine ⟨_, _, _, _, ?_, TreeShape.length_root .., (write ..).2, rfl, rfl, rfl, rfl⟩
    rw [List.length_append, List.length_append, TreeShape.length_root]; erw [(write ..).1]; simp [top]
  obtain ⟨_, _, root, _, l, l', fit, w, u, e, t⟩ := this
  refine ⟨e ▸ fit.1, ?_, t⟩
  simp only [dataIn, posted, w, u, e, List.append_assoc, List.drop_left' l, List.take_left' fit.2]
  rw [← List.append_assoc, List.drop_left' (by simp [littleEndian, l'])]
namespace Lode
variable {A : Lode Tail} {trees leaves : ℕ}
section
variable {room abort once moves} (good : A.Good trees leaves room abort once moves)
include good
theorem Good.holdsAt (link x) (μ : Master Tail) (d : A.Drawn × Salts) (long : ∀ i, (d.2 i).length = 32) :
    (A.store false).Holds h x (d, ((filled (A.part link)).salted.release [] ((A.prover link x μ.1 d.1).salted (μ.onto d.2))).evaluate h) := by
  obtain ⟨a, b, c⟩ := shape_of (h := h) (P := filled (A.part link)) (good.plain link).1.2.2.2 (A.prover link x μ.1 d.1) (μ.onto d.2) (F := A.Fit x d.1) fun u v c => by
    obtain ⟨_, -, k⟩ := good.neat link x μ.1 d.1
    exact ⟨((k v).2 c).1, good.fits link x μ.1 d.1 v c⟩
  have e := good.copied link; have e' := good.copied false
  refine ⟨a, (congrArg (dataIn · _) (e'.1.2.2.1.trans e.1.2.2.2.symm)).trans b, long, c.trans ?_⟩
  show [((A.part link).copy.1, DeterministicOracleAlgorithm.evaluate h ((A.part link).copy.2.build ((A.part link).copy.2.salted _ _)))] = [((A.whole false).copy.1, DeterministicOracleAlgorithm.evaluate h ((A.whole false).copy.2.build ((A.whole false).copy.2.salted ((A.committer false x d.1).copy [] 1) _)))]
  rw [e.1.2.1, e'.1.1, e'.2]; rfl
theorem Good.quiet : A.draw.QueryBound 0 := (good.store false).stock.draw
theorem Good.holds {link x μ a} (m : a ∈ ((A.make trees leaves link x μ).run h).support) : (A.store false).Holds h x a := by
  obtain ⟨d, u, m⟩ := mem_bind m; rw [step_map, PMF.mem_support_pure_iff] at m; subst m
  exact good.holdsAt link x μ d fun i => (length_tableOver (mem_withSalts.1 (always_of_quiet h (withSalts_noQuery good.quiet ..) u)).2).trans (ite_self _)
theorem Good.only {ok} (lets : Lets' h ok) (link) (first : ∀ y, Begins (A.part link) y → ok y) (x t d σ s) : Only h ok ((filled (A.part link)).salted.release s ((A.prover link x t d).salted σ)) :=
  (lets.release (part := (filled (A.part link)).salted) s _ (good.plain link).1 (fun _ v c => let ⟨_, _, w⟩ := good.neat link x t d; (Fixed.even ((w v).2 c).2.1).salted _) first).1
theorem Good.begins (link y) (u : Begins (A.part link) y) : ¬First y ∧ ¬Seal y :=
  ⟨begins_off (fun l m => by
    have k := good.labels link; simp only [taken, List.mem_cons, not_or] at k
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m; obtain rfl | rfl := m; exacts [⟨k.1.1, k.2.1.1.1⟩, ⟨k.1.2, k.2.1.2.1⟩]) y u, by obtain ⟨_, rfl | ⟨-, rfl⟩⟩ := u <;> exact (unsealing (h := fun _ => default)).2 _ _ _⟩
theorem Good.avoids (link x μ) : Avoids h (¬First ·) (A.make trees leaves link x μ) ∧ Avoids h (¬Seal ·) (A.make trees leaves link x μ) :=
  ⟨(Avoids.quiet (withSalts_noQuery good.quiet ..)).bind fun _ _ => (Avoids.step (good.only Keys.lets.1 link (fun y u => (good.begins link y u).1) _ _ _ _ _)).map _,
    (Avoids.quiet (withSalts_noQuery good.quiet ..)).bind fun _ _ => (Avoids.step (good.only unsealing.1 link (fun y u => (good.begins link y u).2) _ _ _ _ _)).map _⟩
theorem Good.asks (link x μ) : (A.make trees leaves link x μ).QueryBound (4 * once.start + 7) :=
  Nat.zero_add (4 * once.start + 7) ▸ ManyProofsKit.qb_bind (withSalts_noQuery good.quiet ..) fun d => qb_done (FewAlg.queryBound (Counted.mono (few_made (P := (filled (A.part link)).salted) (a := once.start) (n := once.start) (good.plain link).1
    (fun y m => ((good.plain link).2.2.2 y m).2.2) [] fun _ v c _ _ _ => let ⟨_, _, w⟩ := good.neat link x μ.1 d.1; few_run ((w v).2 c).2.2 ..) (fun _ _ => trivial) (by omega) : Few _ _ Any)) _
end
variable {name : ℕ} {B : Desk (A.Root × Unit) (A.Drawn × Unit) V Report} {vo : Report → Option V} {x z : A.Root} {bounds sizes once asks}
  (g : ∀ link, LoneGood (A.store link) name B vo [] trees leaves x z bounds sizes once asks) [Fintype Tail] [Nonempty Tail] (f l : ℕ)
theorem rows_eq (b) : rows g f l b = (Keys.kitsBegun (K := toy g f l) fun _ => b).bind fun y => .done fun e => keptOf g (y e).1 (y e).2 := (Ride.assoc ..).symm
/-- The copies of the word are made on one master. -/
theorem rows_law (b) : ((rows g f l b).run h).map (fun y e => (y e).2.1) = ((master Tail (A.part false).anchor.2.leaves).run h).bind fun μ => (each fun e : Fin (f + 1 + l) => A.make trees leaves (f < e.1) ((g false).secret b) μ).run h := by
  have one (μ : Fin 2 → Master Tail) : (each fun e : Fin (f + 1 + l) => A.make trees leaves (f < e.1) ((g false).secret b) (μ 0)).run h =
      ((each fun e => ((toy g f l).life e).begin b (μ ∘ (toy g f l).of e)).run h).map fun y e => (keptOf g (y e).1 (y e).2).2.1 := each_map (h := h) (h' := h) (fun e (y : ((toy g f l).life e).Begun) => (keptOf g y.1 y.2).2.1) fun e => by
    simp only [make, Life.begin, Life.made, Ride.run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.map_bind, PMF.pure_map, evaluate_bind, evaluate_pure]; rfl
  simp only [rows, Kits.masters, each, Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map_bind, PMF.pure_map, PMF.bind_bind, PMF.pure_bind]
  refine congrArg _ (funext fun μ => Eq.trans (congrArg _ (funext fun ν => (one (Fin.cons μ (Fin.cons ν finZeroElim))).symm)) ?_)
  simp only [Fin.cons_zero, PMF.bind_const]
variable {moves} (good : A.Good trees leaves (bounds.opens * bounds.serves) bounds.abort once moves)
include good
theorem rows_hold {b y} (m : y ∈ ((rows g f l b).run h).support) (e) : (y e).1 = [] ∧ (A.store false).Holds h ((g false).secret b) (y e).2.1 ∧ ∃ T, ((y e).2.2 0).2.trees 1 = [(name, T)] := by
  obtain ⟨μ, -, m⟩ := mem_bind m; obtain ⟨w, m', rfl⟩ := mem_map_run m
  replace m := mem_each m' e; unfold Life.begin at m
  obtain ⟨r, u, m⟩ := mem_bind m; rw [step_map, PMF.mem_support_pure_iff] at m
  simp only [keptOf, m, Life.made, evaluate_bind, evaluate_pure]
  exact ⟨trivial, good.holdsAt _ _ (μ 0) r fun i => (length_tableOver (mem_withSalts.1 (always_of_quiet h (withSalts_noQuery good.quiet ..) u)).2).trans (ite_self _), (release_one h (filled (void name)).salted rfl ..).2⟩
theorem rows_avoid (b) : Avoids h (¬First ·) (rows g f l b) := by
  refine (Avoids.each fun _ => Avoids.quiet (master_still _)).bind fun μ _ => (Avoids.each fun e => (Avoids.quiet (withSalts_noQuery good.quiet ..)).bind fun r _ => (Avoids.step ?_).map _).map _
  refine (Keys.lets.1.string _).bind ((good.only Keys.lets.1 _ (fun y u => (good.begins _ y u).1) _ _ _ _ _).bind (Only.bind ?_ (only_pure _)))
  exact (Keys.lets.1.release (part := (filled (void name)).salted) _ _ ⟨nofun, nofun, rfl, rfl⟩ (fun _ _ _ => by exact trivial) (begins_off (by simp [Ride.Fit]; decide))).1
end Lode
end FlashProve.Compiler
