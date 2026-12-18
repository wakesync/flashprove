-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedRootFiles.lean: root and twins, made from the model alone, with the coins that open the root. -/
import KL.FinalRootWholeKits
import KL.FinalRootWholeAnew
import KL.FinalRootMore
import KL.FinalKeyedSets
import KL.FinalKeyedMore
import KL.RingTagged
import KL.KeyedKitsTaggedServes
noncomputable section
namespace KL.Keyed.Root
open KL.Klv KL.Bond KL.Final HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open RandomizedOracleAlgorithm (each)
open scoped ENNReal Classical
section
variable {n m k : ℕ} (memberOf : Fin k → Fin n) (rootOf : Fin k → Fin m) (maker : Fin m → Fin k) (cut : Fin k → List ℕ)
  {R : Fin n → Type} (E : ∀ e, Ridden p128 Unit (R (memberOf e))) (side : ∀ i, R i → DeterministicOracleAlgorithm Star.Seen) (r : ∀ i, R i)
/-- As strapFiles. It also returns what the roots drew. -/
def strapDrawn : RandomizedOracleAlgorithm ((∀ j, ((E (maker j)).stock ()).Drawn × Salts) × (Fin m → Star.Posted) × (Fin k → List Bytes)) :=
  (each fun i => (side i (r i)).asExperimentStep).bind fun sides =>
  (each fun j => let K := (E (maker j)).stock (); (withSalts K.draw K.trees K.leaves 32).bind fun d => (K.release () d).asExperimentStep.bind fun a => .done (d, a)).bind fun roots =>
  (each fun e => let B := (E e).bond ((), r _); let a := sides (memberOf e); let b := roots (rootOf e)
    B.own.bind fun o => (B.make ((), r _, Tied.retape (cut e) b.1.1) o a.1 (B.order b.2.2 a.2)).asExperimentStep).bind fun made => .done (fun j => (roots j).1, fun j => (roots j).2.1, made)
variable {memberOf rootOf maker cut E side r}
theorem steps {n} {α : Fin n → Type} (x : ∀ i, DeterministicOracleAlgorithm (α i)) (h) : (each fun i => (x i).asExperimentStep).run h = PMF.pure fun i => (x i).evaluate h := by
  have k : ∀ a ∈ ((each fun i => (x i).asExperimentStep).run h).support, a = fun i => (x i).evaluate h := fun a m => Kits.Proof.Serving.each_step m
  generalize (each fun i => (x i).asExperimentStep).run h = p at k
  rw [← PMF.bind_pure p, ← PMF.bind_const p (PMF.pure _)]
  ext z; simp only [PMF.bind_apply]
  exact tsum_congr fun a => by by_cases u : a ∈ p.support; · rw [k a u]
                               rw [(PMF.apply_eq_zero_iff ..).2 u, zero_mul, zero_mul]
/-- Twins read the string and the model's side alone. -/
theorem strap_files {side'} (twins : ∀ e, (E e).front = false) (h) (same : ∀ i, let a := (side i (r i)).evaluate h; let b := (side' i (r i)).evaluate h; a.1 = b.1 ∧ a.2 false = b.2 false) :
    ((strapDrawn memberOf rootOf maker cut E side r).run h).map (·.2) = (strapFiles memberOf rootOf maker cut E side' r).run h := by
  have roots := Star.each_map (h := h) (h' := h) (f := fun j => let K := (E (maker j)).stock (); (withSalts K.draw K.trees K.leaves 32).bind fun d => (K.release () d).asExperimentStep.bind fun a => .done (d, a))
    (g := fun j => ((E (maker j)).stock ()).make ()) (fun _ y => (y.1.1, y.2)) fun j => by
      simp only [Star.Stock.make, Ride.run_bind, Ride.run_step, PMF.pure_bind, PMF.map_bind, ManyProofsKit.run_done, PMF.pure_map]
  have order e (root) : ((E e).bond ((), r _)).order root ((side _ (r (memberOf e))).evaluate h).2 = ((E e).bond ((), r _)).order root ((side' _ (r (memberOf e))).evaluate h).2 := funext fun c => by
    unfold Star.Bond.order; split; swap; · rfl
    rename_i u; rw [u, show ((E e).bond ((), r _)).front = false from twins e]; exact (same _).2
  simp only [strapDrawn, strapFiles, Ride.run_bind, steps, PMF.pure_bind, roots, PMF.map_bind, PMF.bind_map, ManyProofsKit.run_done, PMF.pure_map, Function.comp_def, order, fun i => (same i).1]
theorem strap_root {h y} (m : y ∈ ((strapDrawn memberOf rootOf maker cut E side r).run h).support) (j) : y.2.1 j = ((((E (maker j)).stock ()).release () (y.1 j)).evaluate h).1 := by
  obtain ⟨_, -, c⟩ := Ride.mem_bind m; obtain ⟨roots, u, c⟩ := Ride.mem_bind c; obtain ⟨_, -, rfl⟩ := Ride.mem_map_run c
  obtain ⟨d, -, v⟩ := Ride.mem_bind (Star.mem_each u j); obtain ⟨_, v', w⟩ := Ride.mem_map_run v; rw [Ride.run_step, PMF.mem_support_pure_iff] at v'
  dsimp only; rw [w, v']
end
theorem opens {setup base g} (t : Bound setup base g) (no : g = false) (z : t.Hands) (d : t.wide.A.Drawn t.wide.plans × Salts) : ∃ coins, ∀ h (rows : RootRows t.root), rows.1 = z.2.rows →
    ((t.wide.rider.part.salted.release [] ((t.wide.rider.committer z d.1).salted d.2)).evaluate (endRule.on h)).commitment = (commitRoot setup t.root rows coins).evaluate h := by
  subst no
  let S := t.kernel; let c := (S.workers _ z.2.tables S.bareKinds id id).committers (t.wide.mix z) (t.wide.join (fun _ _ => 0, fun _ _ => 0) d.1)
  have k h := Committed.release_commitment (h := endRule.on h) (S.indexScheme.dress S.spun.safeguard).salted S.index.pieces (((c.safeguard _ rfl).dress _).salted d.2)
  have none h : (drawString S.index.pieces).evaluate (endRule.on h) = [] := by rw [show S.index.pieces = [] from t.form.2.2]; rfl
  have k' h := k h; simp only [none] at k'
  have all : ∃ coins, ∀ h, ((t.wide.rider.part.salted.release [] ((t.wide.rider.committer z d.1).salted d.2)).evaluate (endRule.on h)).commitment = (commitRoot setup t.root ⟨z.2.rows, z.2.equal.1⟩ coins).evaluate h :=
    ⟨_, fun h => (k' h).trans (evaluate_underRule ..).symm⟩
  exact all.imp fun _ u h rows e => (show rows = ⟨z.2.rows, z.2.equal.1⟩ from Subtype.ext e) ▸ u h
/-- The coins that open a root, from tail and salts. -/
def rootCoins {setup base g} (t : Bound setup base g) (no : g = false) (z : t.Hands) (d : t.wide.A.Drawn t.wide.plans × Salts) : RootCoins setup t.root := (opens t no z d).choose
/-- A twin reads weights, rows and tables of its hand. -/
theorem only_twin {setup base g} (t : Bound setup base g) (no : g = false) (z z' : t.Hands) (same : z.1.2.1 = z'.1.2.1 ∧ z.2.rows = z'.2.rows ∧ z.2.tables = z'.2.tables) : t.wide.only z = t.wide.only z' := by
  subst no
  obtain ⟨⟨_, _, _⟩, _, _, _, _, _⟩ := z; obtain ⟨⟨_, _, _⟩, _, _, _, _, _⟩ := z'
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := same; rfl
variable {G : Grove}
/-- A kit's first copy of the weights. -/
def modelSide (kit) (model : Witness ((G.sets kit).setup 0).kernel.model) (weights : (G.sets kit).Weights) (drawn : G.ring.circle.wheel.Drawn kit × Salts) : DeterministicOracleAlgorithm Star.Seen := do
  let M := (G.sets kit).protocols
  let string ← drawString M.randomString
  let side ← Star.sideOf (← M.model.release string (Rooms.modelProver (G.site kit).provider.toStaff model weights drawn))
  pure (string, fun _ => side)
abbrev Opening (G : Grove) : Type := let maker := G.ties.maker G.root; RootCoins (G.site (G.ties.memberOf maker)).member.base (G.ties.tie maker).root
theorem rootIsTwin (G : Grove) : G.ties.guard (G.ties.maker G.root) = false := by
  have := (G.ties.same (G.twinOf 0)).1; rw [(G.twins 0).2.1, (G.twins 0).2.2] at this; exact this.symm
variable (weights : ∀ kit, (G.sets kit).Weights) (model : ∀ kit, Witness ((G.sets kit).setup 0).kernel.model) (hand : ∀ e, (G.ring.circle.tie e).bound.Hands)
/-- **Root and twins**, from the weights, the model's tables and the twins' hands. -/
def twinFiles (drawn : ∀ kit, G.ring.circle.wheel.Drawn kit × Salts) : RandomizedOracleAlgorithm (Opening G × G.ring.circle.Files) :=
  (strapDrawn (R := fun i => G.ring.circle.wheel.Drawn i × Salts) G.ties.memberOf G.ties.rootOf G.ties.maker (fun e => (G.ties.tie e).cut) (fun e => ((G.ring.circle.tie e).bound.wide.only (hand e)).via Prod.fst)
    (fun kit => modelSide kit (model kit) (weights kit)) drawn).bind fun made => .done (rootCoins (G.ring.circle.tie (G.ties.maker G.root)).bound (rootIsTwin G) (hand _) (made.1 G.root :), made.2)
end KL.Keyed.Root
