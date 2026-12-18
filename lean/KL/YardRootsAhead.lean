-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRootsAhead.lean: bonds that are made as sites join may be made at the start and shown late. -/
import KL.YardEarly
import KL.YardRoots
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys Function
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {h : Hash}
theorem each_twice : ∀ {n} {α : Fin n → Type} (f : ∀ i, RA (α i)) (P : Fin n → Prop), (each f).run h = ((each f).run h).bind fun a => ((each f).run h).map fun b i => if P i then a i else b i
  | 0, _, _, _ => by simp only [each, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.pure_map]; exact congrArg _ (funext finZeroElim)
  | _ + 1, _, f, P => by
    have ih := each_twice (fun i => f i.succ) (P ·.succ)
    have cons {α : Fin _ → Type} (a b : α 0) (u v : ∀ i, α (Fin.succ i)) : (fun i => if P i then Fin.cons (α := α) a u i else Fin.cons (α := α) b v i) = Fin.cons (if P 0 then a else b) fun i => if P i.succ then u i else v i :=
      funext fun i => by cases i using Fin.cases <;> rfl
    let p := (f 0).run h; let q := (each fun i : Fin _ => f i.succ).run h
    have two {β : Type} (G : _ → PMF β) : (p.bind fun a => p.bind fun b => G (if P 0 then a else b)) = p.bind G := by by_cases c : P 0 <;> simp only [c, if_true, if_false, PMF.bind_const]
    have e : (each f).run h = p.bind fun a => q.map (Fin.cons a) := run_each f
    rw [e]
    have r : ((p.bind fun a => q.map (Fin.cons (α := _) a)).bind fun u => (p.bind fun a => q.map (Fin.cons a)).map fun b i => if P i then u i else b i) =
        p.bind fun a => p.bind fun b => q.bind fun u => q.map fun v => Fin.cons (if P 0 then a else b) fun i => if P i.succ then u i else v i := by
      simp only [PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp, comp_def]
      exact congrArg _ (funext fun a => (PMF.bind_comm ..).trans (congrArg _ (funext fun b => congrArg _ (funext fun u => congrArg (PMF.map · q) (funext (cons a b u))))))
    rw [r, two fun c => q.bind fun u => q.map fun v => Fin.cons c fun i => if P i.succ then u i else v i]
    exact congrArg _ (funext fun c => (congrArg (PMF.map _) ih).trans ((PMF.map_bind ..).trans (congrArg _ (funext fun u => PMF.map_comp ..))))
namespace Roots
variable {R : Y.Roots} (s : R.Secrets) (D : Deck Y) (x : ∀ g, (Y.guard g).Root) (any : Y.Print)
abbrev Files (R : Y.Roots) : Type := (Fin R.m → Posted) × (Fin R.k → List Bytes)
def widen (y : VerifiableInference.Shown Y.face) (f : Fin R.k → Option (List Bytes)) : VerifiableInference.Shown R.face := (y.1, (y.2.1, f), y.2.2)
/-- The deck with the bonds of each turn. -/
def bonded (mk : D.S → Bool → ℕ → RA Y.Print) : Star.Layer R.face := ⟨D.S × R.Made, fun σ => D.laid σ.1,
  fun σ b => ((D.layer x mk).batch σ.1 b).bind fun y => (after s σ.2 (D.ground σ.1) (D.ground y.2)).bind fun f => .done (widen y.1 f, y.2, σ.2), fun σ t a => (D.part σ.1 t a).bind fun y => .done (y.1, y.2, σ.2)⟩
def opening : RA (Commitment × R.face.Published × D.S × R.Made) := (master Tail (Y.model.part false).anchor.2.leaves).bind fun μ => (roots s).bind fun made => .done (default, fun j => (made j).2.1, D.begin μ, made)
def bonds (made : R.Made) (U : Fin Y.size → Y.Print) : RA (Fin R.k → List Bytes) := each fun e => tie s made (wide any U (R.slot e)) e
/-- Roots and all bonds. -/
def files (U : Fin Y.size → Y.Print) : RA R.Files := (roots s).bind fun made => (bonds s any made U).bind fun F => .done (fun j => (made j).2.1, F)
def joins {α β : Type} : α ⊕ Option β → Bool | .inr (some _) => true | _ => false
def due (F : Fin R.k → List Bytes) (n : ℕ) (f : Y.face.BatchFile) (e : Fin R.k) : Option (List Bytes) := if joins f ∧ R.slot e = n then some (F e) else none
variable (R) in
/-- **The party** that keeps each bond back until a site takes its copy. -/
def keeper : Veil (Y.face.also R.Files) R.face where
  State := (Fin R.k → List Bytes) × ℕ
  start c p := .done (c, p.2.1, p.2.2, 0)
  laid _ _ := none
  name _ := id
  call _ b := some b
  batch σ b o := let y := o.getD (b.mode, .inl none, []); .done (widen y (due σ.1 σ.2 y.2.1), σ.1, σ.2 + (joins y.2.1).toNat)
  ask _ t a := some (t, a)
  part σ _ _ p := .done (p, σ)
theorem keeper_fair (ok) : R.keeper.Fair true 0 ok ok := ⟨⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ k => ⟨fun _ => rfl, fun _ e => Option.some.inj e ▸ k⟩, fun _ _ _ _ e => ⟨rfl, Option.some.inj e ▸ rfl⟩⟩, fun _ _ => trivial⟩
variable {sched : ServiceView R.face → Option (Batch R.face.Mode)}
theorem copies_ahead (room : 0 < Y.firsts none) (z μ) {a} {a' : (Fin Y.size → Y.Print) → RA (Commitment × R.face.Published × D.S × R.Made)} (E : Adversary R.face) : ∀ n v σ made T, (D.ground σ).Sane → (D.ground σ).first = μ →
    (((bonded s D x fun σ link _ => Y.model.make Y.trees Y.leaves link z (D.ground σ).first).world a).steps sched E n v (σ, made)).run h =
    (Spokes.fill h ((D.ground σ).made T) (gen z μ)).bind fun U => (((bonded s D x fun _ _ e => .done (wide any U e)).world (a' U)).steps sched E n v (σ, made)).run h := by
  induction E with
  | «stop» => exact fun _ _ _ _ _ _ _ => (PMF.bind_const ..).symm
  | query y _ ih => intro n v σ made T k e; simp only [World.steps, Star.Layer.world, bind, Ride.run_bind, run_ask, PMF.pure_bind]; exact ih _ _ _ _ _ T k e
  | sample b _ ih => intro n v σ made T k e; simp only [World.steps, Star.Layer.world, bind, Ride.run_bind]; rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => ih _ _ _ _ _ T k e)
  | askPart t u _ ih =>
    intro n v σ made T k e
    simp only [World.steps, Star.Layer.world, bonded, bind, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]; rw [PMF.bind_comm]
    refine bind_on fun y m => ?_
    obtain ⟨p, q, r, w⟩ := D.stays h σ t u y m
    refine (ih _ _ _ _ _ T (k.same q r w) (p.trans e)).trans ?_
    unfold Ground.made Ground.used; rw [q, r]; rfl
  | nextBatch _ ih =>
    rintro (_ | n) v σ made T k e; · exact (PMF.bind_const ..).symm
    simp only [World.steps]; cases sched v; · exact (PMF.bind_const ..).symm
    simp only [Star.Layer.world, bonded, Deck.layer, bind, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
    refine turn_ahead x z μ any room k e T _ _ _ _ _ _ _ fun o T k e => ?_
    have f := D.finished σ ‹_› o
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun _ => (ih _ _ _ _ _ T (f ▸ k) (f ▸ e)).trans (by rw [f]; rfl))
variable {x} in
theorem turn_joins {Own X} {σ : Y.Ground Own} {v : ℕ → Y.Print} {none' count} {u : X} {serve move o} (m : o ∈ ((σ.turnWith x (fun _ e => .done (v e)) none' count u serve move).run h).support) (made : R.Made) :
    o.2.2.1.joined.length = σ.joined.length + (joins o.1).toNat ∧ after s made σ o.2.2.1 = if joins o.1 then ties s made σ.joined.length (v σ.joined.length) else .done fun _ => none := by
  have same {o : Out Own X} (a : o.2.2.1.joined = σ.joined) (b : joins o.1 = false) : o.2.2.1.joined.length = σ.joined.length + (joins o.1).toNat ∧ after s made σ o.2.2.1 = if joins o.1 then ties s made σ.joined.length (v σ.joined.length) else .done fun _ => none := by
    simp [after, a, b]
  obtain ⟨i, move⟩ | i := move <;> simp only [Ground.turnWith] at m
  · split at m; swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact same rfl rfl
    split at m; swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact same rfl rfl
    cases move <;> (obtain ⟨_, -, rfl⟩ := mem_map_run m; exact same rfl rfl)
  split at m; swap; · cases (PMF.mem_support_pure_iff ..).1 m; exact same rfl rfl
  obtain ⟨ν, -, m⟩ := mem_bind m; obtain ⟨y, w, rfl⟩ := mem_map_run m
  obtain ⟨_, -, w⟩ := mem_bind (show y ∈ ((besides x i false ν (v σ.joined.length)).run h).support from w); obtain ⟨_, -, rfl⟩ := mem_map_run w
  simp [after, joins, Ground.joining]
variable (shows : ∀ σ b o, (D.finish σ b o).1.2.1 = o.1) {a : RA _}
theorem kept_past (c : Star.Layer (Y.face.also R.Files)) {a} (E : Adversary R.face) : ∀ n v F F' k σ, (∀ e, k ≤ R.slot e → F e = F' e) → ((R.keeper.world c a).steps sched E n v ((F, k), σ)).run h = ((R.keeper.world c a).steps sched E n v ((F', k), σ)).run h := by
  induction E with
  | «stop» => exact fun _ _ _ _ _ _ _ => rfl
  | query y _ ih => intro n v F F' k σ e; simp only [World.steps, Veil.world, bind, Ride.run_bind, run_ask, PMF.pure_bind]; exact ih _ _ _ _ _ _ _ e
  | sample b _ ih => intro n v F F' k σ e; simp only [World.steps, Veil.world, bind, Ride.run_bind]; exact congrArg _ (funext fun _ => ih _ _ _ _ _ _ _ e)
  | askPart t u _ ih =>
    intro n v F F' k σ e
    simp only [World.steps, Veil.world, keeper, Option.elim, bind, Ride.run_bind, run_withValues, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind] at ih ⊢
    exact congrArg _ (funext fun _ => ih _ _ _ _ _ _ _ e)
  | nextBatch _ ih =>
    rintro (_ | n) v F F' k σ e; · rfl
    simp only [World.steps]; cases sched v; · rfl
    simp only [Veil.world, keeper, Option.elim, bind, Ride.run_bind, run_withValues, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, Option.getD] at ih ⊢
    refine congrArg _ (funext fun y => ?_)
    rw [show due F k y.1.2.1 = due F' k y.1.2.1 from funext fun i => ite_congr rfl (fun c => by rw [e i c.2.ge]) fun _ => rfl]
    exact ih _ _ _ _ _ _ _ fun i le => e i (le_trans (Nat.le_add_right ..) le)
include shows
theorem bonds_ahead (U made) {a a'} (E : Adversary R.face) : ∀ n v σ, (((bonded s D x fun _ _ e => .done (wide any U e)).world a).steps sched E n v (σ, made)).run h =
    ((bonds s any made U).run h).bind fun F => ((R.keeper.world (D.table x any _) a').steps sched E n v ((F, (D.ground σ).joined.length), σ, U)).run h := by
  induction E with
  | «stop» => exact fun _ _ _ => (PMF.bind_const ..).symm
  | query y _ ih => intro n v σ; simp only [World.steps, Star.Layer.world, Veil.world, bind, Ride.run_bind, run_ask, PMF.pure_bind]; exact ih ..
  | sample b _ ih => intro n v σ; simp only [World.steps, Star.Layer.world, Veil.world, bind, Ride.run_bind]; rw [PMF.bind_comm]; exact congrArg _ (funext fun _ => ih ..)
  | askPart t u _ ih =>
    intro n v σ
    simp only [World.steps, Star.Layer.world, Veil.world, keeper, bonded, Deck.table, Option.elim, bind, Ride.run_bind, run_withValues, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind] at ih ⊢; rw [PMF.bind_comm]
    exact bind_on fun y m => (ih ..).trans (by rw [(D.stays h σ t u y m).2.1])
  | nextBatch next ih =>
    rintro (_ | n) v σ; · exact (PMF.bind_const ..).symm
    simp only [World.steps]; cases sched v; · exact (PMF.bind_const ..).symm
    rename_i b
    let k := (D.ground σ).joined.length; let turn := ((D.ground σ).turnWith x (fun _ e => .done (wide any U e)) D.none' D.count (D.more σ) (D.serve σ b) b.mode).run h
    let W := R.keeper.world (D.table x any _) a'
    let rest (o : Out D.Own D.X) f F := let y := widen (D.finish σ b o).1 f; (W.steps sched (next y) n { v with batches := v.batches ++ [y] } ((F, k + (joins o.1).toNat), (D.finish σ b o).2, U)).run h
    have one F : (W.batch ((F, k), σ, U) b).run h = turn.map fun o => (widen (D.finish σ b o).1 (due F k o.1), (F, k + (joins o.1).toNat), (D.finish σ b o).2, U) := by
      simp only [W, Veil.world, keeper, Deck.table, Deck.layer, Option.elim, Option.getD, Ride.run_bind, run_withValues, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, shows]; rfl
    refine Eq.trans ?_ (Eq.trans (PMF.bind_comm ..) (congrArg _ (funext fun F => Eq.symm ((Ride.run_bind ..).trans ((congrArg (PMF.bind · _) (one F)).trans (PMF.bind_map ..))))) : (turn.bind fun o => ((bonds s any made U).run h).bind fun F => rest o (due F k o.1) F) = _)
    simp only [Star.Layer.world, bonded, Deck.layer, bind, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind] at ih ⊢
    refine bind_on fun o m => ?_
    obtain ⟨p, q⟩ := turn_joins s m made
    refine Eq.trans (congrArg₂ PMF.bind (by rw [D.finished, q]) (funext fun f => (ih ..).trans (by rw [D.finished, p])) : _ = (RandomizedOracleAlgorithm.run h (if joins o.1 then ties s made k (wide any U k) else .done fun _ => none)).bind fun f => ((bonds s any made U).run h).bind (rest o f)) ?_
    cases c : joins o.1
    · exact (PMF.pure_bind ..).trans (congrArg _ (funext fun F => congrArg (rest o · F) (funext fun _ => (if_neg fun u => Bool.false_ne_true (c.symm.trans u.1)).symm)))
    have t : (ties s made k (wide any U k)).run h = ((bonds s any made U).run h).map (due · k o.1) := each_map (fun e f => if R.slot e = k then some f else none) (fun e => by
      split; exacts [by rw [‹R.slot e = _›]; exact Ride.run_map .., (PMF.map_const ..).symm]) |>.trans (congrArg (PMF.map · _) (funext₂ fun _ _ => by simp [due, c]))
    rw [if_pos rfl, t, PMF.bind_map]
    conv_rhs => rw [bonds, each_twice _ (R.slot · = k), PMF.bind_bind]
    refine congrArg _ (funext fun F => ?_)
    rw [comp_apply, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun F' => ?_)
    have key G (u : ∀ i, R.slot i = k → G i = F i) (w : ∀ i, R.slot i ≠ k → G i = F' i) : rest o (due F k o.1) F' = rest o (due G k o.1) G := by
      rw [show due G k o.1 = due F k o.1 from funext fun i => ite_congr rfl (fun y => congrArg some (u i y.2)) fun _ => rfl]
      exact kept_past _ _ _ _ _ _ _ _ fun i le => (w i (by rw [c] at le; simp at le; omega)).symm
    exact key _ (fun _ u => if_pos u) fun _ u => if_neg u
/-- **Ahead**: the world with bonds at joins is the party's over that with all at the start. -/
theorem ahead (room : 0 < Y.firsts none) (z) {limits} (run : Run R.face limits) :
    (((bonded s D x fun σ link _ => Y.model.make Y.trees Y.leaves link z (D.ground σ).first).world (opening s D)).experiment run.scheduler run.adversary run.batchCount).run h =
      ((R.keeper.world (D.table x any _) (D.opening x any z (files s any))).experiment run.scheduler run.adversary run.batchCount).run h := by
  simp only [World.experiment, Star.Layer.world, Veil.world, opening, Deck.opening, files, keeper, bind, Ride.run_bind, run_withValues, PMF.bind_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind]
  refine (congrArg (PMF.bind · _) (Ride.run_bind ..)).trans ((PMF.bind_bind ..).trans (congrArg _ (funext fun μ => ?_)))
  erw [Ride.run_bind, PMF.bind_bind]; simp only [RandomizedOracleAlgorithm.run, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine congrArg _ (funext fun made => (copies_ahead s D x any room z μ (a' := fun _ => opening s D) _ _ _ _ _ (fun _ => any) (by rw [D.begun]; exact ⟨⟨List.nodup_nil, Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨by simp, Nat.zero_le _⟩, rfl⟩) (by rw [D.begun])).trans ?_)
  rw [D.begun]
  refine congrArg₂ PMF.bind (congrArg (RandomizedOracleAlgorithm.run h <| each ·) (funext fun e => ?_)) (funext fun U => (bonds_ahead s D x any shows U made (a' := D.opening x any z (files s any)) ..).trans (by rw [D.begun]; rfl))
  rw [Ground.made, if_neg (by simp [Ground.used])]; rfl
end Roots
end FlashProve.Compiler.Yard
