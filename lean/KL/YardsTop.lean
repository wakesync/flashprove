-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardsTop.lean: yards side by side under common roots hide. After KL/YardRootsAhead and YardRootsTop. -/
import KL.Yards
import KL.KeysLateLinked
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yards
open VerifiableInference Ride Counted Star Kits Keys Function Yard
open RandomizedOracleAlgorithm (each)
local notation "RA" => RandomizedOracleAlgorithm
local notation "Batch" => VerifiableInference.Batch
variable {Report : Type} {n : ℕ} {V Tail : Fin n → Type} [∀ j, Fintype (Tail j)] [∀ j, Nonempty (Tail j)]
theorem each_split {h k} {α β : Fin k → Type} {γ : Type} (p : ∀ i, RA (α i)) (q : ∀ i, α i → RA (β i)) (r : ∀ i, RA (β i)) (φ : ∀ i, β i → α i) (e : ∀ i, ((p i).bind fun a => (q i a).bind fun b => .done (a, b)).run h = ((r i).run h).map fun b => (φ i b, b))
    (G : _ → _ → PMF γ) : (((each p).run h).bind fun a => ((each fun i => q i (a i)).run h).bind (G a)) = ((each r).run h).bind fun b => G (fun i => φ i (b i)) b := by
  simpa only [PMF.bind_bind, PMF.bind_map, comp_def] using congrArg (PMF.bind · fun z => G (fun i => (z i).1) fun i => (z i).2) ((each_then p q fun _ => Prod.mk).symm.trans (each_map _ e))
namespace Roots
variable {Y : ∀ j, Yard (V j) Report (Tail j)} {R : Roots Y} (s : R.Secrets) (x : ∀ j, (Y j).Secrets) (any : ∀ j, (Y j).Print) {h : Hash}
abbrev Prints (Y : ∀ j, Yard (V j) Report (Tail j)) : Type := ∀ j, Fin (Y j).size → (Y j).Print
abbrev sooner := tied s (fun j => earlyService (x j) (any j)) fun _ => Prod.fst
variable {sched : ServiceView R.face → Option (Batch R.face.Mode)}
theorem copies_ahead (room : ∀ j, 0 < (Y j).firsts none) (μ : ∀ j, Master (Tail j)) (E : Adversary R.face) : ∀ k v (σ : ∀ j, (Y j).Ground fun _ => List (ProofFiles × List Bytes × List Report)) who made (T : Prints Y), (∀ j, Ground.Sane (σ j) ∧ (σ j).first = μ j) →
    ((service s x).world.steps sched E k v ((σ, who), made)).run h = ((each fun j => each fun e => (Ground.made (σ j) (T j) e).elim (gen (x j).1 (μ j) e) .done).run h).bind fun U => ((sooner s x any).world.steps sched E k v ((fun j => (σ j, U j), who), made)).run h := by
  induction E with
  | «stop» => exact fun _ _ _ _ _ _ _ => (PMF.bind_const ..).symm
  | query y _ ih => exact fun k v σ who made T u => ih _ _ _ _ _ _ T u
  | sample b _ ih => exact fun k v σ who made T u => (congrArg _ (funext fun _ => ih _ _ _ _ _ _ T u)).trans (PMF.bind_comm ..)
  | askPart t a _ ih =>
    intro k v σ who made T u
    simp only [World.steps, Service.world, service, tied, Service.all]
    cases who[t]?; · exact ih _ _ _ _ _ _ T u
    have := fun p v => ih p k v σ who made T u
    simp only [Option.elim, Yard.service, earlyService, bind, RandomizedOracleAlgorithm.bind, update_eq_self, show ∀ U : Prints Y, ∀ j, update (fun j => (σ j, U j)) j (σ j, U j) = fun j => (σ j, U j) from fun U j => update_eq_self j _]
    exact this ..
  | nextBatch _ ih =>
    rintro (_ | k) v σ who made T u; · exact (PMF.bind_const ..).symm
    simp only [World.steps]; rcases sched v with _ | ⟨⟨j, move⟩, l⟩; · exact (PMF.bind_const ..).symm
    let f (σ : ∀ j, (Y j).Ground fun _ => List (ProofFiles × List Bytes × List Report)) (T : Prints Y) j := each fun e => (Ground.made (σ j) (T j) e).elim (gen (x j).1 (μ j) e) .done
    have pair (U : Prints Y) a c : update (fun i => (σ i, update U j c i)) j (a, c) = fun i => (update σ j a i, update U j c i) := funext fun i => by by_cases e : i = j; exacts [by subst e; simp, by simp [e]]
    rw [each_first (f := f σ T) (g := f σ T) j fun _ _ => rfl]
    simp only [Service.world, service, tied, Service.all, Yard.service, earlyService, bind, pure, Ride.run_bind, PMF.bind_bind, PMF.bind_map, comp_def, RandomizedOracleAlgorithm.run, PMF.pure_bind, update_self, pair, id]
    refine Eq.trans ?_ (congrArg _ (funext fun _ => PMF.bind_comm ..))
    erw [Yard.turn_eq]
    refine turn_ahead (x j).2 (x j).1 (μ j) (any j) (room j) (u j).1 (u j).2 (T j) _ _ _ _ _ _ _ fun o T' a c => ?_
    refine Eq.trans (congrArg _ (funext fun _ => ih _ _ _ _ _ _ (update T j T') fun i => Star.keep (Q := fun i (a : (Y i).Ground fun _ => List (ProofFiles × List Bytes × List Report)) => Ground.Sane a ∧ a.first = μ i) (u i) fun _ => ⟨a, c⟩)) ((PMF.bind_comm ..).trans ?_)
    rw [each_first (f := f _ _) (g := f σ T) j fun i ne => by simp only [f, update_of_ne ne]]
    simp only [f, update_self, PMF.bind_bind, PMF.bind_map, comp_def]; rfl
abbrev Files (R : Roots Y) : Type := (Fin R.m → Posted) × (Fin R.k → List Bytes)
variable (R) in
/-- **The party** that keeps each bond back until a site takes its copy. -/
def keeper : Veil ((all Y (lane Report)).also R.Files) R.face where
  State := (Fin R.k → List Bytes) × (Fin n → ℕ)
  start _ p := .done (default, p.2.1, p.2.2, fun _ => 0)
  laid _ _ := none
  name _ := id
  call _ b := some b
  batch σ b o := let y := o.getD (b.mode, .inl none, []); .done ((y.1, (y.2.1, due σ.1 σ.2 b.mode.1 y.2.1), y.2.2), σ.1, update σ.2 b.mode.1 (σ.2 b.mode.1 + (Yard.Roots.joins y.2.1).toNat))
  ask _ t a := some (t, a)
  part σ _ _ p := .done (p, σ)
abbrev services := Service.all (I := lane Report) fun j => earlyService (x j) (any j)
theorem joined_at {j} {σ : (earlyService (x j) (any j)).State} {move l o} (m : o ∈ (((earlyService (x j) (any j)).batch σ move l).run h).support) : let c := σ.1.joined.length; o.2.2.2 = σ.2 ∧
    o.2.2.1.joined.length = c + (Yard.Roots.joins o.1).toNat ∧ (o.2.2.1.joined[c]?.bind fun i => (o.2.2.1.site i).map (·.2.1.2.1)) = if Yard.Roots.joins o.1 then some (wide (any j) σ.2 c) else none := by
  obtain ⟨o, m', rfl⟩ := mem_map_run m; clear m
  obtain ⟨i, move⟩ | i := move <;> simp only [Ground.turnWith] at m' <;> split at m'
  · split at m'; swap; · cases (PMF.mem_support_pure_iff ..).1 m'; simp [Yard.Roots.joins, Ground.refusing]
    cases move <;> obtain ⟨_, -, rfl⟩ := mem_map_run m' <;> simp [Yard.Roots.joins, Ground.linking, Ground.serving]
  · cases (PMF.mem_support_pure_iff ..).1 m'; simp [Yard.Roots.joins, Ground.passing]
  · obtain ⟨ν, -, m⟩ := mem_bind m'; obtain ⟨y, w, rfl⟩ := mem_map_run m
    obtain ⟨_, -, w⟩ := mem_bind (show y ∈ ((besides (x j).2 i false ν _).run h).support from w); obtain ⟨_, -, rfl⟩ := mem_map_run w
    simp [Yard.Roots.joins, Ground.joining]
  · cases (PMF.mem_support_pure_iff ..).1 m'; simp [Yard.Roots.joins, Ground.passing]
theorem bonds_ahead (made a) (E : Adversary R.face) : ∀ k v (σ : (services x any).State) (F : Fin R.k → List Bytes), ((sooner s x any).world.steps sched E k v (σ, made)).run h =
    ((each fun e => let τ := σ.1 (R.yardOf e); if R.slot e < τ.1.joined.length then .done (F e) else tie s made e (wide (any _) τ.2 (R.slot e))).run h).bind fun F =>
      ((R.keeper.world (Joint.also (plainly (services x any)) _) a).steps sched E k v ((F, fun j => (σ.1 j).1.joined.length), σ)).run h := by
  induction E with
  | «stop» => exact fun _ _ _ _ => (PMF.bind_const ..).symm
  | query y _ ih => exact fun k v σ F => ih _ _ _ _ F
  | sample b _ ih => exact fun k v σ F => (congrArg _ (funext fun _ => ih _ _ _ _ F)).trans (PMF.bind_comm ..)
  | askPart t u _ ih =>
    rintro k v ⟨σ, who⟩ F
    simp only [World.steps, Service.world, tied, Veil.world, keeper, plainly, Service.all, Option.elim]
    cases who[t]?; · exact ih _ _ _ _ F
    have := fun p v => ih p k v (σ, who) F
    simp only [Yard.service, earlyService, bind, RandomizedOracleAlgorithm.bind, Prod.mk.eta, update_eq_self, RandomizedOracleAlgorithm.withValues]
    exact this ..
  | nextBatch _ ih =>
    rintro (_ | k) v ⟨σ, who⟩ F; · exact (PMF.bind_const ..).symm
    simp only [World.steps]; rcases sched v with _ | ⟨⟨j, move⟩, l⟩; · exact (PMF.bind_const ..).symm
    simp only [Service.world, tied, Veil.world, keeper, plainly, Service.all, Option.elim, Option.getD, bind, pure, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, RandomizedOracleAlgorithm.withValues, PMF.pure_bind]
    refine Eq.trans (bind_on fun o m => ?_) (PMF.bind_comm ..)
    obtain ⟨same, count, copy⟩ := joined_at x any m
    have counts : (fun i => (update σ j o.2.2 i).1.joined.length) = update (fun i => (σ i).1.joined.length) j ((σ j).1.joined.length + (Yard.Roots.joins o.1).toNat) := funext fun i => by by_cases e : i = j; exacts [by subst e; simp [count], by simp [e]]
    refine (congrArg _ (funext fun f => ih _ _ _ (update σ j o.2.2, _) fun e => (f e).getD (F e))).trans ?_
    simp only [counts]
    refine each_split _ (fun e f => let τ := update σ j o.2.2 (R.yardOf e); if R.slot e < τ.1.joined.length then .done (Option.getD f (F e)) else tie s made e (wide (any _) τ.2 (R.slot e))) _ (fun e a => due (fun _ => a) (fun i => (σ i).1.joined.length) j o.1 e) (fun e => ?_) _
    by_cases c : R.yardOf e = j; swap
    · simp only [update_of_ne c, due, c, false_and, and_false, if_false]
      rw [show ite _ _ _ = none by split; exacts [by rw [List.getElem?_eq_none (by omega)]; rfl, rfl]]; exact Ride.run_map ..
    subst c
    simp only [update_self, due, true_and, same, count]
    by_cases d : (σ (R.yardOf e)).1.joined.length = R.slot e
    · rw [if_pos d, ← d, copy]
      cases Yard.Roots.joins o.1 <;> simp [Ride.run_bind, RandomizedOracleAlgorithm.run, PMF.map, comp_def]
    rw [if_neg d]; simp only [Ne.symm d, and_false, if_false, show R.slot e < (σ (R.yardOf e)).1.joined.length + (Yard.Roots.joins o.1).toNat ↔ R.slot e < (σ (R.yardOf e)).1.joined.length by have := Bool.toNat_le (Yard.Roots.joins o.1); omega]
    exact Ride.run_map ..
variable {x} {bounds : Fin n → HidingBounds} {sizes once moves asks} (good : ∀ j, (Y j).Good (x j) (bounds j) sizes once moves asks)
  (g : ∀ j link, LoneGood ((Y j).model.store link) (Y j).second (modelDesk (x j)) (Y j).verdictOf [] (Y j).trees (Y j).leaves (x j).1 (Y j).model.blank (bounds j) sizes once asks)
variable (R) in
/-- Each bond has its copy as a node. -/
abbrev star : Star Report := ⟨R.k, R.m, R.k, fun e => (Lode.life (g (R.yardOf e)) false).node, R.stock, R.bond, id, R.stockOf⟩
abbrev Secrets.star : (R.star g).Secrets := ⟨fun _ => false, s.y, s.data⟩
abbrev Drawn (Y : ∀ j, Yard (V j) Report (Tail j)) : Type := ∀ j, Master (Tail j) × (Fin (Y j).size → (Y j).Print)
variable (R) in
def pre {c : Star.Layer (all Y (lane Report))} (φ : Drawn Y → c.State) (w : ∀ j, (Y j).model.Root) : RA (Joint.Pre (R.star g) c) := (each fun j => (Y j).prints (w j)).bind fun u => let a e := wide (any _) (u (R.yardOf e)).2 (R.slot e)
  (each fun e => ((Y _).model.side (a e)).asExperimentStep).bind fun v => .done ((default, fun _ => (default, ()), φ u), fun e => (a e).1, fun e => ([], fun _ => v e))
abbrev programs := Program.all (I := lane Report) fun j => earlyProgram (Y j).blank (any j)
variable (x) in
abbrev tells := leakOfAll fun j => (Y j).tells (x j)
variable (x) in
def real (u : Drawn Y) : (plainly (services x any)).State := (fun j => (bare (u j).1, (u j).2), [])
variable (x) in
def feigned (u : Drawn Y) : ((programs any).layer (tells x)).State := ((fun j => ((bare (u j).1, fun _ _ => none), (u j).2), []), [])
theorem served_start {c φ} (w) : (Joint.served (R.pre any g (c := c) φ w) (s.star g)).start.run h = ((each fun j => (Y j).prints (w j)).run h).bind fun u => ((roots s).run h).bind fun made =>
    ((each fun e => tie s made e (wide (any _) (u (R.yardOf e)).2 (R.slot e))).run h).map fun F => (default, (fun _ => (default, ()), fun j => (made j).2.1, F), φ u) := by
  simp only [Joint.served, Star.Layer.world, pre, Joint.filesFrom, roots, Ride.run_bind, each_sure, PMF.bind_bind, PMF.pure_bind, RandomizedOracleAlgorithm.run]
  refine congrArg _ (funext fun u => congrArg _ (funext fun made => congrArg (PMF.bind · _) ((each_map (h := h) (h' := h) (fun _ => id) fun e => ?_).trans (PMF.map_id _))))
  simp only [tie, Ride.run_bind, run_step, PMF.pure_bind, PMF.map_id, id]
theorem ends (room : ∀ j, 0 < (Y j).firsts none) (limits) : Below (service s x).world (R.keeper.world (Joint.also (plainly (services x any)) _) (Joint.served (R.pre any g (real x any) fun j => (x j).1) (s.star g)).start) limits 0 ∧
    Below (R.keeper.world (Joint.also ((programs any).layer (tells x)) _) (Joint.served (R.pre any g (feigned x any) fun j => (Y j).model.blank) (s.star g)).start) ((program s any).world (tells x)) limits 0 := by
  refine ⟨fun run E => prob_le fun h => (congrArg (eventProbability · E) ?_).trans_le le_self_add, .of_along fun h => ⟨fun _ _ _ σ σ' => σ' = ((σ.1, σ.2.1), σ.2.2), ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩⟩
  · have e : (service s x).start.run h = ((each fun j => master (Tail j) ((Y j).model.part false).anchor.2.leaves).run h).bind fun μ => ((roots s).run h).map fun made => (default, fun j => (made j).2.1, (fun j => bare (μ j), []), made) := by
      simp only [service, tied, Service.all, Ride.run_bind, PMF.bind_bind]
      rw [each_map (h := h) (g := fun j => ((Y j).service (x j)).start) (f := fun j => master (Tail j) ((Y j).model.part false).anchor.2.leaves) (fun j μ => (default, (), bare μ)) fun j => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_map ..), PMF.bind_map]
      exact congrArg _ (funext fun _ => PMF.pure_bind ..)
    refine (Ride.run_bind ..).trans (Eq.trans ?_ (Eq.symm ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (served_start ..)))))))
    erw [e, each_then (fun j => master (Tail j) ((Y j).model.part false).anchor.2.leaves) (fun j μ => each (gen (x j).1 μ)) fun _ => Prod.mk]
    simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    refine (PMF.bind_bind ..).trans (congrArg _ (funext fun μ => (PMF.bind_map ..).trans (Eq.trans (congrArg _ (funext fun made => ?_)) (PMF.bind_comm ..))))
    refine (copies_ahead s x any room μ _ _ _ _ _ _ (fun j _ => any j) fun j => ⟨(by exact ⟨⟨List.nodup_nil, Nat.zero_le _, Nat.zero_le _⟩, fun _ => ⟨by simp [Yard.bare], Nat.zero_le _⟩, rfl⟩), rfl⟩).trans ?_
    refine congrArg₂ _ (by simp [Ground.made, Ground.used, Yard.bare, show ∀ a e : ℕ, ¬(a ≤ e ∧ e < a) by omega]) (funext fun U => (bonds_ahead s x any made (Joint.served (R.pre any g (real x any) fun j => (x j).1) (s.star g)).start _ _ _ _ default).trans ?_)
    exact congrArg _ (funext fun F => Eq.symm (PMF.pure_bind ..))
  · rintro _ _ _ σ _ y rfl; exact .of (run_ask ..) (run_ask ..) (.pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ b - rfl; exact .of ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) ((congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans (Ride.run_bind ..)) (.both fun _ _ => .pure ⟨rfl, rfl⟩)
  · rintro _ _ _ σ _ t a rfl
    simp only [World.at, Veil.world, keeper, Star.Layer.world, Program.layer, program, Option.elim_some]
    cases σ.2.2[t]? <;> simp only [Option.elim, Ride.run_bind, PMF.bind_bind, RandomizedOracleAlgorithm.run, RandomizedOracleAlgorithm.withValues, PMF.pure_bind]; exacts [.pure ⟨rfl, rfl⟩, .both fun _ _ => .pure ⟨rfl, rfl⟩]
  refine .of ((Ride.run_bind ..).trans (congrArg (PMF.bind · _) (served_start ..))) rfl ?_
  simp only [Star.Layer.world, Program.begin, program, Program.all, Ride.run_bind, PMF.bind_bind, PMF.bind_map]
  rw [each_map (g := fun j => (earlyProgram (Y j).blank (any j)).start) (f := fun j => (Y j).prints (Y j).model.blank) _ fun j => Ride.run_map .., PMF.bind_map]
  simp only [comp_def, keeper, RandomizedOracleAlgorithm.run, RandomizedOracleAlgorithm.withValues, PMF.pure_bind]
  exact .both fun _ _ => .both fun _ _ => .both fun _ _ => .pure ⟨rfl, rfl, rfl⟩
variable (R) in
/-- **The party** that makes roots and bonds from what is opened. -/
def opener (M : ℕ) (L : (R.star g).Key → Digest) : Veil (all Y ((lane Report).also (ℕ → Side))) ((all Y (lane Report)).also R.Files) :=
  ⟨Entries, fun _ p => ((R.star g).more M L (cut L fun e => ([], fun _ => (p (R.yardOf e)).2.2 (R.slot e)))).bind fun y => .done (default, (fun _ => (default, ()), y.1), y.2), fun σ => (σ.lookup ·), fun _ => id, fun _ => some,
    fun σ b o => .done (o.getD (b.mode, .inl none, []), σ), fun _ t a => some (t, a), fun σ _ _ p => .done (p, σ)⟩
attribute [local irreducible] Star.more DeterministicOracleAlgorithm.evaluate in
theorem opener_both {c : Star.Layer (all Y (lane Report))} (φ w M L a) (none : ∀ u, c.laid (φ u) = fun _ => none) (start : ∀ h, RandomizedOracleAlgorithm.run h a = ((each fun j => (Y j).prints (w j)).run h).bind fun u =>
      ((each fun j => (Y j).model.opened (R.lists ((R.star g).coins L) j) (u j).2).run h).map fun o => (default, fun j => (default, (), o j), φ u)) (limits) : let W := (R.opener g M L).world ⟨c.State, c.laid, c.batch, c.part⟩ a
    Below (Joint.last (R.pre any g φ w) M L) W limits 0 ∧ Below W (Joint.last (R.pre any g φ w) M L) limits 0 := by
  intro W
  suffices e : ∀ h, W.start.run h = (Joint.last (R.pre any g φ w) M L).start.run h from ⟨same_start (Joint.laid c R.Files) (b := W.start) (fun h => (e h).symm) _, same_start (Joint.laid c R.Files) (a := W.start) e _⟩
  intro h
  have one j l U : ((Y j).model.opened (n := (Y j).size) l U).run h = (pure fun e => if lt : e < (Y j).size then (((Y j).model.side (U ⟨e, lt⟩)).evaluate h).cut (l e) else default : DeterministicOracleAlgorithm _).asExperimentStep.run h := by
    simp only [Lode.opened, Ride.run_bind, each_sure, PMF.pure_bind, run_step, evaluate_pure]; rfl
  have two (u : Drawn Y) := ((each_map (fun _ => id) fun j => (one j (R.lists ((R.star g).coins L) j) (u j).2).trans (PMF.map_id _).symm).trans (PMF.map_id _)).trans (each_sure ..)
  simp only [W, Veil.world, opener, Joint.last, Star.Layer.world, pre, Ride.run_bind, start, two, PMF.bind_bind, PMF.pure_map, none, Star.values_none, each_sure, PMF.pure_bind, RandomizedOracleAlgorithm.run]
  refine congrArg _ (funext fun u => congrArg (fun v => (((R.star g).more M L v).run h).bind _) (funext fun e => congrArg (Prod.mk []) (funext fun b => ?_)))
  have lt : R.slot e < (Y (R.yardOf e)).size := by have := R.early e; show _ < _ - 1 + 1 + _; omega
  simp only [evaluate_pure, wide, dif_pos lt, Side.cut]
  refine congrArg (Side.mk _ _ <| Tree.mk _ ·) (funext fun l => ite_congr rfl (fun m₀ => if_pos ?_) fun _ => rfl)
  obtain ⟨i, -, m⟩ := List.mem_flatMap.1 m₀; clear m₀; split at m; swap; · cases m
  obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
  exact List.mem_flatMap.2 ⟨i, List.mem_finRange _, by rw [if_pos ⟨rfl, rfl⟩, ← R.behind i]; exact m⟩
variable {most : ℕ} (small : ∀ j, (Y j).size ≤ most)
include good small in
theorem tame {c φ} (w) (none : ∀ u, c.laid (φ u) = fun _ => none) {turn} (few : ∀ σ, (∀ b, (c.batch σ b).QueryBound turn) ∧ ∀ i a, (c.part σ i a).QueryBound 0) (avoids : ∀ h ok, Lets' h ok → Seals ok → (∀ j y, (Y j).Begins y → ok y) → ∀ σ b, Avoids h ok (c.batch σ b))
    (seals : let Sealed σ := ∀ y, c.laid σ y ≠ Option.none → HasUse [6, 23, 24, 26] y; ∀ h σ, Sealed σ → (∀ b, ∀ y ∈ ((c.batch σ b).run h).support, Sealed y.2) ∧ ∀ i a, ∀ y ∈ ((c.part σ i a).run h).support, Sealed y.2) :
    Joint.Tame (R.pre any g (c := c) φ w) (∃ j, (Y j).Begins ·) (n * (most * (4 * once.start + 7)) + R.k * 2) turn := by
  refine ⟨⟨ManyProofsKit.qb_bind (qb_each fun j => qb_mono _ (prints_asks (good j) _) (Nat.mul_le_mul_right _ (small j))) fun _ => qb_done (qb_each fun _ => by exact fun _ _ => trivial) _, few⟩, fun h ok a b d => ⟨(Avoids.each fun j =>
    (early_avoids (x j) (any j) (good j) a fun y u => d y ⟨j, u⟩).1 _).bind fun _ _ => (Avoids.each fun _ => .step (only_side (a.statement _ _ _ _))).map _, avoids h ok a b fun j y u => d y ⟨j, u⟩⟩, fun h w m => ?_, seals⟩
  obtain ⟨u, -, m⟩ := mem_bind m; obtain ⟨v, m', rfl⟩ := mem_map_run m
  rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
  exact ⟨congrFun (none u), fun i _ => by simp only [Lode.side, sideOf, statementOf, evaluate_bind, evaluate_pure, Compiler.hash, List.length_append, length_digestBytes]⟩
omit [∀ j, Fintype (Tail j)] [∀ j, Nonempty (Tail j)] in
theorem first_some {k} {T : Fin k → VerifiableInference.Table} {y} : firstOf T y ≠ none ↔ ∃ e, T e y ≠ none := by simp [firstOf]
variable {places room abort guess once' M asks'} (good' : R.Good places room abort guess once' M asks') (cap shows : Fin n → ℕ) (b q : ℕ)
variable (R sizes once asks most once' M asks') in
/-- The queries that one yard meets: those for roots and bonds, and those of all yards. -/
def queries : ℕ := q + (R.m * (once'.start + 2) + R.k * (asks' + (M * 2 ^ 41 + 5)) + b * 0) + (n * (most * (4 * once.start + 9) + stepCost sizes once asks) + b * stepCost sizes once asks)
variable (R moves most abort guess once' M asks') in
def error (ε : Fin n → ℝ≥0∞) : ℝ≥0∞ := ∑ j, (openError moves (g j) (cap j) (shows j) b (R.queries sizes once asks most once' M asks' b q) + ε j + b * ((4 * sizes.slots * (4 * sizes.slots * b) : ℕ) * (1 / 2 ^ 256))) +
  2 * Joint.bondError (R.star g) M abort guess once' asks' (n * (most * (4 * once.start + 7)) + R.k * 2) (stepCost sizes once asks) b q
variable {cap shows b q}
include good good' small
attribute [local irreducible] World.Near in
/-- **Yards under common roots.** The last premise is step C for each yard (Yard.guardsEarly). -/
theorem below {s s' : R.Secrets} (ready : Ready s (fun j => (x j).1) abort) (ready' : Ready s' (fun j => (Y j).model.blank) abort) (some : 2 ≤ once.start) (asked : 1 ≤ asks)
    (fit : ∀ j, (∀ i, ((Y j).budget i).batches ≤ cap j) ∧ shows j ≠ 0 ∧ places j ≤ shows j * (bounds j).opens ∧ cap j + shows j ≤ (bounds j).serves ∧ cap j ≤ b) {p} {ε : Fin n → ℝ≥0∞}
    (guards : ∀ j, Below (earlyAt (x j) ((Y j).model.blank, (x j).2) (any j)) (earlyAt (x j) (Y j).blank (any j)) ⟨(Y j).takes, b, R.queries sizes once asks most once' M asks' b q + (Y j).size * 2, p⟩ (ε j)) :
    Below (service s x).world ((program s' any).world (tells x)) (Limits.all (fun j => (Y j).takes) b q p) (R.error moves g most abort guess once' M asks' cap shows b q ε) := by
  have roots : Joint.Good (R.star g) (∃ j, (Y j).Begins ·) room abort guess once' M asks' := by
    refine ⟨good'.stock, good'.bond, fun e c => ?_, fun τ j => ?_, fun e y ⟨d, u⟩ => ?_, by rintro _ ⟨_, ⟨_, ⟨_, rfl | ⟨-, rfl⟩⟩ | ⟨_, _, rfl | ⟨-, rfl⟩⟩⟩ | ⟨_, _, _, rfl⟩⟩ <;> exact ⟨_, _, rfl⟩⟩
    · unfold Bond.order; rw [show (R.bond e).front = false from R.behind e]; cases c; exacts [(good'.shapes e).1.trans (congrArg (·.2) ((good _).model.copied _).1.1).symm, (good'.shapes e).2]
    · have := (good'.few τ).2 j; simpa only [Star.atStock, R.behind, Bool.not_false] using this
    replace u : y = first ((R.bond e).configuration ++ d) := u.trans (by rw [show (R.bond e).label = _ from (good'.named e).1]; rfl)
    refine ⟨?_, fun j b => begins_off (good'.labels j) y b ⟨_, u⟩⟩
    rintro ⟨j, ⟨_, b | ⟨_, b⟩⟩ | ⟨i, m, d', v⟩⟩
    exacts [((good j).model.begins _ y b).1 ⟨_, u⟩, (((good j).guard _).begins _ y b).1 ⟨_, u⟩, ((good'.named e).2 j i m).ne _ _ (first_inj (u.symm.trans v))]
  have steady {c φ w} {t : R.Secrets} (r : Ready t w abort) : Joint.Ready (R.pre any g (c := c) φ w) (t.star g) abort := fun e h _ m u v => by
    obtain ⟨a, k, m⟩ := mem_bind m; obtain ⟨_, m', rfl⟩ := mem_map_run m
    rw [each_sure, PMF.mem_support_pure_iff] at m'; subst m'
    obtain ⟨μ, -, k⟩ := mem_bind (mem_each k (R.yardOf e)); obtain ⟨U, k, is⟩ := mem_map_run k
    have early := R.early e; have lt : R.slot e < (Y (R.yardOf e)).size := by show _ < _ - 1 + 1 + _; omega
    have := mem_each k ⟨_, lt⟩; rw [gen, decide_eq_false (by show ¬_ < R.slot e; omega)] at this
    refine r e h μ _ ?_ u v
    simpa only [id, wide, dif_pos lt, is] using this
  have bare {k} : firstOf (fun (_ : Fin k) _ => (none : Option Digest)) = fun _ => none := funext fun _ => List.findSome?_eq_none_iff.2 fun _ _ => rfl
  have blank u : ((programs any).layer (tells x)).laid (feigned x any u) = fun _ => none := by simp only [Program.layer, Program.all, earlyProgram, Yard.program, feigned, bare]
  have t := tame (R := R) any good g small (φ := real x any) (fun j => (x j).1) (fun _ => rfl) (turn := stepCost sizes once asks) (fun σ => ⟨fun _ => qb_done (qb_done ((early_asks (x _) _ (good _)).1 _ _ _) _) _, fun i _ => by
      simp only [plainly, Service.all]; cases σ.2[i]? <;> trivial⟩) (fun h ok a b d σ _ => (((early_avoids (x _) _ (good _) a (d _)).2.1 b _ _ _).map _).map _) fun _ _ _ => ⟨fun _ _ _ _ c => absurd rfl c, fun _ _ _ _ _ c => absurd rfl c⟩
  have t' := tame (R := R) any good g small (φ := feigned x any) (fun j => (Y j).model.blank) blank (turn := stepCost sizes once asks) (fun σ => ⟨fun _ => qb_done (qb_done ((early_asks _ _ (good _)).2 _ _ _ _) _) _, fun i _ => by
      simp only [Program.layer, Program.all]; cases σ.2[i]?; · trivial
      cases σ.1.2[i]?; exacts [trivial, qb_done (qb_done (opens_quiet ..) _) _]⟩) (fun h ok a b d σ _ => (((early_avoids _ _ (good _) a (d _)).2.2 _ _ _ _).map _).map _) fun h σ k => by
    have lays j := early_lays (h := h) _ (any j) (good j) (σ := σ.1.1 j) (c := 0) (new := fun e y => (σ.1.1 j).1.2 e y = none) ⟨[], le_rfl, fun _ _ a c => absurd a c⟩
    have keep {j c} {τ : (earlyProgram (Y j).blank (any j)).State} (u : Spent c τ.1.2 fun e y => (σ.1.1 j).1.2 e y = none) y (m : firstOf (fun i => (earlyProgram (Y i).blank (any i)).laid (update σ.1.1 j τ i)) y ≠ none) : HasUse [6, 23, 24, 26] y := by
      obtain ⟨i, m⟩ := first_some.1 m
      by_cases c : i = j; swap; · rw [update_of_ne c] at m; exact k y (first_some.2 ⟨i, m⟩)
      subst c; rw [update_self] at m; obtain ⟨e, m⟩ := first_some.1 m
      exact by_contra fun no => no (u.choose_spec.2 e y (by_contra fun c => no (k y (first_some.2 ⟨i, first_some.2 ⟨e, c⟩⟩))) m).2
    refine ⟨fun b y m => ?_, fun i a y m => ?_⟩
    · obtain ⟨_, m', rfl⟩ := mem_map_run m; obtain ⟨z, u, rfl⟩ := mem_map_run m'; exact keep ((lays _).1 _ _ _ z u).1
    simp only [Program.layer, Program.all] at m
    cases e : σ.2[i]? <;> rw [e] at m; · cases (PMF.mem_support_pure_iff ..).1 m; exact k
    obtain ⟨_, m', rfl⟩ := mem_map_run m
    cases e : σ.1.2[i]? <;> rw [e] at m'; · cases (PMF.mem_support_pure_iff ..).1 m'; exact k
    obtain ⟨z, u, rfl⟩ := mem_map_run m'; exact keep ((lays _).2 _ _ _ z u).2.choose_spec.1
  have bonded := Joint.bonds_below roots t t' (steady ready) (steady ready') (limits := Limits.all (fun j => (Y j).takes) b q p)
    (ε := ∑ j, (openError moves (g j) (cap j) (shows j) b (R.queries sizes once asks most once' M asks' b q) + ε j + b * ((4 * sizes.slots * (4 * sizes.slots * b) : ℕ) * (1 / 2 ^ 256)))) fun L => by
    let l := R.lists ((R.star g).coins L)
    have side := Star.all_below (I := (lane Report).also (ℕ → Side)) (fun j => (Y j).tells (x j)) (q := q + (R.m * (once'.start + 2) + R.k * (asks' + (M * 2 ^ 41 + 5)) + b * 0)) (first := most * (4 * once.start + 9) + stepCost sizes once asks)
      (fun j => meet (Y j).blank (any j) (good j) (opened_asks (l j)) ⟨by have := Nat.mul_le_mul_right (4 * once.start + 9) (small j); simp only [Nat.mul_add] at this ⊢; omega, le_add_self⟩ b) (fun j => early_asks _ _ (good j))
      fun j => (opened_below (any j) (good j) (g j) some asked (fit j).1 (fit j).2.1 (fit j).2.2.2.1 (fit j).2.2.2.2 (fun e => ⟨fun place m => by
        obtain ⟨_, u₀, v⟩ := List.mem_flatten.1 m; obtain ⟨i, -, u⟩ := List.mem_flatMap.1 u₀; clear u₀; split at u; swap; · cases u
        obtain ⟨rfl, -⟩ := ‹_ ∧ _›
        refine (good'.shapes i).1 ▸ (good'.bond i).within _ false place ((List.mem_append.1 u).elim (fun u => List.mem_flatten.2 ⟨_, u, v⟩) fun u => ?_)
        obtain ⟨y, u', rfl⟩ := List.mem_map.1 u; exact List.mem_singleton.1 v ▸ u', ((good'.few _).1 j e).trans (fit j).2.2.1⟩) (guards j)).near
    have two {σ : Fin n → Type} (w : ∀ j, (Y j).model.Root) (φ : ∀ j, Master (Tail j) × (Fin (Y j).size → (Y j).Print) → σ j) (U : ∀ j, σ j → _) (e : ∀ j u, U j (φ j u) = u.2) h : (each fun j => (((Y j).prints (w j)).bind fun u => .done ((default : Commitment), (), φ j u)).bind fun a => ((Y j).model.opened (l j) (U j a.2.2)).bind fun o => .done (a.1, (a.2.1, o), a.2.2)).run h =
        ((each fun j => (Y j).prints (w j)).run h).bind fun u => ((each fun j => (Y j).model.opened (l j) (u j).2).run h).map fun o j => (default, ((), o j), φ j (u j)) := by
      rw [← each_then (fun j => (Y j).prints (w j)) (fun j u => (Y j).model.opened (l j) u.2) fun j u o => ((default : Commitment), ((), o), φ j u)]
      exact congrArg (RandomizedOracleAlgorithm.run h <| each ·) (funext fun j => (Ride.assoc ..).trans (congrArg _ (funext fun u => by rw [← e j u]; rfl)))
    let S := Service.all (I := (lane Report).also (ℕ → Side)) fun j => (earlyService (x j) (any j)).also ((Y j).model.opened (l j) ·.2)
    let P := Program.all (I := (lane Report).also (ℕ → Side)) fun j => (earlyProgram (Y j).blank (any j)).also ((Y j).model.opened (l j) ·.2)
    have a := (opener_both any g (real x any) (fun j => (x j).1) M L S.start (fun _ => rfl) (fun h => (Ride.run_map ..).trans ((congrArg (PMF.map _) (two (σ := fun j => (earlyService (x j) (any j)).State) (fun j => (x j).1) (fun _ u => (Yard.bare u.1, u.2)) (fun _ => Prod.snd) (fun _ _ => rfl) h)).trans
      ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..))))) (Limits.all (fun j => (Y j).takes) b q p)).1
    have c := (opener_both any g (feigned x any) (fun j => (Y j).model.blank) M L (P.begin (tells x)) blank (fun h => (congrArg (RandomizedOracleAlgorithm.run h) (Ride.assoc ..)).trans ((Ride.run_map ..).trans ((congrArg (PMF.map _) (two (σ := fun j => (earlyProgram (Y j).blank (any j)).State) (fun j => (Y j).model.blank) (fun _ u => ((Yard.bare u.1, fun _ _ => none), u.2)) (fun _ => Prod.snd) (fun _ _ => rfl) h)).trans
      ((PMF.map_bind ..).trans (congrArg _ (funext fun _ => PMF.map_comp ..)))))) (Limits.all (fun j => (Y j).takes) b q p)).2
    have mid := Veil.nearFrom (w := R.opener g M L) (c := plainly S) (c' := P.layer (tells x)) (a := S.start) (a' := P.begin (tells x)) (asks := true) (cost := 0) (admits' := fun m => (Y m.1).takes m.2) ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ k => ⟨fun _ => rfl, fun _ e => Option.some.inj e ▸ k⟩,
      fun _ _ _ _ e => ⟨rfl, Option.some.inj e ▸ rfl⟩⟩ (fun _ _ => qb_done (Joint.more_bound roots ..) _) side.near
    have := (a.trans mid).trans c
    rwa [zero_add, add_zero] at this
  have := ((ends s any g (fun j => (good j).room none) _).1.trans (Veil.nearFrom (w := R.keeper) (asks := true) (cost := 0) (first := 0) (q := q) (admits' := fun m => (Y m.1).takes m.2) ⟨fun _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ k => ⟨fun _ => rfl, fun _ e => Option.some.inj e ▸ k⟩,
    fun _ _ _ _ e => ⟨rfl, Option.some.inj e ▸ rfl⟩⟩ (fun _ _ => trivial) bonded.near)).trans (ends s' any g (fun j => (good j).room none) _).2
  rwa [zero_add, add_zero] at this
end Roots
end FlashProve.Compiler.Yards
