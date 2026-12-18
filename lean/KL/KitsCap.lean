-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsCap.lean: a service without links is charged for the batches of its budget alone. After Star.Wrap.near and Node.trim. -/
import KL.StarShow
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride Posting Extending
variable {I : Interface} {M P Report : Type} {w : Wrap I M P} {left : w.State → ℕ}
theorem Wrap.tree_left (less : ∀ σ m, left (w.next σ m) + (w.pass σ m).isLeft.toNat ≤ left σ) (c : Layer I) (sched a b) : ∀ (D : Adversary w.face) k m v σ s, left σ ≤ m → (w.tree sched D k v σ).out (c.world a) m s = ((w.on c).world b).steps sched D k v (σ, s)
  | .stop, _, _, _, _, _, _ | .nextBatch _, 0, _, _, _, _, _ => by simp only [tree]; rfl
  | .sample n next, k, m, _, _, _, le => congrArg (RandomizedOracleAlgorithm.sample n) (funext fun i => tree_left less c sched a b (next i) k m _ _ _ le)
  | .query x next, k, m, v, σ, s, le => by
    rw [tree, lift_out]
    simp only [fun z v => tree_left less c sched a b (next z) k m v σ s le]
    show _ = (ask ((w.top σ x).or (c.laid s x)) x _).bind _
    cases w.top σ x; swap; · rfl
    simp only [ask, Option.elim, RandomizedOracleAlgorithm.withValues, Option.none_or]
    cases c.laid s x <;> rfl
  | .nextBatch next, k + 1, m, v, σ, s, le => by
    rw [tree, World.steps]
    obtain _ | x := sched v; · rfl
    show Tree.out _ (Sum.elim ..) .. = RandomizedOracleAlgorithm.bind (Sum.elim _ _ (w.pass σ x.mode)) _
    have := (less σ x.mode).trans le
    revert this; cases w.pass σ x.mode <;> intro u; swap; · exact tree_left less c sched a b (next _) k _ _ _ _ u
    obtain _ | m := m; · cases u
    exact Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_left less c sched a b (next _) k m _ _ _ (Nat.le_of_succ_le_succ u)).symm)))
  | .askPart t x next, k, m, v, σ, s, le => by
    rw [tree, World.steps]
    show _ = RandomizedOracleAlgorithm.bind ((w.place σ t).elim _ _) _
    cases w.place σ t
    exacts [tree_left less c sched a b (next _) k m _ _ _ le, Eq.symm ((Ride.assoc ..).trans (congrArg _ (funext fun y => (tree_left less c sched a b (next _) k m _ _ _ le).symm)))]
namespace Node
variable (A : Node Report)
/-- It refuses what the service would refuse. -/
def cap : Wrap A.face (Option A.T.Mode) (List ProofFiles) := let go (t : List Served) (m : Option A.T.Mode) := m.isSome ∧ t.count .batch < A.budget.batches
  ⟨List Served, none, fun _ p _ => .done (p, []), id, fun _ _ => none, fun t m => if go t m then .inl m else .inr (none, none), fun t m => t ++ [if go t m then .batch else .refused], batchAt⟩
variable {A} (none' : A.budget.links = 0)
include none'
theorem allows {t : List Served} (free : .link ∉ t) (m : Option A.T.Mode) : A.budget.Allows t m ↔ m.isSome ∧ t.count .batch < A.budget.batches := by
  cases m; · simp [LinkBudget.Allows, none']
  rw [LinkBudget.Allows, List.takeWhile_eq_self_iff.2 fun x m => by simpa using fun e : x = .link => free (List.mem_reverse.1 (e ▸ m))]; simp
theorem capped {x q p ε} (near : (A.service x).world.Near (A.program.world (A.tells x)) ⟨A.takes, A.budget.batches, q, p⟩ ε) (b) : (A.service x).world.Near (A.program.world (A.tells x)) ⟨A.takes, b, q, p⟩ ε := by
  have at' {t j i} (e : batchAt t j = some i) : i < t.count .batch ∧ j < t.length := by
    obtain ⟨m, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨lt, m⟩ := List.getElem?_eq_some_iff.1 m
    refine ⟨?_, lt⟩; conv_rhs => rw [← List.take_append_drop j t, List.drop_eq_getElem_cons lt, m]
    simp
  have full {n i} (lt : i < n) : batchAt (List.replicate n .batch) i = some i := by simp [batchAt, lt, lt.le]
  have inner n m := allows none' (t := List.replicate n .batch) (by simp) m
  simp only [List.count_replicate_self] at inner
  let c := plainly (A.service x); let c' := A.program.layer (A.tells x)
  have one : Below (c.world (A.service x).start) ((A.cap.on c).world (A.cap.begin c (A.service x).start)) ⟨A.takes, b, q, p⟩ 0 := .of_along fun h => by
    refine ⟨fun _ _ _ σ σ' => σ' = (σ.1, List.replicate (σ.1.count .batch) .batch, σ.2) ∧ .link ∉ σ.1, ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
    · rintro _ _ _ σ _ y ⟨rfl, k⟩; exact .pure ⟨rfl, rfl, k⟩
    · rintro _ _ _ ⟨t, σ⟩ _ ⟨m, members⟩ - ⟨rfl, k⟩
      simp only [c, World.at, Layer.world, Wrap.on, cap, plainly, Service.world, service, LinkingService.within, allows none' k]
      split <;> rename_i u; swap
      · exact .pure ⟨Prod.ext rfl (Prod.ext rfl (by rw [corrupted_eq ⟨m, members⟩ fun _ => (), List.map_map, List.map_map]; rfl)), by simp, by simpa using k⟩
      obtain _ | m := m; · cases u.1
      simp only [Sum.elim_inl, inner, u, and_self, if_true, bind, pure, Ride.run_map, PMF.map_comp]
      exact .maps fun y _ => ⟨rfl, by simp [List.replicate_succ'], by simpa using k⟩
    · rintro _ _ _ σ _ j y ⟨rfl, k⟩
      simp only [c, World.at, Layer.world, Wrap.on, cap, plainly, part_eq, look]
      cases e : batchAt σ.1 j; · exact .pure ⟨rfl, rfl, k⟩
      exact .pure ⟨by simp [full (at' e).1], rfl, k⟩
    refine .of (PMF.map_id _).symm (Ride.run_map ..) (.maps fun y m => ?_)
    obtain ⟨_, -, rfl⟩ := mem_map_run m; exact ⟨rfl, rfl, rfl, nofun⟩
  have two : Below ((A.cap.on c').world (A.cap.begin c' (A.program.begin _))) (A.program.world (A.tells x)) ⟨A.takes, b, q, p⟩ 0 := .of_along fun h => by
    refine ⟨fun _ _ _ σ' σ => ∃ l, σ' = (σ.1.2.1, (σ.1.1, List.replicate (σ.1.2.1.count .batch) .batch, σ.1.2.2), l) ∧ .link ∉ σ.1.2.1 ∧ σ.2.length = σ.1.2.1.length ∧ l.length = σ.1.2.1.count .batch ∧ ∀ j i, batchAt σ.1.2.1 j = some i → l[i]? = σ.2[j]?,
      ⟨fun _ => rfl, ?_, ?_, ?_⟩, fun _ _ => ?_⟩
    · rintro _ _ _ _ σ y ⟨l, rfl, k⟩
      simp only [World.at, Layer.world, run_ask]; exact .pure ⟨rfl, l, rfl, k⟩
    · rintro _ _ _ _ ⟨⟨L, t, σ⟩, told⟩ ⟨m, members⟩ - ⟨l, rfl, k, u, v, z⟩
      have old s j i (e : batchAt (t ++ [s]) j = some i) : batchAt t j = some i ∨ j = t.length ∧ i = t.count .batch ∧ s = Served.batch := by
        by_cases lt : j < t.length; · exact .inl (by simpa [batchAt, List.getElem?_append_left lt, List.take_append_of_le_length lt.le] using e)
        obtain rfl : j = t.length := by have := (at' e).2; simp at this; omega
        exact .inr (by simpa [batchAt, and_comm, eq_comm] using e)
      simp only [c', World.at, Layer.world, Wrap.on, cap, Program.layer, program, turn, allows none' k] at u v z ⊢
      split <;> rename_i y; swap
      · exact .pure ⟨Prod.ext rfl (Prod.ext rfl ((congrArg (List.map _) (List.zipIdx_map_fst 0 _).symm).trans List.map_map)), l, by simp [programAll], by simpa using k, by simp [u], by simp [v], fun j i e => (old _ j i e).elim (fun e => (z j i e).trans (List.getElem?_append_left (u ▸ (at' e).2)).symm) fun c => nomatch c.2.2⟩
      obtain _ | m := m; · cases y.1
      simp only [Sum.elim_inl, inner, y, and_self, if_true, tells, Prod.map, Ride.run_map, PMF.map_comp]
      refine .maps fun y _ => ⟨rfl, _, by simp [List.replicate_succ']; rfl, by simpa using k, by simp [u], by simp [v], fun j i e => ?_⟩
      obtain e | ⟨rfl, rfl, -⟩ := old _ j i e
      exacts [(List.getElem?_append_left (v ▸ (at' e).1)).trans ((z j i e).trans (List.getElem?_append_left (u ▸ (at' e).2)).symm), by simp [← u, ← v]]
    · rintro _ _ _ _ ⟨⟨L, t, σ⟩, told⟩ j y ⟨l, rfl, k⟩
      simp only [c', World.at, Layer.world, Wrap.on, cap, Program.layer, program, bitCheck]
      cases e : batchAt t j; · cases told[j]? <;> exact .pure ⟨rfl, l, rfl, k⟩
      rename_i i
      simp only [Option.elim_some, k.2.2.2 _ _ e, full (at' e).1]
      obtain _ | _ | r := told[j]?
      iterate 2 exact .pure ⟨rfl, l, rfl, k⟩
      simp only [Option.elim_some]
      rcases σ.2[i]? with _ | ⟨draft, _ | files⟩
      on_goal 2 => simp only [Ride.run_map, PMF.map_comp]; exact .maps fun _ _ => ⟨rfl, l, rfl, k⟩
      all_goals exact Lift.pure ⟨rfl, l, rfl, k⟩
    refine .of (Ride.run_map ..) (PMF.map_id _).symm (.maps fun y m => ?_)
    obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact ⟨rfl, rfl, [], rfl, nofun, rfl, rfl, nofun⟩
  refine Below.near fun run E => (one run E).trans ((add_zero _).trans_le (le_trans ?_ (add_le_add ((two run E).trans_eq (add_zero _)) le_rfl)))
  let root x y := A.cap.tree run.scheduler (run.adversary x y) run.batchCount { commitment := x, published := y } []
  have out (c : Layer A.face) a : (a.bind fun s => (root s.1 s.2.1).out (c.world a) A.budget.batches s.2.2) = ((A.cap.on c).world (A.cap.begin c a)).experiment run.scheduler run.adversary run.batchCount :=
    (congrArg _ (funext fun s => Wrap.tree_left (w := A.cap) (left := fun t : List Served => A.budget.batches - t.count .batch) (fun t m => by simp only [cap]; split <;> simp; omega) c _ a (A.cap.begin c a) _ _ _ _ _ _ (Nat.sub_le ..))).trans (Eq.symm (Ride.assoc ..))
  rw [← out, ← out]
  exact tree_near (W := c.world _) near root le_rfl (fun x y => Wrap.tree_ok (w := A.cap) (seen := fun (t : List Served) _ => t.count .batch) (fun t m _ => by simp only [cap]; split <;> simp) (fun _ _ _ _ _ e => (at' e).1)
    (fun v b m σ _ e => by simp only [cap] at e; split at e <;> cases e; exact run.fits v b m) _ _ _ _ _ _ _ (run.bounded x y)) E
end Node
end FlashProve.Compiler.Star
