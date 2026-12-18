-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideLinkTop.lean: the service with links and roots has zero knowledge. -/
import KL.RideLinkHides
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference Counted Prob HashCore HashCore.ZK
attribute [-simp] evaluate_hash
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {R : ι → Rider (protocol honest.first).Name Secrets T.Randomness} {l : List ι} {later : LinkStrategies protocol Secrets Tape} {budget : LinkBudget}
  {G has leak admits bounds sizes abort moves asks opens} {g : Given honest R G has leak admits bounds sizes abort moves asks}
section
variable {A : Type} {n b : ℕ} {t t' : List Served} {a a' e e' : List A} {s s' : Served}
def since (t : List Served) : ℕ := (t.reverse.takeWhile (· ≠ .link)).count .batch
def look (t : List Served) (a : List A) (i : ℕ) : Option A := (batchAt t i).bind (a[·]?)
theorem look_old (c : t.count .batch = a.length) {i} (m : t[i]? = some .batch) : look (t ++ [s]) (a ++ e) i = look t a i := by
  obtain ⟨lt, m'⟩ := List.getElem?_eq_some_iff.1 m
  have : (t.take i).count .batch < a.length := by
    rw [← c]; conv_rhs => rw [← List.take_append_drop i t, List.drop_eq_getElem_cons lt, m']
    simp
  simp only [look, batchAt, List.getElem?_append_left lt, m, if_true, List.take_append_of_le_length lt.le, Option.bind_some, List.getElem?_append_left this]
theorem look_new (c : t.count .batch = a.length) : look (t ++ [.batch]) (a ++ e) t.length = e[0]? := by simp [look, batchAt, c, List.getElem?_append_right]
/-- The turns and bit checks above and below. -/
structure Keeps (n b : ℕ) (t : List Served) (a : List A) (t' : List Served) (a' : List A) : Prop where
  length : t'.length = t.length + n
  links : t'.count .link = t.count .link
  counts : t.count .batch = a.length ∧ t'.count .batch = a'.length
  room : since t < b → since t' ≤ since t + n
  same : ∀ i, t[i]? = some .batch → t'[i + n]? = some .batch ∧ look t' a' (i + n) = look t a i
theorem Keeps.next (k : Keeps n b t a t' a') (kinds : s = s' ∧ e = e' ∨ s = .refused ∧ s' = .batch ∧ b ≤ since t) (u : [s].count .batch = e.length) (v : [s'].count .batch = e'.length) :
    Keeps n b (t ++ [s]) (a ++ e) (t' ++ [s']) (a' ++ e') := by
  obtain ⟨p, q, c, r, w⟩ := k
  refine ⟨by simp [p]; omega, ?_, by simp only [List.count_append, List.length_append, c, u, v, and_self], ?_, fun i m => ?_⟩
  · obtain ⟨rfl, -⟩ | ⟨rfl, rfl, -⟩ := kinds <;> simp [q]
  · unfold since at *
    obtain ⟨rfl, -⟩ | ⟨rfl, rfl, x⟩ := kinds <;> (try cases s) <;> simp at * <;> omega
  by_cases lt : i < t.length
  · rw [List.getElem?_append_left lt] at m
    rw [look_old c.1 m, look_old c.2 (w i m).1, List.getElem?_append_left (by omega)]; exact w i m
  obtain rfl : i = t.length := by have := (List.getElem?_eq_some_iff.1 m).1; simp at this; omega
  obtain rfl : s = .batch := by simpa using m
  obtain ⟨rfl, rfl⟩ | ⟨⟨⟩, -⟩ := kinds
  rw [← p, look_new c.1, look_new c.2]; simp
end
theorem Sim.skip {α β : Type} {h h' S} {x : α} {b : ROA β} {Q : α → β → Prop} (r : ∀ y ∈ (b.run h').support, Q x y) : Sim h h' S (.done x) b Q := fun F G C _ le => by
  simp only [RandomizedOracleAlgorithm.run, expect_pure, cost, zero_add]
  rw [← expect_const (b.run h') (F x), ← expect_const (b.run h') (C x), ← expect_add]
  exact expect_mono_support _ fun y m => le x y (r y m)
theorem ahead_within {I : Interface} {F C : Type} (s : Service I) (link after) (h : Hash) : ∀ (l : List I.Mode) j σ, j + l.length ≤ budget.batches →
    (inTurn (fun σ a => ((s.linking (LinkFile := F) (Current := C) link after).within budget).batch σ a [] >>= fun y => pure (y.1, y.2.2)) (l.map some) (List.replicate j .batch, none, σ)).run h =
    ((inTurn (fun σ a => s.batch σ a [] >>= fun y => pure (y.1, y.2.2)) l σ).run h).map fun y => (y.1.map (some ∘ .inl), List.replicate (j + l.length) .batch, none, y.2)
  | [], _, _, _ => Eq.symm (PMF.pure_map ..)
  | a :: l, j, σ, le => by
    have yes : budget.Allows (List.replicate j .batch) (some a) := by simp [LinkBudget.Allows, List.takeWhile_replicate] at le ⊢; omega
    have ih σ := ahead_within s link after h l (j + 1) σ (by simp at le; omega)
    simp only [List.map_cons, inTurn, List.replicate_succ', List.length_cons, Nat.add_right_comm j 1, ← Nat.add_assoc] at ih ⊢
    conv_lhs => enter [2, 1, 1]; simp only [LinkingService.within, if_pos yes]
    simp only [bind, pure, run_bind, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, PMF.map_bind, PMF.pure_map, Service.linking, Option.elim] at ih ⊢
    erw [run_map, run_map, PMF.bind_map, PMF.bind_map]
    refine congrArg _ (funext fun y => ?_)
    dsimp only [Function.comp]
    erw [ih, PMF.bind_map]; rfl
variable (k : GivenLinks later g budget.links opens) {x : Secrets} {r : T.Randomness}
section
variable (honest R l later budget x)
abbrev realL := (serviceWithLinks honest R l later budget x).world
abbrev aheadL := (((wider honest R).linkingService (widerLater honest R later) x).within (widerBudget budget l.length)).ahead (l.map (some ∘ Sum.inr))
abbrev wideL := (aheadL honest R l later budget x).world.extend (cuttingWithLinks honest R l budget).remembering
def lifted (s : Commitment × (proofsOnly (T.Mode ⊕ ι) (List ProofFiles) Report).ahead.Published × (aheadOf honest R x l).State) : Commitment × (Linked (T.Mode ⊕ ι) Report).ahead.Published × (aheadL honest R l later budget x).State :=
  (s.1, (s.2.1.1, List.map (some ∘ .inl) s.2.1.2), List.replicate l.length .batch, none, s.2.2)
theorem start_lifted (h) : (aheadL honest R l later budget x).start.run h = ((aheadOf honest R x l).start.run h).map (lifted honest R l later budget x) := by
  have := fun link after σ => ahead_within (budget := widerBudget budget l.length) (F := List ProofFiles) (C := ℕ × later.Fresh) ((wider honest R).service x) link after h (l.map .inr) 0 σ (by simp)
  simp only [List.map_map, List.length_map, Nat.zero_add] at this
  erw [run_bind, run_bind, run_map, PMF.bind_map, PMF.bind_bind]
  refine Eq.trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans ?_)) ((congrArg _ (run_bind ..)).trans (PMF.map_bind ..)).symm
  dsimp only [Function.comp]
  erw [run_map, run_map, this, PMF.map_comp, PMF.map_comp]; rfl
end
include k
theorem quietL (h m n fresh) : let side := honest.afterLink later n fresh
    Only h (¬ Foreign honest R ·) (side.release m x r) ∧ ∀ t texts names, Only h (¬ Foreign honest R ·) (side.prove m x r t texts names) := by
  have ⟨a, b⟩ := k.unlike m; have ⟨d, f⟩ := k.even m x r n fresh
  have via {N S : Type} (link : LinkProof N) (q) : ∀ (o : Option (Committed N S)) f part e, (proverVia link (some q) o f part e).attempts = q.attempts | some _, _, _, rfl => rfl
  exact (only_prove (lets g) _ _ (fun s => only_release (lets g) _ s _ a.1 a.2.1 (fun _ _ _ => (d ..).1) a.2.2.2) fun s part e => only_release (lets g) _ s _ (b part e).1 (b part e).2.1
    (fun u v w => Eq.mpr (congrArg (fun z : List Bytes → Bytes → Bytes → Attempts _ _ => (z s u v w).2.EvenLeaves) (via ..)) (d ..).2) (b part e).2.2.2).imp (·.bind (only_pure _)) fun k t texts names => k _ names (f t texts) (g.unlike m).2.2
theorem sim_stepsL {hR hV S} {red : List Redirect} (query : ∀ y ∉ S, hV ((red.lookup y).getD y) = hR y) (rest : ∀ y ∉ S, ¬ Foreign honest R y → hV y = hR y) {e : List (ProofFiles × List Bytes × List Report)} (len : e.length = l.length) (scheduler adversary n view) :
    Sim hR hV S ((realL honest R l later budget x).steps scheduler adversary n view ([], none, r, [])) ((wideL honest R l later budget x).steps scheduler adversary n view (([], red, []), List.replicate l.length .batch, none, r, e)) Eq := by
  refine Sim.steps (ok := fun _ => True) (R := fun s s' => ∃ t c a t' a' log, s = (t, c, r, a) ∧ s' = ((log, red, t), t', c, r, a') ∧ (∀ q ∈ log, q.2 = hR q.1) ∧ Keeps l.length budget.batches t a t' a')
    (fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_ (fun _ _ _ => trivial) adversary n view _ _
    ⟨[], none, [], _, e, [], rfl, rfl, nofun, by simp, by simp [List.count_replicate], by simp [len], by simp [since, List.takeWhile_replicate], nofun⟩
  · rintro _ _ ⟨t, c, a, t', a', log, rfl, rfl, logged, keeps⟩ y
    cases u : List.lookup y log with
    | some d =>
      refine Sim.query (k := fun d => (d, t, c, r, a)) (y := (d, (log, red, t), t', c, r, a')) ?_ fun _ => ⟨(logged _ (Twin2.mem_of_lookup _ _ _ u)).symm, t, c, a, t', a', log, rfl, rfl, logged, keeps⟩
      simp only [World.extend, Extension.remembering, u]
      rfl
    | none =>
      refine Sim.query (k := fun d => (d, t, c, r, a)) (y := (hV ((red.lookup y).getD y), ((y, hV ((red.lookup y).getD y)) :: log, red, t), t', c, r, a')) ?_
        fun off => ⟨(query y off).symm, t, c, a, t', a', _, rfl, rfl, List.forall_mem_cons.2 ⟨query y off, logged⟩, keeps⟩
      simp only [World.extend, Extension.remembering, u]
      rfl
  · rintro _ _ ⟨t, c, a, t', a', log, rfl, rfl, logged, keeps⟩ ⟨m, members⟩ -
    have same {α : Type} {d : DeterministicOracleAlgorithm α} (o : Only hR (¬ Foreign honest R ·) d) : Sim hR hV S d.asExperimentStep d.asExperimentStep Eq :=
      Sim.step fun off => (same_of_inputs _ fun y u => rest y (off y u) (o y u)).1.symm
    have back {B : Type} (package : ℕ → Option B) : let own := (members.zipIdx.filter (·.1.2)).map fun member => (member.1.1, package member.2)
        own = (VerifiableInference.Batch.mk m members).corrupted.zipIdx.map fun member => (member.1, own[member.2]?.bind (·.2)) := by
      rw [corrupted_eq ⟨m, members⟩ package]
      refine List.ext_getElem (by simp) fun j u v => ?_
      simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem?_eq_getElem u]
      rfl
    have move : budget.Allows t (m.map (Sum.inl (β := ι))) ↔ budget.Allows t m := by cases m <;> rfl
    by_cases yes : budget.Allows t m
    · have yes' : (widerBudget budget l.length).Allows t' (m.map (Sum.inl (β := ι))) := by
        cases m
        exacts [keeps.links.trans_lt yes, (keeps.room yes).trans_lt (Nat.add_lt_add_right yes _)]
      refine Sim.assoc (Sim.bind (R := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ ∃ c z, let s := if m.isSome then Served.batch else .link
        u.2.2 = (t ++ [s], c, r, a ++ z) ∧ v.2.2 = (t' ++ [s], c, r, a' ++ z) ∧ [s].count .batch = z.length) ?_ ?_)
      · simp only [serviceWithLinks, Service.also, Service.ahead, LinkingService.within, cuttingWithLinks, Extension.remembering, if_pos yes, if_pos yes']
        obtain _ | m := m
        · rw [keeps.links]
          refine Sim.bind (Sim.bind (R' := fun u v => u.1 = v.1 ∧ ∃ c, u.2 = (c, r, a) ∧ v.2 = (c, r, a')) (R := fun u v => u.1 = v.1 ∧ ∃ c, u.2 = (c, r, a) ∧ v.2 = (c, r, a')) ((Sim.quiet k.draw).bind fun f _ ⟨e, _⟩ => ?_) ?_) ?_
          · subst e
            refine (same (quietL (x := x) (r := r) k hR honest.first (t.count .link + 1) f).1).bind fun _ _ e => Sim.done ?_
            subst e; exact ⟨rfl, _, rfl, rfl⟩
          · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, c, rfl, rfl⟩; exact Sim.done ⟨rfl, _, rfl, rfl⟩
          · rintro ⟨_, _⟩ ⟨_, _⟩ ⟨rfl, c, rfl, rfl⟩; exact Sim.done ⟨rfl, rfl, c, [], by rw [List.append_nil]; rfl, by rw [List.append_nil]; rfl, rfl⟩
        refine Sim.bind (Sim.bind (R' := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ ∃ z, u.2.2 = (c, r, a ++ [z]) ∧ v.2.2 = (c, r, a' ++ [z])) (R := fun u v => u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ ∃ z, u.2.2 = (r, a ++ [z]) ∧ v.2.2 = (r, a' ++ [z])) ?_ ?_) ?_
        · obtain _ | ⟨j, f⟩ := c <;> refine (Sim.quiet (g.form.draws.2 m)).bind fun t _ ⟨e, _⟩ => ?_ <;> subst e <;>
            [refine (same ((quiet (x := x) (r := r) g hR m).2 t _ _)).bind fun _ _ e => Sim.done ?_; refine (same ((quietL (x := x) (r := r) k hR m j f).2 t _ _)).bind fun _ _ e => Sim.done ?_] <;> subst e <;> exact ⟨rfl, rfl, _, rfl, rfl⟩
        · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨rfl, rfl, z, rfl, rfl⟩; exact Sim.done ⟨rfl, rfl, _, rfl, rfl⟩
        · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨rfl, rfl, z, rfl, rfl⟩; exact Sim.done ⟨rfl, rfl, c, [z], rfl, rfl, rfl⟩
      · rintro ⟨file, package, _⟩ ⟨_, _, _⟩ ⟨rfl, rfl, c, z, rfl, rfl, u⟩
        refine Sim.skip fun y v => ?_
        obtain rfl := (PMF.mem_support_pure_iff ..).1 v
        erw [if_pos (move.2 yes)]
        exact ⟨Prod.ext rfl (Prod.ext rfl (back package)), _, c, _, _, _, log, rfl, by cases m <;> rfl, logged, keeps.next (.inl ⟨rfl, rfl⟩) u u⟩
    simp only [realL, Service.world, serviceWithLinks, Service.also, LinkingService.within, if_neg yes]
    refine Sim.skip fun y v => ?_
    obtain ⟨_, u₀, v⟩ := mem_bind v
    obtain ⟨w, u, rfl⟩ := mem_map_run u₀
    obtain rfl := (PMF.mem_support_pure_iff ..).1 v
    erw [if_neg (mt move.1 yes)]
    suffices ∃ s z, w.2.2 = (t' ++ [s], c, r, a' ++ z) ∧ Keeps l.length budget.batches (t ++ [.refused]) (a ++ []) (t' ++ [s]) (a' ++ z) by
      obtain ⟨s, z, e, q⟩ := this
      refine ⟨Prod.ext rfl (Prod.ext rfl ((back fun _ => none).trans (List.map_congr_left fun _ _ => Prod.ext rfl ?_))), _, c, _, _, _, log, rfl, congrArg (_, ·) e, logged, List.append_nil a ▸ q⟩
      simp
    simp only [Service.ahead, LinkingService.within, cuttingWithLinks, Extension.remembering] at u
    split at u
    swap
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 u
      exact ⟨_, [], by rw [List.append_nil]; rfl, keeps.next (.inl ⟨rfl, rfl⟩) rfl rfl⟩
    rename_i yes'
    obtain _ | m := m
    · exact absurd (keeps.links.symm.trans_lt yes') yes
    obtain ⟨_, u₁, rfl⟩ := mem_map_run u
    obtain ⟨_, u₂, e⟩ := mem_map_run u₁
    obtain _ | _ := c <;> obtain ⟨_, -, u₃⟩ := mem_bind u₂ <;> obtain ⟨_, -, e'⟩ := mem_map_run u₃ <;> rw [e, e'] <;> exact ⟨_, [_], rfl, keeps.next (.inr ⟨rfl, rfl, not_lt.1 yes⟩) rfl rfl⟩
  · rintro _ _ ⟨t, c, a, t', a', log, rfl, rfl, logged, keeps⟩ j y
    have u : (realL honest R l later budget x).part (t, c, r, a) j y = .done (look t a j, t, c, r, a) := by
      simp only [Service.world, serviceWithLinks, Service.also, LinkingService.within, look]; cases batchAt t j <;> rfl
    have v : (aheadL honest R l later budget x).world.part (t', c, r, a') j y = .done (look t' a' (j + l.length), t', c, r, a') := by
      simp only [Service.world, Service.ahead, LinkingService.within, look, List.length_map]; cases batchAt t' _ <;> rfl
    simp only [World.extend, Extension.remembering, cuttingWithLinks, Option.elim]
    erw [u, v]
    refine Sim.done ⟨?_, t, c, a, t', a', log, rfl, rfl, logged, keeps⟩
    dsimp only; split <;> rename_i e
    exacts [(keeps.same j e).2.symm, by simp only [look, batchAt, if_neg e, Option.bind_none]]
variable {limits : Limits (Option T.Mode)} (run : Run ((Linked T.Mode Report).also (List Made)) limits)
section
omit k
variable (honest R l later budget x r)
def restL (c p) := (realL honest R l later budget x).steps run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } ([], none, r, [])
def realAtL (items : List (Item honest R)) := (honest.release honest.first x r).asExperimentStep.bind fun a => (makeAll honest R x r (items.map fun z => ⟨z.1, z.2.1⟩)).asExperimentStep.bind fun b => restL honest R l later budget x r run a.1 (a.2, b)
def wideRestL (c p s) := (wideL honest R l later budget x).steps run.scheduler (run.adversary c p) run.batchCount { commitment := c, published := p } s
def afterL (s : Commitment × _ × (aheadL honest R l later budget x).State) := ((cuttingWithLinks honest R l budget).remembering.start s.1 s.2.1).bind fun y => wideRestL honest R l later budget x run s.1 y.1 (y.2, s.2.2)
end
def stepsL (valid : honest.Valid x) (items : List (Item honest R)) (nd : (items.map (·.1)).Nodup) (fine : ∀ z ∈ items, Fine honest R z) : let l := items.map (·.1)
    Steps (·.2.2) (planAll honest R x r items) (lawOf (ghosts l.length)) (Foreign honest R) (realAtL honest R l later budget x r run items)
      (fun K => (begun honest R x r l items K).asExperimentStep.bind (afterL honest R l later budget x run ∘ lifted honest R l later budget x))
      (fun K => (begun honest R x r l items K).bind fun s => .done (Short s.2.1)) (3 * l.length) (2 * asks + 4 + l.length * (4 * asks + 22)) (limits.queries + limits.batches * asks) :=
  let old := stepsAt (r := r) g (limits := ⟨fun _ _ => True, 0, 0, 0⟩) ⟨fun _ => none, fun _ _ => .stop, 0, nofun, fun _ _ => trivial, le_rfl⟩ valid items nd fine
  { rest o := restL honest R (items.map (·.1)) later budget x r run o.1.1 (o.1.2, o.2.1)
    Extra := {e : List (ProofFiles × List Bytes × List Report) // e.length = (items.map (·.1)).length}
    rest' e o red := wideRestL honest R (items.map (·.1)) later budget x run o.1.1 (o.1.2, o.2.1) (([], red, []), List.replicate (items.map (·.1)).length .batch, none, r, e.1)
    fresh := old.fresh
    marks := old.marks
    few := old.few
    sim _ _ _ o e _ a b := by unfold restL wideRestL; exact sim_stepsL k a b e.2 _ _ _ _
    real h := by
      simp only [planAll, asking_lift]
      simp only [asking_bind, asking_pure, evaluate_bind, evaluate_pure, (both_at g h).1, realAtL, run_bind, run_step, PMF.pure_bind, makeAll, evaluate_mapM, List.map_map, Function.comp_def, Strategies.release]
      exact fun k => by rw [list_real g h _ _ items 0 k]
    wide h K m := by
      refine ⟨?_, (old.wide h K m).2⟩
      obtain ⟨len, yes, no⟩ := list_wide (r := r) (K := K) g h valid items 0 K fine (fun m => by rw [Nat.zero_add]) fun j lt => (ghosts_facts _).2.2 K m j (by simpa using lt)
      simp only [planAll, asking_lift]
      simp only [asking_bind, asking_pure, evaluate_bind, evaluate_pure, List.append_nil]
      refine fun k => ⟨⟨((wideAll honest R x r items K).evaluate h).map bitCheckOf, by simp [len]⟩, ?_⟩
      rw [← (yes k).1, ← (yes k).2, run_bind, run_step, PMF.pure_bind]
      simp only [begun_at, evaluate_bind, evaluate_pure, Strategies.release]
      simp only [afterL, lifted, Function.comp_def, cuttingWithLinks, List.filterMap_map, Option.bind_some, Sum.getLeft?_inl, List.filterMap_eq_map', Extension.remembering, cutting, bind, pure, run_bind, run_step,
        RandomizedOracleAlgorithm.run, PMF.pure_bind, evaluate_mapM, List.zip_map_right, List.map_map]
      rfl
    cost h o := by
      refine (steps_cost (W := realL honest R _ later budget x) (ok := fun _ => True) (P := fun _ => True) (turn := asks) (fun _ => rfl) (fun _ _ _ => ⟨by simp [Service.world, cost], fun _ _ => trivial⟩)
        (fun ⟨t, c, s⟩ _ ⟨m, _⟩ _ => ⟨cost_le h _ _ (qb_done ?_ _), fun _ _ => trivial⟩) (fun ⟨t, c, s⟩ _ j _ => ⟨cost_le h _ 0 ?_, fun _ _ => trivial⟩) (fun _ _ _ => trivial) _ _ _ _ _ _ 0 trivial (run.bounded ..)).trans
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ run.few) _)) <;> simp only [Service.world, serviceWithLinks, Service.also, LinkingService.within]
      swap; · cases batchAt t j <;> trivial
      split; swap; · trivial
      obtain _ | m := m <;> refine qb_done (qb_done ?_ _) _
      · exact Nat.zero_add asks ▸ ManyProofsKit.qb_bind k.draw fun f => qb_done (FewAlg.queryBound (k.turn x s.1 _ f).1) _
      obtain _ | ⟨j, f⟩ := c <;> refine Nat.zero_add asks ▸ ManyProofsKit.qb_bind (g.form.draws.2 m) fun _ => qb_done (FewAlg.queryBound (Q := Any) ?_) _
      exacts [(g.turn x s.1).2 .., (k.turn x s.1 j f).2 ..] }
omit run
theorem nearL (valid : honest.Valid x) (nd : l.Nodup) : (realL honest R l later budget x).Near (wideL honest R l later budget x) limits
    (VerifiableInference.Prob ((aheadOf honest R x l).start.bind fun s => .done (Short s.2.1)) {p | p} +
      (3 * l.length * (2 * asks + 4 + l.length * (4 * asks + 22) + 3 * l.length + (limits.queries + limits.batches * asks)) : ℕ) * (1 / 2 ^ 256)) := fun run => distance_le fun E => by
  have a : VerifiableInference.Prob ((realL honest R l later budget x).experiment run.scheduler run.adversary run.batchCount) E =
      expect (lawOf honest.sample) fun r => expect (lawOf (drawItems honest R l)) fun items => VerifiableInference.Prob (realAtL honest R l later budget x r run items) E := by
    simp only [← prob_quiet (items_facts g l).1, ← prob_quiet g.form.draws.1]
    refine MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) ?_
    have := (items_facts g l).2.2 h
    have e : (realL honest R l later budget x).experiment run.scheduler run.adversary run.batchCount = honest.sample.bind fun r => (honest.release honest.first x r).asExperimentStep.bind fun a =>
        (roots honest R l x r).bind fun b => restL honest R l later budget x r run a.1 (a.2, b) :=
      (Ride.assoc ..).trans ((Ride.assoc ..).trans ((Ride.assoc ..).trans ((Ride.assoc ..).trans (congrArg _ (funext fun _ => (Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..)))))))
    simp only [e, roots, realAtL, bind, pure, run_bind, run_step, RandomizedOracleAlgorithm.run, PMF.pure_bind, PMF.bind_bind, this, PMF.bind_map, Function.comp_def,
      run_quiet h (fun _ _ => false) _ (items_facts g l).1]
    rfl
  have b : VerifiableInference.Prob ((wideL honest R l later budget x).experiment run.scheduler run.adversary run.batchCount) E =
      VerifiableInference.Prob ((aheadOf honest R x l).start.bind (afterL honest R l later budget x run ∘ lifted honest R l later budget x)) E := by
    rw [show (wideL honest R l later budget x).experiment run.scheduler run.adversary run.batchCount = (aheadL honest R l later budget x).start.bind (afterL honest R l later budget x run) from
      (Ride.assoc ..).trans (congrArg _ (funext fun _ => Ride.assoc ..))]
    exact MeasureTheory.lintegral_congr fun h => congrArg (eventProbability · E) (by rw [run_bind, run_bind, start_lifted, PMF.bind_map]; rfl)
  rw [a, b, prob_begun g, prob_begun g, ← add_assoc, ← expect_add]
  refine (expect_mono _ fun r => ?_).trans_eq ((expect_add ..).trans (congrArg _ (expect_const ..)))
  rw [← expect_add]
  refine (expect_mono_support _ fun items mem => ?_).trans_eq ((expect_add ..).trans (congrArg _ (expect_const ..)))
  obtain ⟨rfl, fine⟩ := (items_facts g l).2.1 items mem
  refine (at_draw (stepsL k run valid items nd fine) (ghosts_facts _).1 rfl E).trans (add_le_add (add_le_add le_rfl (expect_mono _ fun K => prob_mono fun h => le_of_eq ?_)) le_rfl)
  rw [run_bind, run_step, run_step, PMF.pure_bind, eval_bind]; rfl
omit k in
variable (g) in
include g in
theorem short_le (valid : honest.Valid x) : VerifiableInference.Prob ((aheadOf honest R x l).start.bind fun s => .done (Short s.2.1)) {p | p} ≤ hidingError (widerBounds bounds abort) (widerSizes sizes moves asks) 1 l.length 0 := by
  have zk : (aheadOf honest R x l).world.SimulatedBy ((wider honest R).simulator.ahead (l.map Sum.inr) ([], [])) (widerLeak leak x) ⟨widerAdmits admits, 0, 0, 0⟩
      (hidingError (widerBounds bounds abort) (widerSizes sizes moves asks) 1 (0 + l.length) 0) := ahead_hides _ (later := []) _ (List.forall_mem_map.2 fun _ _ => ⟨rfl, rfl⟩) fun run => by
    have := (Twin2.atAll (wider honest R) _ (widerHides g) (widerForm g) (.inr (Option.isSome_of_eq_some has)) x valid run).1
    exact this.trans_eq (congrArg₂ (hidingError _ _ · · 0) g.one.1 (congrArg (0 + ·) (List.length_map _)))
  have le := (le_max_left _ _).trans ((le_iSup _ {view | Short view.published}).trans (zk ⟨fun _ => .none, fun _ _ => .stop, 0, nofun, fun _ _ => trivial, le_rfl⟩))
  rw [Nat.zero_add] at le
  refine le_trans (prob_mono fun h => le_of_eq ?_) ((tsub_le_iff_right.1 le).trans (le_of_eq ((congrArg _ ?_).trans (add_zero _))))
  · show _ = eventProbability (((aheadOf honest R x l).start.bind fun s => .done ({ commitment := s.1, published := s.2.1 } : ServiceView (proofsOnly (T.Mode ⊕ ι) (List ProofFiles) Report).ahead)).run h) _
    rw [run_map, run_map, event_map', event_map']; rfl
  · refine le_antisymm (event_none fun view m ⟨f, mem, short⟩ => ?_) zero_le
    obtain ⟨s, u, e⟩ := (PMF.mem_support_bind_iff ..).1 m
    obtain rfl := (PMF.mem_support_pure_iff ..).1 e
    obtain ⟨s, v, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
    obtain ⟨a, -, w⟩ := (PMF.mem_support_bind_iff ..).1 v
    obtain ⟨b, w', e⟩ := (PMF.mem_support_bind_iff ..).1 w
    obtain rfl := (PMF.mem_support_pure_iff ..).1 e
    exact absurd (ideal_long l _ b w' f mem) (not_le.2 short)
/-- **Zero knowledge of the service with links and roots.** -/
theorem hidesWithLinks {limits : Limits T.Mode} (room : budget.links * opens ≤ bounds.spare) (valid : honest.Valid x) (nd : l.Nodup) (same : limits.admits = admits) :
    ZeroKnowledgeBy (simulatorWithLinks honest R l later budget) (serviceWithLinks honest R l later budget x) (leakWithLinks (leak x)) limits.withLinks
      (errorWithLinks budget bounds sizes abort moves asks l.length limits.batches limits.queries) := by
  subst same
  have zk b q p : (aheadL honest R l later budget x).world.SimulatedBy ((((wider honest R).linkingSimulator (widerLater honest R later) fun _ => none).within (widerBudget budget l.length)).ahead (l.map (some ∘ Sum.inr)) (some ([], [])))
      (leakWithLinks (widerLeak leak x)) (Limits.withLinks ⟨widerAdmits limits.admits, b, q, p⟩) (hidingErrorWithLinks (widerBounds bounds abort) (widerSizes sizes moves asks) 1 (widerBudget budget l.length) (b + l.length) q) :=
    ahead_hides _ (later := some []) _ (List.forall_mem_map.2 fun _ _ => ⟨rfl, PMF.pure_map ..⟩) fun run => by
    have := (Twin2.atAllL (wider honest R) (widerLater honest R later) ⟨widerAdmits limits.admits, b + (l.map (some ∘ Sum.inr (α := T.Mode))).length, q, p⟩ (widerBudget budget l.length) (widerHides g) (widerForm g) (widerHidesLinks k) (widerFormLinks k) room
      (.inr (Option.isSome_of_eq_some has)) x valid run).1
    exact this.trans_eq (congrArg₂ (hidingErrorWithLinks _ _ · _ · q) g.one.1 (congrArg (b + ·) (List.length_map _)))
  have simulated := extended (cuttingWithLinks honest R l budget).remembering (remembering_asks (b := l.length * (2 * asks + 32)) ⟨fun _ _ => qb_done ((cut_asks g).start ..) _, fun _ _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial⟩)
    (each := 0) (fun _ _ _ _ => trivial) (Limits.withLinks ⟨widerAdmits limits.admits, limits.batches, limits.queries, limits.parts⟩) (zk limits.batches (limits.queries + (1 + limits.batches) * (l.length * (2 * asks + 32))) limits.parts)
  have e : (Limits.withLinks ⟨widerAdmits limits.admits, limits.batches, limits.queries, limits.parts⟩).on (cuttingWithLinks honest R l budget).remembering.mode = limits.withLinks :=
    congrArg (Limits.mk · _ _ _) (funext fun | none => rfl | some _ => rfl)
  rw [e, show (fun b : VerifiableInference.Batch (Option T.Mode) => leakWithLinks (widerLeak leak x) ⟨(cuttingWithLinks honest R l budget).remembering.mode b.mode, b.members⟩) = leakWithLinks (leak x) from funext fun | ⟨none, _⟩ => rfl | ⟨some _, _⟩ => rfl] at simulated
  exact fun run => ((Extending.nearServiceHides (nearL k valid nd) simulated (remembering_consistent _ _ _ _)) run).imp_left fun le => le.trans (add_le_add le_rfl (add_le_add (short_le g valid) le_rfl))
end FlashProve.Compiler.Ride
