-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalJoinGroupServes.lean: branches under roots are served in every run, and each twin passes. After KL/FinalJoinRootsServes. -/
import KL.FinalJoinRootsServes
import KL.FinalJoinGroup
import KL.YardsServe
noncomputable section
namespace KL.Final.Branching.Proof
open KL.Klv KL.Bridge KL.Ends KL.Paths FlashProve FlashProve.Compiler VerifiableInference HashCore.F128 Function
open scoped ENNReal Classical
variable {G : Branching} {x : G.Secrets} (hands : G.Hands x)
def outward (j) (l : List (VerifiableInference.Shown G.interfaceAsRun)) : List (VerifiableInference.Shown (G.branch j).interfaceAsRun) := l.filterMap fun b => if e : b.1.1 = j then some (e ▸ b.1.2, b.2.1.1, b.2.2) else none
def inward (j) (l : List (VerifiableInference.Shown (G.taggedFace.also (Fin G.n → Indexed Tag)))) : List (VerifiableInference.Shown ((G.branch j).taggedFace.also (Unit → Indexed Tag))) := l.filterMap fun b => if e : b.1.1 = j then some (e ▸ b.1.2, b.2.1.1, b.2.2) else none
/-- The walk of the public programs, seen from one branch. -/
theorem walk_at {h σ inner outer τ} (w : G.front.Walk h σ inner outer τ) : (∀ j, (G.branch j).front.Walk h (σ j) (inward j inner) (outward j outer) (τ j)) ∧ inner.map (fun b => (b.1.1, b.2.1.2)) = outer.map fun b => (b.1.1, b.2.1.2) := by
  induction w with
  | nil => exact ⟨fun _ => .nil, rfl⟩
  | snoc m file own _ a b ih =>
    subst a b; obtain ⟨i, m⟩ := m; obtain ⟨ih, e'⟩ := ih
    simp only [List.map_append, List.map_cons, List.map_nil, e', front, evaluate_bind, evaluate_pure, inward, outward, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, update_self, update_idem, and_true] at ih ⊢
    intro j; by_cases e : i = j
    · subst e; simp only [dif_pos, update_self]; exact Front.Walk.snoc (w := (G.branch i).front) m file.1 own (ih i) rfl rfl
    simp only [dif_neg e, update_of_ne (Ne.symm e), List.append_nil]; exact ih j
theorem made (h j) : G.making.evaluate h j = (G.branch j).making.evaluate h () := by
  simp only [making, evaluate_bind, evaluate_pure, evaluate_mapM, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (show j.1 < (List.finRange G.n).length by simp), List.getElem_finRange, Option.map_some, Option.getD_some]; rfl
theorem keeps [Lifetime] (m l) (y : G.limits.admits m l) : Joining.Proof.plainTakes (x (route x m l).1) (route x m l).2 (l.map ((scores x).tag (route x m l))) ∧ (⟨(route x m l).1, (route x m l).2.map (fun m => ⟨m.1, ((G.branch _).member _).standsFor m.2⟩) id⟩ : G.Mode) = m :=
  (Joining.Proof.keeps (x m.1) m.2 l y).imp id (congrArg (Sigma.mk m.1))
theorem lane_at {β γ κ : Type} {f : β → Option γ} {key : β → κ} {j} (k : ∀ b, (f b).isSome ↔ key b = j) : ∀ {l : List β} {t b}, l[t]? = some b → key b = j → (l.filterMap f)[((l.map key).take t).count j]? = f b
  | _ :: _, 0, b, e, c => by cases e; obtain ⟨a, u⟩ := Option.isSome_iff_exists.1 ((k _).2 c); simp [u]
  | a :: l, t + 1, b, e, c => by
    have ih := lane_at k (l := l) (t := t) (by simpa using e) c
    by_cases q : key a = j
    · obtain ⟨z, u⟩ := Option.isSome_iff_exists.1 ((k a).2 q); simpa [u, q] using ih
    · simpa [Option.not_isSome_iff_eq_none.1 (mt (k a).1 q), q] using ih
variable (formed : G.Formed)
include formed
set_option maxHeartbeats 1600000 in
/-- **Statement 4, where the searches succeed.** -/
theorem found [Lifetime] : HoldsInEveryRun (unruled hands) G.limits fun h view => SearchesFind h → ∀ hash, endRule.on hash = h → G.Served x hash view := by
  have inner (model : Fin G.n → Indexed Tag) b p := Yards.Roots.holds (Y := fun j => Joining.Proof.yard (x j) fun _ => model j) (R := G.upon _ fun _ => rfl) (hands.at fun _ => id) (fun j => ((x j).1, fun g => (x j).2 g.1)) (b := b) (q := 0) (p := p)
    fun j => Joining.Proof.servesAt (formed.1 j) (fun tag => (Joining.Proof.handsAt (x j) tag (formed.1 j)).2) fun _ => model j
  have added := Front.holds (w := G.front) (outer := ⟨fun m => Joining.Proof.plainTakes (x m.1) m.2, Lifetime.turns, 2 ^ 64, 2 ^ 64⟩) (admits := fun m => Joining.Proof.taggedTakes (x m.1) m.2)
    (fun h σ m l y => by rw [show (G.front.call σ m).evaluate h = _ from evaluate_bind ..]; exact Joining.Proof.picked (formed.1 _) h _ m.2 l y) fun b p => Sealed.holds (first := G.making.asExperimentStep) (inner · b p)
  have all := Routing.holds (I := G.interfaceAsRun) (route := route x) (admits := G.limits.admits) (back := fun m => ⟨m.1, m.2.map (fun m => ⟨m.1, ((G.branch _).member _).standsFor m.2⟩) id⟩) keeps
    (HoldsInEveryRun.onRequests (I := G.interfaceAsRun) (change := (scores x).tag) added fun _ _ => id)
  rintro run _ view seen finds hash rfl
  obtain ⟨⟨u, ⟨m, k, roots, drawn, posted, μ, master, tied⟩, ⟨-, shown⟩, ⟨σ, walk⟩, parts⟩, back⟩ := all run _ view seen
  rw [Ride.run_step, PMF.mem_support_pure_iff] at m
  have whole := walk
  obtain ⟨walk, bonds⟩ := walk_at walk
  let h := endRule.on hash; let model := u.published.2
  have is j : (fun _ => model j) = (G.branch j).making.evaluate h := funext fun _ => (congrFun m j).trans (made h j)
  have stays : ∀ b ∈ view.batches, b.2.1.1.1 = b.1.1 := fun b a => congrArg (·.1) (back b a)
  let out (l : List (VerifiableInference.Shown G.interface)) := (ServiceView.onRequests (I := G.interfaceAsRun) (scores x).tag (asRun { view with batches := l })).batches
  have outer j l (sub : l ⊆ view.batches) : outward j (out l) = (ServiceView.onRequests (I := (G.branch j).interfaceAsRun) (Joining.scores (x j)).tag (asRun { only view j with batches := turns j l })).batches := by
    simp only [out, outward, turns, ServiceView.onRequests, asRun, List.map_map, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun b a => ?_
    obtain ⟨⟨i, _⟩, ⟨⟨i', _⟩, _⟩, _⟩ := b; obtain rfl : i' = i := stays _ (sub a)
    by_cases e : i' = j; exacts [by subst e; simp; exact fun _ _ _ => rfl, by simp [e]]
  have lanes : u.batches.map (·.1.1) = view.batches.map (·.1.1) := by
    have := congrArg (List.map (·.1)) bonds; simp only [ServiceView.onRequests, asRun, List.map_map, comp_def] at this; exact this.trans (List.map_congr_left stays)
  let u' j : ServiceView ((G.branch j).taggedFace.also (Unit → Indexed Tag)) := let v := Yards.Roots.only (Y := fun j => Joining.Proof.yard (x j) fun _ => model j) (R := G.upon _ fun _ => rfl) u.without j; { commitment := default, published := ((), fun _ => model j), batches := inward j u.batches, parts := v.parts }
  have walk' j := walk j; simp only [show ∀ j, outward j (ServiceView.onRequests (I := G.interfaceAsRun) (scores x).tag (asRun view)).batches = _ from fun j => outer j _ (.refl _)] at walk'
  refine ⟨stays, fun j => Joining.Proof.servedOf (formed.1 j) (u := u' j) finds (by rw [Ride.run_step, PMF.mem_support_pure_iff]; exact is j) (k j) (walk' j) ?_ (List.forall_mem_filterMap.2 fun b a c e => ?_), fun t b at' e => ?_⟩
  · intro v; rw [show v.batches = outward j (out view.batches) from (outer j _ (.refl _)).symm]
    show view.parts.filterMap _ = (u.parts.filterMap _).map _
    rw [show view.parts = _ from parts, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    simp only [comp_def, ServiceView.without]; erw [lanes]; split; swap; · rfl
    rename_i c; obtain ⟨b, at', c'⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans c)
    have o : (out view.batches)[a.1]? = some (b.2.1.1, b.2.1.2, b.2.2.map fun o => ((scores x).tag b.2.1.1 o.1, o.2)) := by simp only [out, ServiceView.onRequests, asRun, List.getElem?_map, at', Option.map_some]
    have key : (out view.batches).map (·.1.1) = view.batches.map (·.1.1) := by simp only [out, ServiceView.onRequests, asRun, List.map_map, comp_def]; exact List.map_congr_left stays
    have c'' : b.2.1.1.1 = j := (stays b (List.mem_of_getElem? at')).trans c'
    have := lane_at (f := fun b : VerifiableInference.Shown G.interfaceAsRun => if e : b.1.1 = j then some ((e ▸ b.1.2, b.2.1.1, b.2.2) : VerifiableInference.Shown (G.branch j).interfaceAsRun) else none) (key := (·.1.1)) (fun b => by split <;> simp [*]) o c''
    rw [key, dif_pos c''] at this
    simp only [Option.map_some]
    have o' : (ServiceView.onRequests (I := G.interfaceAsRun) (scores x).tag (asRun view)).batches[a.1]? = _ := o
    have t' : (outward j (out view.batches))[((view.batches.map (·.1.1)).take a.1).count j]? = some (c'' ▸ b.2.1.1.2, b.2.1.2.1, b.2.2.map fun o => ((scores x).tag b.2.1.1 o.1, o.2)) := by unfold outward; convert this
    rw [o', t']; rfl
  · split at e <;> cases e
    rename_i q; have := back b a; obtain ⟨⟨i, _⟩, ⟨⟨i', _⟩, _⟩, _⟩ := b; obtain ⟨p, q⟩ := q; dsimp only at p q; subst p q; exact eq_of_heq (Sigma.mk.inj this).2
  intro j
  let J := G.branch j; let Y := Joining.Proof.yard (x j) fun _ => model j
  have lt := (List.getElem?_eq_some_iff.1 at').1
  obtain ⟨c, here⟩ : ∃ c, u.batches[t]? = some c := ⟨_, List.getElem?_eq_getElem (by have := congrArg List.length lanes; simp at this; omega)⟩
  have twins : b.2.1.2.2 = c.2.1.2 := by have := congrArg (·[t]?) bonds; simp only [ServiceView.onRequests, asRun, List.getElem?_map, here, at', Option.map_some] at this; exact (congrArg (·.2) (Option.some.inj this)).symm
  have upTo n : ∃ τ, Joining.Proof.Walked (x j) h (fun _ => model j) (inward j (u.batches.take n)) (outward j (out (view.batches.take n))) τ := by
    obtain ⟨τ, w⟩ := (Joining.Roots.Proof.walk_take whole).2 n
    have w := (walk_at w).1 j; rw [show List.take n _ = out (view.batches.take n) by simp only [out, ServiceView.onRequests, asRun, List.map_take]] at w
    obtain ⟨rest, split⟩ : inward j (u.batches.take n) <+: inward j u.batches := (List.take_prefix ..).filterMap _
    exact ⟨_, (Joining.Proof.walked w (fun v e i s a => by
      have lt := (List.getElem?_eq_some_iff.1 (e ▸ a)).1
      have := (k j).1.1 i s (show (inward j u.batches)[i]? = _ from (congrArg (·[i]?) split.symm).trans ((List.getElem?_append_left lt).trans (e ▸ a)))
      have same : (inward j u.batches).take i = v.batches.take i := (congrArg (List.take i) split.symm).trans ((List.take_append_of_le_length lt.le).trans (congrArg _ e.symm))
      dsimp only at this ⊢; erw [← same]; exact this) ((k j).1.2.1.sublist (List.Sublist.filterMap _ ((List.take_sublist ..).filterMap _)))).1⟩
  have seen n : joined j (view.batches.take n) = ((inward j (u.batches.take n)).filterMap Y.joining).map fun z => (z.1.1, z.2.1, (Joining.Proof.adding h (fun _ => model j) z.1.1).shows z.2.2 (Joining.Proof.known h (fun _ => model j) z.1.1 z.2)) := by
    obtain ⟨_, w⟩ := upTo n; rw [← w.joins, outer j _ (List.take_subset ..), (Joining.Proof.turns_tagged _ _).1]; simp only [joined, asRun, List.map_map]; rfl
  have now : joined j [b] = ((inward j [c]).filterMap Y.joining).map fun z => (z.1.1, z.2.1, (Joining.Proof.adding h (fun _ => model j) z.1.1).shows z.2.2 (Joining.Proof.known h (fun _ => model j) z.1.1 z.2)) := by
    have p := seen (t + 1); rw [List.take_add_one, List.take_add_one, at', here] at p
    have a l l' : joined j (l ++ l') = joined j l ++ joined j l' := by simp only [joined, turns, Joining.joined, List.filterMap_append, List.map_append]
    have a' l l' : inward j (l ++ l') = inward j l ++ inward j l' := List.filterMap_append
    rw [a, seen, a'] at p; erw [List.filterMap_append, List.map_append] at p; exact List.append_cancel_left p
  have ahead : (joined j (view.batches.take t)).length = (Y.members (inward j (u.batches.take t))).length := by rw [seen, List.length_map, Yard.members, ← List.map_filterMap, List.length_map]
  have t₁ := tied t c here e; dsimp only at t₁
  rw [now, ahead, twins, List.head?_map]
  change (((inward j [c]).filterMap Y.joining).head?).elim _ _ at t₁
  cases z : ((inward j [c]).filterMap Y.joining).head? <;> erw [z] at t₁; · exact t₁
  rename_i y; obtain ⟨ν, kept, copies, files, one⟩ := t₁
  show if _ then _ else _; split <;> rename_i s
  swap; · erw [if_neg s] at one; exact one
  erw [if_pos s] at one; obtain ⟨file, from', there⟩ := one
  obtain ⟨a, copy, rest⟩ := Ride.mem_bind copies; obtain ⟨g, -, rest⟩ := Ride.mem_bind rest; obtain ⟨str, -, rfl⟩ := Ride.mem_map_run rest
  have k := Joining.Roots.Proof.takes (formed.1 j) (G.tie e) (G.tie (G.maker (G.rootOf e))) (G.same e) (hands.rows e) (hands.own e) (G.blank _) (G.blank e) hash (congrFun (is j) ()) y.1.1 (Star.mem_each drawn (G.rootOf e)) (master j) copy from' g.2
  have p : view.published = (fun j => (roots j).2.1, fun j => ((model j).tag, (model j).sealed)) := shown.trans (congrArg (·, _) posted)
  rw [p]; dsimp only; erw [files]; exact ⟨_, file, rfl, there, k⟩
end KL.Final.Branching.Proof
