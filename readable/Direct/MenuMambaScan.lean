-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The scan in the words of the rules. -/
import Direct.MenuMambaGeo
import Direct.ScanValue
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct.Mamba
open KL KL.Spec Model Readable.Menu Readable.Menu.Hybrid Function Finset
open KL.Super.Hybrid (head)
open Nemotron (tok cell)
open Scan (turn windowAt)
variable [Setting] [M : Outline] [Bd : Hybrid.Bounds]
/-- The steps only make tensors. -/
abbrev Mute {α} (m : V α) : Prop := Makes m fun _ => True
theorem Mute.bind {α β} {m : V α} {k : α → V β} (h : Mute m) (g : ∀ a, Mute (k a)) : Mute (m >>= k) := Makes.bind h fun a _ => g a
theorem Mute.require {b} : Mute (V.require b) := Makes.require.mono fun _ _ => trivial
theorem Mute.given {s u} : Mute (V.given s u) := Makes.given.mono fun _ _ => trivial
theorem Mute.numbered {a} : Mute (Atom.numbered.V a) := fun _ => gives_numbered.mono fun _ _ _ _ => trivial
theorem Mute.foldlM {α β} {k : β → α → V β} (h : ∀ b a, Mute (k b a)) (l : List α) (b) : Mute (l.foldlM k b) := by
  induction l generalizing b with
  | nil => exact .pure trivial
  | cons a l ih => exact (h b a).bind ih
theorem Mute.ite {α c} [Decidable c] {m m' : V α} (h : Mute m) (g : Mute m') : Mute (if c then m else m') := by split <;> assumption
syntax "mute_step" : tactic
macro_rules | `(tactic| mute_step) => `(tactic| first
  | exact Makes.pure trivial | exact Mute.require | exact Mute.given | exact Mute.numbered
  | (refine Mute.bind ?_ fun _ => ?_) | (refine Mute.foldlM (fun _ _ => ?_) _ _) | refine Mute.ite ?_ ?_)
macro "mute" : tactic => `(tactic| repeat' with_reducible mute_step)
theorem Mute.stored {a b c} : Mute (stored.V a b c) := by unfold Readable.stored.V; mute
theorem Mute.numbers {a b} : Mute (numbers.V a b) := by
  unfold Readable.numbers.V dense.V knownOn.V; rcases b with _ | ⟨_, _ | _⟩ <;> (dsimp only; mute)
theorem Mute.sumOver {a b} : Mute (sumOver.V a b) := by unfold Hybrid.sumOver.V; mute
theorem Mute.weighing {a b} : Mute (weighing.V a b) := by unfold Hybrid.weighing.V; mute
theorem Mute.name {a b} : Mute (name.V a b) := Mute.stored.bind fun _ => .pure trivial
theorem Mute.sparse {a b} : Mute (sparse.V a b) := Mute.numbers.bind fun _ => .pure trivial
theorem Mute.byEdges {a b c} : Mute (byEdges.V a b c) := Mute.sumOver.bind fun _ => Mute.sumOver.bind fun _ => .pure trivial
macro_rules | `(tactic| mute_step) => `(tactic| first
  | exact Mute.numbers | exact Mute.sumOver | exact Mute.weighing | exact Mute.name | exact Mute.sparse | exact Mute.byEdges)
theorem Mute.windows {a} : Mute (windows.V a) := by unfold Hybrid.windows.V; dsimp only; mute
theorem mute_scan {x bc k skip hots} : Mute (scan.V x bc k skip hots) := Mute.require.bind fun _ => Mute.name.bind fun _ => Mute.windows.bind fun _ =>
  Mute.bind (Mute.require.bind fun _ => Mute.sumOver.bind fun _ => .pure trivial) fun _ => Mute.stored.bind fun _ => .pure trivial
variable [Super.Hybrid.Shape] [S : Scene] [Classy S.B] [G : Geo] {Z : Zone} [Zn Z] {x : Both} {K : Masks} {η : Place} {e : Env} {D E : Dict} {m : Menu.View}
theorem In.append (l : ∀ u ∈ E.axes, ∀ i, Z.live u i) (h : Z.In D η) {ξ} (V : (E ++ D).Valid) (w : ∀ a ∉ E.axes, ξ a = η a) : Z.In (E ++ D) ξ :=
  have q : (E ++ D).axes = E.axes ++ D.axes := List.flatMap_append
  ⟨h.1, q ▸ List.forall_mem_append.2 ⟨fun u m => l u m _, fun v d => w v (fun z => (List.nodup_append.1 (q ▸ V.nodup)).2.2 v z v d rfl) ▸ h.2 v d⟩⟩
theorem turned (φ : Scan.Frame m []) (s : ∀ q ∈ E, (G.σ q.1, q.2.map moved) = q) (V : (G.keyed ++ atG E).Valid) (u : G.keyed ++ atG E ⊆ D)
    (h : Match D η e) (i : Z.In D η) : Match (atG E) (η ∘ turn) (e ∘ G.σ) ∧ Z.In (atG E) (η ∘ turn) := by
  have size (v) : (moved v).size = v.size := size_newName (fun _ => size_of_zip G.text.2) v
  have off q (c : q ∈ atG E) v (d : v ∈ q.2) : turn v = moved v := (φ.swap.2 v fun z =>
    (List.nodup_append.1 (show (G.keyed.axes ++ (atG E).axes).Nodup from List.flatMap_append ▸ V.nodup)).2.2 v (G.axes ▸ z) v (List.mem_flatMap.2 ⟨q, c, d⟩) rfl).symm
  have tgt q (c : q ∈ atG E) : (G.σ q.1, q.2.map moved) ∈ D := u <| by
    have := G.moves q; have := s q; simp only [List.cons_append, List.mem_cons, List.mem_append] at *; grind
  refine ⟨⟨fun v p => φ.swap.1.size v ▸ h.range _ (φ.swap.1.size v ▸ p), ok_σ h.ok, fun q c => ?_⟩, i.1, fun v c => ?_⟩
  · have := h.same _ (tgt q c); have j := index_map (η := η) (A := q.2) _ fun w _ => size w
    rw [index_congr (η := η ∘ turn) (ξ := η ∘ moved) fun v d => congrArg η (off q c v d)]
    exact ⟨this.1.trans j.1, j.2.symm.trans (this.2.trans (congrArg (· + 1) (G.top _)))⟩
  obtain ⟨q, c, d⟩ := List.mem_flatMap.1 c
  rw [comp_apply, off q c v d]
  obtain z | z := newName_cases text keys v
  · rw [show moved v = v from z]; exact i.2 v (List.mem_flatMap.2 ⟨q, u (List.mem_append_right _ c), d⟩)
  · exact Zn.text v (List.mem_append_left _ (List.of_mem_zip z).1) _
/-- The window of a token and a key. -/
def windowed (K : Masks) (x : Both) (e : Env) : ℤ := let a (k) := (K.sums (S.ahead k)).val x.W e
  if e Super.MambaRules.window = 0 then (K.sums S.past).val x.W e - a 0 else a 0 - a 1
def Windows (K : Masks) (Z : Zone) (x : Both) (hots : List Tensor.V) : Prop :=
  ∀ η e, Match (G.keyed ++ onHeads [windowD]) η e → Z.In (G.keyed ++ onHeads [windowD]) η → windowAt x.θ η hots = windowed K x e
omit [Zn Z] in
theorem away {v : Var} (h : v.name ∉ [0, 1, 2, 3, 4, 5, 8, 9, 10, 210, 211, 212]) {fs} (s : ∀ u ∈ fs, u.name ∈ [9, 10]) :
    v ∉ varsOf (tok S.B (S.g :: fs)) ∧ v ∉ varsOf (S.earlier fs) := by
  have g : S.g.name ∈ [8, 210] := G.group.vars.subset (.head _)
  have a : v ∉ varsOf (tok S.B (S.g :: fs)) := fun m => by
    have := s v; simp only [Free.tok, Free.token, List.mem_append, List.mem_cons] at *
    rcases m with (rfl | rfl | rfl | rfl | m) | rfl | m <;> simp_all
  refine ⟨a, fun m => (List.mem_append.1 (G.free fs m)).elim (fun m => ?_) a⟩
  obtain ⟨q, c, rfl⟩ := List.mem_map.1 (G.vars ▸ m :); have := G.listed.vars.subset (List.mem_map_of_mem c); simp_all
theorem val_away {z : Spec.Ex} {W} {e : Env} {v j} (h : v ∉ z.free) : z.val W (update e v j) = z.val W e :=
  z.val_free fun u m => update_of_ne (by rintro rfl; exact h m) ..
theorem vals_away {ixs} {e : Env} {v j} (h : v ∉ Spec.varsOf ixs) : vals (update e v j) ixs = vals e ixs := by
  induction ixs with
  | nil => rfl
  | cons q l ih =>
    refine congrArg₂ List.cons ?_ (ih fun m => h (List.mem_append_right _ m))
    cases q; swap; · rfl
    exact Aff.congr _ fun u m => update_of_ne (by rintro rfl; exact h (List.mem_append_left _ (by rwa [radix_vars'] at m))) ..
theorem summed_append {us vs : List Var} {f} {e : Env} : summed (us ++ vs) f e = summed us (summed vs f) e := by
  induction us generalizing e <;> simp [summed, *]
theorem summed_congr {vs : List Var} {f g} {e : Env} (h : ∀ e, Ok e → f e = g e) (o : Ok e) : summed vs f e = summed vs g e :=
  summed_rel (P := Ok) (R := Eq) (fun _ _ _ k => sum_congr rfl fun j m => k j (mem_range.1 m)) (fun _ p _ _ _ => p.update) h o
variable {i j : ℕ} {X bc wts : Atom.V} {skip : Tensor.V} {hots : List Tensor.V}
/-- **The scan.** -/
theorem makes_scan : Makes (scan.V X bc wts skip hots) fun a => ∀ {x : Both} {K Z A s} [Zn Z], K.Lacks [12] → Fit' K Z x G.keyed → (∀ a ∈ hots, Scan.Own a) →
    Windows K Z x hots → (Atom.sized.V X = A ∧ Z.Lights (onHeads [cD]) (Bounds' A)) →
    Zoned Z x (onHeads [cD]) X ((Super.stored S.B j "mamba/x/silu" S.channels).val x.W) →
    Zoned Z x (atG [sideD, stateD]) bc ((Super.stored S.B i "mamba/bc/shifted" S.states).val x.W) →
    Zoned Z x (onHeads [windowD]) wts ((Spec.Ex.leaf (cell i "mamba/steps/weights") (tok S.B S.heads ++ [.on [Super.MambaRules.window]])).val x.W) →
    Zoned Z x onHeads skip s → (∀ k, Super.MambaRules.window ∉ S.past.free ++ (S.ahead k).free ∧ Nemotron.Axis.state ∉ S.past.free ++ (S.ahead k).free) →
    Zoned Z x (onHeads [cD]) a fun e => (K.sums (S.scan i j)).val x.W e + s e * (Super.stored S.B j "mamba/x/silu" S.channels).val x.W e := by
  by_cases P : (X.Good ∧ bc.Good ∧ wts.Good) ∧ skip.Fair ∧ ∀ a ∈ hots, Scan.Own a; swap
  · exact mute_scan.mono fun _ _ _ _ _ _ _ _ _ _ o _ _ a b c d _ => (P ⟨⟨(fair_atom.1 a.fair).1, (fair_atom.1 b.fair).1, (fair_atom.1 c.fair).1⟩, d.fair, o⟩).elim
  refine (Scan.makes_scan P.1 P.2.1 P.2.2).mono fun a ⟨no, φ, sized, val⟩ x K Z A s _ lacks F _ win ⟨eA, lit⟩ hX hb hw hs fr => ?_
  rw [eA] at sized val
  refine ⟨⟨val.fair, fun η e m iz => ?_⟩, fun u v k c => lit u v k (sized ▸ ((bears_atom val.fair.axes).1 c).2)⟩
  have p : Proper (Readable.bare A) := by rw [← eA, P.1.1.fine.bare]; exact hX.fair.axes
  have side (k) (le : k ≤ 1) := Zoned.fix (Z := Z) (A := [side]) (D := atG [stateD]) Nemotron.Axis.side (hb.mono (by simp; exact .inl rfl))
    (Dict.valid (sideD :: atG [stateD])) le (Gate.free (KindZone.all [Hybrid.side]))
  have V := Dict.valid ((G.keyed ++ [windowD, stateD]) ++ onHeads [cD])
  have free : ∀ u ∈ (G.keyed ++ [windowD, stateD]).axes, ∀ i, Z.live u i := by
    rw [Dict.axes, List.flatMap_append]; exact List.forall_mem_append.2 ⟨keys_free, KindZone.all ([window] ++ (states ++ []))⟩
  rw [(val x.θ).2 η m.range]; beta_reduce
  rw [ind_pos (lit.alive p m.range iz), one_mul, (hs.mono (by part_of)).1.2 η e m iz, hX.1.2 η e m iz, add_comm,
    sumOn_perm (show List.Perm _ (G.keyed ++ [windowD, stateD]).axes by
      rw [Dict.axes, List.flatMap_append, ← Dict.axes, G.axes]; simpa using List.perm_middle.symm),
    m.sumOn' V (g := fun e => windowed K x e * (x.W (cell i "mamba/steps/weights") (vals (e ∘ G.σ) (tok S.B S.heads ++ [.on [Super.MambaRules.window]])) *
      x.W (cell i "mamba/bc/shifted") (vals (update (e ∘ G.σ) Nemotron.Axis.side 0) (tok S.B S.states)) * x.W (cell j "mamba/x/silu") (vals (e ∘ G.σ) (tok S.B S.channels))) *
      x.W (cell i "mamba/bc/shifted") (vals (update e Nemotron.Axis.side 1) (tok S.B S.states))) fun ξ e' u w => ?_]
  · push_cast; congr 2
    rw [Scene.scan, ← G.vars, val_sumsK F (V.sub (by simp)) keys_free iz.1 m.ok, List.map_append, summed_append]
    refine summed_congr (fun e o => ?_) m.ok
    have st (ε : Env) (k) : vals (update ε Nemotron.Axis.side k) (tok S.B S.states) = vals ε (tok S.B [S.g]) ++ [k, ε Nemotron.Axis.state] := by
      rw [show tok S.B S.states = tok S.B [S.g] ++ [.on [Nemotron.Axis.side], .on [Nemotron.Axis.state]] by simp [tok, Scene.states, Nemotron.each],
        vals_append, vals_away (away (fs := []) (by decide) nofun).1]; simp [update_of_ne (show Nemotron.Axis.state ≠ Nemotron.Axis.side by decide)]
    have aw (fs : List Var) (s : ∀ u ∈ fs, u.name ∈ [9, 10]) a b := And.intro
      ((vals_away (e := update e Super.MambaRules.window a) (j := b) (away (v := Nemotron.Axis.state) (by decide) s).1).trans (vals_away (away (by decide) s).1))
      ((vals_away (e := update e Super.MambaRules.window a) (j := b) (away (v := Nemotron.Axis.state) (by decide) s).2).trans (vals_away (away (by decide) s).2))
    have ex (z : Spec.Ex) (k) (h : z.free ⊆ S.past.free ++ (S.ahead k).free) a b :
        (K.sums z).val x.W (update (update e Super.MambaRules.window a) Nemotron.Axis.state b) = (K.sums z).val x.W e :=
      (val_away fun m => (fr k).2 (h (Masks.free_sums _ m))).trans (val_away fun m => (fr k).1 (h (Masks.free_sums _ m)))
    simp only [List.map, summed, st, Scene.heads, Scene.channels, vals_append, ← G.earlier [] _ nofun, ← G.earlier [head] _ (by simp),
      ← G.earlier [head, Nemotron.Axis.channel] _ (by simp), aw [] nofun, aw [head] (by simp), aw [head, Nemotron.Axis.channel] (by simp), windowed,
      ex _ 0 (List.subset_append_left ..), ex _ _ (List.subset_append_right ..), Scene.pairs, Scene.matched, Super.MambaRules.weight,
      Masks.sums_mul, Masks.sums_add, Masks.sums_sub, Masks.sums_sum, Masks.sums_leaf, Masks.masked_none (lacks.find (v := Nemotron.Axis.state))]
    simp [G.fixed, sum_range_succ, update_of_ne (show Super.MambaRules.window ≠ Nemotron.Axis.state by decide), vals_away (away (v := Nemotron.Axis.state) (by decide) (fs := []) nofun).1,
      vals_away (away (v := Nemotron.Axis.state) (by decide) (fs := []) nofun).2, mul_sum, sum_mul, add_mul, sum_add_distrib, -Finset.sum_range_succ]
    rw [sum_range_succ, sum_range_one, if_pos rfl, if_neg one_ne_zero]; congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have j := In.append free iz V w
  have T (E : Dict) s V sub := turned (E := E) φ s V sub u j
  obtain ⟨a₁, b₁⟩ := T [(head, hA), windowD] (still _) (Dict.valid _) (by part_of)
  obtain ⟨a₂, b₂⟩ := T [stateD] (still _) (Dict.valid _) (by part_of)
  obtain ⟨a₃, b₃⟩ := T [(head, hA), cD] (still _) (Dict.valid _) (by part_of)
  rw [win ξ e' (u.mono (by part_of)) (j.mono (by part_of)), hw.1.2 _ _ a₁ b₁, (side 0 (by omega)).1.2 _ _ a₂ b₂, hX.1.2 _ _ a₃ b₃,
    (side 1 le_rfl).1.2 ξ e' (u.mono (by part_of)) (j.mono (by part_of))]
  simp [Super.stored]
end Readable.Direct.Mamba
