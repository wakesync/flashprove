-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Committed limbs as cells of the rules, counts of live entries, and ranges. -/
import Direct.ClassPieces
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Menu.Said
open Direct Direct.Once Finset Function Model KL.Spec
open KL (Var Env Ok)
open KL.Nemotron (each Axis.limb)
open Format (adviceAxes limbsFor)
local notation "𝔽" => Direct.F
variable [Setting] {c : Scene} {a : Tensor.V} {us zs : List Label} {f : KL.Spec.World → Env → ℤ} {A : Axes} {W : KL.Spec.World} {e : Env} {E : Dict} {θ : Tabs 𝔽}
theorem counted_eq (n : (bare A).Nodup) (η) : counted A = sumOn (bare A) (fun ξ => ind (Alive A ξ)) η := by
  induction A generalizing η with
  | nil => simp [counted, bare, sumOn, Alive]
  | cons v A ih =>
    obtain ⟨o, n⟩ := List.nodup_cons.1 n
    rw [counted, List.map_cons, List.prod_cons, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← counted, ih n (update η { v with masks := [] } i), ← sumOn_smul]
    exact sumOn_congr' fun ξ _ k => by rw [show Alive (v :: A) ξ ↔ _ from List.forall_mem_cons, ind_and, k _ o, update_self]; rfl
/-- The number of live entries is a sum of gates. -/
theorem counted_val (s : E ⊆ c.D) (p : bare A = E.axes) (d : E.axes.Nodup) (z : c.Sizes A us) (k : ∀ u ∈ us, c.has u ∧ ∃ q ∈ c.D, q.1.name = u.1)
    (n : c.N θ W) (he : Ok e) : counted A = (summed (E.map (·.1)) (c.gate W us) e : ℤ) := by
  obtain ⟨η, m⟩ := c.valid.dict.place he
  rw [counted_eq (p ▸ d) η, p]
  exact m.over c.valid.dict s fun ξ e' r _ => by rw [Sees.alive z (fun u i => (k u i).2) n r, (c.right θ W n).gate r.ok fun u i => (k u i).1]
omit [Setting] in
theorem summed_congr {vs} {g h : Env → ℤ} (he : Ok e) (k : ∀ e', Ok e' → (∀ v ∉ vs, e' v = e v) → g e' = h e') : summed vs g e = summed vs h e := by
  induction vs generalizing e with
  | nil => exact k e he fun _ _ => rfl
  | cons v vs ih =>
    exact sum_congr rfl fun i m => ih (he.update (Nat.le_of_lt_succ (mem_range.1 m))) fun e' o u =>
      k e' o fun x n => (u x fun z => n (.tail _ z)).trans (update_of_ne (by rintro rfl; exact n (.head _)) ..)
omit [Setting] in
theorem summed_mul {vs} {g : Env → ℤ} (x : ℤ) : summed vs (fun e => x * g e) e = x * summed vs g e := by
  induction vs generalizing e <;> simp [summed, mul_sum, *]
def masksOn (K : Masks) (vs : List Var) : List KL.Spec.Ex := vs.filterMap fun v => (K.find v).map fun m => .leaf m.2 [.on [v]]
omit [Setting] in
theorem masked_sums {K : Masks} {vs x} (n : vs.Nodup) (he : Ok e) :
    (K.sums (.sums vs x)).val W e = summed vs (fun e => ((masksOn K vs).map (·.val W e)).prod * (K.sums x).val W e) e := by
  induction vs generalizing e with
  | nil => simp [masksOn, summed, Ex.sums]
  | cons v vs ih =>
    obtain ⟨o, n⟩ := List.nodup_cons.1 n
    refine sum_congr rfl fun i m => ?_
    have u := he.update (Nat.le_of_lt_succ (mem_range.1 m))
    rw [Masks.masked, masksOn, List.filterMap_cons]; cases K.find v; · exact ih n u
    rw [Option.elim, Ex.val_mul, show List.foldr .. = Ex.sums vs x from rfl, ih n u, ← summed_mul]
    exact summed_congr u fun e' _ k => by simp [k v o, masksOn, mul_assoc]
theorem within_iff {n ixs least most} : Rules.Hold { within := [(n, ixs, least, most)] } W ↔ ∀ e, Ok e → least ≤ W n (vals e ixs) ∧ W n (vals e ixs) ≤ most :=
  forall₂_congr fun e _ => ⟨fun h => h.within _ (.head _), fun h => ⟨nofun, nofun, List.forall_mem_singleton.2 h⟩⟩
variable [Outline] [Stating]
theorem Adds.among {least most} (h : Sees c a us zs f) (d : us.all fun u => c.has u → zs.any fun z => c.has z ∧ same u z) (le : least ≤ 0 ∧ 0 ≤ most) :
    Says c.N (StateT.lift (Format.between.V a least most (most - least))) fun W => ∀ e, Ok e → c.Open W us e → Among least most (f W e) := by
  classical
  choose! env m using fun η => c.valid.dict.env (η := η)
  have v θ W (n : c.N θ W) η e (m : Match c.D η e) : a.val θ η = if c.Open W us e then (f W e : 𝔽) else 0 := by
    split; exacts [(h.val θ W n η e m).1 ‹_›, (h.val θ W n η e m).2 (mt (opens d) ‹_›)]
  refine (between (φ := fun W η => if c.Open W us (env η) then f W (env η) else 0) h.fair h.big le fun θ W n η r =>
    ⟨v θ W n η _ (m η r), fun l => if_neg (mt (h.lit n (m η r)) l)⟩).congr fun θ W n => c.valid.dict.forall_iff fun η e k => ?_
  rw [← v θ W n η _ (m η k.range), v θ W n η e k]; split <;> simp [*]; exact ⟨0, le.1, le.2, by simp⟩
/-- **Limbs are a cell n of some world with the same weights.** -/
theorem Adds.cell {β limb most D} {k : Tensor.V → GV β} {R C} (n : Nm) (P E : Dict) (us) (pad : ∀ q ∈ P, q.1.top = 0) (cell : n.kind = .cell) (hD : ∀ q ∈ D, q.1.kind = .data)
    {J : KL.Spec.World → KL.Spec.World → Prop} (hJ : ∀ W U, Twin D W U → (∀ m ≠ n, U m = W m) → J W U) (tame : ∀ W U, J W U → Small U)
    (steady : ∀ θ W, c.N θ W → Based D W ∧ ∀ U, J W U → c.N θ U) (b : Sized (limb :: A)) (small : most ≤ 2 ^ 126) (s : P ++ E ⊆ c.D) (d : (P ++ E).axes.Nodup)
    (ax : (bare (adviceAxes limb A)).Perm (P ++ E).axes) (z : c.Sizes (adviceAxes limb A) us)
    (l : us.map (·.1, 0) ⊆ (P ++ E).map (·.1.name, 0) ∧ (P ++ E).map (·.1.name, 0) ⊆ us)
    (g : ∀ (w : Atom.V) X, (Sees (c.and X) w us us fun W => (KL.Spec.Ex.leaf n (each (E.map (·.1)))).val W) → Adds (c.and X).N (k w) R C) :
    Adds c.N (StateT.lift (Format.limbs.V limb A most) >>= k) R fun W =>
      ∃ U, J W U ∧ Rules.Hold { within := [(n, each (E.map (·.1)), 0, most)] } U ∧ C U := by
  classical
  set L := bare (adviceAxes limb A); set ixs := each (E.map (·.1)); have V := c.valid.dict
  let Rep (U : KL.Spec.World) (t : ℕ → 𝔽) := ∀ η e, Match c.D η e → t (index L η) = U n (vals e ixs)
  have pos q (m : q ∈ P ++ E) : 0 < volume q.2 := V.size q (s m) ▸ Nat.succ_pos _
  have vol : 0 < volume L := List.prod_pos (List.forall_mem_map.2 fun v m => let ⟨q, i, j⟩ := List.mem_flatMap.1 (ax.subset m)
    Nat.pos_of_ne_zero fun o => (pos q i).ne' (List.prod_eq_zero (List.mem_map.2 ⟨v, j, o⟩)))
  have one {η e ξ e'} (m : Match c.D η e) (m' : Match c.D ξ e') : vals e ixs = vals e' ixs ↔ index L η = index L ξ := by
    simp only [ixs, KL.Nemotron.vals_each, List.map_inj_left, List.forall_mem_map]
    exact ⟨fun h => index_congr fun v i => let ⟨q, i, j⟩ := List.mem_flatMap.1 (ax.subset i)
        index_inj m.range m'.range (pos q i) ((m.get (s i)).symm.trans (((List.mem_append.1 i).elim (fun p => (Nat.le_zero.1 (pad q p ▸ m.ok q.1)).trans
          (Nat.le_zero.1 (pad q p ▸ m'.ok q.1)).symm) (h q)).trans (m'.get (s i)))) v j,
      fun h q i => have i := List.mem_append_right P i; (m.get (s i)).trans ((index_congr fun v j => index_inj m.range m'.range vol h v (ax.symm.subset (List.mem_flatMap.2 ⟨q, i, j⟩))).trans (m'.get (s i)).symm)⟩
  have nodup := ax.nodup_iff.2 d
  refine (limbs (D := fun y => ∃ U, J y.1 U ∧ Rep U y.2 ∧ C U) b fun w B v => (g w (fun θ U => Rep U (w.entry θ))
    (.living _ us s (v 0).1 (B.1.1 ▸ ax) (fun _ _ => B.bears.1) z l fun θ W o η e m => ((v θ).2 η m.range).trans (congrArg _ (B.1.1 ▸ o.2 η e m)))).pull
    (fun y U => J y.1 U ∧ Rep U y.2) (fun θ y U o r => ⟨(steady θ _ o.1).2 U r.1, (congrArg (Rep U) o.2).mpr r.2⟩) (fun θ ⟨W, t⟩ o => ?_)
    fun _ _ _ ⟨U, x, y, z⟩ => ⟨U, ⟨x, y⟩, z⟩).congr fun θ W o => ⟨fun ⟨t, r, U, x, y, z⟩ => ⟨U, x, within_iff.2 fun e he => ?_, z⟩, fun ⟨U, x, y, z⟩ => ?_⟩
  · have (l : List ℕ) : ∃ x : 𝔽, ∀ η e, Match c.D η e → vals e ixs = l → t (index L η) = x := by
      by_cases h : ∃ η e, Match c.D η e ∧ vals e ixs = l
      · obtain ⟨η, e, m, rfl⟩ := h; exact ⟨_, fun ξ e' m' q => congrArg t ((one m' m).1 q)⟩
      · exact ⟨0, fun η e m q => (h ⟨η, e, m, q⟩).elim⟩
    choose x hx using this
    obtain ⟨_, i, key⟩ := n; cases cell
    obtain ⟨φ, h⟩ := (fill_field (i := i) key x).world (D := D) fun q m y => nomatch (hD q m).symm.trans y.2.1
    obtain ⟨p, q, same, -⟩ := h W (steady θ W o.1).1
    have r : J W (φ W) ∧ Rep (φ W) t := ⟨hJ _ _ ⟨p, funext₂ fun i key => same _ (by simp [KeyedAt, Keyed])⟩ fun ⟨_, _, _⟩ ne => same _ fun ⟨a, b, c⟩ => ne (by simp_all),
      fun η e m => (hx _ η e m rfl).trans (q _).symm⟩
    exact ⟨_, r, fun z => ⟨_, r.1, r.2, z⟩⟩
  · obtain ⟨η, m⟩ := V.place he
    exact (among_small (tame _ _ x ..) (by norm_num) small).1 (y η e m ▸ r _ (volume_bare ▸ index_lt m.range vol))
  · have (j : ℕ) : ∃ x : 𝔽, (j < volume L → Among 0 most x) ∧ ∀ η e, Match c.D η e → index L η = j → x = U n (vals e ixs) := by
      by_cases h : j < volume L
      · obtain ⟨η, r, -, rfl⟩ := exists_index nodup InRange.zero h; obtain ⟨e, m⟩ := V.env r; have := within_iff.1 y e m.ok
        exact ⟨_, fun _ => ⟨_, this.1, this.2, rfl⟩, fun ξ e' m' q => by rw [(one m' m).2 q]⟩
      · exact ⟨0, (absurd · h), fun η e m q => absurd (q ▸ index_lt m.range vol) h⟩
    choose t h1 h2 using this
    exact ⟨t, fun j lt => h1 j (lt.trans_eq volume_bare.symm), U, x, fun η e m => h2 _ η e m rfl, z⟩
omit [Outline] [Stating] in
/-- A sum of limbs with these worths. -/
theorem sees_limbs {y : Atom.V} {limb : Axis} {m n vs} {worth : ℕ → ℤ} (h : Sees c a us us fun W => (KL.Spec.Ex.leaf n (each (Axis.limb m :: vs))).val W)
    (k : Shows y [limb] fun η => ((List.range m).map worth).getD (index [limb] η) 0) (s : (Axis.limb m, [limb]) ∈ c.D) (t : limb.size = m ∧ Axis.limb m ∉ vs)
    (x : c.among [(Axis.limb m, [limb])] ((26, 0) :: us) = []) : let ls := offOf [(Axis.limb m, [])] us
    Sees c (Tensor.summed.V (y * a) [limb]) ls ls fun W => (KL.Spec.Ex.upTo m fun k => .num (worth k) * .leaf n (.num k :: each vs)).val W := by
  have s' : [(Axis.limb m, [limb])] ⊆ c.D := by simpa using s
  have p : m - 1 + 1 = m := by simpa [t.1] using (c.valid.dict.size _ s).symm
  refine (((Sees.shown (f := fun _ e => worth (e (Axis.limb m))) _ k s' .rfl fun θ W _ η e r => ?_).mul h).across _ s' k.proper.2.1.unmasked.bare
    (List.nodup_singleton _) x nofun).congr fun θ W _ e _ _ => ?_
  · have := r.ok (Axis.limb m); rw [← r.get s]; simp at this; simp [show e (Axis.limb m) < m by omega]
  · have (i : ℕ) : vs.map (update e (Axis.limb m) i) = vs.map e := List.map_congr_left fun v j => update_of_ne (by rintro rfl; exact t.2 j) ..
    simp [summed, Gating.gate, p, this]
/-- So are the limbs of a number. -/
theorem Adds.cells {β most D m} {k : Tensor.V → GV β} {R C} (n : Nm) (P E : Dict) (us) (pad : ∀ q ∈ P, q.1.top = 0) (cell : n.kind = .cell) (hD : ∀ q ∈ D, q.1.kind = .data)
    {J : KL.Spec.World → KL.Spec.World → Prop} (hJ : ∀ W U, Twin D W U → (∀ m ≠ n, U m = W m) → J W U) (tame : ∀ W U, J W U → Small U)
    (steady : ∀ θ W, c.N θ W → Based D W ∧ ∀ U, J W U → c.N θ U) (b : Sized A) {L : Dict} (e : L = P ++ (Axis.limb m, [limbsFor most]) :: E) (s : L ⊆ c.D)
    (d : L.axes.Nodup) (ax : (bare (adviceAxes (limbsFor most) A)).Perm L.axes) (z : c.Sizes (adviceAxes (limbsFor most) A) us)
    (l : us.map (·.1, 0) ⊆ L.map (·.1.name, 0) ∧ L.map (·.1.name, 0) ⊆ us) (t : (limbsFor most).size = m ∧ Axis.limb m ∉ E.map (·.1))
    (x : c.among [(Axis.limb m, [])] ((26, 0) :: us) = []) {ls} (o : offOf [(Axis.limb m, [])] us = ls)
    (g : ∀ a X, (Sees (c.and X) a ls ls fun W => (KL.Spec.Ex.upTo m fun k => .num (128 ^ k) * .leaf n (.num k :: each (E.map (·.1)))).val W) → Adds (c.and X).N (k a) R C) :
    Adds c.N (StateT.lift (Format.number.V A most) >>= k) R fun W =>
      ∃ U, J W U ∧ Rules.Hold { within := [(n, each (Axis.limb m :: E.map (·.1)), 0, 127)] } U ∧ C U := by
  subst e o
  have next {α γ} {m : StateT Format.V V α} {j : α → StateT Format.V V γ} {k : γ → GV β} {N : Knows} {C}
      (h : Adds N (StateT.lift m >>= fun y => StateT.lift (j y) >>= k) R C) : Adds N (StateT.lift (m >>= j) >>= k) R C := h
  simp only [Format.number.V, bind_assoc, pure_bind]
  refine next <| Adds.cell n P _ us pad cell hD hJ tame steady ⟨List.forall_mem_cons.2 ⟨fun _ m => (List.not_mem_nil m).elim, b.1⟩, List.forall_mem_cons.2 ⟨rfl, b.2⟩⟩ (by norm_num) s d ax z l fun w X h =>
    next <| made .require fun _ _ => next <| made (makes_numbers' (List.forall_mem_singleton.2 ⟨rfl, rfl⟩)) fun y q => g _ X (sees_limbs h (t.1 ▸ q.1) (s (List.mem_append_right _ (.head _))) t x)
end Readable.Menu.Said
