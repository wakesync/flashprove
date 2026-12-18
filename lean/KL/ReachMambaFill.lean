-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ReachMambaFill.lean: the block's tables can always be filled. After HybridFillMamba. -/
import KL.ReachMambaSteps
import KL.ReachMambaGate
namespace KL.Reach.MambaRules
open Super
open Super.MambaRules hiding Extra weights honestAt level table store
open Finset Function Spec Axis
open Nemotron hiding Cut Row rectifier rectified none_of rectifying Weight times Carries weights data row_eq earlier In Has
open Nemotron.Axis hiding d group head
open Super.Hybrid (Shape Source d group head)
open Super.Hybrid.MambaRules (weights Extra tableAt storeAt)
open Super.Hybrid.Far.Mamba (honestAt level store)
variable [Shape] [Deal] {κ i g ρ : ℕ} {ε : Ex} {W : World} {e : Env} {S : Source} {X : ℕ → ℕ → Row} {finer : Bool} {w : Layer}
namespace Ready
variable (H : Ready W i w X finer κ ε) (he : In g ρ whole₁ e)
include H he
theorem marked : (marksTab i).own.At W e := by
  have I := H.walked he; have y := (I.walks he.row (he.ok head)).2.1; have x := (H.state_is he).2.1; have := I.has.le; have := he.row
  beta_reduce at y; rw [← I.own_bits he, x] at y
  have T (k) := H.tables 6 (by omega) he (marksAt i (.on [edge]) (.num k)) [e head, e edge, k] rfl (by rw [marksAt, vals_append, heads, he.here H.ok]; simp [spot])
  have v := edges_val (i := i) I.based he.ok; dsimp only at v; rw [x, he.text] at v
  simp only [table, ← v, List.map, Spells, spell_one] at T
  have b : 0 ≤ (edges i).val W e ∧ (edges i).val W e < 2 ^ 17 := by rw [v]; omega
  have z := marks_val (i := i) I.based he.ok
  generalize (edges i).val W e = E at *
  have p0 (k) (_ : k < 32) : markOf W i e 0 k = _ := (T k).2.1 (by omega) (by omega); have p1 (k) (_ : k < 32) : markOf W i e 1 k = _ := (T k).2.2.1 (by omega) (by omega)
  have p2 (k) (_ : k < 32) : markOf W i e 2 k = _ := (T k).2.2.2.1 (by omega) (by omega); have p3 (k) (_ : k < 32) : markOf W i e 3 k = _ := (T k).2.2.2.2.1 (by omega) (by omega)
  have one {j} {t : ℕ → ℤ} (hj : j < 32) (h : ∀ k < 32, t k = if k = j then (1 : ℤ) else 0) : ∑ k ∈ range 32, t k = 1 := by simpa using sum_hot hj h fun _ => 1
  dsimp only at z
  rw [one (by omega) p0, one (by omega) p1, one (by omega) p2, one (by omega) p3, sum_hot (by omega) p0, sum_hot (by omega) p1, sum_hot (by omega) p1, sum_hot (by omega) p2, sum_hot (by omega) p3] at z
  refine ⟨dvd_of (List.forall_mem_map (P := (· = 0)).1 ?_), List.forall_mem_cons.2 ⟨fun j _ => by simpa [Cell.bits, marksAt] using (T (e mark)).1 _ j j.lt_succ_self, List.forall_mem_map.2 fun k _ => (T k).1 _⟩, nofun⟩
  rw [z]; exact List.forall_mem_cons.2 ⟨by omega, List.forall_mem_singleton.2 (by omega)⟩
theorem weighs : ∀ x ∈ [weightRule i], x.val W e = 0 := by
  rw [List.forall_mem_singleton, (H.walked he).weight_val he]
  refine sub_eq_zero.2 (H.stores 8 (by omega) he [_, _] ?_)
  have := Low.step_le (w₁ "floor" [γ₁, e head]) (Hybrid.Far.Mamba.token w₁ ρ₁ γ₁ (e head)) τ₁
  simp only [store, abs_le]; unfold Hybrid.Far.Mamba.words; omega
theorem windows : Windows W i g ρ whole₁ ρ₁ w₁ γ₁ finer κ := ⟨H.walked he, fun _ h => dvd_of (H.weighs (in_all H.ok h)), H.all H.marked⟩
theorem sizes : ∀ h ≤ head.top, ∀ c ≤ 63, |Hybrid.Far.Mamba.gated finer w₁ ρ₁ τ₁ γ₁ h c| ≤ 2 ^ 55 - 1 := fun _ hh c _ => (Hybrid.Far.Mamba.y_le finer ρ₁ τ₁ (H.base he).kept (H.base he).live hh (H.base he).extra c).2.2
theorem measured : (squareRule κ).val W e = 0 ∧ ((lengthTab κ).own.At W e ∧ ∀ R ∈ (norm i κ finer ε).drop 2, R.At W e) ∧
    ((holder κ).number 35 59).val W e = Gate.length (Hybrid.Far.Mamba.gain w₁ ρ₁ τ₁ γ₁) (Hybrid.Far.Mamba.gated finer w₁ ρ₁ τ₁ γ₁) (e head) := by
  obtain ⟨b, z⟩ := H.tables 8 (by omega) he (lengths κ) _ rfl (he.here H.ok _)
  obtain ⟨b', s1, -⟩ := H.tables 13 (by omega) he (holder κ) _ rfl (he.here H.ok _)
  have l := Hybrid.Gate.length_le (G := Hybrid.Far.Mamba.gain w₁ ρ₁ τ₁ γ₁) (fun _ => gaining_le _) (H.sizes he) (he.ok head)
  have v := (H.held he 7 [head] ((abs_of_nonneg (squares_nonneg _)).trans_le l.1.le)).1
  obtain ⟨z1, q, s3⟩ := root_of b z v (squares_nonneg _) l.2.1 (.inl ⟨rfl, rfl⟩)
  replace s1 : spell _ 0 94 = _ + _ := s1 (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨(Ex.val_sub ..).trans (sub_eq_zero.2 (v.trans (sum_congr rfl fun c hc => ?_))), ⟨laid_of b (fun _ => s3 2) z1, List.forall_mem_singleton.2 (laid_of b' nofun (List.forall_mem_singleton.2 ?_))⟩,
    by rw [Cell.val_number, ← (spell_cut (b' 94) 0 94 35).1, s1]; rfl⟩
  · have h := he.update (v := channel) (Nat.le_of_lt_succ (mem_range.1 hc))
    have := (H.held h 5 [head, channel] (H.sizes h _ (h.ok head) _ (h.ok channel))).1
    exact ((congrArg₂ (· * ·) this this).trans (by simp [store])).symm
  · simp only [Ex.val_sub, Ex.val_add, Ex.val_mul, Ex.val_one, Ex.val_num, Cell.val_number, s1, q, (H.state_is he).2.2.1, sub_self]
theorem normed : let G := Hybrid.Far.Mamba.gain w₁ ρ₁ τ₁ γ₁; let g := Hybrid.Far.Mamba.gated finer w₁ ρ₁ τ₁ γ₁
    (∀ R ∈ norm i κ finer ε, R.At W e) ∧ (multiplierTab i κ).own.At W e ∧ (multiplier κ finer).val W e = Hybrid.Gate.multiplier finer G g (e head) := by
  intro G g
  obtain ⟨b1, s1⟩ := H.tables 9 (by omega) he (roots κ) _ rfl (he.here H.ok _)
  obtain ⟨b2, s2⟩ := H.tables 10 (by omega) he (factors κ) _ rfl (he.here H.ok _)
  obtain ⟨b3, s3, s4⟩ := H.tables 11 (by omega) he (multipliers κ) _ rfl (he.here H.ok _)
  have l : Hybrid.Gate.whole G g ≤ _ := (Hybrid.Gate.whole_le (fun _ => gaining_le _) (H.sizes he)).2
  have l' := (Hybrid.Gate.whole_is g G).1; have f := Hybrid.Gate.factor_le finer g G; have := Gate.unit_le finer; have u : 0 ≤ G (e head) ∧ G (e head) ≤ _ := gaining_le _
  obtain ⟨z1, q, s5⟩ := root_of (a := .sum head ((holder κ).number 35 59 * (holder κ).number 35 59) + ε) b1 s1 (congrArg₂ (· + ·) (sum_congr rfl fun h hh => by
    rw [Ex.val_mul, (H.measured (he.update (v := head) (Nat.le_of_lt_succ (mem_range.1 hh)))).2.2]; simp) (H.least e)) (add_nonneg (squares_nonneg _) (by have := Hybrid.fits; omega)) l (.inr ⟨rfl, rfl⟩)
  obtain ⟨z2, p⟩ := divide_of (n := .num (Gate.unit finer)) (d := (roots κ).number 0 63 + 1) (D := Hybrid.Gate.whole G g) s2 rfl (by rw [Ex.val_add, Cell.val_number]; exact q) this.1 (by omega) l (by omega)
  replace s3 : spell _ 0 95 = _ / Hybrid.Gate.whole G g * G (e head) := s3 (mul_nonneg f.1 u.1) ((mul_le_mul f.2.le u.2 u.1 (by norm_num)).trans_lt (by norm_num))
  exact ⟨List.forall_mem_cons.2 ⟨laid_of b1 (fun _ => s5 1) z1, List.forall_mem_cons.2 ⟨laid_of b2 (fun _ => s2.2.2.2 1) z2, (H.measured he).2.1.2⟩⟩,
    laid_of b3 (fun _ => s4 1) (List.forall_mem_singleton.2 (by simp only [Ex.val_sub, Ex.val_mul, Cell.val_number, s3, p, (H.state_is he).2.2.1]; exact sub_self _)),
    by simp only [multiplier, Hybrid.Gate.multiplier, apply_ite (Ex.val W · e), Ex.val_add, Ex.val_one, Cell.val_number, ← s3, (spell_cut (b3 95) 0 95 45).1, (spell_cut (b3 95) 0 95 47).1]⟩
theorem gated : (gateTab i κ finer).own.At W e ∧ (promised i).At W e ∧ (ownPromised κ finer).At W e := by
  obtain ⟨b, s0, z⟩ := H.tables 7 (by omega) he (entry room κ _ channels) _ rfl (he.here H.ok _)
  have I := H.windows he; have g := I.gate_val he; have l := abs_lt.1 (Hybrid.Mamba.x_fits τ₁ I.kept (H.base he).live (he.ok head) (ρ := ρ₁) (fun _ => H.short ..) (he.ok channel)).2
  have v3 := H.held he 3 [head, channel] (Hybrid.Far.Mamba.y_le finer ρ₁ τ₁ I.kept (H.base he).live (he.ok head) I.extra _).2.1 (by split <;> omega)
  have v4 := H.held he 4 [head, channel] (A := 2 ^ if finer then 20 else 21) ((Silu.value_le (Silu.all_ok.2.2 finer) _).trans (by cases finer <;> decide)) (by split <;> omega)
  have v5 := (H.held he 5 [head, channel] (H.sizes he _ (he.ok head) _ (he.ok channel))).1; have v6 := H.held he 6 [head, channel] ((Hybrid.Far.Mamba.out_le finer ρ₁ τ₁ I.kept (H.base he).live I.extra).2 _ (he.ok head) _ (he.ok channel)) (by split <;> omega)
  obtain ⟨z, s1, -⟩ := Silu.all_of (f := 34) (Silu.all_ok.2.2 finer) (by cases finer <;> exact ⟨l.1.le, l.2⟩) b z g.2 v4.1
  refine ⟨laid_of b nofun (List.forall_mem_append.2 ⟨?_, z⟩) ?_, ⟨nofun, nofun, ?_⟩, nofun, nofun, ?_⟩ <;> simp only [promised, ownPromised, List.map, List.forall_mem_cons]
  · exact ⟨shifted_of s0 g.1 v3.1, (Ex.val_sub ..).trans (sub_eq_zero.2 (v5.trans (congrArg₂ (· * ·) v3.1 v4.1).symm)), shifted_of (by cases finer <;> exact s1) (congrArg₂ (· * ·) v5 (H.normed he).2.2) v6.1, nofun⟩
  · exact ⟨v3.2 _ (by cases finer <;> decide), v4.2 _ (by cases finer <;> decide), v6.2 _ (by cases finer <;> decide), nofun⟩
  · exact ⟨(H.held he 1 [side, state] (Hybrid.Mamba.long_le ..)).2 _ (by norm_num), (H.held he 2 [side, state] (bc_le he)).2 _ le_rfl, nofun⟩
  exact ⟨(H.held he 0 [head, channel] (Hybrid.Mamba.x_le ..) (by split <;> omega)).2 _ (by cases finer <;> decide), v4.2 _ le_rfl, v3.2 _ le_rfl, v6.2 _ le_rfl, nofun⟩
end Ready
omit [Deal] in
theorem kept_seen (F : Hybrid.Kept weights w ∧ Extra w) (g) : groupAt g ≤ group.top ∧ Hybrid.Kept weights (seenAt w g) ∧ Extra (seenAt w g) := by
  unfold groupAt seenAt; split_ifs with c; · exact ⟨c, F⟩
  refine ⟨Nat.zero_le _, ?_, fun _ _ _ _ => by simp⟩
  simp [Hybrid.Kept, Hybrid.Weight.Holds, weights, Hybrid.along]
def copied (w : Layer) (name : String) (X : ℕ → ℕ → Row) : List ℕ → ℤ | g :: s :: t :: u :: l => Hybrid.onStream (X (Deal.request u) (Deal.time u s t)) (seenAt w g name) (groupAt g :: l) | _ => 0
def returned (finer : Bool) (w : Layer) (X : ℕ → ℕ → Row) : List ℕ → ℤ | [a, s, t, g, h, c] => Hybrid.Far.Mamba.out finer w (X (Deal.request a)) (Deal.time a s t) g h c | _ => 0
theorem fill (ok : Deal.ok) (few : group.top ≤ 7) (F : Hybrid.Kept weights w ∧ Extra w) (X : ℕ → ℕ → Row) (short : ∀ ρ t, Hybrid.Short (X ρ t)) (apart : i ≠ κ) :
    Fills (fun n => KeyedAt i (tableKeys ++ (storeKeys ++ copies)) n ∨ KeyedAt κ (tableKeys ++ (storeKeys ++ copies)) n) fun W => Based data W → W.weights i = w → (∀ e, ε.val W e = Shape.least) → Allover S W X →
      ((rules i S).Hold W ∧ (ownRules i κ finer ε).Hold W) ∧ (promised i).Hold W ∧ (ownPromised κ finer).Hold W := by
  have f (j) := (fills_all (i := j) ((List.range 14).map fun k => (tableKeys.getD k "", fun | g :: s :: t :: u :: l => table finer w₁ (X (Deal.request u)) (Deal.time u s t) (start (Deal.request u) + Deal.time u s t) k (γ₁ :: l) | _ => []))
    (((List.range 9).map fun k => (storeKeys.getD k "", fun | g :: s :: t :: u :: l => store finer w₁ (X (Deal.request u)) (Deal.time u s t) k (γ₁ :: l) | _ => 0)) ++
      [("mamba/x_across", copied w "x" X), ("mamba/bc_across", copied w "bc" X), ("mamba/z_across", copied w "z" X), ("mamba/steps/summed", copied w "step" X),
        ("mamba/back", returned finer w X)])
    (by simp only [List.map_append, List.map_map, comp_def, List.map]; decide +kernel)).more (k' := tableKeys ++ (storeKeys ++ copies)) (by simp only [List.map_append, List.map_map, comp_def, List.map]; decide +kernel)
  refine ((f i).and (f κ) fun _ p q => apart (p.1.symm.trans q.1)).imp ?_
  rintro W ⟨⟨T, U⟩, T', U'⟩ based rfl least hx
  obtain ⟨U, C⟩ := List.forall_mem_append.1 U
  obtain ⟨U', C'⟩ := List.forall_mem_append.1 U'
  simp only [List.forall_mem_cons] at C C'
  have at' {g ρ e} (he : In g ρ whole₁ e) (l) : spot g (start ρ + τ₁) l = g :: e room.slot :: row room e :: e up :: l := by have := he.here ok []; simp [spot] at this ⊢; omega
  have has {g ρ e} (he : In g ρ whole₁ e) : Has g ρ whole₁ := ⟨ok, he.card ▸ he.ok _, he.request ▸ Deal.request_lt ok (he.ok up), le_rfl⟩
  have sees (g) : Sees W i g (seenAt (W.weights i) g) γ₁ := fun _ _ => by unfold seenAt groupAt; split_ifs <;> rfl
  have x {g ρ e copy name fs} (he : In g ρ whole₁ e) (c : Stored W (cell i copy) (copied (W.weights i) name X))
      (s : ∀ l, List.Forall₂ (· ≤ ·) l (tops fs) → ∀ c ≤ 2, ∀ j ≤ d.top, |seenAt (W.weights i) g name (γ₁ :: l ++ [c] ++ [j])| ≤ 2 ^ 7) : Crossed W i g ρ whole₁ ρ₁ (seenAt (W.weights i) g) γ₁ copy name fs :=
    (has he).index0 fun e he l hl => by rw [at' he, ← he.request]; exact c (_ :: _ :: _ :: _ :: l) ((Hybrid.onStream_le (s l hl)).trans (by norm_num))
  have H : Ready W i (W.weights i) X finer κ ε := ⟨least, ok, short, fun {g _ _} he => have k := kept_seen F g; have := k.1; ⟨has he, based, sees g, k.1, k.2.1, k.2.2,
      x he C.1 (by rintro _ (_ | ⟨_, _ | ⟨_, _ | _⟩⟩) _ _ _ _; exact sized k.2.1 "x" [group, head, channel, byte 3, d] _ (by shape)),
      x he C.2.1 (by rintro _ (_ | ⟨_, _ | ⟨_, _ | _⟩⟩) _ _ _ _; exact sized k.2.1 "bc" [group, side, state, byte 3, d] _ (by shape)),
      x he C.2.2.1 (by rintro _ (_ | ⟨_, _ | ⟨_, _ | _⟩⟩) _ _ _ _; exact sized k.2.1 "z" [group, head, channel, byte 3, d] _ (by shape)),
      x he C.2.2.2.1 (by rintro _ (_ | ⟨_, _ | _⟩) _ _ _ _; exact sized k.2.1 "step" [group, head, byte 3, d] _ (by shape))⟩,
    fun k hk _ _ e he t _ => by
      rw [at' he, ← he.request]; unfold tableAt; split <;> first | exact List.forall_mem_map.1 T _ (List.mem_range.2 hk) t e _ | exact List.forall_mem_map.1 T' _ (List.mem_range.2 hk) t e _,
    fun k hk _ _ _ he _ => by
      rw [at' he, ← he.request]; unfold storeAt; split <;> first | exact List.forall_mem_map.1 U _ (List.mem_range.2 hk) (_ :: _ :: _ :: _ :: _) | exact List.forall_mem_map.1 U' _ (List.mem_range.2 hk) (_ :: _ :: _ :: _ :: _)⟩
  have home (e) (he : Ok e) : (backRule κ).val W e = 0 := by
    have p := place he; have g7 : e group ≤ group.top := he _; have l := fun r t => (Hybrid.Far.Mamba.out_le finer r t F.1 g7 F.2).2
    have q := (⟨ok, g7.trans few, Deal.request_lt ok p.1, le_rfl⟩ : Has (e group) (Deal.request (e room.card)) whole₁).index2 head channel
      (P := fun t h c => W (cell κ "mamba/gate/normed") (spot (e group) (start (Deal.request (e room.card)) + t) [h, c]) = Hybrid.Far.Mamba.out finer (W.weights i) (X (Deal.request (e room.card))) t (e group) h c) fun e' he' => by
        have := H.stores 6 (by omega) he' [e' head, e' channel]
        rw [seenAt, groupAt, if_pos g7, if_pos g7] at this
        exact this ((l _ _ _ (he'.ok _) _ (he'.ok _)).trans (by split <;> norm_num))
    rw [home_val ok he few, q _ (clock_lt ok he).1 _ (he _) _ (he _), val_stored]
    exact sub_eq_zero.2 (C'.2.2.2.2.1 [e room.card, e room.slot, row room e, e group, e head, e channel] ((l _ (clock e) _ (he head) _ (he channel)).trans (by split <;> norm_num)))
  refine ⟨⟨H.all fun {g ρ e} he => .all ?_, H.all fun {g ρ e} he => .all ?_⟩, H.all fun he => (H.gated he).2.1, H.all fun he => (H.gated he).2.2⟩ <;>
    have I := H.windows he <;> have h := he.ok <;> simp only [tabs, ownTabs, hashed, ownOthers, List.map, List.forall_mem_cons, List.forall_mem_append]
  · have y {copy name fs} (c : Crossed W i g ρ whole₁ ρ₁ (seenAt (W.weights i) g) γ₁ copy name fs) (hf : ∀ v ∈ fs, v.name ≠ 8 ∧ v.name ≠ 6 ∧ v.name ≠ 28 := by simp) : (across i S copy name fs).val W e = 0 :=
      ((sees g).across ok he (clock_lt ok h).2 (hx ρ) copy name hf).trans (sub_eq_zero.2 (c _ he.row _ (Ok.tops h fs)))
    exact ⟨⟨I.bc e h, I.step e h, I.gain e h, I.marks e h, I.weigh e h, nofun⟩, I.choices e h, I.words e h, ⟨dvd_of (H.weighs he), nofun, nofun⟩,
      ⟨dvd_of (by simp only [crossing, List.forall_mem_cons]; exact ⟨y I.xs, y I.bcs, y I.zs, y I.sums, nofun⟩), nofun, nofun⟩, nofun⟩
  have m := H.measured he; have n := H.normed he
  exact ⟨⟨I.x e h, (H.gated he).1, m.2.1.1, n.2.1, nofun⟩, ⟨dvd_of (by simp [m.1, home e h]), nofun, nofun⟩, n.1⟩
end KL.Reach.MambaRules
