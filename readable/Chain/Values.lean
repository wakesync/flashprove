-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The table of folded values. -/
import Chain.Sums
import Chain.Carrying
import Chain.Spots
import Floats.Seconds
noncomputable section
namespace Readable.Direct.Dy
open Finset Bfloat Readable.Bfloat Readable.Chain Chain Readable.Model
variable [Setting] [M : Readable.Far] {r : Chain.Region.V} {values : Tensor.V} {x : Fold.V} {Θ Θ' : Tabs F}
def Chain.Region.V.pairs (r : Chain.Region.V) (Θ : Tabs F) : Pairs := pairsOf fun _ => r.toP.bits (tabsP Θ)
omit M in
theorem tabsP_congr {i} (e : Θ i = Θ' i) : tabsP Θ i = tabsP Θ' i := by unfold tabsP; rw [e]
theorem bits_congr (f : r.toP.Fine) {θ θ'} (e : ∀ i ∈ Region.reads.V r, θ i = θ' i) : r.toP.bits θ = r.toP.bits θ' :=
  bits_reads f θ fun i m => e i (by simp only [Region.V.toP, toP_tensorReads] at m; simp [Region.reads.V] at m ⊢; tauto)
theorem limbs_congr (h : r.Paired values) (e : ∀ i ∈ Region.reads.V r, Θ i = Θ' i) (u : ∀ η, InRange η → values.val Θ η = values.val Θ' η) :
    r.sums values Θ = r.sums values Θ' := by
  have H Θ := ((Has.self (θ := Θ) h.picked).mul (.self h.good.1)).summed (A := [Bfloat.source]) (by simp) (by simp [Bare, Bfloat.source, axis])
  have : r.seen values Θ = r.seen values Θ' := funext₃ fun _ _ _ => by
    simp only [Region.V.seen, Tensor.V.rat, (H _).2 _ spot_range]
    rw [sumOn_congr spot_range fun η i _ => by rw [u η i, h.picked.val_reads fun i m => e i (by simp [Region.reads.V, m])]]
  rw [Region.V.sums, this, bits_congr h.fine fun i m => tabsP_congr (e i m)]; rfl
theorem up_sums {named θ i} (off : ∀ w ∈ weightsOf named, w.1 ≠ i) (e : θ i = r.sums values Θ) : up named θ i = (.lift <| r.sums values Θ ·) :=
  funext fun l => by
    rw [up, exactly, if_neg fun k => off _ k.2 rfl, bitsOnly, e]; split; swap; · rfl
    rw [Region.V.sums, Chain.imp, if_neg (by omega)]
theorem summed_layer {B layer} {keys : Place → Dya} : x.summed (pairsOf B) layer keys = x.summed (pairsOf fun _ => B layer) 0 keys := rfl
variable (r values x) in
/-- The table t has the values under the fold's weights if the rule holds. -/
structure Keyed (keys : Tensor.V) (t : Table.V) (rule : Tensor.V) : Prop where
  (plain : t.Plain ∧ t.hashed ∧ t.coded = []) (good : rule.Good ∧ keys.Good)
  blind : ∀ Θ Θ', Θ t.id = Θ' t.id → (∀ η, InRange η → values.val Θ η = values.val Θ' η) → ∀ η, InRange η → rule.val Θ η = rule.val Θ' η
  folds : ∀ Θ, Tame Θ → (∀ η, InRange η → rule.val Θ η = 0) → x.implied (.lift <| r.sums values Θ ·) = x.summed (r.pairs Θ) 0 (keys.val Θ)
  honest : ∀ Θ, Tame Θ → ∃ T, (∀ l, Bit (T l)) ∧ ∀ Θ', Tame Θ' → Θ' t.id = T → (∀ η, InRange η → values.val Θ' η = values.val Θ η) →
    t.Neat (tabsP Θ') ∧ ∀ η, InRange η → rule.val Θ' η = 0
omit M in
theorem whole_sumOn {A : Axes} {g : Place → F} {b : ℤ} {η} (i : InRange η) (h : ∀ ξ, InRange ξ → ∃ n : ℤ, |n| ≤ b ∧ g ξ = n) :
    ∃ n : ℤ, |n| ≤ Readable.volume A * b ∧ sumOn A g η = n := by
  induction A generalizing η with
  | nil => simpa [sumOn] using h η i
  | cons a A ih =>
    choose! n p using fun j (m : j ∈ range a.size) => ih (i.update (mem_range.1 m))
    exact ⟨∑ j ∈ range a.size, n j, (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun j m => (p j m).1).trans_eq (by simp [mul_assoc])),
      (sum_congr rfl fun j m => (p j m).2).trans (Int.cast_sum ..).symm⟩
variable (f : Framed) (h : r.Paired values)
include f h
theorem seen_at (t : Tame Θ) {η} (i : InRange η) : (r.seen values Θ (index Bfloat.heads η) (index tokens η) (index coordinates η) : F) =
    sumOn [Bfloat.source] (fun ξ => r.picked.val Θ ξ * (values.val Θ ξ * 2 ^ 133)) η := by
  have p := framed_proper f; have b : Bare [Bfloat.source] := by simp [Bare, Bfloat.source, axis]
  obtain ⟨n, -, e⟩ := whole_sumOn (A := [Bfloat.source]) (b := 2 ^ 266) (g := fun ξ => r.picked.val Θ ξ * (values.val Θ ξ * 2 ^ 133)) i fun ξ j => by
    obtain ⟨u | u, n, a, v⟩ := h.whole Θ t ξ j; exacts [⟨0, by simp [u]⟩, ⟨n, a, by simp [u, v]⟩]
  rw [Region.V.seen, Tensor.V.rat, val_congr (ξ := η) fun v m => ?_, (((Has.self h.picked).mul (.self h.good.1)).summed (by simp) b).2 η i, e,
    ← Int.floor_intCast (R := ℚ) n, ← map_intCast Dya.rat, ← e]
  · simp [sumOn, sum_mul, mul_assoc, map_ofNat]
  · refine spot_index (l := [tokens, Bfloat.heads, coordinates]) (p.1.sublist (by simp)) i (fun v m => p.2.2 v (by simp at m ⊢; tauto)) v ?_
    have := @h.good.2 v; have := @h.fine.picked.2 v; rw [mem_summed b, mem_mul] at m; simp [tokens, Region.V.toP, Tensor.V.toP] at *; tauto
theorem gives_foldValues [Lengthy] (cards : M.cards = cardCount) (fine : x.Fine) {name s q n} {c : Atom.V}
    (is : Shows c coordinates fun η => (x.c [index coordinates η]).valMinAbs) (k : Cached s) : Gives (foldValues.V name r values c s q) n fun y n' =>
      ∃ keys known, y.1.1.1 = { r with keys } ∧ y.1.2 = { s with numbers := known } ∧ y.2 = q ∧ Cached y.1.2 ∧
        (n ≤ y.1.1.2.1.id ∧ y.1.1.2.1.id < n') ∧ Keyed r values x keys y.1.1.2.1 y.1.1.2.2 := by
  have p := framed_proper f; have b : Bare [Bfloat.source] := by simp [Bare, Bfloat.source, axis]
  have pc := is.proper; obtain ⟨v₁, -, v₂, v₃, -, v₄⟩ := framed_volumes f
  have apart := List.nodup_append.1 p.1; have no : Bfloat.source ∉ coordinates := (List.nodup_cons.1 apart.2.1).1
  refine gives_lift (Q := fun y _ => y = (q, q)) (.pure rfl) ?_; rintro _ n₀ le₀ rfl
  unfold Bfloat.words.V wordTable.V; simp only [show (starts [13]).zip [13] = [(0, 13)] from rfl, List.mapM_cons, List.mapM_nil, bind_assoc, LawfulMonad.pure_bind]
  refine gives_lift (gives_table (by simp [Bare, tokens, slot, Outline.spanAxes, Model.pos, position, Bfloat.source, axis, Bfloat.bitLane])) ?_
  rintro ⟨t, _⟩ _ _; dsimp only; rintro ⟨i, ⟨t1, t2, -⟩, T, rfl, a1, a2, a3, a4, a5, a6⟩
  refine gives_next (Places.numberIn T _ _ _ k) ?_
  rintro ⟨⟨a, _⟩, _⟩ _ le; dsimp only; rintro ⟨⟨⟨_, rfl⟩, k, rfl⟩, N⟩
  have two θ (e : ℕ) : Has (two.V e) θ fun _ => 2 ^ e := (Has.number (.two_zpow _)).congr (by simp)
  let S θ := sumOn coordinates fun ξ => (x.c [index coordinates ξ]).valMinAbs * values.val θ ξ * 2 ^ 133
  have H θ := ((Has.self (N θ).1).sub (two θ 400)).sub ((((is.2 θ).mul (.self h.good.1)).mul (two θ 133)).summed pc.1 pc.2.1)
  have K θ := ((Has.self h.picked).mul ((Has.self (N θ).1).sub (two θ 400))).summed (by simp) b
  have G : Ruled.V.Good ⟨{ t with table.aside := true }, [], [], []⟩ := ⟨{ T.good with }, nofun, nofun, rfl⟩
  have same {θ θ'} (u : ∀ η, InRange η → values.val θ η = values.val θ' η) η (j : InRange η) : S θ η = S θ' η :=
    sumOn_congr j fun ξ l _ => by rw [u ξ l]
  refine .pure ⟨_, _, rfl, rfl, rfl, k, ⟨le₀.trans i.1, i.2.trans_le le⟩, ⟨G.plain t2, T.hashed, t2⟩, ⟨(H 0).1, (K 0).1⟩, fun θ θ' e u η j => ?_,
    fun θ tame zero => x.implied_eq (r.seen values θ) (fun head lt row _ => ?_) fun head lt key lt' => ?_, fun θ tame => ?_⟩
  · erw [(H θ).2 η j, (H θ').2 η j]; simp only [(N _).2 η j, at_congr (t := t) (fun _ _ => rfl) e]; exact congrArg _ (same u η j)
  · have w k n := whole_imp (k := k) (n := n) (sums_le (P := r.pairs θ) (i := 0) f (@seen_le _ _ _ ⟨⊤, ⊤⟩ _ _ _ h tame))
    have : curves.length ≤ 2 := by unfold curves; cases isTotal <;> simp
    rw [v₂] at lt; rw [v₂, v₃]
    exact ⟨fun k m => (w ..).trans (by simp [sumsOf, m.trans_le this, Nat.mul_add_div f.heads.2, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]),
      fun d m => (w ..).trans (by simp [sumsOf, Nat.mul_add_div f.heads.2, Nat.mul_add_div, Nat.div_eq_of_lt, Nat.mod_eq_of_lt, lt, m])⟩
  · generalize e : Finset.sum (M := F) _ _ = z
    refine (sumOn_index (g := fun i => if i = Readable.volume Bfloat.heads * key + head then z else 0) apart.1 .zero fun η j _ => ?_).trans (by
      rw [sum_ite_eq', if_pos (mem_range.2 (by rw [volume_append, v₁, ← v₄]; nlinarith))])
    have := index_lt j (Nat.zero_lt_of_lt lt)
    refine ite_congr (propext ⟨fun u => by rw [index_append, u.1, u.2], fun u => ?_⟩) (fun u => ?_) fun _ => rfl
    all_goals rw [index_append] at u; obtain rfl : index tokens η = key := (by nlinarith); obtain rfl := Nat.add_left_cancel u
    · exact ⟨rfl, rfl⟩
    erw [(K θ).2 η j]
    rw [← e, ← sumOn_index (f := sumOn [Bfloat.source] fun ξ => r.picked.val θ ξ * ((x.c [index coordinates ξ]).valMinAbs * values.val θ ξ * 2 ^ 133)) pc.1 j
      fun ξ l o => ?_, ← sumOn_append, sumOn_perm List.perm_append_comm, sumOn_append]
    · refine sumOn_congr j fun ξ l _ => .trans (congrArg _ (sub_eq_zero.1 (((H θ).2 ξ l).symm.trans (zero ξ l)))) (sumOn_mul fun _ _ o =>
        val_congr fun v m => o v fun c => ?_).symm
      have := h.fine.picked.2 m; have := apart.2.2 v; simp [tokens] at *; grind
    · have o A (s : A ⊆ tokens ++ Bfloat.heads) : index A η = index A ξ := index_congr fun v m => (o v fun c => apart.2.2 v (s m) v (.tail _ c) rfl).symm
      rw [o tokens (by simp), o _ (by simp), seen_at f h tame l, ← sumOn_smul]
      exact sumOn_congr l fun ζ _ o => by rw [index_congr (ξ := ξ) fun v m => o v (by simpa using ne_of_mem_of_not_mem m no)]; ring
  let n η := ⌊(2 ^ 400 + S θ η).rat⌋.toNat; let P η (_ : ℕ) (c : F) := c = (n η / 2 ^ index (t.slots ++ t.lanes) η % 2 : ℕ)
  have nd : (tokens ++ [Bfloat.source] ++ (t.slots ++ t.lanes)).Nodup ∧ Grid.axes.V t = tokens ++ [Bfloat.source] ++ (t.slots ++ t.lanes) := by
    refine (and_iff_right_of_imp (· ▸ T.good.axes.1)).2 ?_; simp [Grid.axes.V, Grid.place.V, tokens, a1, a2, a3, a4]
  refine ⟨t.fill P, fun l => ?_, fun θ' tame' e u => ⟨(Ruled.V.Full.neat ⟨⟨P, e⟩, fun η _ => ⟨fun _ _ => tame' _ _ rfl, by simp [t1], by simp⟩⟩ G
    (a1 ▸ cards) tame').1, fun η j => ?_⟩⟩
  · unfold Grid.V.fill; split_ifs with c; swap; · exact .inl rfl
    obtain ⟨η, -, _, -, -, e⟩ := c.choose_spec; rw [e]
    rcases Nat.mod_two_eq_zero_or_one (n η / 2 ^ index (t.slots ++ t.lanes) η) with c | c <;> simp [c, Bit]
  obtain ⟨z, lt, add⟩ : ∃ z : ℤ, |z| ≤ _ * (2 ^ 126 * 2 ^ 266) ∧ S θ η = z := whole_sumOn j fun ξ l => by
    obtain ⟨-, n, a, v⟩ := h.whole θ tame ξ l; have := fine.short x.c (by simp) [index coordinates ξ]
    refine ⟨_ * n, (abs_mul ..).trans_le (mul_le_mul ?_ a (abs_nonneg _) (by positivity)), by rw [mul_assoc, v, Int.cast_mul]⟩
    rw [← ZMod.natCast_zmod_val (x.c _), ZMod.valMinAbs_natCast_of_le_half (this.le.trans (by decide)), Nat.abs_cast]; exact_mod_cast this.le
  rw [v₃, abs_le] at lt
  have val : (n η : ℤ) = 2 ^ 400 + z := by
    rw [show n η = (2 ^ 400 + z).toNat by simp only [n, add]; rw [← Int.floor_intCast (R := ℚ) (_ + z)]; simp [map_ofNat]]; omega
  erw [(H θ').2 η j]; dsimp only
  rw [(N θ').2 η j, sumOn_index (R := F) (g := fun i => (n η / 2 ^ i % 2 * 2 ^ i : ℕ)) (List.nodup_append.1 nd.1).2.1 j fun ξ l o => ?_, ← Nat.cast_sum, spelt_bits,
    volume_append, T.good.lanes, a5, Nat.mod_eq_of_lt (by show _ < 2 ^ 512; omega), ← Int.cast_natCast, val]
  · exact sub_eq_zero.2 (.trans (by push_cast; ring) ((same u η j).trans add).symm)
  obtain ⟨ζ, -, v, w⟩ := fill_at T.good e l (k := 0) (by rw [T.width]; decide) rfl
  rw [nd.2, List.forall_mem_append] at v
  have : S θ ζ = S θ η := ReadsOnly.sumOn (p := (· ∈ tokens ++ Bfloat.source :: coordinates)) (fun _ _ o => by
      rw [index_congr fun v m => o v (by simp [m]), val_congr fun v m => o v (h.good.2 m)]) _ _ _ fun y m => have m := by simpa [m.2] using m.1
    (v.1 y m).symm.trans (o y fun c => (List.nodup_append.1 nd.1).2.2 y m y c rfl)
  rw [w, show n ζ = n η by simp only [n, this], ← index_congr v.2, index_append, T.good.lanes]; split; · simp
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le (by show _ < 2 ^ 416; omega) (Nat.pow_le_pow_right two_pos (by omega)))]; simp
end Readable.Direct.Dy
