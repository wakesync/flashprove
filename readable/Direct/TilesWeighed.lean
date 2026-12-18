-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Public terms as weights of summands. -/
import Direct.TilesSum
import Direct.TilesNext
import Direct.Twins.Tiles
import Direct.Again
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable
open Direct List TermOf
local notation "F" => Direct.F
variable [Setting] {t u : TermV} {A : Axes} {b : Bool} {θ : Tabs F} {η : Axis → ℕ}
theorem overAll_sub {ns ms} {f : Values} (le : Forall₂ (· ≤ ·) ns ms) (h : ∀ l, InBox l ms → ¬InBox l ns → f l = 0) : overAll ms f = overAll ns f := by
  induction le generalizing f with
  | nil => rfl
  | cons le _ ih =>
    refine (Finset.sum_subset_zero_on_sdiff (Finset.range_mono le) (fun i m => ?_) fun i m => .symm ?_).symm <;> simp only [Finset.mem_sdiff, Finset.mem_range] at m
    · exact (overAll_congr fun l k => h _ (.cons m.1 k) fun | .cons a _ => m.2 a).trans (overAll_zero _)
    · exact ih fun l k n => h _ (.cons (m.trans_le le) k) fun | .cons _ a => n a
theorem overAll_tie {ns is} (e : is.length = ns.length) (f : Values) :
    overAll ns (fun js => (zipWith (fun a b : ℕ => if a = b then (1 : F) else 0) is js).prod * f js) = ind (InBox is ns) * f is := by
  induction ns generalizing is f with
  | nil => cases is; simp; cases e
  | cons n ns ih =>
    obtain _ | ⟨i, is⟩ := is; cases e
    simp only [overAll_cons, zipWith_cons_cons, prod_cons, mul_assoc, overAll_mul, ih (Nat.succ.inj e), forall₂_cons, ind_and]
    by_cases i < n <;> simp [*]
def ownAxes (t : TermV) (A : Axes) := (bare A).zipIdx.filter fun x => !x.1.full ∨ x.1 ∈ vars.V t
theorem weighed_known : (weighedOn.V t A b).known = [((ownAxes t A).map (·.2), fun is => overAll (sizes ((ownAxes t A).map (·.1))) fun js =>
    (zipWith (fun a b : ℕ => if a = b then (1 : F) else 0) is js).prod * value.V t (((ownAxes t A).map (·.1)).zip js) false)] := by
  simp only [weighedOn.V, unzip_eq_map]; rfl
theorem weighed_sizes : (weighedOn.V t A b).dims.map (·.size) = A.map (2 ^ log2 ·.size) := stacked_size ..
theorem weighed_unknown : (weighedOn.V t A b).unknown = [(range (weighedOn.V t A b).dims.length, 1)] := by simp [weighedOn.V, stacked]
theorem weighed_number (k) : (weighedOn.V t A b).number k ((bare A).map η) = bitIndex (A.drop k) η := by
  rw [Summand.V.number, weighed_sizes, bare, map_map, zip_map', ← map_drop, ← bitIndex_digits]; rfl
theorem weighed_cubic {B : Axes} (h : B.map (2 ^ log2 ·.size) = [cardCount].take b.toNat) : (weighedOn.V t (B ++ A) b).Cubic b (bitsOfAxes A) := by
  refine ⟨_, rfl, rfl, rfl, weighed_unknown, ?_⟩
  simp only [weighedOn.V, map_append, h, map_map]; cases b; exacts [⟨0, rfl⟩, ⟨_, stacked_cons ..⟩]
theorem ownAxes_congr (h : ∀ v, v ∈ vars.V t ↔ v ∈ vars.V u) : ownAxes t A = ownAxes u A := by simp only [ownAxes, h]
theorem weighed_front (l) : (weighedOn.V t A b).front l = (ownAxes t A).map (l[·.2]!) := by simp only [Summand.V.front, weighed_known, head!_cons, map_map]; rfl
theorem front_at {a} (m : a ∈ A) (k : a.bare ∈ vars.V t) (l) : ((weighedOn.V t A b).front l)[((ownAxes t A).map (·.2)).idxOf (A.idxOf a)]! = l[A.idxOf a]! := by
  have lt := idxOf_lt_length_iff.2 (mem_map_of_mem (f := (·.2)) (show (a.bare, A.idxOf a) ∈ ownAxes t A from
    mem_filter.2 ⟨mem_zipIdx_iff_getElem?.2 (by simp [bare, getElem?_idxOf m]), by simp [k]⟩))
  rw [weighed_front, show (ownAxes t A).map (l[·.2]!) = ((ownAxes t A).map (·.2)).map (l[·]!) from map_map.symm, getElem!_pos _ _ (by simpa using lt), getElem_map, getElem_idxOf]
theorem front_head {a} (k : a.bare ∈ vars.V t) (l) : ((weighedOn.V t (a :: A) b).front l).head! = l[0]! := by
  simp [weighed_front, ownAxes, bare, zipIdx_cons, show _ ∈ _ from k]
theorem value_weighed (h : t.Good) (k : AllShown t.factors) (n : (bare A).Nodup) (Y) :
    ((weighedOn.V t A b).value fun _ => Y) = sumOn (bare A) (fun η => t.val θ (bare A) η * Y ((bare A).map η)) 0 := by
  have mem {q} : q ∈ ownAxes t A ↔ (bare A)[q.2]? = some q.1 ∧ (¬q.1.full ∨ q.1 ∈ vars.V t) := by simp [ownAxes, mem_zipIdx_iff_getElem?]
  rw [value_one weighed_unknown, weighed_sizes, weighed_known]
  simp only [map_singleton, prod_singleton, overAll_tie (by simp [sizes] : length (((ownAxes t A).map (·.2)).map _) = (sizes ((ownAxes t A).map (·.1))).length)]
  rw [overAll_sub (ns := sizes (bare A)) (by simpa [sizes, bare, forall₂_same] using fun _ _ => le_pow_log2 _) fun l box out => ?_, overAll_sizes (η := 0) n]
  · refine sumOn_congr' fun η lt _ => congrArg (· * _) ?_
    have sub v (m : v ∈ (ownAxes t A).map (·.1)) : v ∈ bare A := by obtain ⟨q, u, rfl⟩ := mem_map.1 m; exact mem_of_getElem? (mem.1 u).1
    rw [show map _ _ = ((ownAxes t A).map (·.1)).map η by simp only [map_map]; exact map_congr_left fun q m => by simp [(mem.1 m).1],
      ind_pos (p := InBox _ (sizes _)) (forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (forall₂_same.2 fun v m => lt v (sub v m)))), one_mul,
      value_eq (θ := θ) (η := η) h k _ _ fun q m _ => ?_, map_fst_zip (by simp), reads_val _ _ fun v m => assign_zip_map m.2, val_eq, val_eq]
    · refine sumOn_same nodup_others nodup_others fun v => by
        simp only [mem_remove]; refine and_congr_right fun m => not_congr ⟨sub v, fun a => ?_⟩
        obtain ⟨i, a⟩ := getElem?_of_mem a; exact mem_map_of_mem (a := (v, i)) (mem.2 ⟨a, .inr m⟩)
    · rw [← map_prod_left_eq_zip] at m; obtain ⟨v, u, rfl⟩ := mem_map.1 m; exact lt v (sub v u)
  rw [ind_neg fun a => out ?_, zero_mul, zero_mul]
  simp only [sizes, map_map, forall₂_map_left_iff, forall₂_map_right_iff, forall₂_same] at a
  obtain ⟨len, box⟩ := forall₂_iff_get.1 box
  refine forall₂_iff_get.2 ⟨by simpa [sizes] using len, fun i x y => ?_⟩
  replace y : i < A.length := by simpa [sizes] using y
  by_cases f : A[i].bare.full
  · have := box i x (by simpa using y); simp only [get_eq_getElem, getElem_map, sizes, bare] at this ⊢
    exact this.trans_eq (of_decide_eq_true (Bool.and_eq_true_iff.1 f).2).symm
  · simpa [sizes, bare, x] using a (A[i].bare, i) (mem.2 ⟨by simp [bare, y], .inl f⟩)
def OnceMore (t u : TermV) : Prop := (∀ v, v ∈ vars.V u ↔ v ∈ vars.V t) ∧ (t.Good → Again t u)
theorem makes_again' {name} : Makes (again.V t name) (OnceMore t) := by
  by_cases g : t.Good; · exact (makes_again g).mono fun _ h => ⟨fun _ => h.vars, fun _ => h⟩
  unfold again.V; split; · exact .pure ⟨fun _ => .rfl, (g · |>.elim)⟩
  refine .classOnly (makes_choicesOf.bind fun l _ => Makes.require.bind fun _ _ => .pure ⟨fun v => ?_, (g · |>.elim)⟩)
  simp only [mem_varsV, mem_append, or_and_right, exists_or]; refine or_iff_left_of_imp fun ⟨f, m, k⟩ => ?_
  obtain ⟨⟨⟨m, w⟩, n⟩, a, y⟩ := mem_flatMap.1 m; obtain rfl := eq_of_mem_replicate y
  obtain ⟨f, b, q, c, -, ⟨-, ⟨⟩⟩ | ⟨-, -, ⟨⟩⟩⟩ := mem_masksOf.1 (of_mem_zip a).1
  exacts [⟨f, b, mem_singleton.1 k ▸ (of_mem_zip c).1⟩, nomatch k]
end Readable
