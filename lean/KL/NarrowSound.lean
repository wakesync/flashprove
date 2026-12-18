-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowSound.lean: what passes the compiled lines is admitted by the spec. -/
import KL.NarrowRun
namespace KL.Narrow
open Spec Eval
open Dsl (Value Model)
variable {levers : List Lever} {w : Tensors} {g : Gate} {σ held : String → Value} {X : Scope}
local notation "All" => Hold levers w
@[simp] theorem own_val (x) : (own x).val w = w 0 x [0] := rfl
@[simp] theorem not_val (h : Word) : h.not.val w = 1 - h.val w := Ex.val_sub ..
theorem On.add {h} (a : On w g) (b : h.val w = 1) : On w (g ++ [h]) := List.forall_mem_append.2 ⟨a, List.forall_mem_singleton.2 b⟩
theorem On.enter {h} (a : On w g) (b : h.val w = 1) : On w (enter g h) := by
  unfold Narrow.enter; split; exacts [On.add (fun x m => a x (List.mem_filter.1 m).1) b, a.add b]
theorem bind_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by cases x; cases h; exact ⟨_, rfl, h⟩
theorem map_ok {ε α β} {x : Except ε α} {f : α → β} {y} (h : x.map f = .ok y) : ∃ a, x = .ok a ∧ f a = y := by cases x <;> cases h; exact ⟨_, rfl, rfl⟩
theorem error_ok {ε ε' α} {x : Except ε α} {f : ε → ε'} {y} (h : x.mapError f = .ok y) : x = .ok y := by cases x <;> cases h; rfl
theorem then_ok {ε α β} {x : Except ε α} {z : Except ε β} {y} (h : x *> z = .ok y) : z = .ok y := by cases x; cases h; exact h
theorem soft_ok {x l} (h : soft x = .ok (some l)) : x = .ok l := by unfold soft at h; split at h <;> cases h; rfl
theorem mapM_ok {ε α β} {f : α → Except ε β} : ∀ {l : List α} {ys}, l.mapM f = .ok ys → List.Forall₂ (f · = .ok ·) l ys
  | [], _, h => by cases h; exact .nil
  | _ :: _, _, h => by rw [List.mapM_cons] at h; obtain ⟨_, a, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; cases h; exact .cons a (mapM_ok b)
theorem left_of {α β} {R : α → β → Prop} {a b} (h : List.Forall₂ R a b) : ∀ x ∈ a, ∃ y ∈ b, R x y := by
  induction h with | nil => nofun | cons r _ ih => exact List.forall_mem_cons.2 ⟨⟨_, .head _, r⟩, fun x m => (ih x m).imp fun _ k => ⟨.tail _ k.1, k.2⟩⟩
theorem each_ok {α} {f : α → Tried} {l : List α} {ls} (e : l.mapM f = .ok ls) (h : All ls.flatten) : ∀ a ∈ l, ∃ x, f a = .ok x ∧ All x := fun a m =>
  let ⟨x, u, r⟩ := left_of (mapM_ok e) a m; ⟨x, r, fun y k => h y (List.mem_flatten.2 ⟨x, u, k⟩)⟩

/-! ## What a spec admits -/
theorem isAll_int (n) : IsConstant n (.int n) := by simp [IsConstant, Value.parts]
theorem itemsAdmit : ∀ {a b : List Value}, a.length = b.length → (∀ q ∈ a.zip b, Admits σ q.1 q.2) → ItemsAdmit σ a b
  | [], [], _, _ => rfl | _ :: _, _ :: _, e, h => ⟨_, _, rfl, h _ (.head _), itemsAdmit (Nat.succ.inj e) fun q m => h q (.tail _ m)⟩
theorem fieldsAdmit : ∀ {a b : List (String × Value)}, a.map (·.1) = b.map (·.1) → (∀ q ∈ a.zip b, Admits σ q.1.2 q.2.2) → FieldsAdmit σ a b
  | [], [], _, _ => rfl | (_, _) :: _, (_, y) :: _, e, h => ⟨y, _, congrArg (· :: _) (Prod.ext (List.cons.inj e).1.symm rfl), h _ (.head _), fieldsAdmit (List.cons.inj e).2 fun q m => h q (.tail _ m)⟩
mutual
theorem admits_self : (t : Value) → (∀ x ∈ t.parts, x matches .atom _ | .node .. | .list _) → Admits σ t t
  | .atom a, _ => by cases a <;> first | exact isAll_int _ | rfl
  | .node _ l, h => ⟨l, rfl, fields_self l fun x m => h x (.tail _ m)⟩
  | .list l, h => ⟨l, rfl, items_self l fun x m => h x (.tail _ m)⟩
  | .byLayer _, h | .size .., h | .upTo .., h | .secret, h | .once .., h | .automaton .., h | .choice .., h | .times .., h => nomatch h _ (.head _)
theorem items_self : (l : List Value) → (∀ x ∈ Value.partsOfItems l, x matches .atom _ | .node .. | .list _) → ItemsAdmit σ l l
  | [], _ => rfl | t :: l, h => ⟨_, _, rfl, admits_self t fun x m => h x (List.mem_append_left _ m), items_self l fun x m => h x (List.mem_append_right _ m)⟩
theorem fields_self : (l : List (String × Value)) → (∀ x ∈ Value.partsOfFields l, x matches .atom _ | .node .. | .list _) → FieldsAdmit σ l l
  | [], _ => rfl | (_, t) :: l, h => ⟨_, _, rfl, admits_self t fun x m => h x (List.mem_append_left _ m), fields_self l fun x m => h x (List.mem_append_right _ m)⟩
end
mutual
theorem rewrite_self {f : Value → Value} : (t : Value) → (∀ x ∈ t.parts, f x = x) → t.rewrite f = t
  | .node _ l, h => by rw [Value.rewrite, rewrite_fields l fun x m => h x (.tail _ m), h _ (.head _)]
  | .list l, h => by rw [Value.rewrite, rewrite_items l fun x m => h x (.tail _ m), h _ (.head _)]
  | .choice a b, h => by rw [Value.rewrite, rewrite_self a fun x m => h x (.tail _ (List.mem_append_left _ m)), rewrite_self b fun x m => h x (.tail _ (List.mem_append_right _ m)), h _ (.head _)]
  | .byLayer a, h | .once _ a, h | .times _ _ _ _ a, h => by rw [Value.rewrite, rewrite_self a fun x m => h x (.tail _ m), h _ (.head _)]
  | .atom _, h | .size .., h | .upTo .., h | .secret, h | .automaton .., h => h _ (.head _)
theorem rewrite_items {f : Value → Value} : (l : List Value) → (∀ x ∈ Value.partsOfItems l, f x = x) → Value.rewriteItems f l = l
  | [], _ => rfl | t :: l, h => by rw [Value.rewriteItems, rewrite_self t fun x m => h x (List.mem_append_left _ m), rewrite_items l fun x m => h x (List.mem_append_right _ m)]
theorem rewrite_fields {f : Value → Value} : (l : List (String × Value)) → (∀ x ∈ Value.partsOfFields l, f x = x) → Value.rewriteFields f l = l
  | [], _ => rfl | (_, t) :: l, h => by rw [Value.rewriteFields, rewrite_self t fun x m => h x (List.mem_append_left _ m), rewrite_fields l fun x m => h x (List.mem_append_right _ m)]
end
theorem of_alternative {P : Value → Prop} (k : ∀ a b, P a ∨ P b → P (.choice a b)) {a} (h : P a) : (s : Value) → a ∈ s.alternatives → P s
  | .choice x y, m => k _ _ ((List.mem_append.1 m).imp (of_alternative k h x) (of_alternative k h y))
  | .atom _, m | .node .., m | .list _, m | .byLayer _, m | .size .., m | .upTo .., m | .secret, m | .once .., m | .automaton .., m | .times .., m => List.mem_singleton.1 m ▸ h

/-! ## The steps -/
theorem pick_sound {α} {l : List (α × String)} {try' none r} (e : pick l try' g none = .ok r) (h : All r) (on : On w g) : none = .ok r ∨ ∃ q ∈ l, ∃ g l, try' q.1 g = .ok l ∧ All l ∧ On w g := by
  obtain ⟨ys, a, e⟩ := bind_ok e
  have known q (m : q ∈ ys.filterMap id) : q.1 ∈ l ∧ try' q.1.1 [own q.1.2] = .ok q.2 := by
    obtain ⟨x, u, r⟩ := left_of (mapM_ok a).flip (some q) (by simpa using m); obtain ⟨_ | y, r', ⟨⟩⟩ := map_ok r; exact ⟨u, soft_ok r'⟩
  split at e; · exact .inl e
  · rename_i q z; exact .inr ⟨_, (known q (z ▸ .head _)).1, _, _, e, h, on⟩
  cases e; generalize ys.filterMap id = left at *; obtain ⟨a, h⟩ := List.forall_mem_append.1 h; obtain ⟨b, h⟩ := List.forall_mem_cons.1 h
  refine .inr (by_contra fun no => ?_)
  have z : ∀ q ∈ left, w 0 q.1.2 [0] = 0 := fun q m => by
    have : _ ∧ _ := a _ (List.mem_map_of_mem m)
    by_contra k; exact no ⟨_, (known q m).1, _, _, (known q m).2, fun x u => h x (List.mem_flatMap.2 ⟨_, m, u⟩), List.forall_mem_singleton.2 (by simp at this k ⊢; omega)⟩
  have := b on; rw [List.sum_eq_zero (List.forall_mem_map.2 (List.forall_mem_map.2 z))] at this; exact absurd (zero_of_le this (by simp) (by simp)) (by simp)
section
variable {c : Count} {n low high step : ℕ} (is : c.Is w n) (ok : c.serves low high step) (on : On w g)
include is ok on
theorem bounded_sound (p : c.plain low step) (h : All (c.bounded low high step g)) : low ≤ n ∧ n ≤ high ∧ step ∣ n := by
  obtain ⟨-, ⟨pos, -, ⟨a, rfl⟩, b, rfl⟩, x, y, z⟩ := of_decide_eq_true ok; have small := (of_decide_eq_true ok).1.2; obtain ⟨rfl, p⟩ := of_decide_eq_true p; obtain ⟨v, r, bit⟩ := is
  obtain ⟨k, rfl⟩ : c.size.unit ∣ n := Int.natCast_dvd_natCast.1 (v ▸ Dvd.intro _ rfl)
  refine and_assoc.1 ⟨?_, Dvd.intro _ rfl⟩; unfold Count.bounded at h; split at h <;> rename_i e
  · obtain ⟨u, bit⟩ := bit _ e; obtain ⟨up, down⟩ := List.forall_mem_append.1 h; simp only [Nat.mul_div_cancel_left _ pos] at up down
    refine ⟨le_of_not_gt fun lt => ?_, le_of_not_gt fun lt => ?_⟩
    · rw [if_pos (by omega)] at down; have k1 : k < a := lt_of_mul_lt_mul_left lt (Nat.zero_le _); have k0 : 0 < k := Nat.pos_of_mul_pos_left (a := c.size.unit) (by omega)
      have := Nat.mul_le_mul_left c.size.unit (show k ≤ a - 1 by omega); have := (Nat.mul_lt_mul_left pos).2 (show a - 1 < a by omega)
      exact down _ (.head _) (on.add (by rw [not_val, bit _ (by omega) (by omega), if_neg (by omega)]; rfl))
    · rw [if_pos (by omega)] at up; exact up _ (.head _) (on.add (by rw [bit _ (Nat.pos_of_mul_pos_left (a := c.size.unit) (by omega)) (by omega), if_pos lt]))
  rw [e] at p; refine ⟨by simp at p; omega, ?_⟩; split at h; swap; · omega
  have := h _ (.head _) on (by rw [v, abs_le]; omega); rw [v] at this; exact_mod_cast this
theorem worded_sound {name} (h : All (c.worded low high step g name)) : (step * w 0 name [0] = n) ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n := by
  obtain ⟨⟨-, small⟩, ⟨pos, -, ⟨a, rfl⟩, b, rfl⟩, x, y, z⟩ := of_decide_eq_true ok; obtain ⟨v, r, -⟩ := is
  have k : _ ∧ _ := h _ (.head _); have d := h _ (.tail _ (.head _)) on; simp only [Nat.mul_div_cancel_left _ pos] at k
  rw [v, show Size.val ⟨step, _⟩ w = step * (w 0 name [0] * 1) from rfl, mul_one] at d
  have := mul_le_mul_of_nonneg_left k.1 (Int.natCast_nonneg step); have := mul_le_mul_of_nonneg_left k.2 (Int.natCast_nonneg step)
  have e : step * w 0 name [0] = n := by have := zero_of_le d; push_cast at *; omega
  exact ⟨e, by zify; omega, by zify; omega, Int.natCast_dvd_natCast.1 (Dvd.intro _ e)⟩
end
/-- The values of a family's variables. -/
def Scope.values (X : Scope) (w : Tensors) (held : String → Value) (x : String) : Value := match X.roles.lookup x with
  | some (.home h) => held h | some (.size e) => .int (e.val w) | some (.word k) => .int (k * w 0 (X.named x) [0]) | none => default
variable (real : X.probe = false)
local notation "τ" => Scope.values X w held
include real
theorem counted_sound {c} {n : ℕ} {s path l} (is : c.Is w n) (e : counted X c s g path = .ok l) (h : All l) (on : On w g) : Admits τ s (.int n) := by
  unfold counted at e; simp only [real, Bool.false_eq_true, if_false] at e; split at e <;> (try split_ifs at e) <;> cases e
  · rename_i m k; have d := h _ (.head _) on; rw [is.1, show Size.val ⟨m.toNat, []⟩ w = m.toNat from mul_one _] at d
    obtain rfl : m = n := by have := zero_of_le d; have := is.2.1; omega
    exact isAll_int _
  · exact ⟨n, isAll_int _, bounded_sound is ‹_› on ‹_› h⟩
  · exact ⟨n, isAll_int _, (worded_sound is ‹_› on h).2⟩
  · rename_i k; exact ⟨n, by rw [Scope.values, k.1, ← is.1], isAll_int _, bounded_sound is ‹_› on k.2 h⟩
  · rename_i k; have := worded_sound is ‹_› on h; exact ⟨n, by rw [Scope.values, k, ← this.1], isAll_int _, this.2⟩
theorem run_sound {d} : ∀ {up s v g path l t}, run X d up s v g path = .ok l → All l → On w g → Is levers w held v t → Admits τ s t := by
  induction d with | zero => exact nofun | succ d ih => ?_
  intro up s v g path l t e h on is
  have among (e : pick (s.alternatives.zipIdx.map fun q => (q, s!"{path}/p{q.2}")) (fun q g => run X d up q.1 v g s!"{path}/a{q.2}") g (apart path s!"{s.gist} isn't offered") = .ok l) : Admits τ s t := by
    obtain ⟨⟨⟩⟩ | ⟨_, m, _, _, a, b, c⟩ := pick_sound e h on; obtain ⟨q, _, rfl⟩ := List.mem_map.1 m
    exact of_alternative (P := (Admits τ · t)) (fun _ _ => id) (ih a b c is) s (List.fst_mem_of_mem_zipIdx ‹_›)
  rw [run.eq_def] at e; dsimp only at e; split at e
  · obtain ⟨tried, a, e⟩ := bind_ok e; split at e; · cases then_ok e
    cases e; obtain _ | _ | _ | _ | @⟨_, q, _, m, up, is⟩ := is; obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
    obtain ⟨_, u, r⟩ := left_of (mapM_ok a) (q, j) (List.mem_zipIdx_iff_getElem?.2 m); obtain ⟨o, r', rfl⟩ := map_ok r
    have k x y := h x (List.mem_flatMap.2 ⟨_, u, y⟩); cases o; exacts [absurd (on.enter up) (k _ (.head _)), ih (soft_ok r') k (on.enter up) is]
  · split at e; swap; · exact among e
    cases e; cases is with | free k => exact k _ _ _ _ _ ‹_› h on _
  · exact among e
  · split at e; swap; · split at e <;> cases e
    rename_i k; cases is with | once is => exact ⟨by rw [Scope.values, k], ih e h on is⟩
  · split at e; swap; · cases e
    cases is with | once is => exact ih e h on is
  · simp only [real, Bool.false_eq_true, if_false] at e; split_ifs at e with k; swap; · cases e
    have := ih e h on is; cases is with | count is => exact ⟨by rw [Scope.values, k, ← is.1], this⟩
  · cases is with | count is => exact counted_sound real is e h on
  · split at e; swap; · split at e <;> cases e
    rename_i k; cases is; rw [k.1]; exact admits_self _ fun x m => by have := List.all_eq_true.1 k.2 x m; cases x <;> first | rfl | cases this
  · cases is with | free k => exact k _ _ _ _ _ e h on _
  · split at e; swap; · cases e
    rename_i k; obtain ⟨rfl, k⟩ := k; obtain ⟨_, a, rfl⟩ := map_ok e
    cases is with | node same is => ?_
    refine ⟨_, rfl, fieldsAdmit (k.symm.trans same) fun q m => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; have := congrArg List.length k; simp only [List.length_map, List.length_zip] at this hi
    obtain ⟨x, r, y⟩ := each_ok a h _ (List.getElem_mem (n := i) (by simp; omega))
    simpa using ih r y on (by have := is _ (List.getElem_mem (n := i) (by simp; omega)); simp only [List.getElem_zip, List.getElem_zipIdx] at this ⊢; exact this)
  · split at e; swap; · cases e
    rename_i k; obtain ⟨_, a, rfl⟩ := map_ok e
    cases is with | list same is => ?_
    refine ⟨_, rfl, itemsAdmit (k.symm.trans same) fun q m => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; simp only [List.length_zip] at hi
    obtain ⟨x, r, y⟩ := each_ok a h _ (List.getElem_mem (n := i) (by simp; omega))
    simpa using ih r y on (by have := is _ (List.getElem_mem (n := i) (by simp; omega)); simp only [List.getElem_zip, List.getElem_zipIdx] at this ⊢; exact this)
  · cases e
  · split at e <;> cases e
theorem whole_sound {s v path l t} (e : whole X s v g path = .ok l) : All l → On w g → Is levers w held v t → Admits τ s t := run_sound real (then_ok (error_ok e))
variable {H : Host} {ls es} (is : H.Is levers w held ls es) (on : On w g)
include is on
omit real in
theorem depth_sound {a b} (h : All (busy H a g ++ idle H b g)) (le : a ≤ H.places.length) : a ≤ ls.length ∧ ls.length ≤ b := by
  obtain ⟨x, y⟩ := List.forall_mem_append.1 h; have := is.deep
  refine ⟨le_of_not_gt fun lt => x (.off _) ?_ (on.add (h := H.places[a - 1].1.not) (by rw [not_val, is.live, if_neg (by omega)]; rfl)), le_of_not_gt fun lt => y (.off _) ?_ (on.enter ((is.live b (by omega)).trans (if_pos lt)))⟩
  · rw [busy, if_neg (by omega), List.getElem?_eq_getElem (by omega)]; exact .head _
  · rw [idle, List.getElem?_eq_getElem (by omega)]; exact .head _
theorem stack_sound {s path l} (e : stack X H s g path = .ok l) (h : All l) : AdmitsLayers τ s ls := by
  have deep := is.deep; have at' i (hi : i < ls.length) := is.layers _ (List.getElem_mem (n := i) (by simp; omega))
  unfold stack at e; split at e <;> (try split at e) <;> (try cases e)
  all_goals obtain ⟨_, a, rfl⟩ := map_ok e; obtain ⟨x, y⟩ := List.forall_mem_append.1 h; have := depth_sound is on x (by omega)
  · refine itemsAdmit (by simp; omega) fun q m => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; simp only [List.length_zip, List.length_mapIdx] at hi
    obtain ⟨_, r, z⟩ := each_ok a y _ (List.getElem_mem (n := i) (by simp; omega))
    simpa using whole_sound real r z on (by simpa using at' i (by omega))
  rename_i k _; refine ⟨⟨_, isAll_int _, this.1, this.2, k.1 ▸ one_dvd _⟩, fun q m => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; rw [List.length_zipIdx] at hi
  obtain ⟨_, r, z⟩ := each_ok a y _ (List.getElem_mem (n := i) (by simp; omega))
  simpa using whole_sound real r z (on.enter (by simpa using (is.live i (by omega)).trans (if_pos hi))) (by simpa using at' i hi)
theorem fields_sound {m : Model} {l} (e : fields X H m g = .ok l) (h : All l) : (AdmitsLayers τ m.layers ls ∧ ∀ x ∈ es, ∀ i, Admits τ ((m.field x.1).inLayer i) x.2) ∧ m.fields.map (·.1) ⊆ "layers" :: H.ends.map (·.1) := by
  unfold fields at e; dsimp only at e; split at e; swap; · cases e
  rename_i k; obtain ⟨_, a, rfl⟩ := map_ok e
  have own key (u : key ∈ "layers" :: H.ends.map (·.1)) : ∃ path l, field X H key (m.field key) g path = .ok l ∧ All l := by
    obtain ⟨q, u', rfl⟩ := List.mem_map.1 (k.2 u); obtain ⟨y, z⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨q, u', by simp⟩ : (m.fields.lookup q.1).isSome)
    obtain ⟨_, _, v, -⟩ := List.lookup_eq_some_iff.1 z; rw [show m.field q.1 = y by simp [Model.field, Model.value, Value.field, z]]; exact ⟨_, each_ok a h (q.1, y) (by simp [v])⟩
  refine ⟨⟨?_, fun x u i => ?_⟩, fun _ u => ?_⟩; rotate_right
  · obtain ⟨q, u', rfl⟩ := List.mem_map.1 u; obtain ⟨_, e, -⟩ := each_ok a h q u'; unfold field at e; split at e; · simp [*]
    split at e; swap; · cases e
    rename_i z; obtain ⟨_, _, y, -⟩ := List.lookup_eq_some_iff.1 z; simp [y]
  · obtain ⟨_, l, e, h⟩ := own _ (.head _); unfold field at e; rw [if_pos rfl] at e; split_ifs at e; swap; · exact stack_sound real is on e h
    obtain ⟨⟨⟩⟩ | ⟨_, u, _, _, a, b, c⟩ := pick_sound e h on; obtain ⟨q, u', rfl⟩ := List.mem_map.1 u
    exact of_alternative (P := (AdmitsLayers τ · ls)) (fun _ _ => id) (stack_sound real is c a b) _ (List.fst_mem_of_mem_zipIdx u')
  obtain ⟨no, v, z, r⟩ := is.ends x u; obtain ⟨_, _, y, -⟩ := List.lookup_eq_some_iff.1 z
  obtain ⟨_, l, e, h⟩ := own x.1 (by simp [y]); unfold field at e; rw [if_neg no, z] at e; dsimp only at e; split_ifs at e with flat; · cases e
  rw [Value.inLayer, rewrite_self _ fun p u => by split; exacts [absurd (List.any_eq_true.2 ⟨_, u, rfl⟩) flat, rfl]]; exact whole_sound real e h on r
omit real is on
theorem Word.val_eq {x : Word} {W : World} (ok : x.ok) (e) : x.ex.val W e = x.val W.weights := by
  obtain ⟨f, k⟩ := of_decide_eq_true ok
  exact (x.ex.val_free (e' := 0) (by simp [f])).trans (x.ex.val_congr _ fun ⟨_, _, _⟩ m => by obtain ⟨⟩ := k _ m; rfl).symm
theorem val_product {W : World} {l : List Word} (ok : ∀ x ∈ l, x.ok) (e) : (product l).val W e = (l.map (·.val W.weights)).prod := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg₂ _ (Word.val_eq (ok _ (.head _)) e) (ih fun y m => ok y (.tail _ m))
theorem On.product {W : World} (on : On W.weights g) (ok : ∀ x ∈ g, x.ok) (e) : (product g).val W e = 1 := (val_product ok e).trans (List.prod_eq_one (List.forall_mem_map.2 on))
theorem tagged_mem {x} : ∀ {l k n}, x ∈ l → ∃ j, (x, j) ∈ tagged l k n
  | _ :: _, _, _, .head _ => by unfold tagged; split_ifs <;> exact ⟨_, .head _⟩
  | _ :: _, _, _, .tail _ m => by unfold tagged; split <;> exact (tagged_mem m).imp fun _ => .tail _
/-- **The rules show the lines.** -/
theorem lines_hold {l} (sound : ∀ L ∈ levers, L.Sound) (ok : ∀ x ∈ l, x.ok) (h : (more levers l).rules.Passes (more levers l).data w) : All l := fun x m => by
  obtain ⟨W, D, rfl, H⟩ := h; obtain ⟨j, t⟩ := tagged_mem (k := 0) (n := 0) m; have r : (x.rules levers j).Hold W := H.of_all (List.mem_map_of_mem t); have o := ok x m
  have no : ¬prime ∣ 1 := fun h => absurd (zero_of_le h (by simp) (by simp)) one_ne_zero
  cases x <;> simp only [Line.ok, decide_eq_true_eq, List.all_eq_true, List.forall_mem_append] at o
  · simpa [ranged, Line.Holds, World.weights] using (r 0 ok_zero).within _ (.head _)
  · intro on; have := (r 0 ok_zero).zero _ (.head _); rw [on.product o] at this; exact no this
  · intro on; have := (r 0 ok_zero).zero _ (.head _); rwa [Ex.val_sub, on.product o, Ex.val_total, List.map_map] at this
  · intro on; have := (r 0 ok_zero).zero _ (.head _)
    rwa [Ex.val_mul, on.product o.1.1, one_mul, Ex.val_sub, Size.ex, Size.ex, Ex.val_mul, Ex.val_mul, val_product o.1.2, val_product o.2] at this
  · rename_i g high a; intro on small; have size : high.size ≤ 40 := Nat.size_le.2 o.2
    have := room_nonneg r (by unfold Ints.atMost; dsimp only; split <;> simp [Ints.anyCard]) (by unfold Ints.atMost; dsimp only; omega) ok_zero
    rw [show Ex.val W (Ints.atMost ..).a _ = high - a.val W.weights by simp only [Ints.atMost, Ex.val_sub, Ex.val_mul, on.product o.1.1, Size.ex, val_product o.1.2, Ex.val_num, Ex.val_zero, Size.val]; ring, abs_le] at this
    rw [abs_le] at small; have := o.2; omega
  rename_i name p g s; intro on; simp only [Line.rules, Line.by] at r
  cases a : levers.find? (·.name = name) with
  | none => rw [a] at r; exact absurd ((r 0 ok_zero).zero _ (.head _)) no
  | some L => rw [a] at r; exact ⟨L, a, sound L (List.mem_of_find?_eq_some a) j p s _ W (D.mono fun q u => List.mem_flatMap.2 ⟨_, t, by simpa [Line.by, a] using u⟩) r (on.product o)⟩
/-- **What passes the lines is admitted by a family of the spec.** -/
theorem admitted {hosts families l} (sound : ∀ L ∈ levers, L.Sound) (c : compile hosts families = .ok l) (h : (more levers l).rules.Passes (more levers l).data w) (m : H ∈ hosts) (is : H.Is levers w held ls es) :
    ∃ family ∈ families, (family.scheme = H.scheme ∧ family.fields.map (·.1) ⊆ "layers" :: H.ends.map (·.1)) ∧ ∃ σ, AdmitsLayers σ family.layers ls ∧ ∀ x ∈ es, ∀ i, Admits σ ((family.field x.1).inLayer i) x.2 := by
  obtain ⟨_, -, c⟩ := bind_ok (error_ok c); obtain ⟨raw, a, c⟩ := bind_ok c; obtain ⟨_, b, c⟩ := bind_ok c; cases c
  unfold need at b; split at b; swap; · cases b
  rename_i k; have all := lines_hold sound (List.all_eq_true.1 (of_decide_eq_true k).1) h; obtain ⟨_, a', rfl⟩ := map_ok a; obtain ⟨j, m⟩ := List.mem_iff_getElem?.1 m
  obtain ⟨x, e, y⟩ := each_ok a' (fun x u => all x (List.mem_eraseDups.2 u)) (H, j) (List.mem_zipIdx_iff_getElem?.2 m)
  have on : On w [H.on] := List.forall_mem_singleton.2 is.on
  obtain ⟨⟨⟩⟩ | ⟨_, u, _, _, e, y, on⟩ := pick_sound e y on; · exact absurd on (y _ (.head _))
  obtain ⟨q, u', rfl⟩ := List.mem_map.1 u; obtain ⟨u, v⟩ := List.mem_filter.1 u'
  exact ⟨q.1, List.fst_mem_of_mem_zipIdx u, ⟨of_decide_eq_true v, (fields_sound rfl is on e y).2⟩, _, (fields_sound rfl is on e y).1⟩
end KL.Narrow
