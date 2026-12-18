-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberGeneralTensors.lean: all tensors of the family wide for a network of int_general. -/
import KL.MemberGeneralTo
import KL.MemberGeneralOf
import KL.MemberHost
set_option maxRecDepth 20000
namespace KL.Eval.General
open Finset Allow.WideEq Allow.WideShared Allow.ClassFormat
open Spec (Tensors Reach unplaced placed_ok)
open Menu (Depth layers turnPower starts Has Extent wideWords wideUses)
deriving instance Inhabited for Vec, RMSNorm, HeadScale, OutScale, RoPE, Attention, Router, TiledMLP, Ends
/-- Parts and groups of each layer's own tiles, two tables of angles, and each layer's pick among them. -/
structure Choice where
  (parts : ℕ → ℕ × ℕ) (table : Bool → RoPE) (pick : ℕ → Bool)
def RoPE.z (R : RoPE) (y k : ℕ) : ℤ × ℤ := (R.rotation y k 0, R.rotation y k 1)
def opening (m : ℕ) (E : Ends) (T : Bool → RoPE) (a : Ints.Layer) : List Entry :=
  let both k n b (f : List ℕ → ℤ × ℤ) : List Entry := let s := n ++ [2, 2, 64]; [⟨"words/" ++ (k ++ "cos"), s, s, true, b, (f · |>.1)⟩, ⟨"words/" ++ (k ++ "sin"), s, s, true, b, (f · |>.2)⟩]
  ones 0 E.embedding_norm.words a ++ ([helper a "roots" [2] [2] 14, word "last" [16] [16] 1 (if · = [E.bias_block] then 1 else 0), ⟨"live/last", [8192], [8192], false, 1, fun l => if E.constant (l.headD 0) then 1 else 0⟩] ++
  both "" [m] 14 (fun | [t, b, y, k] => (T (b = 1)).table m y k t | _ => 0) ++ both "within_" [32] 48 (fun | [u, b, y, k] => turnPower ((T (b = 1)).z y k) u | _ => 0) ++
  both "step_" [] 48 (fun | [b, y, k] => turnPower ((T (b = 1)).z y k) 32 | _ => 0) ++ both "span_" [m / 32] 47 fun | [s, b, y, k] => starts ((T (b = 1)).amplitude y k) ((T (b = 1)).z y k) s | _ => 0)
def paired : Option (List scheme.Block) → Option (Attention × TiledMLP) | some [.attention A, .tiledMLP M] => some (A, M) | _ => none
def pair (N : Network scheme) (i : ℕ) := paired N.layers[i]?
def twice (k : String) (n grain : ℕ) : List (String × ℕ) := [(k ++ "*", n), (k, n / grain)]
section
variable [Reach] (N : Network scheme) (C : Choice) (a : ℕ → Ints.Layer)
def tableAt : ℕ → List Entry
  | 0 => opening (32 * Reach.spans) N.ends C.table (a 0) | i + 1 => (pair N i).elim [] fun x => entries (Ends.d_model N.ends) (32 * Reach.spans) x.1 x.2 (C.pick i) (a (i + 1))
omit [Reach] in
/-- Masks and switches, by their live entries. -/
def marks : ℕ → List (String × ℕ)
  | 0 => (pair N 0).elim [] fun x => ("mask/wide/family", 1) :: twice "mask/wide_head0" (x.1.heads / 2) 2 ++ twice "mask/wide_group" x.2.expert_tiles 1 ++ twice "mask/wide_expert" x.2.experts 8
  | i + 1 => (pair N i).elim [] fun x => (switches x.1 x.2).map (fun q => ("mask/wide/" ++ q.1, q.2.toNat)) ++ twice "mask/wide/dense" (C.parts i).1 1 ++ twice "mask/wide/dense_groups" (C.parts i).2 1 ++ twice "mask/wide/chosen" x.2.top_k 1
omit [Reach] in
def count (i : ℕ) (k : String) : ℕ := ((marks N C i).lookup k).getD 0
omit [Reach] in
def back (i : ℕ) (k : String) (l : List ℕ) : List ℕ := (Allow.WideEq.moved.lookup k).elim l fun x => l.modify x.1 (unplaced (count N C i "mask/wide/dense*") (count N C i "mask/wide/dense_groups*"))
/-- **The family's tensors**, with the helper words a. -/
def lay : Tensors := fun i k => ((tableAt N C a i).find? ("wide/" ++ ·.key = k)).elim (leading (count N C i k)) fun q l => q.at (back N C i q.key l)
def Entry.form (q : Entry) := (q.key, q.room, q.bits)
def forms (i : ℕ) := (if i = 0 then opening (32 * Reach.spans) default default 0 else entries 0 (32 * Reach.spans) default default false 0).map Entry.form
variable {N C a} {i : ℕ} {q : Entry} {w : Tensors}
theorem forms_ok (i) : ((forms i).map (·.1)).Nodup ∧ ∀ x ∈ forms i, x.2.2 ≤ 90 ∧ Menu.Parts.shared x.1 = false ∧ x.1 ≠ "mask/wide/dense*" ∧ ∀ y ∈ Allow.WideEq.moved.lookup x.1, y.2 = 255 ∧ x.2.1[y.1]? = some 256 := by
  unfold forms; split <;> reaches <;> decide +kernel
theorem table_forms (i) : (tableAt N C a i).map Entry.form = forms i ∨ tableAt N C a i = [] := by
  cases i; · exact .inl (by computes)
  rw [tableAt]; cases pair N _; exacts [.inr rfl, .inl (by computes)]
theorem form_mem (m : q ∈ tableAt N C a i) : q.form ∈ forms i := (table_forms i).elim (· ▸ List.mem_map_of_mem m) fun e => nomatch e ▸ m
theorem lay_own (m : q ∈ tableAt N C a i) : lay N C a i ("wide/" ++ q.key) = fun l => q.at (back N C i q.key l) := by
  have n : ((tableAt N C a i).map (·.key)).Nodup := (table_forms i).elim (fun e => by have := (forms_ok i).1; rwa [← e, List.map_map] at this) fun e => e ▸ .nil
  unfold lay; cases f : List.find? .. with
  | none => simpa using List.find?_eq_none.1 f q m
  | some y => rw [List.inj_on_of_nodup_map n (List.mem_of_find?_eq_some f) m (by simpa using List.find?_some f)]; rfl
theorem lay_mask {k} (h : ¬Menu.begins "wide/" k) : lay N C a i k = leading (count N C i k) := by
  rw [lay, List.find?_eq_none.2 fun q _ e => h (by rw [← of_decide_eq_true e]; exact Menu.begins_append ..)]; rfl
theorem lay_cases {k l} (z : lay N C a i k l ≠ 0) : (∃ q ∈ tableAt N C a i, "wide/" ++ q.key = k ∧ lay N C a i k l = q.at (back N C i q.key l)) ∨ ∃ n, (k, n) ∈ marks N C i ∧ lay N C a i k l = 1 ∧ ∃ j < n, l = [j] := by
  unfold lay at z ⊢; cases f : List.find? .. with
  | some y => exact .inl ⟨y, List.mem_of_find?_eq_some f, by simpa using List.find?_some f, rfl⟩
  | none =>
    rw [f] at z; obtain ⟨j, u, rfl⟩ := Menu.leading_ne z; refine .inr ⟨_, ?_, if_pos u, j, u, rfl⟩
    unfold count at u ⊢; cases g : (marks N C i).lookup k with | none => simp [g] at u | some n => obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 g; simp [e]
theorem lay_tiny (f : ∀ i, Fit (tableAt N C a i)) : Menu.Tiny (lay N C a) := fun i k l => by
  by_cases z : lay N C a i k l = 0; · simp [z, Spec.prime_val]
  obtain ⟨q, m, -, e⟩ | ⟨_, -, e, -⟩ := lay_cases z <;> rw [e, Spec.prime_val]; swap; · norm_num
  have r := (f i).at m (back N C i q.key l); have b : q.bits ≤ 90 := ((forms_ok i).2 _ (form_mem m)).1
  have p : (2 : ℤ) ^ q.bits ≤ 2 ^ 90 := pow_le_pow_right₀ one_le_two b; have s : (2 : ℤ) ^ (q.bits - 1) ≤ 2 ^ 90 := pow_le_pow_right₀ one_le_two (by omega)
  unfold Entry.Ranged IsSigned IsUnsigned at r; rw [abs_eq_max_neg]; split at r <;> omega
end
theorem below_trans {l s r : List ℕ} (b : List.Forall₂ (· < ·) l s) (d : List.Forall₂ (· ≤ ·) s r) : List.Forall₂ (· < ·) l r :=
  List.forall₂_iff_get.2 ⟨b.length_eq.trans d.length_eq, fun _ u v => (b.get u (b.length_eq ▸ u)).trans_le (d.get _ v)⟩
theorem modified {f : ℕ → ℕ} {n} (h : ∀ x, f x < n → x < n) : ∀ {j} {l s r : List ℕ}, List.Forall₂ (· < ·) (l.modify j f) s → List.Forall₂ (· ≤ ·) s r → r[j]? = some n → List.Forall₂ (· < ·) l r
  | _, [], _, _, a, b, _ => by simp_all
  | 0, _ :: _, _, _, .cons a b, .cons c d, e => by cases e; exact .cons (h _ (a.trans_le c)) (below_trans b d)
  | _ + 1, _ :: _, _, _, .cons a b, .cons c d, e => .cons (a.trans_le c) (modified h b d e)
theorem modify_back {f g : ℕ → ℕ} : ∀ {j} {l : List ℕ}, g (f (l.getD j 0)) = l.getD j 0 → (l.modify j f).modify j g = l
  | _, [], _ => by simp | 0, _ :: _, e => congrArg (· :: _) e | _ + 1, _ :: _, e => congrArg (_ :: ·) (modify_back e)
abbrev Roomy (t : List Entry) : Prop := ∀ q ∈ t, List.Forall₂ (· ≤ ·) q.size q.room
theorem ones_roomy {i o a} : Roomy (ones i o a) := List.forall_mem_flatMap.2 fun q _ => by unfold one; split <;> simp
theorem roomy {d m A M p a} (h : d ≤ 8192 ∧ A.heads ≤ 128 ∧ M.dense_tiles ≤ 256 ∧ M.experts ≤ 256 ∧ M.expert_tiles ≤ 64) : Roomy (entries d m A M p a) := List.forall_mem_append.2 ⟨ones_roomy, by
  spread [attending, feeding, headed, tiling, List.forall₂_cons, List.Forall₂.nil, le_refl, true_and]; split <;> omega⟩
attribute [local instance] Depth.reach
variable [Depth] {N : Network scheme} {C : Choice} {a : ℕ → Ints.Layer} {i : ℕ} {w : Tensors} (h : Has w .wide (lay N C a)) (hi : i ≤ layers)
include h hi
theorem has_own {q} (m : q ∈ tableAt N C a i) : w i ("wide/" ++ q.key) = fun l => q.at (back N C i q.key l) := (h _ _ ((Menu.owner_low (hi.trans_lt (by have := Menu.layers_le; omega)) _).trans (Menu.ownerOf_wide _).1)).trans (lay_own m)
theorem has_mask (k) (u : Menu.ownerOf k = .wide ∧ ¬Menu.begins "wide/" k := by decide +kernel) : w i k = leading (count N C i k) := (h _ _ ((Menu.owner_low (hi.trans_lt (by have := Menu.layers_le; omega)) _).trans u.1)).trans (lay_mask u.2)
theorem has_live {m : Menu.Mask} (k) (e : m.layer = i ∧ m.name.key = k) (le : count N C i k ≤ m.axis.top + 1) (u : Menu.ownerOf k = .wide ∧ ¬Menu.begins "wide/" k := by decide +kernel) : m.live w = count N C i k :=
  Menu.card_run le fun j _ => by rw [e.1, e.2, has_mask h hi k u]; simp [leading]
theorem seen_laid (r : Roomy (tableAt N C a i)) (p : count N C i "mask/wide/dense*" ≤ 4 ∧ count N C i "mask/wide/dense_groups*" ≤ 64) : Laid (tableAt N C a i) (K.seen w i) := fun q m => funext fun l => by
  obtain ⟨-, s, n, o⟩ := (forms_ok i).2 _ (form_mem m); dsimp only [Entry.form] at s n o
  rw [seen_is _ _ _ n, keyOf, if_pos s, has_own h hi m, Menu.Parts.place, has_live h hi (m := K.parts i) "mask/wide/dense*" ⟨rfl, rfl⟩ p.1, has_live h hi (m := K.groups i) "mask/wide/dense_groups*" ⟨rfl, rfl⟩ p.2]; unfold back
  generalize Allow.WideEq.moved.lookup q.key = g at o; obtain _ | ⟨j, t⟩ := g; · rfl
  replace o : t = 255 ∧ q.room[j]? = some 256 := o (j, t) rfl; obtain ⟨rfl, o⟩ := o; dsimp only [Option.elim]; split
  · rw [if_pos rfl, modify_back (placed_ok _ (by omega) _ (by omega) _ (by omega)).2.1.1]
  refine (if_neg fun u => ?_).symm
  have v := below_trans u (r q m); obtain ⟨x, y⟩ := List.getElem?_eq_some_iff.1 o
  have := v.get (v.length_eq ▸ x) x; simp_all [v.length_eq]; omega
end KL.Eval.General
