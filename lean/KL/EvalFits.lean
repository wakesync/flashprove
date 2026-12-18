-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalFits.lean: the networks of a text that fits a family are instances of the family, if the family is keyed, the member spelt and the scheme Writes. -/
import KL.DslCovers
import KL.DslMember
import KL.DslDigest
namespace KL.Dsl
open Value Eval
variable {ρ τ : String → Value} {K : List String} {S : Dsl.Scheme}
namespace Value
def varies : Value → Bool | .once .. => true | .choice a b => a.varies || b.varies | _ => false
/-- Variables of values stand only in these fields. -/
def keyed (K : List String) : Value → Bool
  | .node _ fields => fields.all fun x => x.2.varies → x.1 ∈ K | .list items => items.all (!·.varies) | .times _ _ _ _ x | .once _ x => !x.varies | _ => true
/-- An array of this rank, where words may stand for lists. -/
def rank : ℕ → Value → Bool | 0, .atom _ | _ + 1, .word _ => true | r + 1, .list l => l.all (rank r) | _, _ => false
def isList : Value → Bool | .list _ => true | _ => false
end Value
def sizeKeys : List String := ["heads", "kv_heads", "groups", "experts", "top_k", "hidden", "dense_tiles", "expert_tiles", "bytes", "d_model"]
def scalar (S : Dsl.Scheme) (key : String) : Bool := key ∈ sizeKeys ∨ key ∈ ["norm_eps", "period", "floor", "offset", "original_context", "length"] ∨ S = .bf16 ∧ key = "eps"
def angled (S : Dsl.Scheme) (key : String) : Bool := S = .transformer ∧ key ∈ ["rotation", "amplitude"]
/-- How networks write lists. -/
def Arrayed (S : Dsl.Scheme) (key : String) (l : List Value) : Prop := ¬scalar S key ∧ (angled S key → l.all (rank 1) ∧ (key = "amplitude" → .word "by_pair" ∈ l))
def Ranked (S : Dsl.Scheme) (key : String) : Value → Prop | .list l => Arrayed S key l | _ => True
def Written (S : Dsl.Scheme) (v : Value) : Prop := ∀ p ∈ v.parts, match p with | .node _ fields => ∀ x ∈ fields, Ranked S x.1 x.2 | .atom _ | .list _ | .secret => True | _ => False
mutual
/-- No integer in it stands for an array. -/
def exact (S : Dsl.Scheme) (key : String) : Value → Bool
  | .atom (.int _) => scalar S key || (angled S key && key = "amplitude") | .atom _ => true | .list l => angled S key && l.all (rank 1) | .node _ fields => exactFields S fields | _ => false
def exactFields (S : Dsl.Scheme) : List (String × Value) → Bool | [] => true | (key, x) :: l => exact S key x && exactFields S l
end
/-- Public values in these fields are exact, sizes are atoms, and variables stand neither for experts nor for variables. -/
def Value.spelt (S : Dsl.Scheme) (K : List String) : Value → Bool
  | .node _ fields => fields.all fun x => (x.1 ∈ K → x.2.isPublic → exact S x.1 x.2) ∧ (x.1 ∈ sizeKeys → x.2.rank 0) ∧ (x.1 ∈ ["expert", "shared"] → x.2.bare = x.2)
  | .list l => l.all fun x => x.bare = x | .once _ x => x.bare = x | .atom _ | .secret | .byLayer _ => true | _ => false
theorem self_part (v : Value) : v ∈ v.parts := by cases v <;> exact .head _
theorem itemsAdmit_forall {σ} : ∀ {l own : List Value}, ItemsAdmit σ l own ↔ List.Forall₂ (Admits σ) l own
  | [], _ => List.forall₂_nil_left_iff.symm
  | _ :: _, _ => by simp only [ItemsAdmit, List.forall₂_cons_left_iff, itemsAdmit_forall]; exact exists₂_congr fun _ _ => by tauto
theorem atom_eq {a v} (k : Admits ρ (.atom a) v) (h : ¬v.isList) : v = .atom a := by
  cases a <;> first | exact k | exact (k v (self_part v)).resolve_right fun l => h (by cases v <;> cases l; rfl)
theorem size_eq {m v key} (a : m.rank 0) (i : key ∈ sizeKeys) (g : Ranked S key v) (k : Admits ρ m v) : v = m := by
  cases m <;> cases a; exact atom_eq k fun l => by cases v <;> cases l; exact g.1 (decide_eq_true (.inl i))
theorem all_eq {P : Value → Bool} (ih : ∀ {m v}, P m → P v → Admits ρ m v → v = m) {l own} (k : ItemsAdmit ρ l own) (a : l.all P) (b : own.all P) : own = l := by
  replace k := itemsAdmit_forall.1 k
  induction k with | nil => rfl | cons h _ i => rw [List.all_cons, Bool.and_eq_true] at a b; rw [ih a.1 b.1 h, i a.2 b.2]
theorem rank_eq : ∀ r {m v}, rank r m → rank r v → Admits ρ m v → v = m
  | 0, .atom _, .atom _, _, _, k => atom_eq k nofun
  | r + 1, .list _, _, a, b, ⟨_, e, k⟩ => by subst e; rw [all_eq (rank_eq r) k a b]
  | _ + 1, .word _, _, _, _, k => k
theorem Written.node {name l} : Written S (.node name l) ↔ ∀ x ∈ l, Ranked S x.1 x.2 ∧ Written S x.2 := by
  have e p : p ∈ partsOfFields l ↔ ∃ x ∈ l, p ∈ x.2.parts := by induction l with | nil => simp [partsOfFields] | cons x l ih => rw [partsOfFields, List.mem_append, ih]; simp only [List.mem_cons, exists_eq_or_imp]
  simp only [Written, Value.parts, List.forall_mem_cons, e]; exact ⟨fun h x m => ⟨h.1 x m, fun p j => h.2 p ⟨x, m, j⟩⟩, fun h => ⟨(h · · |>.1), fun p ⟨x, m, j⟩ => (h x m).2 p j⟩⟩
theorem Written.list {l} : Written S (.list l) ↔ ∀ x ∈ l, Written S x := by
  have e p : p ∈ partsOfItems l ↔ ∃ x ∈ l, p ∈ x.parts := by induction l <;> simp [partsOfItems, *]
  simp only [Written, Value.parts, List.forall_mem_cons, e, true_and]; exact ⟨fun h x m p j => h p ⟨x, m, j⟩, fun h p ⟨x, m, j⟩ => h x m p j⟩
mutual
theorem exact_eq : (m : Value) → ∀ {key v}, exact S key m → Ranked S key v → Written S v → Admits ρ m v → v = m
  | .atom a, _, v, h, g, _, k => by
    refine atom_eq k fun l => ?_; cases v <;> cases l; cases a <;> try cases k
    obtain h | h := Bool.or_eq_true_iff.1 h; · exact g.1 h
    have h := Bool.and_eq_true_iff.1 h; simpa using k _ (.tail _ (parts_item ((g.2 h.1).2 (of_decide_eq_true h.2)) (.head _)))
  | .list _, _, _, h, g, _, ⟨_, e, k⟩ => by subst e; have h := Bool.and_eq_true_iff.1 h; rw [all_eq (rank_eq 1) k h.2 (g.2 h.1).1]
  | .node _ l, _, _, h, _, r, ⟨_, e, k⟩ => by subst e; rw [fields_eq l h (Written.node.1 r) k]
theorem fields_eq : (l : List (String × Value)) → ∀ {own}, exactFields S l → (∀ x ∈ own, Ranked S x.1 x.2 ∧ Written S x.2) → FieldsAdmit ρ l own → own = l
  | [], _, _, _, k => k
  | (_, m) :: l, _, h, r, ⟨_, _, e, k, k'⟩ => by
    subst e; have h := Bool.and_eq_true_iff.1 h; exact congrArg₂ (Prod.mk _ · :: ·) (exact_eq m h.1 (r _ (.head _)).1 (r _ (.head _)).2 k) (fields_eq l h.2 (fun x i => r x (.tail _ i)) k')
end
theorem bare_parts {m p : Value} (h : p ∈ m.bare.parts) : p ∈ m.parts := by cases m <;> first | exact h | exact .tail _ h
theorem Admits.bare {m v} (k : Admits ρ m v) : Admits ρ m.bare v := by cases m <;> first | exact k.2 | exact k
theorem numeric_admits {m v σ} (h : m.numeric) (k : Admits ρ m v) : Admits σ .secret v := by
  unfold numeric at h; split at h <;> try cases h
  · exact k
  · obtain ⟨_, rfl, -⟩ := k; exact .inr nofun
  · exact k.elim
  · refine .inr ?_; obtain rfl | l := k v (by cases v <;> exact .head _); · exact nofun
    cases v <;> first | cases l; done | simp
  · obtain rfl : v = _ := k; exact .inr nofun
  · exact .inl k
mutual
theorem Matches.admits : (a : Value) → ∀ {m v}, (∀ p ∈ a.parts, p.keyed K) → (∀ p ∈ m.parts, p.spelt S K) → Written S v → (a.varies → m.isPublic → v = m) → Matches τ a m → Admits ρ m v → Admits (Value.under ρ <| τ ·) a v
  | .atom _, _, _, _, _, _, _, h, k => atom_free (h ▸ k)
  | .byLayer _, _, _, _, _, _, _, h, k | .automaton .., _, _, _, _, _, _, h, k => by cases h; exact k
  | .secret, _, _, _, _, _, _, h, k => numeric_admits h (Admits.bare k)
  | .upTo .., _, _, _, _, _, _, ⟨n, e, b⟩, k => by subst e; exact ⟨n, k, b⟩
  | .size .., _, _, _, _, _, _, ⟨x, n, e, b⟩, k => by subst e; exact ⟨n, congrArg (Value.under ρ) x.symm, k, b⟩
  | .choice a b, _, _, t, s, u, w, h, k => h.imp (Matches.admits a (fun p i => t p (.tail _ (List.mem_append_left _ i))) s u (fun y => w (Bool.or_eq_true_iff.2 (.inl y))) · k)
      (Matches.admits b (fun p i => t p (.tail _ (List.mem_append_right _ i))) s u (fun y => w (Bool.or_eq_true_iff.2 (.inr y))) · k)
  | .once x a, _, _, t, s, u, w, ⟨⟨e, o⟩, h⟩, k => by
    refine ⟨?_, Matches.admits a (fun p i => t p (.tail _ i)) (fun p i => s p (bare_parts i)) u (fun y => by simpa [keyed, y] using t _ (.head _)) h (Admits.bare k)⟩
    subst e; have := w rfl; dsimp only; generalize τ x = m at *
    cases m <;> first | exact this o | exact k.1 | cases o
  | .list l, _, _, t, s, u, _, ⟨_, e, h⟩, k => by
    subst e; obtain ⟨own, rfl, k⟩ := k
    exact ⟨own, rfl, items_admit l (fun p i => t p (.tail _ i)) (fun p i => s p (.tail _ i)) (Written.list.1 u) (t _ (.head _)) h k⟩
  | .node _ l, _, _, t, s, u, _, ⟨_, e, h⟩, k => by
    replace k := Admits.bare k; replace s p i := s p (bare_parts i); rw [e] at k s; obtain ⟨own, rfl, k⟩ := k
    exact ⟨own, rfl, fields_admit l (fun p i => t p (.tail _ i)) (fun p i => s p (.tail _ i)) (Written.node.1 u) (t _ (.head _))
      (fun x i => (of_decide_eq_true (List.all_eq_true.1 (s _ (.head _)) x i)).1) h k⟩
theorem items_admit : (l : List Value) → ∀ {m own}, (∀ p ∈ partsOfItems l, p.keyed K) → (∀ p ∈ partsOfItems m, p.spelt S K) → (∀ v ∈ own, Written S v) → l.all (!·.varies) →
    ItemsMatch τ l m → ItemsAdmit ρ m own → ItemsAdmit (Value.under ρ <| τ ·) l own
  | [], _, _, _, _, _, _, h, k => by cases h; exact k
  | a :: l, _, _, t, s, u, w, ⟨_, _, e, h, h'⟩, k => by
    subst e; obtain ⟨v, rest, rfl, k, k'⟩ := k; have w := Bool.and_eq_true_iff.1 w
    exact ⟨v, rest, rfl, Matches.admits a (fun p i => t p (List.mem_append_left _ i)) (fun p i => s p (List.mem_append_left _ i)) (u _ (.head _)) (fun y => by simp [y] at w) h k,
      items_admit l (fun p i => t p (List.mem_append_right _ i)) (fun p i => s p (List.mem_append_right _ i)) (fun p i => u p (.tail _ i)) w.2 h' k'⟩
theorem fields_admit : (l : List (String × Value)) → ∀ {m own}, (∀ p ∈ partsOfFields l, p.keyed K) → (∀ p ∈ partsOfFields m, p.spelt S K) → (∀ x ∈ own, Ranked S x.1 x.2 ∧ Written S x.2) →
    (l.all fun x => x.2.varies → x.1 ∈ K) → (∀ x ∈ m, x.1 ∈ K → x.2.isPublic → exact S x.1 x.2) → FieldsMatch τ l m → FieldsAdmit ρ m own → FieldsAdmit (Value.under ρ <| τ ·) l own
  | [], _, _, _, _, _, _, _, h, k => by cases h; exact k
  | (_, a) :: l, _, _, t, s, u, w, z, ⟨_, _, e, h, h'⟩, k => by
    subst e; obtain ⟨v, rest, rfl, k, k'⟩ := k; have w := Bool.and_eq_true_iff.1 w; have r := u _ (.head _)
    exact ⟨v, rest, rfl, Matches.admits a (fun p i => t p (List.mem_append_left _ i)) (fun p i => s p (List.mem_append_left _ i)) r.2
        (fun y o => exact_eq _ (z _ (.head _) (of_decide_eq_true w.1 y) o) r.1 r.2 k) h k,
      fields_admit l (fun p i => t p (List.mem_append_right _ i)) (fun p i => s p (List.mem_append_right _ i)) (fun p i => u p (.tail _ i)) w.2 (fun p i => z p (.tail _ i)) h' k'⟩
end
theorem Rows.admits {l m own : List Value} (t : ∀ a ∈ l, ∀ i < m.length, ¬(a.inLayer i).varies ∧ ∀ p ∈ (a.inLayer i).parts, p.keyed K) (s : ∀ a ∈ m, ∀ i < m.length, ∀ p ∈ (a.inLayer i).parts, p.spelt S K)
    (u : ∀ v ∈ own, Written S v) (h : Rows τ l m) (k : ItemsAdmit ρ (m.mapIdx inLayer) own) :
    l.length = own.length ∧ ∀ i (a : i < l.length) (b : i < own.length), Admits (Value.under ρ <| τ ·) (l[i].inLayer i) own[i] := by
  obtain ⟨e, k⟩ := List.forall₂_iff_get.1 (itemsAdmit_forall.1 k); rw [List.length_mapIdx] at e
  refine ⟨h.1.trans e, fun i a b => ?_⟩; have c : i < m.length := e ▸ b; have t := t _ (List.getElem_mem a) i c
  exact Matches.admits _ t.2 (s _ (List.getElem_mem c) i c) (u _ (List.getElem_mem b)) (absurd · t.1) (h.2 ((l[i], m[i]), i) (by simp [List.mem_zipIdx_iff_getElem?, a, c])) (by simpa using k i (by simpa) b)
/-- The layers that the field layers offers. -/
def Value.offered : Value → List Value | .choice a b => a.offered ++ b.offered | .list items => items | .times _ _ _ _ layer => [layer] | _ => []
theorem Stacks.admits {m own : List Value} (s : ∀ a ∈ m, ∀ i < m.length, ∀ p ∈ (a.inLayer i).parts, p.spelt S K) (u : ∀ v ∈ own, Written S v) (k : ItemsAdmit ρ (m.mapIdx inLayer) own) : (a : Value) →
    (∀ x ∈ a.offered, ∀ i < m.length, ¬(x.inLayer i).varies ∧ ∀ p ∈ (x.inLayer i).parts, p.keyed K) → Stacks τ m a → AdmitsLayers (Value.under ρ <| τ ·) a own
  | .choice a b, t, h => h.imp (Stacks.admits s u k a fun x i => t x (List.mem_append_left _ i)) (Stacks.admits s u k b fun x i => t x (List.mem_append_right _ i))
  | .list l, t, h => have := Rows.admits (l := l) t s u h k
    itemsAdmit_forall.2 (List.forall₂_iff_get.2 ⟨by simpa using this.1, fun i a b => by simpa using this.2 i (by simpa using a) b⟩)
  | .times .., t, ⟨⟨_, n, e, b⟩, h⟩ => by
    have := Rows.admits (fun x i => t x (by cases List.eq_of_mem_replicate i; exact .head _)) s u h k; have l := List.length_replicate.symm.trans this.1
    refine ⟨⟨n, List.forall_mem_singleton.2 (.inl (l ▸ e)), b⟩, fun x i => ?_⟩
    obtain ⟨c, y⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 i)
    simpa [y] using this.2 x.2 (this.1 ▸ c) c
/-- Up to this depth, variables of values stand only in these fields of constructors. -/
def Model.keyed (family : Model) (K : List String) (depth : ℕ) : Bool :=
  ∀ x ∈ family.layers.offered ++ family.fields.map (·.2), ∀ i ≤ depth, ¬(x.inLayer i).varies ∧ ∀ p ∈ (x.inLayer i).parts, p.keyed K
def Model.spelt (member : Model) (K : List String) : Bool := (member.width.rank 0 ∧ member.layers.isList ∧ member.layers.items.all (·.isList)) ∧
  ∀ x ∈ member.layers.items ++ member.fields.map (·.2), ∀ i ≤ member.depth, ∀ p ∈ (x.inLayer i).parts, p.spelt member.scheme K
theorem Model.look (M : Model) (key) : (key, M.field key) ∈ M.fields ∨ key ∉ M.fields.map (·.1) ∧ M.field key = .word "none" := by
  unfold Model.field Model.value Value.field; dsimp only; cases e : M.fields.lookup key
  · exact .inr ⟨fun m => let ⟨x, i, y⟩ := List.mem_map.1 m; by simpa [y] using List.lookup_eq_none_iff.1 e x i, rfl⟩
  · obtain ⟨_, _, e, -⟩ := List.lookup_eq_some_iff.1 e; exact .inl (by simp [e])
end KL.Dsl
namespace KL.Eval
open Dsl
/-- The scheme writes no list for a size, angles as arrays, and nothing open but the mark private. -/
structure Scheme.Writes (S : Scheme) : Prop where
  block : ∀ b, Written S.numerics (S.written b)
  ends : ∀ E, ∀ x ∈ S.endFields E, x.1 ≠ "layers" ∧ Ranked S.numerics x.1 x.2 ∧ Written S.numerics x.2
  model : ∀ b, ∀ x ∈ S.modelFields b, x.1 ≠ "layers" ∧ Written S.numerics x.2
variable {S : Scheme} {N : Network S}
theorem Scheme.Writes.layer (W : S.Writes) : ∀ v ∈ N.layers.map (Value.list <| ·.map S.written), Written S.numerics v :=
  List.forall_mem_map.2 fun _ _ => Written.list.2 (List.forall_mem_map.2 fun b _ => W.block b)
/-- An instance of the member's text is an instance of the family, if the family is keyed, the member spelt and the scheme Writes. -/
theorem Network.Instantiates.of_fits (W : S.Writes) {member family : Model} {τ K} (fit : member.FitsAt family τ) (keyed : family.keyed K member.depth) (spelt : member.spelt K)
    (h : N.Instantiates member) : N.Instantiates family := by
  obtain ⟨⟨name, keys⟩, ρ, rows, ends, own⟩ := h; obtain ⟨same, -, perm⟩ := of_decide_eq_true fit.1; have perm := List.isPerm_iff.1 perm
  have keyed := of_decide_eq_true keyed; obtain ⟨⟨-, listed, -⟩, spelt⟩ := of_decide_eq_true spelt; rw [name] at spelt
  obtain ⟨m, e⟩ : ∃ m, member.layers = .list m := by revert listed; cases member.layers <;> simp [Value.isList]
  have deep : member.depth = m.length := by rw [Model.depth, e]; rfl
  rw [e] at rows spelt; have long : m.length = N.layers.length := by simpa using (itemsAdmit_forall.1 rows).length_eq
  have outer (x : String × Value) (a : x.1 ≠ "layers") (r : Written S.numerics x.2) (i) (le : i ≤ N.layers.length) (k : Admits ρ ((member.field x.1).inLayer i) x.2) :
      Admits (Value.under ρ <| τ ·) ((family.field x.1).inLayer i) x.2 := by
    obtain f | f := family.look x.1
    · have t := keyed _ (List.mem_append_right _ (List.mem_map_of_mem f)) i (by omega); have h := fit.2 _ f; rw [Model.Meets, if_neg a] at h
      have g := (member.look x.1).resolve_right fun g => g.1 (perm.symm.subset (List.mem_map.2 ⟨_, f, rfl⟩))
      exact Matches.admits _ t.2 (spelt _ (List.mem_append_right _ (List.mem_map_of_mem g)) i (by omega)) r (absurd · t.1) (h i (List.mem_range.2 (by omega))) k
    · rw [((member.look x.1).resolve_left fun g => f.1 (perm.subset (List.mem_map.2 ⟨_, g, rfl⟩))).2] at k; rw [f.2]; exact k
  refine ⟨⟨same ▸ name, List.Subset.trans perm.symm.subset keys⟩, _, ?_, fun x a => outer x (W.ends _ x a).1 (W.ends _ x a).2.2 _ le_rfl (ends x a), fun l a b c x d =>
    outer x (W.model b x d).1 (W.model b x d).2 _ (List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 a)).1.le (own l a b c x d)⟩
  have f := (family.look "layers").resolve_right fun f => f.1 (perm.subset (List.mem_map_of_mem ((member.look "layers").resolve_right fun g => by cases e.symm.trans g.2)))
  have h := fit.2 _ f; rw [Model.Meets, if_pos rfl, e] at h
  exact Stacks.admits (m := m) (fun x a i lt => spelt x (List.mem_append_left _ a) i (by omega)) W.layer rows _ (fun x a i lt => keyed x (List.mem_append_left _ a) i (by omega)) h
end KL.Eval
