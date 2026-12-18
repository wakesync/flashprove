-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.EvalTop
import KL.NarrowBack

/-! Residual gains that a text leaves private can be 0. -/

namespace KL.Dsl.Value
open KL.Eval
def Free (l : List Value) : Prop := ∀ v ∈ l, v.field "residual_gain" ∈ [Value.secret, .word "none"]
theorem Free.left {a b} (h : Free (a ++ b)) : Free a := fun v m => h v (List.mem_append_left _ m)
theorem Free.right {a b} (h : Free (a ++ b)) : Free b := fun v m => h v (List.mem_append_right _ m)
theorem Free.tail {a b} (h : Free (a :: b)) : Free b := fun v m => h v (.tail _ m)
theorem Free.append {a b} (h : Free a) (k : Free b) : Free (a ++ b) := List.forall_mem_append.2 ⟨h, k⟩
theorem Free.item {l : List Value} (h : Free (partsOfItems l)) : ∀ x ∈ l, Free x.parts := by
  induction l with
  | nil => nofun
  | cons a l ih => exact List.forall_mem_cons.2 ⟨h.left, ih h.right⟩
theorem Free.fieldOf {l : List (String × Value)} (h : Free (partsOfFields l)) (k) : Free ((l.lookup k).getD (.word "none")).parts := by
  induction l with
  | nil => exact List.forall_mem_singleton.2 (.tail _ (.head _))
  | cons a l ih => obtain ⟨n, a⟩ := a; rw [List.lookup_cons]; split; exacts [h.left, ih h.right]
theorem lookup_rewrite (f k) : ∀ l : List (String × Value), (rewriteFields f l).lookup k = (l.lookup k).map (·.rewrite f)
  | [] => rfl
  | (n, a) :: l => by rw [rewriteFields, List.lookup_cons, List.lookup_cons, lookup_rewrite f k l]; split <;> rfl
section
variable (i : ℕ)
def layerRule : Value → Value | .byLayer (.list entries) => entries.getD i (.list []) | other => other
mutual
theorem free_rewrite : (s : Value) → Free s.parts → Free (s.rewrite (layerRule i)).parts
  | .node n l, h => List.forall_mem_cons.2 ⟨by
      have := h _ (.head _); simp only [field, lookup_rewrite] at this ⊢; revert this; cases l.lookup "residual_gain"; · exact id
      rintro (_ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩); exacts [.head _, .tail _ (.head _)], free_fields l h.tail⟩
  | .list l, h => List.forall_mem_cons.2 ⟨.tail _ (.head _), free_items l h.tail⟩
  | .choice a b, h => List.forall_mem_cons.2 ⟨.tail _ (.head _), (free_rewrite a h.tail.left).append (free_rewrite b h.tail.right)⟩
  | .times _ _ _ _ a, h | .once _ a, h => List.forall_mem_cons.2 ⟨.tail _ (.head _), free_rewrite a h.tail⟩
  | .byLayer a, h => by
    have := free_rewrite a h.tail; rw [rewrite]; generalize a.rewrite _ = b at this
    cases b <;> try exact List.forall_mem_cons.2 ⟨.tail _ (.head _), this⟩
    rename_i l; show Free (l.getD i (.list [])).parts; rw [List.getD_eq_getElem?_getD]; cases e : l[i]?
    exacts [List.forall_mem_singleton.2 (.tail _ (.head _)), this.tail.item _ (List.mem_of_getElem? e)]
  | .atom _, h | .size .., h | .upTo .., h | .secret, h | .automaton .., h => h
theorem free_items : (l : List Value) → Free (partsOfItems l) → Free (partsOfItems (rewriteItems (layerRule i) l))
  | [], h => h
  | a :: l, h => (free_rewrite a h.left).append (free_items l h.right)
theorem free_fields : (l : List (String × Value)) → Free (partsOfFields l) → Free (partsOfFields (rewriteFields (layerRule i) l))
  | [], h => h
  | (_, a) :: l, h => (free_rewrite a h.left).append (free_fields l h.right)
end
theorem Free.inLayer {s : Value} (h : Free s.parts) : Free (s.inLayer i).parts := free_rewrite i s h
end

def nought : Value → Value | .atom (.int _) => .int 0 | v => v
mutual
/-- The first residual gain of each constructor is 0. -/
def ungain : Value → Value
  | .node n l => .node n (ungainFields true l)
  | .list l => .list (ungainItems l)
  | v => v
def ungainItems : List Value → List Value | [] => [] | a :: l => a.ungain :: ungainItems l
def ungainFields (first : Bool) : List (String × Value) → List (String × Value)
  | [] => []
  | (k, a) :: l => if first ∧ k = "residual_gain" then (k, a.ungain.nought) :: ungainFields false l else (k, a.ungain) :: ungainFields first l
end
theorem ungainItems_eq : ∀ l, ungainItems l = l.map ungain | [] => rfl | a :: l => by rw [ungainItems, ungainItems_eq l]; rfl
mutual
theorem calm_constant {n} : (v : Value) → IsConstant n v → v.ungain = v
  | .node .., h => by simpa using h _ (.head _)
  | .list l, h => by rw [ungain, calm_constants l fun x m => h x (.tail _ m)]
  | .atom _, _ | .byLayer _, _ | .size .., _ | .upTo .., _ | .secret, _ | .once .., _ | .automaton .., _ | .choice .., _ | .times .., _ => rfl
theorem calm_constants {n} : (l : List Value) → (∀ x ∈ partsOfItems l, x = .int n ∨ x matches .list _) → ungainItems l = l
  | [], _ => rfl
  | a :: l, h => by rw [ungainItems, calm_constant a fun x m => h x (List.mem_append_left _ m), calm_constants l fun x m => h x (List.mem_append_right _ m)]
end
variable {σ : String → Value}
mutual
theorem admits_calm : (s : Value) → ∀ {t}, Free s.parts → Admits σ s t → Admits (ungain ∘ σ) s t.ungain
  | .atom a, t, _, h => by
    cases a <;> simp only [Admits] at h ⊢ <;> first | (subst h; rfl) | rwa [calm_constant t h]
  | .node _ l, _, f, h => by
    rw [Admits] at h ⊢; obtain ⟨own, rfl, h⟩ := h; exact ⟨_, rfl, fields_calm l true f.tail (fun _ => f _ (.head _)) h⟩
  | .list l, _, f, h => by rw [Admits] at h ⊢; obtain ⟨own, rfl, h⟩ := h; exact ⟨_, rfl, items_calm l f.tail h⟩
  | .secret, t, _, h => by cases t <;> first | exact h | exact .inr Bool.false_ne_true | exact (h.elim nofun (· rfl)).elim
  | .automaton .., _, _, h => by rw [Admits] at h ⊢; subst h; rfl
  | .upTo .., t, _, h => by rw [Admits] at h ⊢; obtain ⟨n, a, b⟩ := h; exact ⟨n, (calm_constant t a).symm ▸ a, b⟩
  | .size .., t, _, h => by rw [Admits] at h ⊢; obtain ⟨n, e, a, b⟩ := h; exact ⟨n, congrArg ungain e, (calm_constant t a).symm ▸ a, b⟩
  | .once _ a, _, f, h => by rw [Admits] at h ⊢; exact ⟨congrArg ungain h.1, admits_calm a f.tail h.2⟩
  | .choice a b, _, f, h => by rw [Admits] at h ⊢; exact h.imp (admits_calm a f.tail.left) (admits_calm b f.tail.right)
  | .byLayer _, _, _, h | .times .., _, _, h => by simp [Admits] at h
theorem items_calm : (l : List Value) → ∀ {own}, Free (partsOfItems l) → ItemsAdmit σ l own → ItemsAdmit (ungain ∘ σ) l (ungainItems own)
  | [], _, _, h => by rw [ItemsAdmit] at h ⊢; subst h; rfl
  | a :: l, _, f, h => by rw [ItemsAdmit] at h ⊢; obtain ⟨v, r, rfl, p, q⟩ := h; exact ⟨_, _, rfl, admits_calm a f.left p, items_calm l f.right q⟩
theorem fields_calm : (l : List (String × Value)) → ∀ first {own}, Free (partsOfFields l) → (first = true → (l.lookup "residual_gain").getD (.word "none") ∈ [Value.secret, .word "none"]) →
    FieldsAdmit σ l own → FieldsAdmit (ungain ∘ σ) l (ungainFields first own)
  | [], _, _, _, _, h => by rw [FieldsAdmit] at h ⊢; subst h; rfl
  | (k, a) :: l, first, _, f, g, h => by
    rw [FieldsAdmit] at h ⊢; obtain ⟨v, r, rfl, p, q⟩ := h; rw [ungainFields]; split <;> rename_i c
    · obtain ⟨rfl, rfl⟩ := c
      refine ⟨_, _, rfl, ?_, fields_calm l false f.right nofun q⟩
      have p := admits_calm a f.left p; replace g := g rfl; simp only [List.lookup_cons, BEq.rfl, Option.getD_some] at g
      generalize v.ungain = u at p
      rcases g with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩
      · unfold nought; split; exacts [.inr Bool.false_ne_true, p]
      · simp only [Value.word, Admits] at p ⊢; subst p; rfl
    · refine ⟨_, _, rfl, admits_calm a f.left p, fields_calm l first f.right (fun e => ?_) q⟩
      have := g e; rwa [List.lookup_cons, show ("residual_gain" == k) = false from beq_false_of_ne fun x => c ⟨e, x.symm⟩] at this
end
theorem layers_calm : (s : Value) → ∀ {own}, Free s.parts → AdmitsLayers σ s own → AdmitsLayers (ungain ∘ σ) s (own.map ungain)
  | .choice a b, _, f, h => by rw [AdmitsLayers] at h ⊢; exact h.imp (layers_calm a f.tail.left) (layers_calm b f.tail.right)
  | .list l, _, f, h => by
    rw [AdmitsLayers] at h ⊢; rw [← ungainItems_eq]; refine items_calm _ ?_ h
    have k (l : List Value) (h : ∀ x ∈ l, Free x.parts) : Free (partsOfItems l) := by
      induction l with
      | nil => nofun
      | cons a l ih => exact (h _ (.head _)).append (ih fun x m => h x (.tail _ m))
    refine k _ fun x m => ?_; obtain ⟨i, lt, rfl⟩ := List.mem_mapIdx.1 m; exact (f.tail.item _ (List.getElem_mem _)).inLayer _
  | .times _ _ _ _ a, own, f, h => by
    rw [AdmitsLayers] at h ⊢
    refine ⟨by rw [List.length_map]; have := h.1; rwa [Admits] at this ⊢, fun x m => ?_⟩
    obtain ⟨y, n, rfl⟩ : ∃ y ∈ numbered own, x = (y.1.ungain, y.2) := by
      simp only [numbered, List.zipIdx_map] at m ⊢; obtain ⟨y, n, rfl⟩ := List.mem_map.1 m; exact ⟨y, n, rfl⟩
    exact admits_calm _ (f.tail.inLayer _) (h.2 y n)
  | .atom _, _, _, h | .node .., _, _, h | .byLayer _, _, _, h | .size .., _, _, h | .upTo .., _, _, h | .secret, _, _, h | .once .., _, _, h | .automaton .., _, _, h => by simp [AdmitsLayers] at h
end KL.Dsl.Value
namespace KL.Eval
open Dsl Dsl.Value
theorem inst_calm {S : Scheme} {N N' : Network S} {m : Model} (free : Free m.value.parts) (h : N.Instantiates m) (none : ∀ b, S.modelFields b = [])
    (layers : N'.layers.map (Value.list <| ·.map S.written) = (N.layers.map (Value.list <| ·.map S.written)).map ungain) (ends : S.endFields N'.ends = (S.endFields N.ends).map fun x => (x.1, x.2.ungain)) : N'.Instantiates m := by
  obtain ⟨⟨a, c⟩, σ, l, e, -⟩ := h
  have len : N'.layers.length = N.layers.length := by simpa using congrArg List.length layers
  refine ⟨⟨a, by simpa [Network.written, ends, Function.comp_def, Named.name] using c⟩, ungain ∘ σ, layers ▸ layers_calm _ (free.tail.fieldOf _) l, ?_, fun _ _ b _ _ k => by rw [none] at k; cases k⟩
  rw [ends, len]; exact List.forall_mem_map.2 fun x k => admits_calm _ ((free.tail.fieldOf _).inLayer _) (e x k)
end KL.Eval
