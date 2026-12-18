-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SeatKit.lean: a member's run is the meaning of the program in the weights. -/
import KL.EvalCore
import KL.SaysNarrow
namespace KL.Eval
open Finset
/-- On texts of 1 to so many tokens. -/
structure Same (R : Run) (M : Says.Meant) (rows : ℕ) (unit : ℕ := 0) : Prop where
  sizes : R.vocab = M.vocabulary ∧ R.depth = M.layers
  unused : ∀ v < R.vocab, R.unused v = !M.answerable v
  logit : ∀ l : List ℕ, 0 < l.length → l.length ≤ rows → ∀ v < R.vocab, M.logit l (l.length - 1) v = R.logits l v
  probe : ∀ l : List ℕ, 0 < l.length → l.length ≤ rows → ∀ i ≤ R.depth, ∀ p, M.probe l (Says.tap R.depth i) (l.length - 1) p = some (∑ c ∈ range R.d_model, 2 ^ unit * R.activation l i c * p c)
  flagged : ∀ l : List ℕ, 0 < l.length → l.length ≤ rows → ∀ u, M.flagged l (l.length - 1) u = R.saturated l
open StatementLanguage in
/-- As below, where late may read the position, A may read the rules' mark, and a block may read all rows that are ok. A relates the streams ahead of a site, I the inputs; all holds on the first rows. The rules tell the final norm's saturation (late) in the last block. -/
theorem Same.ofTimed {S : Scheme} {m : Network S} {R : Says.Rules} {a : Architecture} {N : R.Numbers} {rows unit L : ℕ} (A : Site → S.Stream → R.Stream × Bool → Prop) (I : Site → S.Input → R.Input → Prop) (late : ℕ → R.Stream → Bool) (ok : ℕ → Prop) (low : ∀ t < rows, ok t)
    (sizes : S.vocab m.ends = a.vocabulary ∧ m.layers.map (·.length) = a.layers.map (·.length) ∧ [] ∉ a.layers ∧ a.layers ≠ [])
    (unused : ∀ v < a.vocabulary, S.unused m.ends v = !(R.meaning a N).answerable v)
    (embed : ∀ l : Vec ℕ, ∀ t, ok t → A ⟨0, 0⟩ (S.embed m.ends l t) (R.embed a N (l t), false))
    (block : ∀ i j x b, (m.layers.getD i [])[j]? = some x → (a.layers.getD i [])[j]? = some b → ∀ (s : Vec S.Stream) (z : ℕ → R.Stream × Bool), ∀ t, ok t → (∀ r, ok r → A ⟨i, j⟩ (s r) (z r)) →
      let y := S.apply m.ends x (S.norm m.ends x s) t; let u := R.block a N ⟨i, j⟩ b z t
      I ⟨i, j⟩ (S.norm m.ends x s t) (R.enter a N ⟨i, j⟩ b (z t).1) ∧ A (if j + 1 < (a.layers.getD i []).length then ⟨i, j + 1⟩ else ⟨i + 1, 0⟩) y.1 u ∧ u.2 = ((z t).2 || y.2 || (i + 1 = a.layers.length ∧ j + 1 = (a.layers.getD i []).length) && late t u.1))
    (last : ∀ (s : Vec S.Stream) (z : R.Stream × Bool) t, A ⟨a.layers.length, 0⟩ (s t) z → let y := S.finalNorm m.ends (L ≤ a.layers.length) s t; y.2 = late t z.1 ∧ I ⟨a.layers.length, 0⟩ y.1 (R.finish a N z.1) ∧ ∀ v < a.vocabulary, R.logit a N (R.finish a N z.1) v = S.logits m.ends y.1 v)
    (probe : ∀ i x y, I ⟨i, 0⟩ x y → ∀ p : ℕ → ℤ, ∑ c ∈ range a.width, R.probed y c * p c = ∑ c ∈ range (S.d_model m.ends), 2 ^ unit * S.activation x c * p c) : Same (m.run L) (R.meaning a N) rows unit := by
  obtain ⟨voc, lens, full, some⟩ := sizes
  have len : m.layers.length = a.layers.length := by simpa using congrArg List.length lens
  have wide (i) : (m.layers.getD i []).length = (a.layers.getD i []).length := by
    have := congrArg (·.getD i 0) lens; simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this ⊢
    revert this; cases m.layers[i]? <;> cases a.layers[i]? <;> simp
  let P (i j : ℕ) (s : Vec (S.Stream × Bool)) (z : ℕ → R.Stream × Bool) := ∀ t, ok t → let out := j = (a.layers.getD i []).length
    A (if out then ⟨i + 1, 0⟩ else ⟨i, j⟩) (s t).1 (z t) ∧ (z t).2 = ((s t).2 || (i + 1 = a.layers.length ∧ out) && late t (z t).1)
  have inner (i) (s z) (h : P i 0 s z) (j) (le : j ≤ (a.layers.getD i []).length) :
      P i j (((m.layers.getD i []).take j).foldl m.step s) (((a.layers.getD i []).zipIdx.take j).foldl (fun s q => R.block a N ⟨i, q.2⟩ q.1 s) z) := by
    induction j with
    | zero => exact h
    | succ j ih =>
      have x := List.getElem?_eq_getElem (show j < _ from le.trans_eq (wide i).symm); have b := List.getElem?_eq_getElem (show j < _ from le)
      rw [List.take_add_one, List.take_add_one, List.getElem?_zipIdx, x, b, List.foldl_append, List.foldl_append]
      replace ih := ih (by omega); generalize List.foldl m.step s _ = s, List.foldl _ z _ = z at ih ⊢
      intro t lt; simp only [P, show j ≠ _ from Nat.ne_of_lt le, and_false, decide_false, Bool.false_and, Bool.or_false] at ih
      obtain ⟨-, u, v⟩ := block i j _ _ x b (vec s.size fun t => (s t).1) z t lt fun r k => (ih r k).1
      simp only [Option.map_some, Option.toList_some, List.foldl_cons, List.foldl_nil, Nat.zero_add]
      exact ⟨by by_cases c : j + 1 = (a.layers.getD i []).length; exacts [by rw [if_pos c]; rwa [if_neg (by omega)] at u, by rw [if_neg c]; rwa [if_pos (by omega)] at u], by rw [v, (ih t lt).2]; rfl⟩
  have pos (i) (lt : i < a.layers.length) : 0 ≠ (a.layers.getD i []).length := fun e => full (by rw [← List.length_eq_zero_iff.1 e.symm]; simp [lt])
  have all (l i) (le : i ≤ a.layers.length) : ∀ t, ok t → A ⟨i, 0⟩ (m.streams l i t).1 (R.before a N l i t) ∧ (R.before a N l i t).2 = ((m.streams l i t).2 || (i = a.layers.length) && late t (R.before a N l i t).1) := by
    induction i with
    | zero => exact fun t lt => ⟨embed (vec l.length (l.getD · 0)) t lt, by simp [Says.Rules.before, Network.streams, eq_comm (a := 0), some]⟩
    | succ i ih =>
      have := inner i (m.streams l i) (R.before a N l i) (fun t lt => by simpa [pos i le, show i ≠ a.layers.length by omega, -List.getD_eq_getElem?_getD] using ih (by omega) t lt) _ le_rfl
      rw [List.take_of_length_le (wide i).le, List.take_of_length_le (by simp)] at this
      have e : m.streams l (i + 1) = (m.layers.getD i []).foldl m.step (m.streams l i) := by
        simp only [Network.streams, List.take_add_one, List.flatten_append, List.foldl_append, List.getD_eq_getElem?_getD]; cases m.layers[i]? <;> simp
      rw [e, Says.Rules.before]; simpa only [P, if_true, and_true] using this
  have fin (l : List ℕ) (p : 0 < l.length) (q : l.length ≤ rows) := And.intro (all l _ le_rfl (l.length - 1) (low _ (by omega))).2
    (last (vec (m.streams l a.layers.length).size fun t => (m.streams l a.layers.length t).1) _ _ (all l _ le_rfl (l.length - 1) (low _ (by omega))).1)
  refine ⟨⟨voc, len⟩, fun v h => unused v (voc ▸ h), fun l p q v h => ?_, fun l p q i h f => ?_, fun l p q u => ?_⟩ <;> simp only [Network.run, len]
  · rw [Says.Rules.logit_eq, (fin l p q).2.2.2 v (voc ▸ h)]; simp [Network.tap, len]
  · replace h : i ≤ a.layers.length := len ▸ h
    unfold Says.tap; split <;> rename_i c; swap
    · obtain rfl := h.antisymm (not_lt.1 c); rw [Says.Rules.probe_eq.1, probe _ _ _ (fin l p q).2.2.1]; simp [Network.tap, len]
    obtain ⟨b, rest, e⟩ := List.exists_cons_of_length_pos (Nat.pos_of_ne_zero (pos i c).symm); obtain ⟨x, rest', e'⟩ := List.exists_cons_of_length_pos ((Nat.pos_of_ne_zero (pos i c).symm).trans_eq (wide i).symm)
    have k := (block i 0 x b (by rw [e']; rfl) (by rw [e]; rfl) (vec (m.streams l i).size fun t => (m.streams l i t).1) _ (l.length - 1) (low _ (by omega)) fun r k => (all l i h r k).1).1
    have : m.layers[i]?.bind (·.head?) = .some x := by rw [List.getD_eq_getElem?_getD] at e'; revert e'; cases m.layers[i]? <;> simp +contextual
    rw [Says.Rules.probe_eq.2 i c b rest e, probe _ _ _ k]; simp only [Network.tap, this]
  · rw [Says.Rules.flagged_eq, (fin l p q).1, ← (fin l p q).2.1]; simp [Network.tap, len]
open StatementLanguage in
/-- As below, where A may read the rules' mark, and a block may read all rows that are ok. A relates the streams ahead of a site, I the inputs; all holds on the first rows. The rules tell the final norm's saturation (late) in the last block. -/
theorem Same.ofMarked {S : Scheme} {m : Network S} {R : Says.Rules} {a : Architecture} {N : R.Numbers} {rows unit L : ℕ} (A : Site → S.Stream → R.Stream × Bool → Prop) (I : Site → S.Input → R.Input → Prop) (late : R.Stream → Bool) (ok : ℕ → Prop) (low : ∀ t < rows, ok t)
    (sizes : S.vocab m.ends = a.vocabulary ∧ m.layers.map (·.length) = a.layers.map (·.length) ∧ [] ∉ a.layers ∧ a.layers ≠ [])
    (unused : ∀ v < a.vocabulary, S.unused m.ends v = !(R.meaning a N).answerable v)
    (embed : ∀ l : Vec ℕ, ∀ t, ok t → A ⟨0, 0⟩ (S.embed m.ends l t) (R.embed a N (l t), false))
    (block : ∀ i j x b, (m.layers.getD i [])[j]? = some x → (a.layers.getD i [])[j]? = some b → ∀ (s : Vec S.Stream) (z : ℕ → R.Stream × Bool), ∀ t, ok t → (∀ r, ok r → A ⟨i, j⟩ (s r) (z r)) →
      let y := S.apply m.ends x (S.norm m.ends x s) t; let u := R.block a N ⟨i, j⟩ b z t
      I ⟨i, j⟩ (S.norm m.ends x s t) (R.enter a N ⟨i, j⟩ b (z t).1) ∧ A (if j + 1 < (a.layers.getD i []).length then ⟨i, j + 1⟩ else ⟨i + 1, 0⟩) y.1 u ∧ u.2 = ((z t).2 || y.2 || (i + 1 = a.layers.length ∧ j + 1 = (a.layers.getD i []).length) && late u.1))
    (last : ∀ (s : Vec S.Stream) (z : R.Stream × Bool) t, A ⟨a.layers.length, 0⟩ (s t) z → let y := S.finalNorm m.ends (L ≤ a.layers.length) s t; y.2 = late z.1 ∧ I ⟨a.layers.length, 0⟩ y.1 (R.finish a N z.1) ∧ ∀ v < a.vocabulary, R.logit a N (R.finish a N z.1) v = S.logits m.ends y.1 v)
    (probe : ∀ i x y, I ⟨i, 0⟩ x y → ∀ p : ℕ → ℤ, ∑ c ∈ range a.width, R.probed y c * p c = ∑ c ∈ range (S.d_model m.ends), 2 ^ unit * S.activation x c * p c) : Same (m.run L) (R.meaning a N) rows unit :=
  .ofTimed A I (fun _ => late) ok low sizes unused embed block last probe
open StatementLanguage in
/-- **Block by block.** A relates the streams ahead of a site, I the inputs; all holds on the first rows. The rules tell the final norm's saturation (late) in the last block. -/
theorem Same.ofBlocks {S : Scheme} {m : Network S} {R : Says.Rules} {a : Architecture} {N : R.Numbers} {rows unit L : ℕ} (A : Site → S.Stream → R.Stream → Prop) (I : Site → S.Input → R.Input → Prop) (late : R.Stream → Bool)
    (sizes : S.vocab m.ends = a.vocabulary ∧ m.layers.map (·.length) = a.layers.map (·.length) ∧ [] ∉ a.layers ∧ a.layers ≠ [])
    (unused : ∀ v < a.vocabulary, S.unused m.ends v = !(R.meaning a N).answerable v)
    (embed : ∀ l : Vec ℕ, ∀ t < rows, A ⟨0, 0⟩ (S.embed m.ends l t) (R.embed a N (l t)))
    (block : ∀ i j x b, (m.layers.getD i [])[j]? = some x → (a.layers.getD i [])[j]? = some b → ∀ (s : Vec S.Stream) (z : ℕ → R.Stream × Bool), ∀ t < rows, (∀ r ≤ t, A ⟨i, j⟩ (s r) (z r).1) →
      let y := S.apply m.ends x (S.norm m.ends x s) t; let u := R.block a N ⟨i, j⟩ b z t
      I ⟨i, j⟩ (S.norm m.ends x s t) (R.enter a N ⟨i, j⟩ b (z t).1) ∧ A (if j + 1 < (a.layers.getD i []).length then ⟨i, j + 1⟩ else ⟨i + 1, 0⟩) y.1 u.1 ∧ u.2 = ((z t).2 || y.2 || (i + 1 = a.layers.length ∧ j + 1 = (a.layers.getD i []).length) && late u.1))
    (last : ∀ (s : Vec S.Stream) z t, A ⟨a.layers.length, 0⟩ (s t) z → let y := S.finalNorm m.ends (L ≤ a.layers.length) s t; y.2 = late z ∧ I ⟨a.layers.length, 0⟩ y.1 (R.finish a N z) ∧ ∀ v < a.vocabulary, R.logit a N (R.finish a N z) v = S.logits m.ends y.1 v)
    (probe : ∀ i x y, I ⟨i, 0⟩ x y → ∀ p : ℕ → ℤ, ∑ c ∈ range a.width, R.probed y c * p c = ∑ c ∈ range (S.d_model m.ends), 2 ^ unit * S.activation x c * p c) : Same (m.run L) (R.meaning a N) rows unit :=
  .ofMarked (fun x s z => A x s z.1) I late (· < rows) (fun _ => id) sizes unused embed (fun i j x b e f s z t lt h => block i j x b e f s z t lt fun r k => h r (k.trans_lt lt)) (fun s z => last s z.1) probe
open Dsl
@[simp] theorem isAll_int {n m} : IsConstant n (.int m) ↔ m = n := by simp [IsConstant, Value.parts]
def Kept (σ τ : String → Value) : Value → Prop | .size x .. => τ x = σ x | .times .. => False | _ => True
mutual
/-- What an instance admits, its family admits. A value made once keeps its name, and τ has it. -/
theorem Admits.ofFixes {σ τ} : (a : Value) → ∀ {b v i}, (∀ p ∈ a.parts, Kept σ τ p) → a.Fixes σ b → Admits τ (b.inLayer i) v → Admits τ (a.inLayer i) v
  | .atom _, _, _, _, _, h, k | .byLayer _, _, _, _, _, h, k | .secret, _, _, _, _, h, k | .automaton .., _, _, _, _, h, k => by cases h; exact k
  | .node _ l, _, _, _, s, ⟨_, e, h⟩, k => by cases e; obtain ⟨_, e, k⟩ := k; exact ⟨_, e, FieldsAdmit.ofFixes l (fun _ m => s _ (.tail _ m)) h k⟩
  | .list l, _, _, _, s, ⟨_, e, h⟩, k => by cases e; obtain ⟨_, e, k⟩ := k; exact ⟨_, e, ItemsAdmit.ofFixes l (fun _ m => s _ (.tail _ m)) h k⟩
  | .choice a c, _, _, _, s, h, k => h.imp (Admits.ofFixes a (fun _ m => s _ (.tail _ (List.mem_append_left _ m))) · k) (Admits.ofFixes c (fun _ m => s _ (.tail _ (List.mem_append_right _ m))) · k)
  | .once _ a, _, _, _, s, ⟨e, h⟩, k => by cases e; exact ⟨k.1, Admits.ofFixes a (fun _ m => s _ (.tail _ m)) h k.2⟩
  | .size .., _, _, _, s, ⟨e, n, f, h⟩, k => by cases f; exact ⟨n, (s _ (.head _)).trans e.symm, k, h⟩
  | .upTo .., _, _, _, _, ⟨n, f, h⟩, k => by cases f; exact ⟨n, k, h⟩
  | .times .., _, _, _, s, _, _ => (s _ (.head _)).elim
theorem ItemsAdmit.ofFixes {σ τ} : (l : List Value) → ∀ {m o i}, (∀ p ∈ Value.partsOfItems l, Kept σ τ p) → Value.ItemsFix σ l m → ItemsAdmit τ (Value.rewriteItems (fun | .byLayer (.list e) => e.getD i (.list []) | y => y) m) o → ItemsAdmit τ (Value.rewriteItems (fun | .byLayer (.list e) => e.getD i (.list []) | y => y) l) o
  | [], _, _, _, _, h, k => by cases h; exact k
  | a :: l, _, _, _, s, ⟨_, _, e, h, h'⟩, k => by cases e; obtain ⟨_, _, e, k, k'⟩ := k; exact ⟨_, _, e, Admits.ofFixes a (fun _ m => s _ (List.mem_append_left _ m)) h k, ItemsAdmit.ofFixes l (fun _ m => s _ (List.mem_append_right _ m)) h' k'⟩
theorem FieldsAdmit.ofFixes {σ τ} : (l : List (String × Value)) → ∀ {m o i}, (∀ p ∈ Value.partsOfFields l, Kept σ τ p) → Value.FieldsFix σ l m → FieldsAdmit τ (Value.rewriteFields (fun | .byLayer (.list e) => e.getD i (.list []) | y => y) m) o → FieldsAdmit τ (Value.rewriteFields (fun | .byLayer (.list e) => e.getD i (.list []) | y => y) l) o
  | [], _, _, _, _, h, k => by cases h; exact k
  | (_, a) :: l, _, _, _, s, ⟨_, _, e, h, h'⟩, k => by cases e; obtain ⟨_, _, e, k, k'⟩ := k; exact ⟨_, _, e, Admits.ofFixes a (fun _ m => s _ (List.mem_append_left _ m)) h k, FieldsAdmit.ofFixes l (fun _ m => s _ (List.mem_append_right _ m)) h' k'⟩
end
theorem itemsAdmit_iff {σ} : ∀ {l o}, ItemsAdmit σ l o ↔ List.Forall₂ (Admits σ) l o
  | [], o => by simp [ItemsAdmit]
  | a :: l, o => by cases o <;> simp [ItemsAdmit, itemsAdmit_iff (l := l), and_assoc]
theorem itemsFix_iff {σ} : ∀ {l o}, Value.ItemsFix σ l o ↔ List.Forall₂ (Value.Fixes σ) l o
  | [], o => by simp [Value.ItemsFix]
  | a :: l, o => by cases o <;> simp [Value.ItemsFix, itemsFix_iff (l := l), and_assoc]
theorem parts_item {x : Value} : ∀ {l}, x ∈ l → x.parts ⊆ Value.partsOfItems l
  | _ :: _, .head _ => List.subset_append_left .. | _ :: _, .tail _ m => fun _ k => List.mem_append_right _ (parts_item m k)
/-- Layers are a list, a repeat or a choice of these. -/
def Stacked (σ τ : String → Value) : Value → Prop
  | .choice a b => Stacked σ τ a ∧ Stacked σ τ b | .list l => ∀ p ∈ Value.partsOfItems l, Kept σ τ p | .times _ _ _ _ x => ∀ p ∈ x.parts, Kept σ τ p | _ => False
theorem AdmitsLayers.ofFixes {σ τ b o} : (a : Value) → Stacked σ τ a → a.Fixes σ b → AdmitsLayers τ b o → AdmitsLayers τ a o
  | .choice a c, s, h, k => h.imp (ofFixes a s.1 · k) (ofFixes c s.2 · k)
  | .list l, s, ⟨m, e, h⟩, k => by
    cases e; simp only [AdmitsLayers, itemsAdmit_iff, itemsFix_iff, List.forall₂_iff_get, List.length_mapIdx, List.get_eq_getElem, List.getElem_mapIdx] at h k ⊢
    exact ⟨h.1.trans k.1, fun i a b => .ofFixes _ (fun p m => s p (parts_item (List.getElem_mem a) m)) (h.2 i a (h.1 ▸ a)) (k.2 i (h.1 ▸ a) b)⟩
  | .times _ _ _ _ x, s, ⟨m, e, n, h⟩, k => by
    cases e; simp only [AdmitsLayers, itemsAdmit_iff, List.forall₂_iff_get, List.length_mapIdx, List.get_eq_getElem, List.getElem_mapIdx] at k ⊢
    refine ⟨⟨_, by simp, k.1 ▸ n⟩, fun y u => ?_⟩
    obtain ⟨a, b⟩ := List.getElem?_eq_some_iff.1 (List.mem_zipIdx_iff_getElem?.1 u); exact .ofFixes x s (h _ (List.getElem_mem (k.1 ▸ a))) ((show _ = y.item from b) ▸ k.2 _ (k.1 ▸ a) a)
theorem fixes_field {σ key} : ∀ {l o}, Value.FieldsFix σ l o → ((Value.node "model" l).field key).Fixes σ ((Value.node "model" o).field key)
  | [], _, h => by cases h; rfl
  | (k, _) :: _, _, ⟨_, _, e, h, h'⟩ => by cases e; have := fixes_field (key := key) h'; simp only [Value.field, List.lookup_cons] at *; split; exacts [h, this]
/-- **An instance of an instance.** τ has the sizes of σ. -/
theorem Network.Instantiates.ofFixes {S} {N : Network S} {family model : Model} {σ τ} (h : family.Fixes σ model) (name : model.scheme = S.numerics) (keys : family.fields.map (·.1) ⊆ N.written.fields.map (·.1)) (stacked : Stacked σ τ family.layers)
    (kept : ∀ key ≠ "layers", ∀ p ∈ (family.field key).parts, Kept σ τ p) (layers : AdmitsLayers τ model.layers (N.layers.map (.list <| ·.map S.written)))
    (ends : ∀ x ∈ S.endFields N.ends, x.1 ≠ "layers" ∧ Admits τ ((model.field x.1).inLayer N.layers.length) x.2)
    (blocks : ∀ layer ∈ N.layers.zipIdx, ∀ b ∈ layer.1, ∀ x ∈ S.modelFields b, x.1 ≠ "layers" ∧ Admits τ ((model.field x.1).inLayer layer.2) x.2) : N.Instantiates family := by
  obtain ⟨⟨e, -⟩, _, f, h⟩ := h; cases f
  exact ⟨⟨e ▸ name, keys⟩, τ, .ofFixes _ stacked (fixes_field h) layers, fun x m => .ofFixes _ (kept _ (ends x m).1) (fixes_field h) (ends x m).2, fun l a b c x m => .ofFixes _ (kept _ (blocks l a b c x m).1) (fixes_field h) (blocks l a b c x m).2⟩
end KL.Eval
