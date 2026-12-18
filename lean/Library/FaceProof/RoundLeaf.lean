-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/RoundLeaf.lean: a leaf is read back from its digest in a good log, and one level of a tree from the level above.
-/
import FaceProof.RoundAsks

set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal

namespace FlashProve.Compiler
open VerifiableInference HashCore HashCore.Game

variable {X : Bytes → List Dig} {h : Hash} {L H : Log} {shape : TreeShape} {file rest : Bytes} {qs : List Bytes} {α β : Type}

theorem evaluate_hash' (x : Bytes) : (hash x).evaluate h = (fn h x).bytes := evaluate_hash h x

theorem does_mapM {f : α → _root_.FlashProve.Compiler.Reading β} {P : α → β → List Bytes → Prop}
    (hP : ∀ a file b rest q, Reading.Does h (f a) file b rest q → P a b q) : ∀ {l : List α} {file r rest qs},
    Reading.Does h (l.mapM f) file r rest qs →
      List.Forall₂ (fun a b => ∃ q, q ⊆ qs ∧ P a b q) l r ∧ ∀ y ∈ qs, ∃ a b q, (q ⊆ qs ∧ P a b q) ∧ y ∈ q
  | [], _, _, _, _, e => by
    rw [List.mapM_nil, Reading.does_pure] at e
    obtain ⟨rfl, -, rfl⟩ := e
    exact ⟨.nil, fun _ m => nomatch m⟩
  | a :: l, _, _, _, _, e => by
    simp only [List.mapM_cons, Reading.does_bind, Reading.does_pure] at e
    obtain ⟨b, _, q, _, e1, ⟨r, _, q', _, e2, ⟨rfl, -, rfl⟩, rfl⟩, rfl⟩ := e
    obtain ⟨i1, i2⟩ := does_mapM hP e2
    refine ⟨.cons ⟨q, List.subset_append_left _ _, hP _ _ _ _ _ e1⟩ (i1.imp fun _ _ ⟨u, s, p⟩ => ⟨u, fun y m => by simp [s m], p⟩),
      fun y m => ?_⟩
    · rw [List.append_nil] at m
      exact (List.mem_append.1 m).elim (fun m => ⟨a, b, q, ⟨List.subset_append_left _ _, hP _ _ _ _ _ e1⟩, m⟩) fun m =>
        let ⟨a, b, u, ⟨s, p⟩, m⟩ := i2 y m; ⟨a, b, u, ⟨fun y m => by simp [s m], p⟩, m⟩

theorem forall₂_right {R : α → β → Prop} : ∀ {l : List α} {r : List β}, List.Forall₂ R l r → ∀ b ∈ r, ∃ a ∈ l, R a b
  | _, _, .cons x t, b, m => (List.mem_cons.1 m).elim (fun e => ⟨_, List.mem_cons_self, e ▸ x⟩)
      fun m => let ⟨a, m', y⟩ := forall₂_right t b m; ⟨a, List.mem_cons_of_mem _ m', y⟩

theorem forall₂_left {R : α → β → Prop} : ∀ {l : List α} {r : List β}, List.Forall₂ R l r → ∀ a ∈ l, ∃ b ∈ r, R a b
  | _, _, .cons x t, b, m => (List.mem_cons.1 m).elim (fun e => ⟨_, List.mem_cons_self, e ▸ x⟩)
      fun m => let ⟨a, m', y⟩ := forall₂_left t b m; ⟨a, List.mem_cons_of_mem _ m', y⟩

theorem forall₂_map {R : α → β → Prop} {g : β → α} (e : ∀ a b, R a b → g b = a) :
    ∀ {l : List α} {r : List β}, List.Forall₂ R l r → r.map g = l
  | _, _, .nil => rfl
  | _, _, .cons x t => by rw [List.map_cons, e _ _ x, forall₂_map e t]

theorem down_step {node : ℕ → Bytes} {r : Dig} {k width i : ℕ} {v : Bytes} (good : Good X H) (long : ∀ j < width, (node j).length = 32)
    (hi : i < width) (up : down H r k ((width + 1) / 2) (i / 2) = some (Dig.ofBytes v))
    (hv : if 2 * (i / 2) + 1 < width then v = (fn h (node (2 * (i / 2)) ++ node (2 * (i / 2) + 1))).bytes ∧
      (node (2 * (i / 2)) ++ node (2 * (i / 2) + 1), fn h (node (2 * (i / 2)) ++ node (2 * (i / 2) + 1))) ∈ H
      else v = node (2 * (i / 2))) :
    down H r (k + 1) width i = some (Dig.ofBytes (node i)) := by
  rw [down, halfUp, up, Option.bind_some]
  split
  · next z =>
    rw [if_pos z] at hv
    rw [hv.1, Dig.ofBytes_bytes, good.pre hv.2, Option.map_some, digAt]
    have a := long (2 * (i / 2)) (by omega)
    have b := long _ z
    rcases Nat.mod_two_eq_zero_or_one i with e | e
    · rw [e, List.drop_zero, List.take_left' a, show 2 * (i / 2) = i by omega]
    · rw [e, List.drop_left' a, List.take_of_length_le b.le, show 2 * (i / 2) + 1 = i by omega]
  · next z =>
    rw [if_neg z] at hv
    rw [hv, show 2 * (i / 2) = i by omega]

/-- The content that the input of a leaf's digest gives. -/
def leafAt (pre : ℕ → Option Bytes) (shape : TreeShape) (input : Option Bytes) : Bytes :=
  ((match shape.rule with
    | .parts count => input.map fun digests => (List.range count).flatMap fun i =>
      ((pre (digestAt digests (32 * i))).getD []).take (shape.leafLength / count)
    | _ => input).getD []).takeD shape.leafLength 0

theorem oracle_eq (pre : ℕ → Option Bytes) (shape : TreeShape) (root : ℕ) : shape.oracle pre root =
    (List.range shape.leaves).map fun place =>
      leafAt pre shape ((shape.leafBelow pre root place).bind pre) := rfl

theorem takeD_left (a b : Bytes) : (a ++ b).takeD a.length 0 = a := by
  induction a with
  | nil => rfl
  | cons x a ih => simp [ih]

theorem tagged_append (u : ℕ) (x : Bytes) : ∃ t, tagged u x = x ++ t :=
  let ⟨t, e, _⟩ := hInput_eq u x; ⟨t, tagged_eq ▸ e⟩

theorem use_tagged {u : ℕ} (hu : u < 128) (x : Bytes) : use (tagged u x) = u := tagged_eq ▸ use_hInput hu x

theorem flatMap_parts (c : Bytes) (n : ℕ) : ∀ k, ((List.range k).flatMap fun i => (c.drop (n * i)).take n) = c.take (n * k)
  | 0 => by simp
  | k + 1 => by rw [List.range_succ, List.flatMap_append, flatMap_parts c n k, Nat.mul_succ, List.take_add]; simp

theorem length_digests (D : ℕ → Dig) (k : ℕ) : ((List.range k).map fun i => (D i).bytes).flatten.length = 32 * k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]; simp [Dig.length_bytes]; omega

theorem digAt_digests (D : ℕ → Dig) (t : Bytes) {i : ℕ} : ∀ {k}, i < k →
    digAt (((List.range k).map fun i => (D i).bytes).flatten ++ t) (32 * i) = D i := by
  intro k hk
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.append_assoc]
    by_cases e : i = k
    · subst e
      simpa using digAt_eq _ t (D i) (length_digests D i)
    · exact ih _ (by omega)

theorem leaf_back {place : ℕ} {salt content : Bytes} (good : Good X H) (ok : shape.Regular)
    (long : content.length = shape.leafLength) (logged : Logged h H (asks h (shape.rule.hash place salt content))) :
    Silent (asks h (shape.rule.hash place salt content)) ∧ ∃ d : Dig, (shape.rule.hash place salt content).evaluate h = d.bytes ∧
      leafAt (preAt H) shape (pre d H) = content := by
  obtain ⟨leaves, n, rule, fours⟩ := shape
  obtain rfl : content.length = n := long
  cases rule with
  | salted tree padded =>
    simp only [LeafRule.hash, asks_hash, logged_cons, silent_cons, evaluate_hash'] at logged ⊢
    refine ⟨⟨by rw [use_tagged (by omega)]; omega, silent_nil⟩, _, rfl, ?_⟩
    rw [good.pre logged.1]
    obtain ⟨t, e⟩ := tagged_append 1 (content ++ (if padded = true then List.replicate ((64 - content.length % 64) % 64) 0 else []) ++
      salt ++ littleEndian 4 place ++ littleEndian 2 (leafMark tree place))
    rw [e]
    simp only [leafAt, Option.getD_some, List.append_assoc, takeD_left]
  | whole =>
    simp only [LeafRule.hash, asks_hash, logged_cons, silent_cons, evaluate_hash'] at logged ⊢
    refine ⟨⟨by rw [use_even (even_iff_two_dvd.1 ok)]; omega, silent_nil⟩, _, rfl, ?_⟩
    rw [good.pre logged.1]
    simpa [leafAt] using takeD_left content []
  | parts count =>
    obtain ⟨-, m, hm⟩ := ok
    dsimp only at hm
    simp only [LeafRule.hash, asks_bind, asks_mapM, evaluate_bind, evaluate_mapM, asks_hash, logged_append, logged_cons,
      silent_append, silent_cons, evaluate_hash'] at logged ⊢
    generalize hP : (fun i => if (List.take (content.length / count) (List.drop (content.length / count * i) content)).length = 128
      then List.take (content.length / count) (List.drop (content.length / count * i) content)
      else tagged 16 (List.take (content.length / count) (List.drop (content.length / count * i) content))) = P
    have hP' := fun i => congrFun hP i
    simp only [hP'] at logged ⊢
    refine ⟨⟨fun y my => ?_, ?_, silent_nil⟩, _, rfl, ?_⟩
    · obtain ⟨i, -, my⟩ := List.mem_flatMap.1 my
      rw [List.mem_singleton.1 my, ← hP' i]
      split
      · next z => rw [use_even (by omega)]; omega
      · rw [use_tagged (by omega)]; omega
    · split
      · rw [use_even (by rw [length_digests fun i => fn h (P i)]; omega)]; omega
      · rw [use_tagged (by omega)]; omega
    · rw [good.pre logged.2.1]
      obtain ⟨t, e⟩ : ∃ t, (if count = 8 then ((List.range count).map fun i => (fn h (P i)).bytes).flatten
          else tagged 18 ((List.range count).map fun i => (fn h (P i)).bytes).flatten) =
          ((List.range count).map fun i => (fn h (P i)).bytes).flatten ++ t := by
        split
        exacts [⟨[], (List.append_nil _).symm⟩, tagged_append _ _]
      rw [e]
      simp only [leafAt, Option.map_some, Option.getD_some]
      rw [List.flatMap_congr (g := fun i => (content.drop (content.length / count * i)).take (content.length / count)),
        flatMap_parts, Nat.div_mul_cancel ⟨m, hm⟩, List.take_length]
      · simpa using takeD_left content []
      intro i hi
      rw [digestAt_eq, digAt_digests (fun i => fn h (P i)) t (List.mem_range.1 hi), preAt_toNat,
        good.pre (logged.1 _ (List.mem_flatMap.2 ⟨i, hi, List.mem_singleton.2 rfl⟩)), Option.getD_some, ← hP' i]
      have len : ((content.drop (content.length / count * i)).take (content.length / count)).length = content.length / count := by
        have hi := List.mem_range.1 hi
        have e : content.length / count = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
        rw [List.length_take, List.length_drop, e, hm]
        have : m * (i + 1) ≤ count * m := by rw [Nat.mul_comm count]; exact Nat.mul_le_mul_left _ hi
        rw [Nat.mul_succ] at this
        omega
      split
      · exact List.take_of_length_le len.le
      · obtain ⟨t, e⟩ := tagged_append 16 ((content.drop (content.length / count * i)).take (content.length / count))
        rw [e, List.take_left' len]

end FlashProve.Compiler
