-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DslCovers.lean: a test that one value of a spec admits all that another admits. -/
import KL.EvalCore
import KL.DslWalkKit
namespace KL.Dsl.Value
open Eval
mutual
/-- All ways to decide the choices, but those of variables. -/
def ways : Value → List Value
  | .node name fields => (fieldWays fields).map (.node name) | .list items => (itemWays items).map .list | .choice a b => a.ways ++ b.ways | x => [x]
def itemWays : List Value → List (List Value) | [] => [[]] | x :: l => x.ways.flatMap fun a => (itemWays l).map (a :: ·)
def fieldWays : List (String × Value) → List (List (String × Value)) | [] => [[]] | (k, x) :: l => x.ways.flatMap fun a => (fieldWays l).map ((k, a) :: ·)
end
/-- The numbers that a size takes. -/
def span : Value → Option (ℕ × ℕ × ℕ) | .upTo a b g | .size _ a b g => some (a, b, g) | .int (n : ℕ) => some (n, n, 1) | _ => none
def within (low high step : ℕ) (x : Value) : Bool := x.span.any fun q => low ≤ q.1 ∧ q.2.1 ≤ high ∧ (step ∣ q.2.2 ∨ q.1 = q.2.1 ∧ step ∣ q.1)
def anew : Value → Bool | .upTo .. => true | _ => false
def under (ρ : String → Value) : Value → Value | .size y .. | .once y _ => ρ y | x => x
mutual
/-- **The first admits what the second admits**, where τ gives each variable of the first a value of the second. -/
def covers (τ : String → Value) : (wide narrow : Value) → Bool
  | .secret, x => x = .secret
  | .atom a, x => x = .atom a || (span (.atom a)).any fun q => x.within q.1 q.1 1
  | .node a l, x => match x with | .node b m => a = b && coversFields τ l m | _ => false
  | .list l, x => match x with | .list m => coversItems τ l m | _ => false
  | .upTo low high step, x => x.within low high step
  | .size v low high step, x => x.within low high step && (¬x.anew ∧ τ v = x)
  | .once v a, x => match x with | .once y b => covers τ a b && τ v = .once y b | _ => false
  | .choice a b, x => covers τ a x || covers τ b x
  | _, _ => false
termination_by structural a => a
def coversItems (τ : String → Value) : List Value → List Value → Bool
  | [], m => m.isEmpty | a :: l, m => match m with | b :: m => covers τ a b && coversItems τ l m | [] => false
termination_by structural a => a
def coversFields (τ : String → Value) : List (String × Value) → List (String × Value) → Bool
  | [], m => m.isEmpty | (k, a) :: l, m => match m with | (j, b) :: m => k = j && (covers τ a b && coversFields τ l m) | [] => false
termination_by structural a => a
end
/-- Untrusted: the places where it doesn't, along the nearest alternatives. Another kind weighs more than another value. -/
partial def misses (τ : String → Value) (say : Value → Value → String) (path : String) (wide narrow : Value) : List (ℕ × String) := if covers τ wide narrow then [] else
  let own n := [(n, s!"{path}: {say wide narrow}")]
  match wide, narrow with
  | .choice .., x => ((wide.alternatives.map (misses τ say path · x)).argmin fun l => (l.map (·.1)).sum).getD []
  | .node a l, .node b m => if a = b ∧ l.map (·.1) = m.map (·.1) then (l.zip m).flatMap fun q => misses τ say s!"{path}, {a}.{q.1.1}" q.1.2 q.2.2 else own 100
  | .list l, .list m => if l.length = m.length then (l.zip m).flatMap fun q => misses τ say path q.1 q.2 else own 1000
  | _, _ => own 1
variable {ρ τ : String → Value}
theorem within_ok {low high step x v} (h : within low high step x) (k : Admits ρ x v) : ∃ n : ℕ, (¬x.anew → under ρ x = .int n) ∧ IsConstant n v ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n := by
  have main {a b g n : ℕ} (h : low ≤ a ∧ b ≤ high ∧ (step ∣ g ∨ a = b ∧ step ∣ a)) (k : a ≤ n ∧ n ≤ b ∧ g ∣ n) : low ≤ n ∧ n ≤ high ∧ step ∣ n :=
    ⟨by omega, by omega, h.2.2.elim (·.trans k.2.2) fun y => (show a = n by omega) ▸ y.2⟩
  unfold within span at h; split at h <;> simp only [Option.any, decide_eq_true_eq, Bool.false_eq_true] at h <;> rw [Admits] at k
  · obtain ⟨n, e, k⟩ := k; exact ⟨n, (absurd rfl ·), e, main h k⟩
  · obtain ⟨n, a, e, k⟩ := k; exact ⟨n, fun _ => a, e, main h k⟩
  · exact ⟨_, fun _ => rfl, k, main (g := 1) (by simpa using h) ⟨le_rfl, le_rfl, one_dvd _⟩⟩
theorem atom_free {σ a v} (k : Admits ρ (.atom a) v) : Admits σ (.atom a) v := by cases a <;> simpa [Admits] using k
mutual
theorem covers_ok : (a : Value) → ∀ {x v}, covers τ a x → Admits ρ x v → Admits (under ρ <| τ ·) a v
  | .secret, _, _, h, k => by rw [covers, decide_eq_true_eq] at h; subst h; unfold Admits at k ⊢; exact k
  | .atom a, x, v, h, k => by
    rw [covers, Bool.or_eq_true, decide_eq_true_eq] at h; obtain rfl | h := h; · exact atom_free k
    rcases a with (_ | _) | _ | _ | _ | _ | _ | _ <;> try cases h
    obtain ⟨n, -, e, p, q, -⟩ := within_ok h k; cases Nat.le_antisymm q p; rw [Admits]; exact e
  | .node a l, x, v, h, k => by
    cases x <;> simp only [covers, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Admits] at k ⊢; obtain ⟨own, e, k⟩ := k; exact ⟨own, h.1 ▸ e, fields_ok l h.2 k⟩
  | .list l, x, v, h, k => by
    cases x <;> simp only [covers, Bool.false_eq_true] at h
    rw [Admits] at k ⊢; obtain ⟨own, e, k⟩ := k; exact ⟨own, e, items_ok l h k⟩
  | .upTo .., _, _, h, k => by rw [Admits]; exact (within_ok h k).imp fun _ => And.right
  | .size .., _, _, h, k => by
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at h; rw [Admits]; exact (within_ok h.1 k).imp fun _ y => ⟨h.2.2 ▸ y.1 h.2.1, y.2⟩
  | .once _ a, x, _, h, k => by
    cases x <;> simp only [covers, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [Admits] at k ⊢; exact ⟨by rw [h.2]; exact k.1, covers_ok a h.1 k.2⟩
  | .choice a b, _, _, h, k => by rw [covers, Bool.or_eq_true] at h; rw [Admits]; exact h.imp (covers_ok a · k) (covers_ok b · k)
  | .byLayer _, _, _, h, _ | .automaton .., _, _, h, _ | .times .., _, _, h, _ => by simp [covers] at h
theorem items_ok : (l : List Value) → ∀ {m own}, coversItems τ l m → ItemsAdmit ρ m own → ItemsAdmit (under ρ <| τ ·) l own
  | [], m, _, h, k => by cases m; exact k; cases h
  | a :: l, m, _, h, k => by
    cases m; · cases h
    simp only [coversItems, Bool.and_eq_true] at h; rw [ItemsAdmit] at k ⊢; obtain ⟨v, rest, e, p, q⟩ := k; exact ⟨v, rest, e, covers_ok a h.1 p, items_ok l h.2 q⟩
theorem fields_ok : (l : List (String × Value)) → ∀ {m own}, coversFields τ l m → FieldsAdmit ρ m own → FieldsAdmit (under ρ <| τ ·) l own
  | [], m, _, h, k => by cases m; exact k; cases h
  | (_, a) :: l, m, _, h, k => by
    rcases m with _ | ⟨⟨j, b⟩, m⟩; · cases h
    simp only [coversFields, Bool.and_eq_true, decide_eq_true_eq] at h; rw [FieldsAdmit] at k ⊢; obtain ⟨v, rest, e, p, q⟩ := k; exact ⟨v, rest, h.1 ▸ e, covers_ok a h.2.1 p, fields_ok l h.2.2 q⟩
end
mutual
theorem some_way : (a : Value) → ∀ {v}, Admits ρ a v → ∃ x ∈ a.ways, Admits ρ x v
  | .node a l, _, k => by
    rw [Admits] at k; obtain ⟨own, e, k⟩ := k; obtain ⟨m, p, q⟩ := field_way l k
    exact ⟨.node a m, by rw [ways]; exact List.mem_map_of_mem p, by rw [Admits]; exact ⟨own, e, q⟩⟩
  | .list l, _, k => by
    rw [Admits] at k; obtain ⟨own, e, k⟩ := k; obtain ⟨m, p, q⟩ := item_way l k
    exact ⟨.list m, by rw [ways]; exact List.mem_map_of_mem p, by rw [Admits]; exact ⟨own, e, q⟩⟩
  | .choice a b, _, k => by
    rw [Admits] at k; rw [ways]
    exact k.elim (fun k => (some_way a k).imp fun _ y => ⟨List.mem_append_left _ y.1, y.2⟩) fun k => (some_way b k).imp fun _ y => ⟨List.mem_append_right _ y.1, y.2⟩
  | .atom _, _, k | .byLayer _, _, k | .size .., _, k | .upTo .., _, k | .secret, _, k | .once .., _, k | .automaton .., _, k | .times .., _, k => ⟨_, by simp [ways], k⟩
theorem item_way : (l : List Value) → ∀ {own}, ItemsAdmit ρ l own → ∃ m ∈ itemWays l, ItemsAdmit ρ m own
  | [], _, k => ⟨[], by simp [itemWays], k⟩
  | a :: l, _, k => by
    rw [ItemsAdmit] at k; obtain ⟨v, rest, e, p, q⟩ := k; obtain ⟨x, y, p⟩ := some_way a p; obtain ⟨m, z, q⟩ := item_way l q
    exact ⟨x :: m, by rw [itemWays]; exact List.mem_flatMap.2 ⟨x, y, List.mem_map_of_mem z⟩, by rw [ItemsAdmit]; exact ⟨v, rest, e, p, q⟩⟩
theorem field_way : (l : List (String × Value)) → ∀ {own}, FieldsAdmit ρ l own → ∃ m ∈ fieldWays l, FieldsAdmit ρ m own
  | [], _, k => ⟨[], by simp [fieldWays], k⟩
  | (j, a) :: l, _, k => by
    rw [FieldsAdmit] at k; obtain ⟨v, rest, e, p, q⟩ := k; obtain ⟨x, y, p⟩ := some_way a p; obtain ⟨m, z, q⟩ := field_way l q
    exact ⟨(j, x) :: m, by rw [fieldWays]; exact List.mem_flatMap.2 ⟨x, y, List.mem_map_of_mem z⟩, by rw [FieldsAdmit]; exact ⟨v, rest, e, p, q⟩⟩
end
end KL.Dsl.Value
