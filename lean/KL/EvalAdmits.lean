-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalAdmits.lean: a search for values of the variables at which a model block admits a network. -/
import KL.EvalCore
import KL.DslSolve
namespace KL.Eval
open Dsl Dsl.Outcome
instance (n v) : Decidable (IsConstant n v) := inferInstanceAs (Decidable (∀ x ∈ v.parts, _ ∨ _))
def leading (v : Value) : ℕ := ((v.parts.find? (· matches .atom _)).getD v).number
instance (σ v) : Decidable (Admits σ .secret v) := by unfold Admits; infer_instance
/-- The numbers that bounds can take at a value: its own, or any if it holds no number. -/
def numbers (v : Value) (any : Unit → List ℕ) : List ℕ := if v.parts.any (· matches .atom _) then [leading v] else any ()
def oneOf (miss : Mismatch) (f : ℕ → Outcome) (l : List ℕ) : Outcome := l.foldr (fun n o => (f n).or o) ⟨[], some miss⟩
abbrev Place := List (ℕ × String)
mutual
def seek (place : Place) : (spec v : Value) → Assignment → Outcome
  | .atom (.int n), v, α => test (decide (IsConstant n v)) ⟨place, .int n, v⟩ α
  | .atom a, v, α => test (v == .atom a) ⟨place, .atom a, v⟩ α
  | .node name fields, v, α => opened name (seekFields place 0 fields · α) ⟨place, .node name fields, v⟩ v
  | .list items, .list own, α => seekItems place 0 items own α
  | .secret, v, α => test (decide (Admits default .secret v)) ⟨place, .secret, v⟩ α
  | .automaton id states, v, α => test (v == .automaton id states) ⟨place, .automaton id states, v⟩ α
  | .upTo low high step, v, α => test ((numbers v fun _ => [(low + step - 1) / step * step]).any fun n => IsConstant n v ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n) ⟨place, .upTo low high step, v⟩ α
  | .size name low high step, v, α => let miss := ⟨place, .size name low high step, v⟩
    oneOf miss (fun n => (set name (.int n) miss α).andThen (test (IsConstant n v ∧ low ≤ n ∧ n ≤ high ∧ step ∣ n) miss)) (numbers v fun _ => (α.lookup name).elim (.range' low (high + 1 - low)) ([·.number]))
  | .once name body, v, α => (set name v ⟨place, .once name body, v⟩ α).andThen (seek place body v)
  | .choice first second, v, α => (seek place first v α).or (seek place second v α)
  | spec, v, _ => ⟨[], some ⟨place, spec, v⟩⟩
termination_by structural spec => spec
def seekItems (place : Place) (i : ℕ) : List Value → List Value → Assignment → Outcome
  | [], own, α => test own.isEmpty ⟨place, .list [], .list own⟩ α
  | x :: items, v :: rest, α => (seek (place ++ [(i, toString i)]) x v α).andThen (seekItems place (i + 1) items rest)
  | x :: _, [], _ => ⟨[], some ⟨place ++ [(i, toString i)], x, .list []⟩⟩
termination_by structural items => items
def seekFields (place : Place) (i : ℕ) : List (String × Value) → List (String × Value) → Assignment → Outcome
  | [], own, α => test own.isEmpty ⟨place, .node "" [], .node "" own⟩ α
  | (key, x) :: fields, (key', v) :: rest, α => let here := place ++ [(i, key)]
    if key' = key then (seek here x v α).andThen (seekFields place (i + 1) fields rest) else ⟨[], some ⟨here, .word key, .word key'⟩⟩
  | (key, x) :: _, [], _ => ⟨[], some ⟨place ++ [(i, key)], x, .list []⟩⟩
termination_by structural fields => fields
end
def seekLayers (own : List Value) : Value → Assignment → Outcome
  | .choice first second, α => (seekLayers own first α).or (seekLayers own second α)
  | .list items, α => seekItems [(0, "layers")] 0 (items.mapIdx Value.inLayer) own α
  | .times _ low high step layer, α => (seek [(0, "depth")] (.upTo low high step) (.int own.length) α).andThen (each (fun x => seek [(0, "layers"), (x.2, toString x.2)] (layer.inLayer x.2) x.1) own.zipIdx)
  | other, _ => ⟨[], some ⟨[], other, .list own⟩⟩
def seekAt (family : Model) (i : ℕ) : List (String × Value) → Assignment → Outcome := each fun x => seek [(1, "layer"), (i, toString i), (0, x.1)] ((family.field x.1).inLayer i) x.2
def Network.seek {S : Scheme} (N : Network S) (family : Model) : Outcome :=
  (((test (family.scheme = S.numerics ∧ family.fields.map (·.1) ⊆ N.written.fields.map (·.1)) ⟨[], .word family.scheme.word, .word S.numerics.word⟩ []).andThen (seekLayers (N.layers.map (.list <| ·.map S.written)) family.layers)).andThen
    (seekAt family N.layers.length (S.endFields N.ends))).andThen (each (fun layer => each (fun b => seekAt family layer.2 (S.modelFields b)) layer.1) N.layers.zipIdx)

variable {σ : String → Value}
theorem has_oneOf {miss f} (l : List ℕ) : (oneOf miss f l).Has σ ↔ ∃ n ∈ l, (f n).Has σ := by
  induction l with | nil => simp [oneOf] | cons n l ih => rw [oneOf, List.foldr_cons, has_or, ← oneOf, ih]; simp
theorem mem_numbers {v any} {n : ℕ} (h : IsConstant n v) : n ∈ numbers v any ∨ numbers v any = any () ∧ ∀ m, IsConstant m v := by
  unfold numbers; split <;> rename_i k
  · obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 (List.any_eq_true.1 k))
    have a := List.find?_some e
    obtain rfl | l := h x (List.mem_of_find?_eq_some e)
    · left; simp [leading, e, Value.number, Value.integer]
    · cases x <;> simp_all
  · exact .inr ⟨rfl, fun m x y => (h x y).imp_left fun e => absurd (List.any_eq_true.2 ⟨x, y, by rw [e]⟩) k⟩
theorem least_multiple {low step n : ℕ} (a : low ≤ n) (b : step ∣ n) : let m := (low + step - 1) / step * step; low ≤ m ∧ m ≤ n := by
  obtain ⟨k, rfl⟩ := b; intro m
  obtain rfl | p := step.eq_zero_or_pos; · simp_all [m]
  have := Nat.div_add_mod (low + step - 1) step; have := Nat.mod_lt (low + step - 1) p
  have c : (low + step - 1) / step < k + 1 := (Nat.div_lt_iff_lt_mul p).2 (by rw [Nat.add_mul, Nat.mul_comm k]; omega)
  exact ⟨by simp only [m]; rw [Nat.mul_comm]; omega, by simp only [m]; rw [Nat.mul_comm step]; exact Nat.mul_le_mul_right _ (by omega)⟩
mutual
theorem has_seek (place) : (spec v : Value) → ∀ α, ((seek place spec v α).Has σ ↔ Agrees σ α ∧ Admits σ spec v)
  | .atom a, v, α => by cases a <;> simp [seek, Admits]
  | .secret, v, α => by rw [seek, has_test, decide_eq_true_eq]; unfold Admits; rfl
  | .automaton .., v, α | .byLayer _, v, α | .times .., v, α => by simp [seek, Admits]
  | .node name fields, v, α => by
    have k := has_seekFields place 0 fields
    rw [seek, has_opened, Admits]; simp only [k]; exact ⟨fun ⟨o, e, a, b⟩ => ⟨a, o, e, b⟩, fun ⟨a, o, e, b⟩ => ⟨o, e, a, b⟩⟩
  | .list items, v, α => by
    have k := fun own => has_seekItems place 0 items own α
    cases v with | list own => rw [seek, k, Admits]; simp | _ => simp [seek, Admits]
  | .upTo low high step, v, α => by
    rw [seek, has_test, Admits, List.any_eq_true]; refine and_congr_right fun _ => ⟨fun ⟨n, _, h⟩ => ⟨n, of_decide_eq_true h⟩, fun ⟨n, h⟩ => ?_⟩
    obtain m | ⟨e, all⟩ := mem_numbers (any := fun _ => [(low + step - 1) / step * step]) h.1; · exact ⟨n, m, decide_eq_true h⟩
    have := least_multiple h.2.1 h.2.2.2
    exact ⟨_, by rw [e]; exact .head _, decide_eq_true ⟨all _, this.1, this.2.trans h.2.2.1, Nat.dvd_mul_left ..⟩⟩
  | .size name low high step, v, α => by
    rw [seek, has_oneOf, Admits]; simp only [has_andThen (has_test _ _), has_set, decide_eq_true_eq]
    refine ⟨fun ⟨n, _, h⟩ => ⟨h.1.1, n, h.1.2, h.2⟩, fun ⟨a, n, e, h⟩ => ⟨n, ?_, ⟨a, e⟩, h⟩⟩
    refine (mem_numbers h.1).elim id fun k => ?_
    rw [k.1]; clear k; obtain ⟨-, h⟩ := h; cases x : α.lookup name with
    | none => simp only [Option.elim, List.mem_range'_1]; omega
    | some y => rw [← a _ _ x, e]; simp [Value.number, Value.integer]
  | .once _ body, v, α => by rw [seek, has_andThen (has_seek place body v), has_set, Admits, and_assoc, eq_comm]
  | .choice a b, v, α => by rw [seek, has_or, has_seek, has_seek, Admits, and_or_left]
termination_by structural spec => spec
theorem has_seekItems (place i) : (items own : List Value) → ∀ α, ((seekItems place i items own α).Has σ ↔ Agrees σ α ∧ ItemsAdmit σ items own)
  | [], _, α | _ :: _, [], α => by simp [seekItems, ItemsAdmit]
  | x :: items, v :: rest, α => by rw [seekItems, ItemsAdmit, has_andThen (has_seekItems place (i + 1) items rest), has_seek]; simp [and_assoc]
termination_by structural items => items
theorem has_seekFields (place i) : (fields own : List (String × Value)) → ∀ α, ((seekFields place i fields own α).Has σ ↔ Agrees σ α ∧ FieldsAdmit σ fields own)
  | [], _, α | (_, _) :: _, [], α => by simp [seekFields, FieldsAdmit]
  | (key, x) :: fields, (key', v) :: rest, α => by
    rw [seekFields, FieldsAdmit]; split
    · subst key'; rw [has_andThen (has_seekFields place (i + 1) fields rest), has_seek]; simp [and_assoc]
    · next e => simp [e]
termination_by structural fields => fields
end
theorem has_seekLayers {own} : (spec : Value) → ∀ α, ((seekLayers own spec α).Has σ ↔ Agrees σ α ∧ AdmitsLayers σ spec own)
  | .choice a b, α => by rw [seekLayers, has_or, has_seekLayers a, has_seekLayers b, AdmitsLayers, and_or_left]
  | .list _, α => has_seekItems ..
  | .times .., α => by rw [seekLayers, has_andThen (has_each (fun _ => has_seek _ _ _) _), has_seek, AdmitsLayers, and_assoc]
  | .atom _, _ | .node .., _ | .byLayer _, _ | .size .., _ | .upTo .., _ | .secret, _ | .once .., _ | .automaton .., _ => by simp [seekLayers, AdmitsLayers]
theorem found_iff {o : Outcome} : o.found ≠ [] ↔ ∃ σ, o.Has σ :=
  ⟨fun h => have ⟨α, m⟩ := List.exists_mem_of_ne_nil _ h; ⟨fun v => (α.lookup v).getD default, α, m, fun v a e => by simp [e]⟩, fun ⟨_, _, m, _⟩ => List.ne_nil_of_mem m⟩
/-- **The search finds just the instances.** -/
theorem Network.seek_iff {S : Scheme} {N : Network S} {family} : (N.seek family).found ≠ [] ↔ N.Instantiates family := by
  rw [found_iff, Instantiates, ← exists_and_left]; refine exists_congr fun σ => ?_
  have k i l : ∀ α, (seekAt family i l α).Has σ ↔ Agrees σ α ∧ ∀ x ∈ l, Admits σ ((family.field x.1).inLayer i) x.2 := has_each (fun _ => has_seek _ _ _) l
  rw [seek, has_andThen (has_each (fun x : List S.Block × ℕ => has_each (fun b => k x.2 (S.modelFields b)) x.1) _), has_andThen (k _ _), has_andThen (has_seekLayers _), has_test, decide_eq_true_eq]
  exact ⟨fun ⟨⟨⟨⟨_, a⟩, b⟩, c⟩, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨⟨⟨⟨nofun, a⟩, b⟩, c⟩, d⟩⟩
theorem Network.instantiates {S : Scheme} {N : Network S} {family} (h : (N.seek family).found ≠ []) : N.Instantiates family := seek_iff.1 h
/-- Without variables. -/
def Outcome.plain (o : Outcome) : Bool := o.found.any fun α => α.all (α.lookup ·.1 = some default)
theorem Outcome.plain_iff {o : Outcome} : Outcome.plain o ↔ o.Has default := by
  simp only [plain, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, Has]
  refine exists_congr fun α => and_congr_right fun _ => ⟨fun h v a e => ?_, fun h x m => ?_⟩
  · obtain ⟨l, r, k, -⟩ := List.lookup_eq_some_iff.1 e; exact Option.some.inj ((h (v, a) (by simp [k])).symm.trans e)
  · obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (List.lookup_isSome_iff.2 ⟨x, m, beq_self_eq_true _⟩); rw [e, ← h _ _ e]; rfl
end KL.Eval
