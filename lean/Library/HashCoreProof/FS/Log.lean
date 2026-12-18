-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
HashCoreProof/FS/Log.lean: the log of a run, its digest places, good logs, and values carried along
chains of absorbs.
-/
import HashCoreProof.FS.Cells
import HashCore.Oracle
noncomputable section
open scoped Classical ENNReal
namespace HashCore.Game

/-- The new queries of a run with their answers, newest first. -/
abbrev Log := List (Bytes × Dig)

/-- The log holds the query x. -/
def Asked (L : Log) (x : Bytes) : Prop := ∃ d, (x, d) ∈ L

/-- The log with x and its answer, if x is new. -/
def push (x : Bytes) (d : Dig) (L : Log) : Log := if Asked L x then L else (x, d) :: L

/-- Every answer of the log is that of f. -/
def Of (f : Fn) (L : Log) : Prop := ∀ x d, (x, d) ∈ L → d = f x

/-- The use of an input of odd length, and 0 for a bare input. -/
def use (x : Bytes) : ℕ := if x.length % 2 = 0 then 0 else (x.getLastD 0).toNat % 128

/-- The 32 bytes of a query from an offset. -/
def digAt (x : Bytes) (off : ℕ) : Dig := Dig.ofBytes ((x.drop off).take 32)

/-- The state that an absorb or a cell names. -/
def name (x : Bytes) : Dig := digAt x 0

variable (X : Bytes → List Dig)

/-- Where D2 stands in a seal behind a probes' pad, two masks and a key: byte 176, or behind the entries where a table (u32 2, its count) stands in the key's place. -/
def keyedOff (x : Bytes) : ℕ := if ofLE ((x.drop 140).take 4) = 2 then 148 + 4 * ofLE ((x.drop 144).take 4) else 176

/-- The digest places of a query: eight from its start (children, parts, the state), the root of an
absorb, the digest of an absorb "names", and the further places X. A seal (use 6) is no absorb: there the second place is keyedOff (byte 176 behind a key), where
D2 stands behind a probes' pad, two pads of y3 and a key (35). -/
def places (x : Bytes) : List Dig :=
  digAt x 40 :: digAt x (if use x = 6 then keyedOff x else 41) :: (List.range 8).map (fun i => digAt x (32 * i)) ++ X x

/-- The zero state, the digest places and the answers of a log. -/
def seen : Log → Finset Dig
  | [] => {0}
  | e :: L => insert e.2 ((places X e.1).toFinset ∪ seen L)

/-- Every query is new, and its answer was not seen before and is no place of its own query. -/
def Good : Log → Prop
  | [] => True
  | e :: L => ¬ Asked L e.1 ∧ e.2 ∉ (places X e.1).toFinset ∪ seen X L ∧ Good L

/-- The first query with answer r. -/
def pre (r : Dig) : Log → Option Bytes
  | [] => none
  | e :: L => (pre r L).or (if e.2 = r then some e.1 else none)

section trace
variable {A : Type _} (init : Log → A) (next : Log → A → A)

mutual
/-- A value carried along absorbs: init at an absorb on the zero state, next at any other. -/
def trace : Log → Dig → Option A
  | [], _ => none
  | e :: L, s => (trace L s).or (if s = e.2 then birth (e :: L) else none)
termination_by L => (L.length, 1)
/-- The value of the state that the newest query bears, if it is an absorb on a state with a value. -/
def birth : Log → Option A
  | [] => none
  | e :: L => if use e.1 = 2 then
      if name e.1 = 0 then some (init (e :: L)) else (trace L (name e.1)).map (next (e :: L))
    else none
termination_by L => (L.length, 0)
end
end trace

variable {X} {L L' H : Log} {x : Bytes} {d r : Dig} {f : Fn}

theorem suffix_ext {P : Log → Prop} (step : ∀ e L, P L → P (e :: L)) (s : L <:+ L') (a : P L) :
    P L' := by
  obtain ⟨t, rfl⟩ := s
  induction t with
  | nil => exact a
  | cons e t ih => exact step e _ ih

theorem Asked.mono (a : Asked L x) (s : L <:+ L') : Asked L' x := ⟨_, s.subset a.choose_spec⟩

theorem suffix_push (x d L) : L <:+ push x d L := by
  unfold push; split
  exacts [List.suffix_refl _, List.suffix_cons _ _]

theorem Of.mem_push (o : Of f L) (x) : (x, f x) ∈ Game.push x (f x) L := by
  unfold Game.push; split
  · next a => exact o _ _ a.choose_spec ▸ a.choose_spec
  · exact List.mem_cons_self

theorem Good.mono : ∀ {L' : Log}, Good X L' → L <:+ L' → Good X L
  | [], c, s => List.suffix_nil.1 s ▸ c
  | _ :: _, c, s => (List.suffix_cons_iff.1 s).elim (· ▸ c) (Good.mono c.2.2)

theorem seen_mono (s : L <:+ L') : seen X L ⊆ seen X L' := fun r a =>
  suffix_ext (P := (r ∈ seen X ·)) (fun e _ a => by simp [seen, a]) s a

theorem zero_seen (L : Log) : (0 : Dig) ∈ seen X L := seen_mono List.nil_suffix (by simp [seen])

theorem moment (m : (x, d) ∈ L) : ∃ g, (x, d) :: g <:+ L :=
  let ⟨a, b, e⟩ := List.append_of_mem m; ⟨b, e ▸ List.suffix_append _ _⟩

theorem seen_place (m : (x, d) ∈ L) (p : r ∈ places X x) : r ∈ seen X L :=
  let ⟨_, s⟩ := moment m; seen_mono s (by simp [seen, p])

theorem seen_out (m : (x, d) ∈ L) : d ∈ seen X L :=
  let ⟨_, s⟩ := moment m; seen_mono s (by simp [seen])

theorem digAt_mem (x : Bytes) {i : ℕ} (h : i < 8) : digAt x (32 * i) ∈ places X x :=
  List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (List.mem_range.2 h))))

theorem name_mem (x : Bytes) : name x ∈ places X x := digAt_mem x (i := 0) (by omega)
theorem root_mem (x : Bytes) : digAt x 40 ∈ places X x := by simp [places]
theorem extra_mem (h : r ∈ X x) : r ∈ places X x := List.mem_append_right _ h

/-- An answer that was seen at L belongs to a query of L. -/
theorem Good.mem_of_seen (c : Good X L') (s : L <:+ L') (e : (x, d) ∈ L') (m : d ∈ seen X L) :
    (x, d) ∈ L := by
  obtain ⟨g, s'⟩ := moment e
  rcases List.suffix_or_suffix_of_suffix s' s with a | a
  · exact a.subset List.mem_cons_self
  · rcases List.suffix_cons_iff.1 a with rfl | a
    · exact List.mem_cons_self
    · exact absurd (Finset.mem_union_right _ (seen_mono a m)) (c.mono s').2.1

/-- No two queries have one answer. -/
theorem Good.inj : ∀ {L : Log} {x'}, Good X L → (x, d) ∈ L → (x', d) ∈ L → x = x'
  | e :: L, _, c, a, b => by
    rcases List.mem_cons.1 a with q' | a' <;> rcases List.mem_cons.1 b with q | b'
    · rw [← q'] at q; cases q; rfl
    · subst q'; exact absurd (Finset.mem_union_right _ (seen_out b')) c.2.1
    · subst q; exact absurd (Finset.mem_union_right _ (seen_out a')) c.2.1
    · exact c.2.2.inj a' b'

theorem pre_some : ∀ {L : Log}, pre r L = some x → (x, r) ∈ L
  | e :: L, h => by
    rcases Option.or_eq_some_iff.1 h with q | ⟨-, q⟩
    · exact List.mem_cons_of_mem _ (pre_some q)
    · split at q
      · next z => cases q; subst z; exact List.mem_cons_self
      · cases q

theorem pre_ne_none : ∀ {L : Log}, (x, r) ∈ L → pre r L ≠ none
  | e :: L, m, h => by
    obtain ⟨a, b⟩ := Option.or_eq_none_iff.1 h
    rcases List.mem_cons.1 m with rfl | m
    · simp at b
    · exact pre_ne_none m a

theorem Good.pre (c : Good X L) (m : (x, r) ∈ L) : pre r L = some x := by
  obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (pre_ne_none m)
  rw [e, c.inj m (pre_some e)]

theorem Good.pre_stable (c : Good X L') (s : L <:+ L') (m : r ∈ seen X L) :
    Game.pre r L' = Game.pre r L := by
  cases e : Game.pre r L' with
  | some y => exact ((c.mono s).pre (c.mem_of_seen s (pre_some e) m)).symm
  | none =>
    cases e' : Game.pre r L with
    | none => rfl
    | some y => exact absurd e (pre_ne_none (s.subset (pre_some e')))

/-! ## Values along absorbs -/

variable {A B : Type _} {init : Log → A} {next : Log → A → A} {a : A} {s : Dig}

theorem trace_mono (e : trace init next L s = some a) (le : L <:+ L') : trace init next L' s = some a :=
  suffix_ext (P := (trace init next · s = some a)) (fun e _ a => by simp [trace, a]) le e

theorem trace_some : ∀ {L : Log}, trace init next L s = some a →
    ∃ x g, (x, s) :: g <:+ L ∧ birth init next ((x, s) :: g) = some a
  | [], h => by simp [trace] at h
  | e :: L, h => by
    rw [trace] at h
    rcases Option.or_eq_some_iff.1 h with q | ⟨-, q⟩
    · obtain ⟨x, g, s', b⟩ := trace_some q
      exact ⟨x, g, s'.trans (List.suffix_cons _ _), b⟩
    · split at q
      · next z => subst z; exact ⟨e.1, L, List.suffix_refl _, q⟩
      · cases q

theorem trace_seen (e : trace init next L s = some a) : s ∈ seen X L :=
  let ⟨_, _, q, _⟩ := trace_some e; seen_out (q.subset List.mem_cons_self)

/-- In a good log a state has the value of its birth. -/
theorem Good.trace {g} (c : Good X L) (s' : (x, d) :: g <:+ L) (b : birth init next ((x, d) :: g) = some a) :
    trace init next L d = some a := by
  refine trace_mono ?_ s'
  have : Game.trace init next g d = none := by
    by_contra n
    obtain ⟨_, q⟩ := Option.ne_none_iff_exists'.1 n
    exact (c.mono s').2.1 (Finset.mem_union_right _ (trace_seen q))
  simp [Game.trace, this, b]

/-- A state that was seen at L has its value at L. -/
theorem Good.trace_stable (c : Good X L') (le : L <:+ L') (m : s ∈ seen X L)
    (e : Game.trace init next L' s = some a) : Game.trace init next L s = some a := by
  obtain ⟨x, g, q, b⟩ := trace_some e
  obtain ⟨g', q'⟩ := moment (c.mem_of_seen le (q.subset List.mem_cons_self) m)
  rcases List.suffix_or_suffix_of_suffix q le with z | z
  · exact (c.mono le).trace z b
  · rcases List.suffix_cons_iff.1 z with rfl | z
    · exact (c.mono le).trace (List.suffix_refl _) b
    · exact absurd ⟨s, (q'.trans z).subset List.mem_cons_self⟩ (c.mono q).1

/-- An absorb on a state with a value bears a state with the next value. -/
theorem Good.birth_next {g} (c : Good X L) (s' : (x, d) :: g <:+ L) (u : use x = 2)
    (e : Game.trace init next L (name x) = some a) :
    birth init next ((x, d) :: g) = some (next ((x, d) :: g) a) := by
  obtain ⟨y, g', q, b⟩ := trace_some e
  have n0 : name x ≠ 0 := fun z => (c.mono q).2.1 (Finset.mem_union_right _ (z ▸ zero_seen _))
  have : Game.trace init next g (name x) = some a := by
    rcases List.suffix_or_suffix_of_suffix q s' with z | z
    · rcases List.suffix_cons_iff.1 z with z | z
      · cases z
        exact absurd (Finset.mem_union_left _ (List.mem_toFinset.2 (name_mem _))) (c.mono q).2.1
      · exact ((c.mono s').2.2).trace z b
    · rcases List.suffix_cons_iff.1 z with z | z
      · obtain ⟨z1, -⟩ := List.cons.inj z
        obtain rfl := (Prod.mk.inj z1).1
        exact absurd (Finset.mem_union_left _ (List.mem_toFinset.2 (name_mem _))) (c.mono q).2.1
      · exact absurd (Finset.mem_union_right _
          (seen_place (z.subset List.mem_cons_self) (name_mem _))) (c.mono q).2.1
  rw [birth, if_pos u, if_neg n0, this]; rfl

/-- A relation between two carried values, kept by every step on a state that was seen. -/
theorem trace_rel {init' : Log → B} {next' : Log → B → B} {R : A → B → Prop} (H : Log)
    (h0 : ∀ τ, R (init τ) (init' τ))
    (h1 : ∀ e g a b, e :: g <:+ H → R a b → R (next (e :: g) a) (next' (e :: g) b)) :
    ∀ L, L <:+ H → (∀ s, Option.Rel R (trace init next L s) (trace init' next' L s)) ∧
      Option.Rel R (birth init next L) (birth init' next' L)
  | [], _ => by simp [trace, birth]
  | e :: L, le => by
    have ih := (trace_rel H h0 h1 L ((List.suffix_cons _ _).trans le)).1
    have b : Option.Rel R (birth init next (e :: L)) (birth init' next' (e :: L)) := by
      rw [birth, birth]
      split_ifs
      · exact .some (h0 _)
      · have := ih (name e.1)
        generalize trace init next L _ = u, trace init' next' L _ = v at this
        cases this with
        | none => exact .none
        | some q => exact .some (h1 _ _ _ _ le q)
      · exact .none
    refine ⟨fun s => ?_, b⟩
    rw [trace, trace]
    have := ih s
    generalize trace init next L _ = u, trace init' next' L _ = v at this
    cases this with
    | some q => exact .some q
    | none => simp only [Option.none_or]; split_ifs; exacts [b, .none]

end HashCore.Game
