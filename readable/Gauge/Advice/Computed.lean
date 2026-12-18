-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- New arrays. -/
import Gauge.Advice.Expression
namespace Readable.Advised
open KL
theorem forall_push {α} {p : α → Prop} {l : Array α} {a} (h : ∀ x ∈ l, p x) (g : p a) : ∀ x ∈ l.push a, p x := fun x m => (Array.mem_push.1 m).elim (h x) (· ▸ g)
theorem forall_modify {α} {p : α → Prop} {l : Array α} {i f} (h : ∀ x ∈ l, p x) (g : ∀ x ∈ l, p (f x)) : ∀ x ∈ l.modify i f, p x := fun x m => by
  obtain ⟨j, lt, rfl⟩ := Array.getElem_of_mem m; rw [Array.getElem_modify]; split; exacts [g _ (Array.getElem_mem _), h _ (Array.getElem_mem _)]
theorem held_next {k : ℕ} {narrow : Bool} : isHeld (2 ^ 25 + k % 2 ^ 31 + if narrow then 2 ^ 32 else 0) := decide_eq_true (.inl (by split <;> omega))
theorem mem_ids {ts : List KL.Term} {i} : i ∈ ids ts ↔ ∃ t ∈ ts, ∃ f ∈ t.fs, i ∈ f.1.ids := by simp only [ids, List.mem_flatMap]
theorem unadvised {ts} : advisedIn ts = [] ↔ ∀ t ∈ ts, ∀ f ∈ t.fs, ∀ i ∈ f.1.ids, ¬isAdvised i := by
  simp only [advisedIn, List.eq_nil_iff_forall_not_mem, List.mem_eraseDups, List.mem_filter, mem_ids]
  exact ⟨fun h t a f b i c u => h i ⟨⟨t, a, f, b, c⟩, u⟩, fun h i ⟨⟨t, a, f, b, c⟩, u⟩ => h t a f b i c u⟩
theorem overPrime_fs {t} : (overPrime t).fs = t.fs.filter (halves · = none) := by
  unfold overPrime; dsimp only; split; swap; · rfl
  exact (List.filter_eq_self.2 fun f m => decide_eq_true (List.filterMap_eq_nil_iff.1 (List.isEmpty_iff.1 ‹_›) f m)).symm
theorem held_under {ts} (h : ∀ t ∈ ts, ∀ f ∈ t.fs, ∀ i ∈ f.1.ids ++ f.1.names.map (·.2), Viewed i) : ∀ i ∈ under (ids ts ++ (names ts).map (·.2)), isHeld i := by
  refine List.forall_mem_map.2 fun j d => ?_
  obtain ⟨d, c⟩ := List.mem_filter.1 d; refine Or.resolve_left (?_ : Viewed j) (of_decide_eq_true c)
  simp only [ids, names, List.mem_append, List.mem_map, List.mem_flatMap] at d h
  obtain ⟨t, a, f, b, c⟩ | ⟨k, ⟨t, a, f, b, c⟩, e⟩ := d; exacts [h t a f b _ (.inl c), h t a f b _ (.inr ⟨k, c, e⟩)]
variable [Setting] {ω ω' : World} {s : Transcript} {e : State} {k n : ℕ} {t : KL.Term} {ts : List KL.Term} {name : String}
theorem World.Is.advised {i x} (h : ω.Is i x) : isAdvised i := let ⟨_, _, _, _, _⟩ := h; decide_eq_true (by omega)
theorem World.Within.unadvised (h : ∀ t ∈ ts, ω.Within false n t) (lt : n < 4) : advisedIn ts = [] :=
  Advised.unadvised.2 fun t a f b _ c u => lt.not_ge (((h t a).1 f b).rests c u).2.1
theorem World.Within.bare (h : ω.Within false n t) (u : n % 4 = 0) (no : ∀ f ∈ t.fs, ∀ i ∈ f.1.ids, ¬isAdvised i) : ω.Within false 0 t :=
  h.imp_left fun h f a => (h f a).imp_right fun h i b => (h i b).imp (.inl <| ·.resolve_right fun c => (four.1 u).2 c.1)
    (.inl <| ·.resolve_right fun ⟨_, _, _, c, _⟩ => no f a i b c.advised)
theorem held_overPrime (h : ∀ t ∈ ts, ω.Within false 0 t) : ∀ i ∈ ids (ts.map overPrime), isHeld i := fun i m => by
  simp only [mem_ids, List.mem_map, exists_exists_and_eq_and, overPrime_fs, List.mem_filter, decide_eq_true_eq] at m
  obtain ⟨t, a, ⟨f, l⟩, ⟨b, c⟩, d⟩ := m
  obtain (u | u) | ⟨⟨⟩, u⟩ | u := ((h t a).1 _ b).2 i d
  exacts [u, absurd u.1 (by decide), by cases l; exacts [absurd rfl u, nomatch c], absurd u.2.1 (by decide)]
theorem held_reid {r} (h : ∀ t ∈ ts, ω.Within false 2 t) (v : ∀ i, Plainly 2 i ∨ i = 2 ^ 40 + 6 → Viewed (r i)) :
    ∀ i ∈ under (ids (ts.map (·.reid r)) ++ (names (ts.map (·.reid r))).map (·.2)), isHeld i :=
  held_under (List.forall_mem_map.2 fun t a => List.forall_mem_map.2 fun ⟨f, _⟩ b => by
    obtain ⟨x, y⟩ := (h t a).1 _ b
    replace y i m := v i ((y i m).imp_right (·.elim (fun u => by rw [u.1] at m; exact List.mem_singleton.1 m) (absurd ·.2.1 (by decide))))
    cases f <;> simp_all [Head.reid, Head.ids, Head.names])
theorem held_integers (h : ∀ t ∈ ts, ω.Within false 2 t) : ∀ i ∈ under (ids (ts.map asIntegers) ++ (names (ts.map asIntegers)).map (·.2)), isHeld i :=
  held_reid h fun i u => by simp only [Plainly, Viewed, isHeld, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false, show Nat.testBit 2 1 from rfl, true_and] at *; split <;> omega
theorem held_sumIn {q vs} (h : ∀ t ∈ ts, ω.Within false 2 t) (g : isHeld q) : ∀ i ∈ (sumIn q vs ts).ids, isHeld i := by
  have (p) (_ : p < 8) := held_reid (r := viewOf p) h fun i u => by
    unfold viewOf; split_ifs <;> simp only [Plainly, Viewed, isHeld, List.mem_cons, List.not_mem_nil, decide_eq_true_eq, or_false, show Nat.testBit 2 1 from rfl, true_and] at u ⊢ <;> omega
  unfold sumIn; split; exacts [this _ (by decide), this _ (by decide), List.forall_mem_cons.2 ⟨g, held_integers h⟩]
omit [Setting] in
theorem kept {p : KL.Term → Prop} (h : ∀ t ∈ ts, p t) : ∀ t ∈ unmasked false ts, p t := fun t m => h t (List.mem_of_mem_filter m)
def State.tick (e : State) : State := { e with made := e.made + 1, named := e.named + 1 }
omit [Setting] in
theorem State.gain_one : e.gain 0 1 = e.tick := by simp [gain, tick]
abbrev nextId (s : Transcript) : ℕ := 2 ^ 44 + 16 * s.names.size
theorem World.Advises.mono {r r' x} (h : ω.Advises r k x) (lt : k < ω.size) (le : ω ≤ ω') (g : r ≤ r') : ω'.Advises r' k x := by
  cases x <;> simp only [Advises, le.2 k lt]
  · exact h.imp fun _ h => ⟨h.1.trans_le g, h.2.1, fun j c => le.2 j (c.trans lt) ▸ h.2.2 j c⟩
  · exact ⟨h.1, h.2.1, fun is l => (h.2.2 is l).mono ⟨le_rfl, fun j c => le.2 j (c.trans lt)⟩⟩
theorem World.Lags.mono {x y} (h : Option.Rel ω.Lags x y) (le : ω ≤ ω') : Option.Rel ω'.Lags x y := by
  cases h with | none => exact .none | some h => exact .some ⟨h.1, h.2.1, h.2.2.imp fun _ _ => .imp (Sem.mono le) (·.mono le)⟩
variable (m : Means ω s e)
include m
theorem Means.tick : Means ω s e.tick :=
  { m with sizes := by have := m.sizes; simp only [State.tick]; omega, runs t a := (m.runs t a).trans (Nat.le_succ _) }
theorem Means.named {x} : Means ω { s with names := s.names.push x } e.tick :=
  { m.tick with sizes := by have := m.sizes; simp only [State.tick, Array.size_push]; omega, clean := { m.clean with } }
theorem Means.emit (x) (h : ∀ i ∈ x.reads, isHeld i) : Means ω { s with steps := s.steps.push x } e := { m with clean := { m.clean with steps := forall_push m.clean.steps h } }
theorem Means.say (x) (h : ∀ i ∈ x.reads, isHeld i) {y} : Means ω { s with names := s.names.push y, steps := s.steps.push x } e.tick := m.named.emit x h
theorem Means.next (room : e.named < 2 ^ 32) : isHeld (nextId s) := decide_eq_true (.inr (by have := m.sizes; unfold nextId; omega))
/-- One more advised array. -/
theorem Means.advise (room : e.named < 2 ^ 32) {x y r} (le : e.roots ≤ r) (h : ∀ ω', ω ≤ ω' → ω'.grade ω.size = y → ω'.Advises r ω.size x) :
    ∃ ω', ω ≤ ω' ∧ ω'.Is (2 ^ 41 + 8 * s.advised.size) y ∧ Means ω' { s with advised := s.advised.push x } { e.tick with roots := r } := by
  have z := m.sizes; have l : ω ≤ ⟨ω.size + 1, Function.update ω.grade ω.size y⟩ := ⟨Nat.le_succ _, fun k a => Function.update_of_ne a.ne ..⟩
  refine ⟨_, l, ⟨_, Nat.lt_succ_self _, by omega, by rw [z.1], Function.update_self ..⟩, { m.tick with
    sizes := by simp only [State.tick, Array.size_push]; omega
    known := m.known.mono l, terms := m.terms.mono l, late := World.Lags.mono m.late l, clean := { m.clean with }, advised k u v := ?_ }⟩
  rw [Array.getElem?_push] at v; split at v
  · cases v; subst k; exact z.1 ▸ h _ l (Function.update_self ..)
  · exact (m.advised k u v).mono (z.1 ▸ (Array.getElem?_eq_some_iff.1 v).1) l le
/-- **A definition** that the verifier follows. -/
theorem Means.remember (room : e.named < 2 ^ 32) {a : Arr} {field step} (plain : field = 0 → advisedIn (unmasked false a.body.2) = [])
    (reads : ∀ id, ∀ i ∈ (step id a.body.1 (unmasked false a.body.2)).reads, isHeld i) : let r := remember field name a step s.toWritten
    isHeld r.1 ∧ Means ω { s with toWritten := r.2 } e.tick ∧ r.2.advised = s.advised ∧ r.2.known = s.known := by
  have c : s.toWritten.classed = false := m.plain.2.2.2
  simp only [Readable.remember, bind, get, getThe, MonadStateOf.get, c]
  rw [← c] at plain; generalize unmasked false a.body.2 = ts at reads
  rcases u : s.old (field, a.body.1, ts) with _ | id; swap
  · unfold Written.old at u; split at u; · cases u
    exact ⟨m.clean.defined _ _ u, m.tick, rfl, rfl⟩
  dsimp only; erw [if_neg fun k : _ ∧ _ ≠ _ ∧ _ => k.2.1 (plain k.1)]
  have := m.say _ (reads (nextId s)) (y := (nextId s, name))
  refine ⟨m.next room, { this with clean := { this.clean with defined _ _ u := ?_ } }, rfl, rfl⟩
  erw [Std.HashMap.getElem?_insert] at u; split at u; exacts [Option.some.inj u ▸ m.next room, m.clean.defined _ _ u]
theorem Means.plainly (room : e.named < 2 ^ 32) {a : Arr} (h : ∀ t ∈ a.body.2, ω.Within false (bif e.late.isSome then 2 else 0) t) : let r := define name a s.toWritten
    r.1.shape = a.shape ∧ isHeld r.1.id ∧ Means ω { s with toWritten := r.2 } e.tick ∧ r.2.advised = s.advised ∧ r.2.known = s.known := by
  have q := m.modulus; rw [← q.1] at h
  simp only [define, Functor.map, bind, get, getThe, MonadStateOf.get, Function.comp, pure, true_and]
  cases u : s.modulus <;> rw [u] at h
  · exact m.remember room (fun _ => World.Within.unadvised (kept h) (by decide)) fun _ => held_overPrime (kept h)
  · exact m.remember room (absurd · (q.2 _ u).2) fun _ => held_sumIn (kept h) (q.2 _ u).1
/-- A definition over the prime, which may be advised. -/
theorem Means.define (room : e.named < 2 ^ 32) {a : Arr} (early : e.late.isSome = false) (u : n % 4 = 0) (full : 0 ∉ a.shape)
    (h : ∀ is : List Ix, is.length = a.shape.length → den ω (a is) n) : let r := define name a s.toWritten
    ∃ ω', ω ≤ ω' ∧ den ω' r.1 ⟨a.shape, n, false⟩ ∧ Means ω' { s with toWritten := r.2 } e.tick ∧ r.2.known = s.known := by
  have body : ∀ t ∈ a.body.2, ω.Within false n t := h _ (by simp) (four.1 u).1 _
  have c : s.toWritten.classed = false := m.plain.2.2.2
  have q : s.toWritten.modulus = none := Option.isSome_eq_false_iff.1 (m.modulus.1.trans early) |> Option.isNone_iff_eq_none.1
  simp only [Readable.define, Functor.map, bind, get, getThe, MonadStateOf.get, Function.comp, pure, q]
  by_cases no : advisedIn (unmasked false a.body.2) = []
  · have := m.remember (name := name) (field := 0) (step := fun id vs ts => .define id vs (ts.map overPrime)) room (fun _ => no) fun _ =>
      held_overPrime fun t b => (kept body t b).bare u (unadvised.1 no t b)
    exact ⟨ω, le_rfl, ⟨rfl, fun _ => .inl (.inl this.1), nofun⟩, this.2.1, this.2.2.2⟩
  have big : 4 ≤ n := not_lt.1 (mt (World.Within.unadvised (kept body)) no)
  simp only [Readable.remember, bind, get, getThe, MonadStateOf.get, c]
  rw [← c] at no
  rcases v : s.old (0, a.body.1, unmasked false a.body.2) with _ | id; swap
  · unfold Written.old at v; split at v; · cases v
    exact ⟨ω, le_rfl, ⟨rfl, fun _ => .inl (.inl (m.clean.defined _ _ v)), nofun⟩, m.tick, rfl⟩
  dsimp only; erw [if_pos ⟨rfl, no, full, m.sizes.2.2.1.trans_lt room⟩]
  obtain ⟨ω', l, is, k⟩ := m.advise room (x := some a) (y := (n, false)) le_rfl fun ω' l g => by
    rw [World.Advises, g]; exact ⟨rfl, u, fun is c => Graded.mono (h is c) ⟨le_rfl, l.2⟩⟩
  exact ⟨ω', l, ⟨rfl, fun _ => .inr ⟨big, _, is, .refl⟩, nofun⟩, k, rfl⟩
end Readable.Advised
