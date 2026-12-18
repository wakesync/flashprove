-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RenderStatesUp.lean: RenderStates with the number of a state bounded by the states of the moves, and its address in the log.
-/
import Hide.Twin2.RenderStates

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr

variable {A Name : Type} (ω : A → Digest) (i : Ad → A)

/-- The log is a list of questions at states from lo to hi, whose addresses but lo's are in it; at lo no coin below "taken" is asked. -/
def AskedUp (hi lo taken : ℕ) (log : List (Entry A)) : Prop := ∃ l : List AtState, log = l.map (AtState.entry ω i) ∧ (l.map (·.2)).Nodup ∧
  ∀ x ∈ l, x.2.2.Fits ∧ lo ≤ x.2.1 ∧ (x.2.1 ≤ hi ∧ (x.2.1 = lo ∨ Ad.state x.2.1 ∈ l.map (·.1))) ∧ (x.2.2.IsNext → x.1 = .state (x.2.1 + 1)) ∧ (x.2.1 = lo → ∀ n, x.2.2 = .cell (.coin n) → taken ≤ n)

variable {ω i}

theorem AskedUp.front {hi lo taken lo' taken' : ℕ} {y : List (Entry A)} (b : List (Ad × StateAsk)) (rest : AskedUp ω i hi lo' taken' y) (once : (b.map (·.2)).Nodup)
    (each : ∀ x ∈ b, x.2.Fits ∧ (x.2.IsNext → x.1 = .state (lo + 1)) ∧ ∀ n, x.2 = .cell (.coin n) → taken ≤ n)
    (below : lo ≤ hi) (then_ : lo' = lo + 1 ∧ Ad.state (lo + 1) ∈ b.map (·.1) ∨ lo' = lo ∧ taken ≤ taken' ∧ ∀ x ∈ b, ∃ n, x.2 = .cell (.coin n) ∧ n < taken') :
    AskedUp ω i hi lo taken ((b.map fun x => AtState.entry ω i (x.1, lo, x.2)) ++ y) := by
  obtain ⟨l, rfl, n, h⟩ := rest
  refine ⟨(b.map fun x => (x.1, lo, x.2)) ++ l, by simp, ?_, List.forall_mem_append.2 ⟨fun x m => ?_, fun x m => ?_⟩⟩
  · rw [List.map_append, List.map_map]
    refine List.nodup_append.2 ⟨.of_map (·.2) (by simpa [Function.comp_def] using once), n, fun p m q m' e => ?_⟩
    obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m'
    have k := h z mz
    have e1 : lo = z.2.1 := congrArg (·.1) e
    rcases then_ with t | ⟨t, -, t'⟩
    · omega
    · obtain ⟨c, ec, lt⟩ := t' x mx
      have := k.2.2.2.2 (by omega) c ((congrArg (·.2) e).symm.trans ec)
      omega
  · obtain ⟨x, mx, rfl⟩ := List.mem_map.1 m
    exact ⟨(each x mx).1, le_rfl, ⟨below, .inl rfl⟩, (each x mx).2.1, fun _ => (each x mx).2.2⟩
  · have k := h x m
    rw [List.map_append, List.map_map, List.mem_append]
    rcases then_ with ⟨t, ne⟩ | ⟨t, le, -⟩
    · exact ⟨k.1, by omega, ⟨k.2.2.1.1, .inr (k.2.2.1.2.imp (fun e => by rw [e, t]; exact ne) id)⟩, k.2.2.2.1, fun e => by omega⟩
    · exact ⟨k.1, by omega, ⟨k.2.2.1.1, k.2.2.1.2.imp (·.trans t) .inr⟩, k.2.2.2.1, fun e c ec => le.trans (k.2.2.2.2 (by omega) c ec)⟩

variable (ω i)

theorem flush_up {t : Transcript} {c : Ctr} {k taken : ℕ} (s : c.states = k + 1) (e : t.state = stateAt ω i k) (count : if t.pending = [] then t.counter = taken else taken = 0) :
    let z := labRun ω (flushA i t c)
    ∃ k', z.1.2.states = k' + 1 ∧ z.1.1 = ⟨stateAt ω i k', taken, []⟩ ∧ k' = k + (decide (t.pending ≠ [])).toNat ∧ ∀ hi y, k' ≤ hi → AskedUp ω i hi k' taken y → AskedUp ω i hi k t.counter (z.2 ++ y) := by
  unfold flushA
  split_ifs at count ⊢ with p
  · exact ⟨k, s, by cases t; simp_all [labRun_pure], by simp [p], fun _ _ _ h => count ▸ h⟩
  · simp only [labRun_bind, labRun_pure, s, e, chain_at, List.append_nil]
    exact ⟨k + 1, rfl, by rw [count], by simp [p], fun _ _ le h => h.front [(.state (k + 1), nextAsk "m" t.pending)] (by simp) (by simp [nextAsk, StateAsk.Fits]) (by omega) (.inl ⟨rfl, by simp⟩)⟩

variable [DecidableEq Name]

theorem replay_up (shows : ℕ → TreeShape → Shown) (hi : ℕ) : ∀ (moves : List (Move Name)) (t : Transcript) (seen : List (Name × Shown)) (file : Bytes) (c : Ctr) (k taken : ℕ),
    RegularMoves moves taken → c.states = k + 1 → t.state = stateAt ω i k → (if t.pending = [] then t.counter = taken else taken = 0) →
    k + states moves (decide (t.pending ≠ [])) ≤ hi → AskedUp ω i hi k t.counter (labRun ω (replayA i shows moves t seen file c)).2 := by
  intro moves
  induction moves with
  | nil => exact fun _ _ _ _ _ _ _ _ _ _ _ => ⟨[], rfl, .nil, nofun⟩
  | cons move rest ih =>
    intro t seen file c k taken regular s e count few
    obtain ⟨k', s', e', k'', h⟩ := flush_up ω i s e count
    have next : ∀ {y label data taken}, k' ≤ hi → AskedUp ω i hi (k' + 1) 0 y → AskedUp ω i hi k' taken ([AtState.entry ω i (.state (k' + 1), k', nextAsk label data)] ++ y) := fun {_ label data _} le r =>
      r.front [(.state (k' + 1), nextAsk label data)] (by simp) (by simp [nextAsk, StateAsk.Fits]) le (.inl ⟨rfl, by simp⟩)
    cases move with
    | message bytes =>
      refine ih { t with pending := t.pending ++ bytes } seen _ c k _ regular s e ?_ ?_
      · by_cases b : bytes = [] <;> simp [b, count]
      · simpa [states, Bool.decide_or, imp_iff_not_or] using few
    | oracle name shape =>
      simp only [replayA, labRun_bind, absorb_flush ω i t c _ _ (by rw [e']), e', absorb_at ω i s', List.append_assoc]
      simp only [states] at few
      exact h _ _ (by omega) (next (by omega) (ih _ _ _ _ (k' + 1) 0 regular rfl rfl (by simp) (by simp; omega)))
    | answer names places marked found =>
      cases marked
      · simp only [replayA, Bool.false_eq_true, if_false, labRun_bind, e']
        simp only [states] at few
        exact h _ _ (by omega) (ih ⟨_, taken, []⟩ _ _ _ k' taken regular s' rfl (by simp) (by simp; omega))
      · simp only [replayA, if_true, labRun_bind, absorb_flush ω i t c _ _ (by rw [e']), e', absorb_at ω i s', List.append_assoc]
        simp only [states] at few
        exact h _ _ (by omega) (next (by omega) (ih _ _ _ _ (k' + 1) 0 regular rfl rfl (by simp) (by simp; omega)))
    | coins n =>
      simp only [states] at few
      simp only [replayA, labRun_bind, e', labRun_mapM, cell_at, ← List.map_eq_flatMap]
      have := (ih ⟨_, taken + n, []⟩ seen file { (labRun ω (flushA i t c)).1.2 with tosses := (labRun ω (flushA i t c)).1.2.tosses + 1 } k' _ regular.2 s' rfl (by simp) (by simp; omega)).front
        ((List.range n).map fun j => (Ad.cell (labRun ω (flushA i t c)).1.2.tosses j, StateAsk.cell (.coin (taken + j)))) (lo := k') (taken := taken)
        (by rw [List.map_map]; exact List.nodup_range.map fun a b q => by simpa using q)
        (fun x m => by
          obtain ⟨j, mj, rfl⟩ := List.mem_map.1 m
          have := List.mem_range.1 mj; have := regular.1
          exact ⟨⟨Nat.zero_le _, by omega⟩, nofun, fun _ q => by cases q; omega⟩)
        (by omega) (.inr ⟨rfl, Nat.le_add_right .., fun x m => by
          obtain ⟨j, mj, rfl⟩ := List.mem_map.1 m
          exact ⟨_, rfl, Nat.add_lt_add_left (List.mem_range.1 mj) _⟩⟩)
      rw [List.map_map] at this
      exact h _ _ (by omega) this
    | draw cells =>
      simp only [states] at few
      simp only [replayA, labRun_bind, e', labRun_mapM, cell_at, ← List.map_eq_flatMap, absorb_at ω i s']
      have := (ih { state := stateAt ω i (k' + 1) } seen file { (labRun ω (flushA i t c)).1.2 with states := k' + 2, tosses := (labRun ω (flushA i t c)).1.2.tosses + 1 }
          (k' + 1) 0 regular.2.2 rfl rfl (by simp) (by simp; omega)).front
        ((cells.zipIdx.map fun x => (Ad.cell (labRun ω (flushA i t c)).1.2.tosses x.2, StateAsk.cell x.1)) ++ [(.state (k' + 1), nextAsk "drawn" [])]) (lo := k') (taken := taken)
        (by
          rw [List.map_append, List.map_map]
          refine List.nodup_append.2 ⟨?_, by simp, by simp only [List.mem_map, List.map_cons, List.map_nil, List.mem_singleton]; rintro _ ⟨_, -, rfl⟩ _ rfl; nofun⟩
          have : cells.zipIdx.map ((·.2) ∘ fun x => (Ad.cell (labRun ω (flushA i t c)).1.2.tosses x.2, StateAsk.cell x.1)) = (cells.zipIdx.map (·.1)).map StateAsk.cell := by
            rw [List.map_map]; rfl
          rw [this, List.zipIdx_map_fst]
          exact regular.1.map fun _ _ q => StateAsk.cell.inj q)
        (List.forall_mem_append.2 ⟨fun x m => by
          obtain ⟨⟨cell, j⟩, mj, rfl⟩ := List.mem_map.1 m
          have f := regular.2.1 cell (List.fst_mem_of_mem_zipIdx mj)
          refine ⟨?_, nofun, fun _ q => by cases q; exact f.1⟩
          cases cell
          exacts [⟨Nat.zero_le _, f.2⟩, f, f], by simp [nextAsk, StateAsk.Fits]⟩)
        (by omega) (.inl ⟨rfl, by simp⟩)
      rw [List.map_append, List.map_map, List.append_assoc] at this
      exact h _ _ (by omega) this
    | work bits =>
      simp only [states] at few
      obtain ⟨n, le, log⟩ := search_at ω i (labRun ω (flushA i t c)).1.2.works bits k' (2 ^ (bits + 9)) 0
      simp only [replayA, labRun_bind, e', absorb_at ω i s', log]
      generalize littleEndian 8 _ = nonce
      have := (ih { state := stateAt ω i (k' + 1) } seen (file ++ nonce) { (labRun ω (flushA i t c)).1.2 with states := k' + 2, works := (labRun ω (flushA i t c)).1.2.works + 1 }
          (k' + 1) 0 regular.2 rfl rfl (by simp) (by simp; omega)).front
        (((List.range' 0 n).map fun m => (Ad.try (labRun ω (flushA i t c)).1.2.works m, StateAsk.try m)) ++ [(.state (k' + 1), nextAsk "c" nonce)]) (lo := k') (taken := taken)
        (by
          rw [List.map_append, List.map_map]
          exact List.nodup_append.2 ⟨(List.nodup_range' (s := 0) (n := n)).map fun _ _ q => StateAsk.try.inj q, by simp, by simp [nextAsk]⟩)
        (List.forall_mem_append.2 ⟨fun x m => by
          obtain ⟨j, mj, rfl⟩ := List.mem_map.1 m
          have := (List.mem_range'_1.1 mj).2
          have : 2 ^ (bits + 9) ≤ 2 ^ 64 := Nat.pow_le_pow_right Nat.two_pos (by have := regular.1; omega)
          exact ⟨show j < _ by omega, nofun, nofun⟩, by simp [nextAsk, StateAsk.Fits]⟩)
        (by omega) (.inl ⟨rfl, by simp⟩)
      rw [List.map_append, List.map_map, List.append_assoc] at this
      exact h _ _ (by omega) this

/-- **One proof**: the first state, then questions at states up to the number of states, each with its address in the log. -/
theorem attempt_asked' (shows : ℕ → TreeShape → Shown) (label : String) (statement : Bytes) {moves : List (Move Name)} (seen) (regular : RegularMoves moves 0) :
    ∃ l : List AtState, (labRun ω (attemptA i shows label statement moves seen)).2 =
      (i (.state 0), bits ((nextAsk label statement).input (littleEndian 32 0)), ω (i (.state 0))) :: l.map (AtState.entry ω i) ∧ (l.map (·.2)).Nodup ∧
      ∀ x ∈ l, x.2.2.Fits ∧ (x.2.2.IsNext → x.1 = .state (x.2.1 + 1)) ∧ x.2.1 ≤ states moves false ∧ (x.2.1 = 0 ∨ Ad.state x.2.1 ∈ l.map (·.1)) := by
  obtain ⟨l, e, n, h⟩ := replay_up ω i shows (states moves false) moves { state := stateAt ω i 0 } seen [] ⟨0, 1, 0, 0⟩ 0 0 regular rfl rfl (by simp) (by simp)
  exact ⟨l, by rw [attemptA, labRun_bind, ← e]; rfl, n, fun x m => ⟨(h x m).1, (h x m).2.2.2.1, (h x m).2.2.1⟩⟩

end HashCore.Hide.Twin2
