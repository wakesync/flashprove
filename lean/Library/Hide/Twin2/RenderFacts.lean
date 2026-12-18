-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/RenderFacts.lean: what replayA reads and asks.
- labRun_congr: a run reads the labels at its own addresses only. replay_congr: replayA reads a tree's showing at the answers among the moves only.
- replay_addresses: its addresses are states, cells and tries, each once, inside bounds. replay_uses: its inputs have the uses 2, 3, 8, 12, 44.
- play_sent, regular_sent: the oracles that were sent are those of the moves, and a regular strategy sends trees that carry their leaves.
-/
import Hide.Twin2.Render
import Hide.Twin2.TreeLab
import Face.HidesForm
import Face.SimulatorFacts

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr

variable {A Name α β : Type}

theorem labRun_congr {ω ω' : A → Digest} : ∀ p : Addr A α, (∀ e ∈ (labRun ω p).2, ω' e.1 = ω e.1) → labRun ω' p = labRun ω p
  | .done _, _ => rfl
  | .query a x next, h => by
    have e : ω' a = ω a := h _ List.mem_cons_self
    simp only [labRun, e, labRun_congr (next (ω a)) fun y m => h y (List.mem_cons_of_mem _ m)]

theorem labRun_label (ω : A → Digest) : ∀ p : Addr A α, ∀ e ∈ (labRun ω p).2, e.2.2 = ω e.1
  | .done _, _, m => nomatch m
  | .query a x next, e, m => by
    rcases List.mem_cons.1 m with rfl | m
    exacts [rfl, labRun_label ω _ e m]

variable [DecidableEq Name] (ω : A → Digest) (i : Ad → A)

/-! ## What it reads of the trees -/

/-- The names and shapes of the oracles among the moves. -/
def oraclesOf (moves : List (Move Name)) : List (Name × TreeShape) := moves.filterMap fun | .oracle name shape => some (name, shape) | _ => none

/-- Two showings give the same openings at every answer among the moves that names the tree. -/
def SameAt (all : List (Move Name)) (name : Name) (a b : Shown) : Prop :=
  ∀ names places marked found, .answer names places marked found ∈ all → name ∈ names → a.opening places = b.opening places

omit ω i in
theorem SameAt.of_salts {all : List (Move Name)} {name : Name} {a b : Shown} (beside : a.beside = b.beside) (salt : ∀ place ∈ opened all name, a.salt place = b.salt place) :
    SameAt all name a b := fun names places marked found m n => funext fun contents => by
  rw [Shown.opening, Shown.opening, beside]
  refine congrArg (· ++ _) (List.flatMap_congr fun p mp => ?_)
  rw [salt p.1 (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨_, m, by simpa [n] using (List.of_mem_zip mp).1⟩))]

theorem replay_congr (shows shows' : ℕ → TreeShape → Shown) (all : List (Move Name)) : ∀ (moves : List (Move Name)) (t : Transcript) (seen seen' : List (Name × Shown))
    (file : Bytes) (c : Ctr), (∀ m ∈ moves, m ∈ all) → List.Forall₂ (fun a b => a.1 = b.1 ∧ SameAt all a.1 a.2 b.2) seen seen' →
    (∀ o ∈ (oraclesOf moves).zipIdx c.trees, (shows o.2 o.1.2).root = (shows' o.2 o.1.2).root ∧ SameAt all o.1.1 (shows o.2 o.1.2) (shows' o.2 o.1.2)) →
    labRun ω (replayA i shows moves t seen file c) = labRun ω (replayA i shows' moves t seen' file c) := by
  intro moves
  induction moves with
  | nil => intros; rfl
  | cons move rest ih =>
    intro t seen seen' file c sub same sent
    have sub' : ∀ m ∈ rest, m ∈ all := fun m h => sub m (List.mem_cons_of_mem _ h)
    cases move with
    | message bytes => exact ih _ _ _ _ _ sub' same sent
    | oracle name shape =>
      have here := sent ((name, shape), c.trees) List.mem_cons_self
      simp only [replayA, labRun_bind, ← here.1]
      rw [ih _ ((name, shows c.trees shape) :: seen) ((name, shows' c.trees shape) :: seen') _ _ sub' (.cons ⟨rfl, here.2⟩ same)]
      rw [(absorb_ctr ω i t c _ _).1]; exact fun o m => sent o (List.mem_cons_of_mem _ m)
    | coins count =>
      simp only [replayA, labRun_bind]
      rw [ih _ _ seen' _ _ sub' same]
      rw [(flush_ctr ω i t c).1]; exact sent
    | draw cells =>
      simp only [replayA, labRun_bind]
      rw [ih _ _ seen' _ _ sub' same]
      rw [(absorb_ctr ω i _ _ _ _).1, (flush_ctr ω i t c).1]; exact sent
    | work bits =>
      simp only [replayA, labRun_bind]
      rw [ih _ _ seen' _ _ sub' same]
      rw [(absorb_ctr ω i _ _ _ _).1, (flush_ctr ω i t c).1]; exact sent
    | answer names places marked found =>
      have one : ∀ name ∈ names, (seen.lookup name).map (·.opening places) = (seen'.lookup name).map (·.opening places) := fun name n => by
        clear ih sent
        induction same with
        | nil => rfl
        | @cons a b _ _ ab _ ih =>
          obtain ⟨n₁, a⟩ := a
          obtain ⟨n₂, b⟩ := b
          obtain rfl : n₁ = n₂ := ab.1
          simp only [List.lookup_cons]
          cases e : name == n₁
          · exact ih
          · obtain rfl := eq_of_beq e
            exact congrArg some (ab.2 _ _ _ _ (sub _ List.mem_cons_self) n)
      have all : ∀ s : List (Name × Shown), (((names.filterMap (s.lookup ·)).zip found).flatMap fun p => p.1.opening places p.2) =
          ((names.filterMap fun name => (s.lookup name).map (·.opening places)).zip found).flatMap fun p => p.1 p.2 := fun s => by
        rw [← List.map_filterMap, List.zip_map_left, List.flatMap_map]; rfl
      have r : ∀ {γ : Type} (f : Transcript × Ctr → Addr A γ), (if marked then absorbA i t c "open" [] >>= f else flushA i t c >>= f) =
          (if marked then absorbA i t c "open" [] else flushA i t c) >>= f := fun f => by split_ifs <;> rfl
      have k : (labRun ω (if marked then absorbA i t c "open" [] else flushA i t c)).1.2.trees = c.trees := by
        cases marked
        exacts [(flush_ctr ω i t c).1, (absorb_ctr ω i t c _ _).1]
      simp only [replayA, r, labRun_bind, all, List.filterMap_congr one]
      rw [ih _ _ seen' _ _ sub' same]
      rw [k]; exact sent

/-! ## What it asks -/

/-- A state, a cell or a try from the counters on, with all numbers within n. -/
def Ad.Within (c : Ctr) (n : ℕ) : Ad → Prop
  | .state k => c.states ≤ k ∧ k < c.states + n
  | .cell toss j => c.tosses ≤ toss ∧ toss < c.tosses + n ∧ j < n
  | .try work number => c.works ≤ work ∧ work < c.works + n ∧ number < n
  | _ => False

/-- The log stands at distinct addresses with the property. -/
def Addressed (P : Ad → Prop) (log : List (Entry A)) : Prop := ∃ l : List Ad, log.map (·.1) = l.map i ∧ l.Nodup ∧ ∀ a ∈ l, P a

omit [DecidableEq Name] ω in
theorem Addressed.append {P Q R : Ad → Prop} {x y : List (Entry A)} (p : Addressed i P x) (q : Addressed i Q y) (apart : ∀ a, P a → ¬ Q a)
    (left : ∀ a, P a → R a) (right : ∀ a, Q a → R a) : Addressed i R (x ++ y) :=
  let ⟨l, e, n, h⟩ := p
  let ⟨l', e', n', h'⟩ := q
  ⟨l ++ l', by rw [List.map_append, e, e', List.map_append], List.nodup_append.2 ⟨n, n', fun a m b m' ab => apart a (h a m) (ab ▸ h' b m')⟩,
    List.forall_mem_append.2 ⟨fun a m => left a (h a m), fun a m => right a (h' a m)⟩⟩

/-- A step that only makes states. -/
def Steps (c : Ctr) (z : Out A (Transcript × Ctr)) : Prop :=
  z.1.2 = { c with states := c.states + z.2.length } ∧ Addressed i (fun a => ∃ k, a = .state k ∧ c.states ≤ k ∧ k < c.states + z.2.length) z.2

omit [DecidableEq Name] in
theorem steps_flush (t : Transcript) (c : Ctr) : Steps i c (labRun ω (flushA i t c)) := by
  unfold flushA
  split_ifs
  · exact ⟨rfl, [], rfl, .nil, nofun⟩
  · exact ⟨rfl, [.state c.states], rfl, by simp, fun _ m => ⟨_, List.mem_singleton.1 m, le_rfl, Nat.lt_succ_self _⟩⟩

omit [DecidableEq Name] in
theorem steps_absorb (t : Transcript) (c : Ctr) (label : String) (data : Bytes) : Steps i c (labRun ω (absorbA i t c label data)) := by
  unfold absorbA flushA
  split_ifs
  · exact ⟨rfl, [.state c.states], rfl, by simp, fun _ m => ⟨_, List.mem_singleton.1 m, le_rfl, Nat.lt_succ_self _⟩⟩
  · refine ⟨rfl, [.state c.states, .state (c.states + 1)], rfl, by simp, fun _ m => ?_⟩
    rcases List.mem_pair.1 m with rfl | rfl
    exacts [⟨_, rfl, le_rfl, Nat.lt_add_of_pos_right Nat.two_pos⟩, ⟨_, rfl, Nat.le_succ _, Nat.lt_succ_self _⟩]

omit [DecidableEq Name] in
theorem cells_addressed (toss : ℕ) (state : Bytes) (l : List β) (place : β → ℕ) (cell : β → Cell) (e : l.map place = List.range l.length) :
    let log := (labRun ω (l.mapM fun b => cellA i toss (place b) state (cell b))).2
    log.length = l.length ∧ Addressed i (fun a => ∃ j, a = .cell toss j ∧ j < l.length) log := by
  have one : ∀ b, ∃ x, (labRun ω (cellA i toss (place b) state (cell b))).2 = [(i (.cell toss (place b)), x)] := fun b => by cases cell b <;> exact ⟨_, rfl⟩
  choose x hx using one
  simp only [labRun_mapM, hx, ← List.map_eq_flatMap, List.length_map, true_and]
  refine ⟨(l.map place).map (.cell toss), by simp only [List.map_map]; rfl, ?_, fun a m => ?_⟩
  · exact e ▸ List.nodup_range.map fun _ _ q => (Ad.cell.inj q).2
  · obtain ⟨j, mj, rfl⟩ := List.mem_map.1 m
    exact ⟨j, rfl, List.mem_range.1 (e ▸ mj)⟩

omit [DecidableEq Name] in
theorem search_addressed (work bits : ℕ) (state : Bytes) : ∀ tries first, let log := (labRun ω (searchA i work bits state tries first)).2
    Addressed i (fun a => ∃ n, a = .try work n ∧ first ≤ n ∧ n < first + log.length) log
  | 0, _ => ⟨[], rfl, .nil, nofun⟩
  | tries + 1, first => by
    have one : Addressed i (· = .try work first) (labRun ω (ask (i (.try work first)) (tagged 44 (state ++ littleEndian 8 first)))).2 :=
      ⟨[.try work first], rfl, by simp, by simp⟩
    simp only [searchA, labRun_bind]
    split_ifs
    · exact one.append i (Q := fun _ => False) ⟨[], rfl, .nil, nofun⟩ (fun _ _ => id) (fun _ e => ⟨_, e, le_rfl, by simp [labRun_ask]⟩) nofun
    · refine one.append i (search_addressed work bits state tries (first + 1)) ?_ (fun _ e => ⟨_, e, le_rfl, by simp [labRun_ask]⟩) ?_
      · rintro _ rfl ⟨n, e, h, -⟩
        cases e; omega
      · rintro _ ⟨n, e, h, h'⟩
        exact ⟨n, e, by omega, by simp only [labRun_ask, List.length_append, List.length_singleton]; omega⟩

omit [DecidableEq Name] ω in
theorem Addressed.states {c c' : Ctr} {x y : List (Entry A)} {lo n N : ℕ} (p : Addressed i (fun a => ∃ k, a = .state k ∧ lo ≤ k ∧ k < lo + x.length) x)
    (q : Addressed i (Ad.Within c' n) y) (e : lo = c.states ∧ c'.states = lo + x.length ∧ c'.tosses = c.tosses ∧ c'.works = c.works) (le : n + x.length ≤ N) :
    Addressed i (Ad.Within c N) (x ++ y) :=
  p.append i q (by rintro _ ⟨k, rfl, h⟩ q; simp only [Ad.Within] at q; omega) (by rintro _ ⟨k, rfl, h⟩; simp only [Ad.Within]; omega)
    fun a q => by cases a <;> simp only [Ad.Within] at q ⊢ <;> omega

omit [DecidableEq Name] ω in
theorem Addressed.cells {c c' : Ctr} {x y : List (Entry A)} {m n N : ℕ} (p : Addressed i (fun a => ∃ j, a = .cell c.tosses j ∧ j < m) x)
    (q : Addressed i (Ad.Within c' n) y) (e : c'.states = c.states ∧ c'.tosses = c.tosses + 1 ∧ c'.works = c.works) (le : n + 1 ≤ N ∧ m ≤ N) :
    Addressed i (Ad.Within c N) (x ++ y) :=
  p.append i q (by rintro _ ⟨k, rfl, h⟩ q; simp only [Ad.Within] at q; omega) (by rintro _ ⟨k, rfl, h⟩; simp only [Ad.Within]; omega)
    fun a q => by cases a <;> simp only [Ad.Within] at q ⊢ <;> omega

omit [DecidableEq Name] ω in
theorem Addressed.tries {c c' : Ctr} {x y : List (Entry A)} {n N : ℕ} (p : Addressed i (fun a => ∃ k, a = .try c.works k ∧ 0 ≤ k ∧ k < 0 + x.length) x)
    (q : Addressed i (Ad.Within c' n) y) (e : c'.states = c.states ∧ c'.tosses = c.tosses ∧ c'.works = c.works + 1) (le : n + 1 ≤ N ∧ x.length ≤ N) :
    Addressed i (Ad.Within c N) (x ++ y) :=
  p.append i q (by rintro _ ⟨k, rfl, h⟩ q; simp only [Ad.Within] at q; omega) (by rintro _ ⟨k, rfl, h⟩; simp only [Ad.Within]; omega)
    fun a q => by cases a <;> simp only [Ad.Within] at q ⊢ <;> omega

/-- **The transcript's addresses differ and are bounded.** -/
theorem replay_addresses (shows : ℕ → TreeShape → Shown) : ∀ (moves : List (Move Name)) (t : Transcript) (seen : List (Name × Shown)) (file : Bytes) (c : Ctr) (N : ℕ),
    moves.length + (labRun ω (replayA i shows moves t seen file c)).2.length ≤ N → Addressed i (Ad.Within c N) (labRun ω (replayA i shows moves t seen file c)).2 := by
  intro moves
  induction moves with
  | nil => exact fun _ _ _ _ _ _ => ⟨[], rfl, .nil, nofun⟩
  | cons move rest ih =>
    intro t seen file c N le
    cases move with
    | message bytes => exact ih _ seen (file ++ bytes) c N ((Nat.add_le_add_right (Nat.le_succ _) _).trans le)
    | oracle name shape =>
      have s := steps_absorb ω i t c "root" (shows c.trees shape).root
      simp only [replayA, labRun_bind, List.length_append, List.length_cons] at le ⊢
      exact s.2.states i (ih _ _ _ _ _ le_rfl) (by rw [s.1]; exact ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    | answer names places marked found =>
      have r : ∀ {γ : Type} (f : Transcript × Ctr → Addr A γ), (if marked then absorbA i t c "open" [] >>= f else flushA i t c >>= f) =
          (if marked then absorbA i t c "open" [] else flushA i t c) >>= f := fun f => by split_ifs <;> rfl
      have s : Steps i c (labRun ω (if marked then absorbA i t c "open" [] else flushA i t c)) := by
        cases marked
        exacts [steps_flush ω i t c, steps_absorb ω i t c _ _]
      simp only [replayA, r, labRun_bind, List.length_append, List.length_cons] at le ⊢
      exact s.2.states i (ih _ _ _ _ _ le_rfl) (by rw [s.1]; exact ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    | coins count =>
      have s := steps_flush ω i t c
      simp only [replayA, labRun_bind, List.length_append, List.length_cons] at le ⊢
      generalize labRun ω (flushA i t c) = z at s le ⊢
      have x := cells_addressed ω i z.1.2.tosses z.1.1.state (List.range count) id (fun j => Cell.coin (z.1.1.counter + j)) (by simp)
      simp only [id] at x
      exact s.2.states i (x.2.cells i (c := z.1.2) (N := N - z.2.length) (ih _ _ _ _ _ le_rfl) ⟨rfl, rfl, rfl⟩ (by omega)) (by rw [s.1]; exact ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    | draw cells =>
      have s := steps_flush ω i t c
      simp only [replayA, labRun_bind, List.length_append, List.length_cons] at le ⊢
      generalize labRun ω (flushA i t c) = z at s le ⊢
      have s' := steps_absorb ω i z.1.1 z.1.2 "drawn" []
      generalize labRun ω (absorbA i z.1.1 z.1.2 "drawn" []) = z' at s' le ⊢
      have x := cells_addressed ω i z.1.2.tosses z.1.1.state cells.zipIdx (·.2) (·.1) (by simp [List.range_eq_range'])
      exact s.2.states i (x.2.cells i (c := z.1.2) (N := N - z.2.length) (s'.2.states i (c := { z.1.2 with tosses := z.1.2.tosses + 1 }) (ih _ _ _ _ _ le_rfl)
        (by rw [s'.1]; exact ⟨rfl, rfl, rfl, rfl⟩) le_rfl) ⟨rfl, rfl, rfl⟩ (by omega)) (by rw [s.1]; exact ⟨rfl, rfl, rfl, rfl⟩) (by omega)
    | work bits =>
      have s := steps_flush ω i t c
      simp only [replayA, labRun_bind, List.length_append, List.length_cons] at le ⊢
      generalize labRun ω (flushA i t c) = z at s le ⊢
      have x := search_addressed ω i z.1.2.works bits z.1.1.state (2 ^ (bits + 9)) 0
      generalize labRun ω (searchA i z.1.2.works bits z.1.1.state (2 ^ (bits + 9)) 0) = y at x le ⊢
      have s' := steps_absorb ω i z.1.1 z.1.2 "c" (littleEndian 8 (y.1.getD 0))
      generalize labRun ω (absorbA i z.1.1 z.1.2 "c" (littleEndian 8 (y.1.getD 0))) = z' at s' le ⊢
      exact s.2.states i (Addressed.tries i (c := z.1.2) (N := N - z.2.length) x (s'.2.states i (c := { z.1.2 with works := z.1.2.works + 1 }) (ih _ _ _ _ _ le_rfl)
        (by rw [s'.1]; exact ⟨rfl, rfl, rfl, rfl⟩) le_rfl) ⟨rfl, rfl, rfl⟩ (by omega)) (by rw [s.1]; exact ⟨rfl, rfl, rfl, rfl⟩) (by omega)

/-- Every entry of the log has the property. -/
structure Only (P : BitString → Prop) (p : Addr A α) : Prop where
  all : ∀ e ∈ (labRun ω p).2, P e.2.1

section
omit [DecidableEq Name]
variable {ω i} {P : BitString → Prop}
theorem Only.pure (r : α) : Only ω P (pure r : Addr A α) := ⟨nofun⟩
theorem Only.bind {p : Addr A α} {k : α → Addr A β} (a : Only ω P p) (b : Only ω P (k (labRun ω p).1)) : Only ω P (p >>= k) :=
  ⟨by rw [labRun_bind]; exact List.forall_mem_append.2 ⟨a.all, b.all⟩⟩
theorem Only.ask {a : A} {x : Bytes} (h : P (bits x)) : Only ω P (ask a x) := ⟨fun _ m => List.mem_singleton.1 m ▸ h⟩
theorem Only.mapM {f : β → Addr A α} {l : List β} (h : ∀ b ∈ l, Only ω P (f b)) : Only ω P (l.mapM f) :=
  ⟨by rw [labRun_mapM]; exact fun e m => let ⟨b, mb, me⟩ := List.mem_flatMap.1 m; (h b mb).all e me⟩

variable (uses : ∀ u ∈ [2, 3, 8, 12, 44], ∀ x, P (bits (tagged u x)))
include uses
theorem only_chain (k state label data) : Only ω P (chainA i k state label data) := (Only.ask (uses _ (by simp) _)).bind (.pure _)
theorem only_flush (t c) : Only ω P (flushA i t c) := by
  unfold flushA; split_ifs
  exacts [.pure _, (only_chain uses ..).bind (.pure _)]
theorem only_absorb (t c label data) : Only ω P (absorbA i t c label data) := (only_flush uses t c).bind ((only_chain uses ..).bind (.pure _))
theorem only_cell (toss j state cell) : Only ω P (cellA i toss j state cell) := by cases cell <;> exact .ask (uses _ (by simp) _)
theorem only_search (work bits state) : ∀ tries first, Only ω P (searchA i work bits state tries first)
  | 0, _ => .pure _
  | tries + 1, first => (Only.ask (uses _ (by simp) _)).bind (by split_ifs; exacts [.pure _, only_search work bits state tries _])
end

/-- **The transcript asks at its five uses only.** -/
theorem replay_only {P : BitString → Prop} (uses : ∀ u ∈ [2, 3, 8, 12, 44], ∀ x, P (bits (tagged u x))) (shows : ℕ → TreeShape → Shown) :
    ∀ (moves : List (Move Name)) (t : Transcript) (seen : List (Name × Shown)) (file : Bytes) (c : Ctr), Only ω P (replayA i shows moves t seen file c)
  | [], _, _, _, _ => .pure _
  | .message _ :: rest, _, _, _, _ => replay_only uses shows rest ..
  | .oracle _ _ :: rest, _, _, _, _ => (only_absorb uses ..).bind (replay_only uses shows rest ..)
  | .coins _ :: rest, _, _, _, _ => (only_flush uses ..).bind ((Only.mapM fun _ _ => only_cell uses ..).bind (replay_only uses shows rest ..))
  | .draw _ :: rest, _, _, _, _ => (only_flush uses ..).bind ((Only.mapM fun _ _ => only_cell uses ..).bind ((only_absorb uses ..).bind (replay_only uses shows rest ..)))
  | .answer _ _ true _ :: rest, _, _, _, _ => (only_absorb uses ..).bind (replay_only uses shows rest ..)
  | .answer _ _ false _ :: rest, _, _, _, _ => (only_flush uses ..).bind (replay_only uses shows rest ..)
  | .work _ :: rest, _, _, _, _ => (only_flush uses ..).bind ((only_search uses ..).bind ((only_absorb uses ..).bind (replay_only uses shows rest ..)))

/-! ## The oracles that were sent -/

omit ω i in
theorem play_sent (τ : Tosses) (given : Oracles Name) : ∀ (s : Strategy Name α) (moves : List (Move Name)) (sent : Oracles Name),
    sent.map (fun o => (o.1, o.2.1)) = oraclesOf moves → (s.play τ given moves sent).sent.map (fun o => (o.1, o.2.1)) = oraclesOf (s.play τ given moves sent).moves := by
  intro s
  induction s with
  | done _ => exact fun _ _ h => h
  | coins _ _ ih | draw _ _ ih | work _ _ ih => exact fun _ _ h => ih _ _ _ (by simpa [oraclesOf] using h)
  | message _ _ ih | answer _ _ _ _ ih | oracle _ _ _ _ ih => exact fun _ _ h => ih _ _ (by simpa [oraclesOf] using h)

omit [DecidableEq Name] ω i in
theorem coins_values (τ : Tosses) (moves : List (Move Name)) (n : ℕ) : Coins n (Strategy.play.values τ moves n) :=
  ⟨by simp [values_eq], fun _ m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 (values_eq τ moves n ▸ m); simp [digestBytes, littleEndian]⟩

omit ω i in
theorem regular_sent (τ : Tosses) (given : Oracles Name) : ∀ (s : Strategy Name α) (trees taken) (moves : List (Move Name)) (sent : Oracles Name),
    s.Regular trees taken → (∀ o ∈ sent, o.2.1.Carries o.2.2) → ∀ o ∈ (s.play τ given moves sent).sent, o.2.1.Carries o.2.2 := by
  intro s
  induction s with
  | done _ => exact fun _ _ _ _ _ h => h
  | message _ _ ih => exact fun _ _ _ _ r h => ih _ _ _ _ r h
  | oracle _ _ _ _ ih => exact fun _ _ _ _ r h => ih _ _ _ _ r.2.2 (List.forall_mem_append.2 ⟨h, fun _ m => List.mem_singleton.1 m ▸ r.2.1⟩)
  | coins _ _ ih => exact fun _ _ _ _ r h => ih _ _ _ _ _ (r.2 _ (coins_values ..)) h
  | draw _ _ ih => exact fun _ _ _ _ r h => ih _ _ _ _ _ (r.2.2 _ (coins_values ..)) h
  | answer _ _ _ _ ih => exact fun _ _ _ _ r h => ih _ _ _ _ r.2 h
  | work _ _ ih => exact fun _ _ _ _ r h => ih _ _ _ _ _ r.2 h

end HashCore.Hide.Twin2
