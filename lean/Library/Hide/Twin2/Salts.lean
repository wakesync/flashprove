-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Salts.lean: all salts fresh at once, and the play of a strategy whose salts are replaced.
About definitions, not programs.
-/
import Hide.Twin2.Fresh
set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Twin
open VerifiableInference
variable {G K X Name α : Type}

/-- One draw of q for each key of the list. -/
def draws [Inhabited X] (q : PMF X) : List K → PMF (K → X)
  | [] => PMF.pure fun _ => default
  | κ :: l => (draws q l).bind fun σ => q.map (Function.update σ κ)

/-- Another draw at κ. -/
def redraw (q : PMF X) (κ : K) (σ : K → X) : PMF (K → X) := q.map (Function.update σ κ)

theorem draws_stable [Inhabited X] (q : PMF X) {κ : K} : ∀ {l : List K}, κ ∈ l → Stable (draws q l) (redraw q κ)
  | a :: l, h => fun f => by
    simp only [draws, redraw, tsum_bind, tsum_map]
    by_cases e : κ = a
    · subst e
      simp only [Function.update_idem, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · rw [draws_stable q ((List.mem_cons.1 h).resolve_left e)]
      simp only [redraw, tsum_map]
      refine tsum_congr fun σ => congrArg _ ?_
      simp only [Function.update_comm e]
      exact tsum_swap q q fun x y => f (Function.update (Function.update σ a x) κ y)

theorem redraw_le {n : ℕ} {κ : K} {σ : K → Bytes} {E : Set (K → Bytes)}
    (one : ∀ s s', s.length = n → s'.length = n → Function.update σ κ s ∈ E → Function.update σ κ s' ∈ E → s = s') :
    eventProbability (redraw (lawOf (drawBytes n)) κ σ) E ≤ 1 / 256 ^ n := by
  rw [eventProbability, redraw, PMF.toOuterMeasure_map_apply]
  exact drawBytes_le fun s a s' b l l' => one s s' l l' a b

/-- The value with σ κ put in at each key of the list. -/
def putAll (replace : K → X → G → G) (l : List K) (σ : K → X) (g : G) : G := l.foldr (fun κ => replace κ (σ κ)) g

theorem putAll_congr (replace : K → X → G → G) {σ σ' : K → X} (g : G) : ∀ {l : List K}, (∀ κ ∈ l, σ κ = σ' κ) → putAll replace l σ g = putAll replace l σ' g
  | [], _ => rfl
  | a :: l, h => by
    show replace a (σ a) (putAll replace l σ g) = replace a (σ' a) (putAll replace l σ' g)
    rw [h a List.mem_cons_self, putAll_congr replace g fun κ m => h κ (List.mem_cons_of_mem _ m)]

/-- **Fresh one by one, so fresh at once.** -/
theorem Stable.all [Inhabited X] {m : G → ℝ≥0∞} {q : PMF X} {replace : K → X → G → G} : ∀ {l : List K}, l.Nodup →
    (∀ κ ∈ l, Stable m fun g => q.map (replace κ · g)) → Stable m fun g => (draws q l).map (putAll replace l · g)
  | [], _, _ => fun f => by simp only [draws, tsum_map, PMF.pure_map, putAll, List.foldr_nil]; exact tsum_congr fun g => by rw [tsum_eq_single g fun _ h => by simp [h]]; simp
  | a :: l, nd, h => fun f => by
    have nd := List.nodup_cons.1 nd
    rw [h a List.mem_cons_self f, Stable.all nd.2 fun κ k => h κ (List.mem_cons_of_mem _ k)]
    simp only [draws, tsum_bind, tsum_map]
    refine tsum_congr fun g => congrArg _ (tsum_congr fun σ => congrArg _ (tsum_congr fun x => congrArg (fun y => _ * f y) ?_))
    show _ = replace a (Function.update σ a x a) (putAll replace l _ g)
    rw [Function.update_self, putAll_congr replace g fun κ k => Function.update_of_ne (fun e : κ = a => nd.1 (e ▸ k)) x σ]

/-- As a law: the value is the value with drawn salts put in. -/
theorem Stable.law {p : PMF G} {res : G → PMF G} (h : Stable p res) : p.bind res = p := by
  ext g
  have e : ∀ r : PMF G, ∑' a, r a * (if a = g then 1 else 0) = r g := fun r => by rw [tsum_eq_single g fun a h => by simp [h]]; simp
  rw [← e, tsum_bind, ← h, e]

/-! ## Plays -/

variable [DecidableEq Name]

/-- An oracle without its salts. -/
def bare (o : Name × TreeShape × Leaves) : Name × TreeShape × (ℕ → Bytes) := (o.1, o.2.1, fun p => (o.2.2 p).2)

/-- Another salt at a place of an oracle. -/
def resalted (place : ℕ) (salt : Bytes) (o : Name × TreeShape × Leaves) : Name × TreeShape × Leaves := (o.1, o.2.1, o.2.1.withSalt o.2.2 place salt)

omit [DecidableEq Name] in
theorem bare_resalted (place : ℕ) (salt : Bytes) (o : Name × TreeShape × Leaves) : bare (resalted place salt o) = bare o := by
  simp only [bare, resalted, TreeShape.withSalt]
  split_ifs
  · congr 2; funext p; by_cases e : p = place
    · subst e; simp
    · simp [e]
  · rfl

theorem found_congr {a b : Oracles Name} (h : a.map bare = b.map bare) (names : List Name) (places : List ℕ) :
    ((names.filterMap (a.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2) =
      (names.filterMap (b.lookup ·)).map fun oracle => places.map fun place => (oracle.2 place).2 := by
  have one : ∀ (c : Oracles Name) name, (c.lookup name).map (fun o => places.map fun place => (o.2 place).2) = ((c.map bare).lookup name).map fun o => places.map o.2 := fun c name => by
    induction c with
    | nil => rfl
    | cons o c ih => obtain ⟨n, o⟩ := o; simp only [List.map_cons, bare, List.lookup_cons]; cases name == n; exacts [ih, rfl]
  simp only [List.map_filterMap, one, h]

/-- **A play doesn't read salts**, and it only adds to what was sent. -/
theorem play_congr (τ : Tosses) {given given' : Oracles Name} (hg : given.map bare = given'.map bare) : ∀ (s : Strategy Name α) (moves) (sent sent' : Oracles Name),
    sent.map bare = sent'.map bare → ∃ more, (s.play τ given moves sent).sent = sent ++ more ∧
      s.play τ given' moves sent' = { s.play τ given moves sent with sent := sent' ++ more } := by
  intro s
  induction s with
  | done r => exact fun _ _ _ _ => ⟨[], by simp [Strategy.play], by simp [Strategy.play]⟩
  | message _ _ ih => exact fun _ _ _ h => ih _ _ _ h
  | oracle name shape leaves next ih =>
    intro moves sent sent' h
    obtain ⟨more, a, b⟩ := ih (moves ++ [.oracle name shape]) (sent ++ [(name, shape, leaves)]) (sent' ++ [(name, shape, leaves)]) (by simp [h])
    exact ⟨(name, shape, leaves) :: more, a.trans (by simp), b.trans (by simp [Strategy.play])⟩
  | coins _ _ ih => exact fun _ _ _ h => ih _ _ _ _ h
  | draw _ _ ih => exact fun _ _ _ h => ih _ _ _ _ h
  | answer names places marked next ih =>
    intro moves sent sent' h
    simp only [Strategy.play]
    rw [found_congr (a := sent'.reverse ++ given') (b := sent.reverse ++ given) (by simp [h, hg])]
    exact ih _ _ _ h
  | work _ _ ih => exact fun _ _ _ h => ih _ _ _ _ h

/-- **The play with another salt**: the same, but for that salt. -/
theorem play_withSalt (τ : Tosses) (given : Oracles Name) (place : ℕ) (salt : Bytes) : ∀ (s : Strategy Name α) (k : ℕ) (moves) (sent : Oracles Name),
    (s.withSalt place salt k).play τ given moves sent =
      { s.play τ given moves sent with sent := (s.play τ given moves sent).sent.modify (sent.length + k) (resalted place salt) } := by
  intro s
  induction s with
  | done r => intro k moves sent; simp [Strategy.play, Strategy.withSalt, List.modify_eq_self]
  | message _ _ ih => exact fun _ _ _ => ih _ _ _
  | oracle name shape leaves next ih =>
    intro k moves sent
    cases k with
    | zero =>
      obtain ⟨more, a, b⟩ := play_congr τ (given := given) rfl next (moves ++ [.oracle name shape]) (sent ++ [(name, shape, leaves)])
        (sent ++ [resalted place salt (name, shape, leaves)]) (by simp [bare_resalted])
      refine b.trans ?_
      simp only [Strategy.play, a, Nat.add_zero, List.append_assoc, List.singleton_append, Play.mk.injEq, true_and]
      clear a b
      induction sent with
      | nil => rfl
      | cons o l ih' => simp [ih']
    | succ k => exact (ih k _ _).trans (by simp [Strategy.play, Nat.add_assoc, Nat.add_comm 1])
  | coins _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | draw _ _ ih => exact fun _ _ _ => ih _ _ _ _
  | answer _ _ _ _ ih => exact fun _ _ _ => ih _ _ _
  | work _ _ ih => exact fun _ _ _ => ih _ _ _ _

/-- A strategy with the salts σ put in at the keys (oracle, place) of the list. -/
def saltAll (l : List (ℕ × ℕ)) (σ : ℕ × ℕ → Bytes) (s : Strategy Name α) : Strategy Name α := putAll (fun κ x s => s.withSalt κ.2 x κ.1) l σ s

/-- The same for what was sent. -/
def sentAll (l : List (ℕ × ℕ)) (σ : ℕ × ℕ → Bytes) (sent : Oracles Name) : Oracles Name := putAll (fun κ x o => o.modify κ.1 (resalted κ.2 x)) l σ sent

theorem play_saltAll (τ : Tosses) (given : Oracles Name) (σ : ℕ × ℕ → Bytes) (s : Strategy Name α) : ∀ l : List (ℕ × ℕ),
    (saltAll l σ s).play τ given [] [] = { s.play τ given [] [] with sent := sentAll l σ (s.play τ given [] []).sent }
  | [] => rfl
  | a :: l => by
    show ((saltAll l σ s).withSalt a.2 (σ a) a.1).play τ given [] [] = _
    rw [play_withSalt, play_saltAll τ given σ s l]
    simp [sentAll, putAll]

/-- The leaves with the salts of the list's keys at oracle k. -/
def saltsAt (l : List (ℕ × ℕ)) (σ : ℕ × ℕ → Bytes) (k : ℕ) (o : Name × TreeShape × Leaves) : Name × TreeShape × Leaves :=
  (o.1, o.2.1, fun p => if (k, p) ∈ l ∧ o.2.1.rule.saltLength ≠ 0 ∧ p < o.2.1.leaves then (σ (k, p), (o.2.2 p).2) else o.2.2 p)

omit [DecidableEq Name] in
theorem sentAll_get (σ : ℕ × ℕ → Bytes) (sent : Oracles Name) (k : ℕ) : ∀ l : List (ℕ × ℕ), (sentAll l σ sent)[k]? = (sent[k]?).map (saltsAt l σ k)
  | [] => by show sent[k]? = _; cases sent[k]? <;> simp [saltsAt]
  | a :: l => by
    show ((sentAll l σ sent).modify a.1 (resalted a.2 (σ a)))[k]? = _
    rw [List.getElem?_modify, sentAll_get σ sent k l]
    cases sent[k]? with
    | none => rfl
    | some o =>
      simp only [Option.map_some, Option.map_eq_map, Option.some.injEq]
      obtain ⟨a, b⟩ := a
      split_ifs with e
      · subst e
        simp only [resalted, saltsAt, TreeShape.withSalt, Prod.mk.injEq, true_and]
        funext p
        by_cases q : p = b
        · subst q; by_cases w : o.2.1.rule.saltLength ≠ 0 ∧ p < o.2.1.leaves <;> simp [w]
          split_ifs <;> rfl
        · split_ifs <;> simp_all
      · simp [saltsAt, Ne.symm e]

end FlashProve.Compiler.Twin
