-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Hide/Twin2/Fixed.lean: the inputs of trees that hold no label (salted leaves, whole leaves, parts) are new and differ, on the law of Hits (value, salts, labels).
Shapes and contents read the value and the coins alone.
- Grove.Ok.fixed_new: a given string is such an input with at most trees / 2^256 + positions times δ.
- Grove.Ok.fixed_apart: two such inputs meet with at most N trees / 2^256 + (pairs of positions) times δ.
δ bounds a part of a leaf without salt against a string or another part (Unguessable's new and apart).
About definitions, not programs.
-/
import Hide.Twin2.New
import Hide.Twin2.Hits

set_option autoImplicit false
noncomputable section
open scoped ENNReal Classical
namespace HashCore.Hide.Twin2
open VerifiableInference FlashProve.Compiler Addr FlashProve.Compiler.Twin

variable {V T A X Y : Type}

theorem both_pos {p : PMF X} {q : PMF Y} {z : X × Y} (h : both p q z ≠ 0) : p z.1 ≠ 0 ∧ q z.2 ≠ 0 := by
  obtain ⟨x, a, b⟩ := (PMF.mem_support_bind_iff ..).1 (show z ∈ (both p q).support from h)
  obtain ⟨y, c, rfl⟩ := (PMF.mem_support_map_iff ..).1 b
  exact ⟨a, c⟩

/-- A bound at each value of the second draw. -/
theorem both_le {p : PMF X} {q : PMF Y} {E : Set (X × Y)} {δ : ℝ≥0∞} (h : ∀ y, eventProbability p {x | (x, y) ∈ E} ≤ δ) : eventProbability (both p q) E ≤ δ := by
  rw [event_eq, both, tsum_bind]
  simp only [tsum_map]
  rw [← tsum_swap]
  calc _ ≤ ∑' y, q y * δ := ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (le_trans (le_of_eq (by rw [event_eq]; rfl)) (h y))
    _ = δ := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

theorem draws_long {l : List X} {σ : X → Bytes} (h : draws (lawOf (drawBytes 32)) l σ ≠ 0) {κ : X} (m : κ ∈ l) : (σ κ).length = 32 := by
  rw [← (draws_stable (lawOf (drawBytes 32)) m).law] at h
  obtain ⟨σ', -, b⟩ := (PMF.mem_support_bind_iff ..).1 (show σ ∈ PMF.support _ from h)
  obtain ⟨x, c, rfl⟩ := (PMF.mem_support_map_iff ..).1 b
  rw [lawOf_drawBytes] at c
  obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 c
  simp [length_littleEndian]

/-- Trees whose shapes and contents read the value and the coins alone. -/
structure Grove (V T A : Type) where
  coins : Set A
  kept : V → (coins → Digest) → Prop
  shape : V → (coins → Digest) → T → Option TreeShape
  content : V → (coins → Digest) → T → ℕ → Bytes

variable (g : Grove V T A)

/-- A part of a leaf without salt, at a position. -/
def Grove.Part (v : V) (c : g.coins → Digest) (y : T × ℕ × ℕ) (b : Bytes) : Prop := ∃ s ∈ g.shape v c y.1, Bare (s, ∅) (g.content v c y.1) y.2.1 y.2.2 b

/-- The inputs of a tree that hold no label, by their addresses. -/
def Grove.fixedOf (z : Drawn V T A) (t : T) : List (Loc × BitString) :=
  (g.shape z.1 (coinsIn g.coins z.2.2) t).elim [] fun s => fixed s fun p => (z.2.1 (t, p), g.content z.1 (coinsIn g.coins z.2.2) t p)

def Grove.fixedIn (trees : List T) (z : Drawn V T A) : List BitString := trees.flatMap fun t => (g.fixedOf z t).map (·.2)

structure Grove.Ok (p : PMF V) (l : List (T × ℕ)) (trees : List T) (pos : Finset (T × ℕ × ℕ)) (N : ℕ) (δ : ℝ≥0∞) : Prop where
  once : trees.Nodup
  few : ∀ v c, p v ≠ 0 → g.kept v c → (trees.map fun t => (g.shape v c t).elim 0 (·.leaves)).sum ≤ N
  form : ∀ v c, p v ≠ 0 → g.kept v c → ∀ t, ∀ s ∈ g.shape v c t, s.leaves ≤ 2 ^ 40 ∧ (∀ q < s.leaves, s.rule = .whole → Even (g.content v c t q).length) ∧
    ∀ q < s.leaves, s.rule.saltLength ≠ 0 → (t, q) ∈ l
  listed : ∀ v c y b, p v ≠ 0 → g.kept v c → g.Part v c y b → y ∈ pos
  new : ∀ c y b, eventProbability p {v | g.kept v c ∧ g.Part v c y b} ≤ δ
  apart : ∀ c y y', y ≠ y' → eventProbability p {v | g.kept v c ∧ ∃ b, g.Part v c y b ∧ g.Part v c y' b} ≤ δ

variable {g}

/-- An entry is a salted leaf or a part. -/
theorem Grove.fixed_cases {z : Drawn V T A} {t : T} {e : Loc × BitString} (m : e ∈ g.fixedOf z t) : ∃ s ∈ g.shape z.1 (coinsIn g.coins z.2.2) t, ∃ q < s.leaves,
    (∃ n pd, s.rule = .salted n pd ∧ e = (.leaf q, bits (saltedInput n pd q (z.2.1 (t, q)) (g.content z.1 (coinsIn g.coins z.2.2) t q)))) ∨
      ∃ k b, Bare (s, ∅) (g.content z.1 (coinsIn g.coins z.2.2) t) q k b ∧ e.2 = bits (partIn s.rule b) ∧ (e.1 = .leaf q ∧ k = 0 ∧ s.rule = .whole ∨ e.1 = .part q k ∧ s.rule ≠ .whole) := by
  unfold Grove.fixedOf at m
  cases h : g.shape z.1 (coinsIn g.coins z.2.2) t with
  | none => simp [h] at m
  | some s =>
    simp only [h, Option.elim_some, fixed, List.mem_flatMap, List.mem_range] at m
    obtain ⟨q, lt, m⟩ := m
    refine ⟨s, rfl, q, lt, ?_⟩
    unfold fixedAt at m
    cases r : s.rule with
    | salted n pd => rw [r] at m; exact .inl ⟨n, pd, rfl, List.mem_singleton.1 m⟩
    | whole => rw [r] at m; obtain rfl := List.mem_singleton.1 m; exact .inr ⟨0, _, ⟨lt, by simp, .inl ⟨r, rfl, rfl⟩⟩, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | parts count =>
      rw [r] at m
      obtain ⟨k, a, rfl⟩ := List.mem_map.1 m
      exact .inr ⟨k, _, ⟨lt, by simp, .inr ⟨count, r, List.mem_range.1 a, rfl⟩⟩, rfl, .inr ⟨rfl, nofun⟩⟩

theorem fixed_locs (s : TreeShape) (leaf : Leaves) : ((fixed s leaf).map (·.1)).Nodup := by
  rw [fixed, List.map_flatMap]
  refine List.nodup_flatMap.2 ⟨fun p _ => ?_, List.nodup_range.pairwise_of_forall_ne fun p _ q _ ne => ?_⟩
  · unfold fixedAt
    cases s.rule <;> simp [List.nodup_map_iff_inj_on, List.nodup_range, Function.comp_def]
  · simp only [Function.onFun, List.disjoint_left]
    unfold fixedAt
    cases s.rule <;> simp [ne] <;> omega

/-- The input of a part, as bytes: even, or of use 16. -/
theorem part_form {s : TreeShape} {c : ℕ → Bytes} {q k : ℕ} {b : Bytes} (h : Bare (s, ∅) c q k b) (ev : s.rule = .whole → Even (c q).length) :
    (Even b.length ∧ partIn s.rule b = b) ∨ partIn s.rule b = tagged 16 b := by
  rcases h.2.2 with ⟨r, -, rfl⟩ | ⟨count, r, -, -⟩
  · exact .inl ⟨ev r, by rw [show s.rule = .whole from r]; rfl⟩
  · rw [show s.rule = .parts count from r, partIn]
    split_ifs with l
    exacts [.inl ⟨l ▸ ⟨64, rfl⟩, rfl⟩, .inr rfl]

variable {p : PMF V} {l : List (T × ℕ)} {S : Finset A} {trees : List T} {pos : Finset (T × ℕ × ℕ)} {N : ℕ} {δ : ℝ≥0∞}

theorem event_finset {K : Type} (p : PMF X) (keys : Finset K) (E : K → Set X) {F : Set X} (h : ∀ x ∈ F, p x ≠ 0 → ∃ κ ∈ keys, x ∈ E κ) {δ : ℝ≥0∞}
    (each : ∀ κ ∈ keys, eventProbability p (E κ) ≤ δ) : eventProbability p F ≤ keys.card * δ := by
  refine (event_support p (F := ⋃ κ ∈ keys, E κ) fun x k m => ?_).trans ((MeasureTheory.measure_biUnion_finset_le _ _).trans ?_)
  · obtain ⟨κ, a, b⟩ := h x m k
    exact Set.mem_biUnion (Finset.mem_coe.2 a) b
  · exact (Finset.sum_le_sum each).trans (by simp)

theorem again_salt (κ : T × ℕ) (z : Drawn V T A) {E : Set (Drawn V T A)} (b : Bytes)
    (h : ∀ z' ∈ E, z'.1 = z.1 → z'.2.2 = z.2.2 → (∀ κ', κ' ≠ κ → z'.2.1 κ' = z.2.1 κ') → z'.2.1 κ = b) : eventProbability (again (.inl κ) z) E ≤ 1 / 2 ^ 256 := by
  simp only [again, event_map]
  refine (redraw_le (n := 32) fun s s' _ _ a a' => ?_).trans_eq (by norm_num)
  have e := h _ a rfl rfl fun κ' ne => by simp [Function.update, ne]
  have e' := h _ a' rfl rfl fun κ' ne => by simp [Function.update, ne]
  simp only [Function.update, dite_true] at e e'
  exact e.trans e'.symm

def placeOf (x : BitString) : ℕ := ((salted x).map fun y => number y.2.1 + 2 ^ 32 * (number y.2.2 / 256)).getD 0
def saltIn (x : BitString) : Bytes := ((salted x).map (·.1)).getD []
def partOf (x : BitString) : Bytes := (raw x).elim [] fun b => if Even b.length then b else HashCore.Game.unH b

theorem salted_key {n q : ℕ} {pd : Bool} {salt : Bytes} (long : salt.length = 32) (lt : q < 2 ^ 40) (c : Bytes) :
    placeOf (bits (saltedInput n pd q salt c)) = q ∧ saltIn (bits (saltedInput n pd q salt c)) = salt := by
  have y := salted_input n pd q long c
  refine ⟨?_, by simp only [saltIn, y, Option.map_some, Option.getD_some]⟩
  simp only [placeOf, y, Option.map_some, Option.getD_some]
  exact place_back n lt

theorem part_key {s : TreeShape} {c : ℕ → Bytes} {q k : ℕ} {b : Bytes} (h : Bare (s, ∅) c q k b) (ev : s.rule = .whole → Even (c q).length) :
    partOf (bits (partIn s.rule b)) = b ∧ salted (bits (partIn s.rule b)) = none := by
  rcases part_form h ev with ⟨ev, e⟩ | e <;> rw [e]
  · exact ⟨by simp [partOf, ev], salted_even ev⟩
  · have od : ¬ Even (tagged 16 b).length := fun ev => tagged_even ev rfl
    exact ⟨by simp [partOf, od, unH_tagged (show 16 < 128 by norm_num)], salted_other (by norm_num) (by norm_num) _⟩

/-- **A given string is rarely such an input.** -/
theorem Grove.Ok.fixed_new (ok : g.Ok p l trees pos N δ) (x : BitString) :
    eventProbability (drawn p l S) {z | g.kept z.1 (coinsIn g.coins z.2.2) ∧ x ∈ g.fixedIn trees z} ≤ trees.length / 2 ^ 256 + pos.card * δ := by
  refine (event_or _ (E := {z | ∃ t ∈ trees, (t, placeOf x) ∈ l ∧ z.2.1 (t, placeOf x) = saltIn x})
    (E' := {z | ∃ y ∈ pos, g.kept z.1 (coinsIn g.coins z.2.2) ∧ g.Part z.1 (coinsIn g.coins z.2.2) y (partOf x)}) fun z h nz => ?_).trans (add_le_add ?_ ?_)
  · obtain ⟨k, m⟩ := h
    obtain ⟨t, a, m⟩ := List.mem_flatMap.1 m
    obtain ⟨e, me, rfl⟩ := List.mem_map.1 m
    obtain ⟨s, hs, q, lt, ⟨n, pd, r, rfl⟩ | ⟨j, b, bare, eb, -⟩⟩ := Grove.fixed_cases me
    · have f := ok.form _ _ (both_pos nz).1 k t s hs
      have ml := f.2.2 q lt (by rw [r]; simp [LeafRule.saltLength])
      have y := salted_key (n := n) (pd := pd) (draws_long (both_pos (both_pos nz).2).1 ml) (lt.trans_le f.1) (g.content z.1 (coinsIn g.coins z.2.2) t q)
      exact .inl ⟨t, a, by rw [y.1]; exact ml, by rw [y.1, y.2]⟩
    · have f := ok.form _ _ (both_pos nz).1 k t s hs
      exact .inr ⟨(t, q, j), ok.listed _ _ _ b (both_pos nz).1 k ⟨s, hs, bare⟩, k, s, hs, by rw [eb, (part_key bare (f.2.1 q lt)).1]; exact bare⟩
  · refine (event_finset _ (trees.toFinset.filter fun t => (t, placeOf x) ∈ l) (fun t => {z | z.2.1 (t, placeOf x) = saltIn x}) (fun z h _ => ?_) (δ := 1 / 2 ^ 256) fun t m => ?_).trans ?_
    · obtain ⟨t, a, b, c⟩ := h
      exact ⟨t, Finset.mem_filter.2 ⟨List.mem_toFinset.2 a, b⟩, c⟩
    · rw [event_eq]
      refine ((drawn_salt p S (Finset.mem_filter.1 m).2).le fun z _ => again_salt _ z (saltIn x) fun z' h _ _ _ => h).trans ?_
      rw [PMF.tsum_coe, mul_one]
    · rw [mul_one_div]
      exact ENNReal.div_le_div_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans (List.toFinset_card_le _))) _
  · exact event_finset _ pos (fun y => {z : Drawn V T A | g.kept z.1 (coinsIn g.coins z.2.2) ∧ g.Part z.1 (coinsIn g.coins z.2.2) y (partOf x)}) (fun z h _ => h)
      fun y _ => both_le fun w => ok.new (coinsIn g.coins w.2) y (partOf x)

/-- Two salts at one place of two trees are rarely equal. -/
theorem Grove.Ok.salts_apart (ok : g.Ok p l trees pos N δ) :
    eventProbability (drawn p l S) {z | g.kept z.1 (coinsIn g.coins z.2.2) ∧ ∃ t ∈ trees, ∃ t' ∈ trees, t ≠ t' ∧ ∃ s ∈ g.shape z.1 (coinsIn g.coins z.2.2) t, ∃ q < s.leaves,
      (t', q) ∈ l ∧ z.2.1 (t, q) = z.2.1 (t', q)} ≤ N * trees.length / 2 ^ 256 := by
  let keys (o : V × (A → Digest)) : Finset (T × T × ℕ) := if p o.1 ≠ 0 ∧ g.kept o.1 (coinsIn g.coins o.2) then
    trees.toFinset.biUnion fun t => ({t} : Finset T) ×ˢ (trees.toFinset ×ˢ Finset.range ((g.shape o.1 (coinsIn g.coins o.2) t).elim 0 (·.leaves))) else ∅
  refine shut_le (K := {κ : T × T × ℕ // κ.1 ≠ κ.2.1 ∧ κ.2 ∈ l}) (fun z => (z.1, z.2.2)) (res := fun κ => again (.inl κ.1.2)) (fun κ => drawn_salt p S κ.2.2)
    (fun o => (keys o).subtype _) (fun o κ _ z z' k => ?_) (At := fun _ κ => {z | z.2.1 (κ.1.1, κ.1.2.2) = z.2.1 κ.1.2}) (fun z h nz => ?_) (δ := fun _ => 1 / 2 ^ 256)
    (fun o κ _ z _ _ => again_salt _ z (z.2.1 (κ.1.1, κ.1.2.2)) fun z' h _ _ same => ?_) fun o => ?_
  · rcases again_cases k with ⟨_, _, -, rfl⟩ | ⟨_, _, e, -⟩
    · rfl
    · cases e
  · obtain ⟨k, t, a, t', a', ne, s, hs, q, lt, m, e⟩ := h
    refine ⟨⟨(t, t', q), ne, m⟩, Finset.mem_subtype.2 ?_, e⟩
    simp only [keys, if_pos (And.intro (both_pos nz).1 k)]
    exact Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 a, by simp [a', Option.mem_def.1 hs, lt]⟩
  · exact (show z'.2.1 (κ.1.1, κ.1.2.2) = z'.2.1 κ.1.2 from h).symm.trans (same _ fun e => κ.2.1 (congrArg Prod.fst e))
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, ← Nat.cast_mul]
    refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
    rw [Finset.card_subtype]
    refine (Finset.card_filter_le _ _).trans ?_
    simp only [keys]
    split_ifs with c
    · refine Finset.card_biUnion_le.trans ?_
      simp only [Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul, List.toFinset_card_of_nodup ok.once, ← Finset.mul_sum]
      rw [List.sum_toFinset _ ok.once, mul_comm]
      exact Nat.mul_le_mul_right _ (ok.few _ _ c.1 c.2)
    · simp

/-- **Two such inputs rarely meet.** -/
theorem Grove.Ok.fixed_apart (ok : g.Ok p l trees pos N δ) :
    eventProbability (drawn p l S) {z | g.kept z.1 (coinsIn g.coins z.2.2) ∧ ¬ (g.fixedIn trees z).Nodup} ≤ N * trees.length / 2 ^ 256 + (pos.card.choose 2 : ℕ) * δ := by
  refine (event_or _ (E' := {z | ∃ y ∈ pos, ∃ y' ∈ pos, y ≠ y' ∧ g.kept z.1 (coinsIn g.coins z.2.2) ∧ ∃ b, g.Part z.1 (coinsIn g.coins z.2.2) y b ∧ g.Part z.1 (coinsIn g.coins z.2.2) y' b})
    fun z h nz => ?_).trans (add_le_add (ok.salts_apart (S := S)) ?_)
  · obtain ⟨k, dup⟩ := h
    have pw : (trees.flatMap fun t => (g.fixedOf z t).map (t, ·)).Pairwise fun x y => x.1 ≠ y.1 ∨ x.2.1 ≠ y.2.1 := by
      refine List.pairwise_flatMap.2 ⟨fun t _ => List.pairwise_map.2 ?_, ok.once.imp fun ne x a y b => ?_⟩
      · unfold Grove.fixedOf
        cases g.shape z.1 (coinsIn g.coins z.2.2) t with
        | none => exact .nil
        | some s => exact (List.pairwise_map.1 (fixed_locs s _)).imp .inr
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 a
        obtain ⟨_, -, rfl⟩ := List.mem_map.1 b
        exact .inl ne
    obtain ⟨x, a, y, b, r, e⟩ := pair_of_dup (f := fun x => x.2.2) pw (by simpa [Grove.fixedIn, List.map_flatMap, Function.comp_def] using dup)
    obtain ⟨t, ht, a⟩ := List.mem_flatMap.1 a
    obtain ⟨x, a', rfl⟩ := List.mem_map.1 a
    obtain ⟨t', ht', b⟩ := List.mem_flatMap.1 b
    obtain ⟨y, b', rfl⟩ := List.mem_map.1 b
    have long := fun κ (m : κ ∈ l) => draws_long (both_pos (both_pos nz).2).1 m
    obtain ⟨s, hs, q, lt, c⟩ := Grove.fixed_cases a'
    obtain ⟨s', hs', q', lt', c'⟩ := Grove.fixed_cases b'
    have f := ok.form _ _ (both_pos nz).1 k t s hs
    have f' := ok.form _ _ (both_pos nz).1 k t' s' hs'
    simp only at e r
    rcases c with ⟨n, pd, ru, rfl⟩ | ⟨j, u, bare, eu, lo⟩ <;> rcases c' with ⟨n', pd', ru', rfl⟩ | ⟨j', u', bare', eu', lo'⟩
    · have ml := f.2.2 q lt (by rw [ru]; simp [LeafRule.saltLength])
      have ml' := f'.2.2 q' lt' (by rw [ru']; simp [LeafRule.saltLength])
      obtain ⟨es, rfl⟩ := salted_inj (long _ ml) (long _ ml') (lt.trans_le f.1) (lt'.trans_le f'.1) (bits_inj e)
      exact .inl ⟨k, t, ht, t', ht', by simpa using r, s, hs, q, lt, ml', es⟩
    · have y := salted_input n pd q (long _ (f.2.2 q lt (by rw [ru]; simp [LeafRule.saltLength]))) (g.content z.1 (coinsIn g.coins z.2.2) t q)
      rw [show bits _ = _ from e, eu', (part_key bare' (f'.2.1 q' lt')).2] at y
      cases y
    · have y := salted_input n' pd' q' (long _ (f'.2.2 q' lt' (by rw [ru']; simp [LeafRule.saltLength]))) (g.content z.1 (coinsIn g.coins z.2.2) t' q')
      rw [show bits _ = _ from e.symm, eu, (part_key bare (f.2.1 q lt)).2] at y
      cases y
    · have same : u = u' := by rw [← (part_key bare (f.2.1 q lt)).1, ← eu, e, eu', (part_key bare' (f'.2.1 q' lt')).1]
      refine .inr ⟨(t, q, j), ok.listed _ _ _ u (both_pos nz).1 k ⟨s, hs, bare⟩, (t', q', j'), ok.listed _ _ _ u' (both_pos nz).1 k ⟨s', hs', bare'⟩, fun c => ?_, k, u,
        ⟨s, hs, bare⟩, ⟨s', hs', same ▸ bare'⟩⟩
      obtain ⟨rfl, rfl, rfl⟩ : t = t' ∧ q = q' ∧ j = j' := by simpa using c
      obtain rfl : s = s' := Option.some.inj (hs.symm.trans hs')
      rcases lo with lo | lo <;> rcases lo' with lo' | lo'
      · simp [lo.1, lo'.1] at r
      · exact lo'.2 lo.2.2
      · exact lo.2 lo'.2.2
      · simp [lo.1, lo'.1] at r
  · rw [← Finset.card_powersetCard]
    refine event_finset _ (pos.powersetCard 2) (fun κ => {z : Drawn V T A | ∃ y y', y ≠ y' ∧ κ = {y, y'} ∧ g.kept z.1 (coinsIn g.coins z.2.2) ∧
      ∃ b, g.Part z.1 (coinsIn g.coins z.2.2) y b ∧ g.Part z.1 (coinsIn g.coins z.2.2) y' b}) (fun z h _ => ?_) fun κ m => ?_
    · obtain ⟨y, a, y', a', ne, c⟩ := h
      exact ⟨{y, y'}, Finset.mem_powersetCard.2 ⟨Finset.insert_subset a (Finset.singleton_subset_iff.2 a'), Finset.card_pair ne⟩, y, y', ne, rfl, c⟩
    · obtain ⟨a, b, ne, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 m).2
      refine (event_support _ (F := {z : Drawn V T A | g.kept z.1 (coinsIn g.coins z.2.2) ∧ ∃ u, g.Part z.1 (coinsIn g.coins z.2.2) a u ∧ g.Part z.1 (coinsIn g.coins z.2.2) b u})
        fun z _ h => ?_).trans (both_le fun w => ok.apart (coinsIn g.coins w.2) a b ne)
      obtain ⟨y, y', ne', e, k, u, c, c'⟩ := h
      have hy : y = a ∨ y = b := by simpa using (e ▸ Finset.mem_insert_self y {y'} : y ∈ ({a, b} : Finset _))
      have hy' : y' = a ∨ y' = b := by simpa using (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y') : y' ∈ ({a, b} : Finset _))
      rcases hy with rfl | rfl <;> rcases hy' with rfl | rfl
      exacts [absurd rfl ne', ⟨k, u, c, c'⟩, ⟨k, u, c', c⟩, absurd rfl ne']

end HashCore.Hide.Twin2
