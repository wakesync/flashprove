-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Words of tables and folded rows can be laid into a message. -/
import Direct.BinaryLayout
import Direct.Lists
noncomputable section
namespace Readable
open KL KL.RulesKit Finset HashCore
variable {α β : Type}
theorem exists_filled [Inhabited β] (start size : α → ℕ) (x : α → ℕ → β) {l : List α}
    (apart : l.Pairwise fun a b => start a + size a ≤ start b ∨ start b + size b ≤ start a) : ∃ M : ℕ → β, ∀ a ∈ l, ∀ j < size a, M (start a + j) = x a j := by
  induction apart with
  | nil => exact ⟨default, nofun⟩
  | @cons a l h _ ih =>
    obtain ⟨M, e⟩ := ih
    refine ⟨fun i => if start a ≤ i ∧ i < start a + size a then x a (i - start a) else M i, List.forall_mem_cons.2 ⟨by simp +contextual, fun b m j hj => ?_⟩⟩
    have := h b m; exact (if_neg (by omega)).trans (e b m j hj)
theorem end_to_end (size : α → ℕ) (a : ℕ) (x : E) : ∀ (l : List α) s, ((l.zip ((l.map size).scanl (· + ·) s)).map fun q =>
    if q.2 ≤ a ∧ a < q.2 + size q.1 then x else 0).sum = if s ≤ a ∧ a < s + (l.map size).sum then x else 0
  | [], s => by simp
  | b :: l, s => by
    simp only [List.map_cons, List.scanl_cons, List.zip_cons_cons, List.sum_cons, end_to_end size a x l]
    split_ifs <;> first | omega | simp
theorem scanl_last : ∀ (l : List ℕ) s, (l.scanl (· + ·) s).getLast! = s + l.sum
  | [], s => by simp
  | [b], s => by simp
  | b :: c :: l, s => by simpa [add_assoc] using scanl_last (c :: l) (s + b)
theorem one_digit (n m s a : ℕ) (x : E) : ∑ u ∈ range m, ∑ i ∈ range n, (if a = s + n * u + i then x else 0) = if s ≤ a ∧ a < s + n * m then x else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have : ∑ i ∈ range n, (if a = s + n * m + i then x else 0) = ∑ i ∈ range n, if i = a - (s + n * m) then if s + n * m ≤ a then x else 0 else 0 :=
      sum_congr rfl fun _ _ => by split_ifs <;> first | omega | rfl
    simp only [sum_range_succ, ih, this, sum_ite_eq', mem_range, mul_add, mul_one]
    split_ifs <;> first | omega | simp
def WordBlock.holds (b : WordBlock) (a word : ℕ) : Prop :=
  (b.a ≤ a ∧ a < b.a + 2 ^ b.size * b.many) ∧ b.first ≤ word ∧ word < b.first + 2 ^ b.width * b.slices
instance (b : WordBlock) (a w) : Decidable (b.holds a w) := by unfold WordBlock.holds; infer_instance
theorem Hashed.own {t : Hashed} {narrow} : ∀ b ∈ t.blocksOfWords narrow, b.table = t := fun b m => by
  simp only [blocksOfWords, List.mem_filter, List.mem_flatMap, List.mem_map] at m
  obtain ⟨⟨_, -, _, -, rfl⟩, -⟩ := m; rfl
theorem Hashed.covered (t : Hashed) {narrow a w} (some : 0 < narrow) (h1 : 0 < t.J1) (ha : a < t.A) (hw : w < t.J2 * t.rows / 2) (x : E) :
    ((t.blocksOfWords narrow).map fun b => if b.holds a w then x else 0).sum = x := by
  have all (l : List WordBlock) (h : ∀ b ∈ l, b.table = t) : ((l.filter (·.words > 0)).map fun b => if b.holds a w then x else 0).sum =
      (l.map fun b => if b.holds a w then x else 0).sum := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.filter_cons, List.map_cons, List.sum_cons, ← ih fun c m => h c (.tail _ m)]
      split; · rfl
      rename_i no; rw [if_neg, zero_add]; refine fun ⟨u, v⟩ => no ?_
      have := Nat.pos_of_mul_pos_left (show 0 < 2 ^ b.size * b.many by omega); have := Nat.pos_of_mul_pos_left (show 0 < 2 ^ b.width * b.slices by omega)
      simp [WordBlock.words, *]
  have runs (n) (y : E) : (((List.range n).map (fun i => (t.A / 2 ^ (i + 1) * 2 ^ (i + 1), t.A / 2 ^ i % 2, i)) ++ [(0, t.A / 2 ^ n, n)]).map fun q : ℕ × ℕ × ℕ =>
      if q.1 ≤ a ∧ a < q.1 + 2 ^ q.2.2 * q.2.1 then y else 0).sum = y := by
    induction n with
    | zero => simp [ha]
    | succ n ih =>
      have e : 2 ^ n * (t.A / 2 ^ n) = t.A / 2 ^ (n + 1) * 2 ^ (n + 1) + 2 ^ n * (t.A / 2 ^ n % 2) := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; nth_rw 1 [← Nat.div_add_mod (t.A / 2 ^ n) 2]; ring
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, zero_add, e] at ih ⊢
      rw [add_assoc, mul_comm (2 ^ (n + 1))]; refine (congrArg _ ?_).trans ih
      split_ifs <;> first | omega | simp
  rw [blocksOfWords, all _ (by simp only [List.mem_flatMap, List.mem_map]; rintro _ ⟨_, -, _, -, rfl⟩; rfl), List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map]
  rw [List.map_congr_left (g := fun q => if q.1 ≤ w ∧ w < q.1 + 2 ^ q.2.2 * q.2.1 then x else 0) fun q _ => by
    refine Eq.trans ?_ (runs 12 _); simp only [Function.comp_def, List.map_map (l := _ ++ _), WordBlock.holds, ite_and]]
  generalize t.J2 * t.rows / 2 = n at hw ⊢
  split
  · simp [ceilDiv, show w < 64 * ((n + 63) / 64) by omega]
  generalize e : List.argmin (β := ℕ) _ _ = o
  obtain _ | l := o
  · exact absurd (List.argmin_eq_none.1 e) (List.ne_nil_of_mem (a := [6]) (List.mem_filter.2 ⟨by decide, by simp; omega⟩))
  have := (List.mem_filter.1 (List.argmin_mem e)).2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  have : n % 64 ≤ (l.map (HPow.hPow 2)).sum := this.2
  simp only [Option.get!_some, ← List.map_uncurry_zip_eq_zipWith, List.map_cons, List.sum_cons, List.map_map, Function.comp_def, Function.uncurry, mul_one, end_to_end]
  split_ifs <;> first | omega | simp
theorem blocks_addressed : ∀ (l : List WordBlock) s, let l' := l.zipWith (fun b address => { b with address }) ((l.map (·.words)).scanl (· + ·) s)
    (∀ b ∈ l', s ≤ b.address) ∧ l'.Pairwise (fun b c => b.address + b.words ≤ c.address) ∧ ∀ f : WordBlock → E, (∀ b address, f { b with address } = f b) → l'.map f = l.map f
  | [], _ => by simp
  | b :: l, s => by
    obtain ⟨u, v, w⟩ := blocks_addressed l (s + b.words)
    simp only [List.map_cons, List.scanl_cons, List.zipWith_cons_cons]
    exact ⟨List.forall_mem_cons.2 ⟨le_rfl, fun c m => le_of_add_le_left (u c m)⟩, .cons u v, fun f h => by rw [h, w f h]⟩

/-- From column tails on, the message N holds the words T(table, j1, a, word) and the rows g(number, i). -/
def RootLayout.Lays (L : RootLayout) (tails : ℕ) (tables : List Hashed) (folded : List ℕ) (T : Hashed → ℕ → ℕ → ℕ → Bf) (g : ℕ → ℕ → E) (N : ℕ → Bf) : Prop :=
  ∀ M : ℕ → E, (∀ a, 64 * tails ≤ a → a < 64 * L.length → M a = .ofB (N a)) →
    (∀ t ∈ tables, ∀ j1 < t.J1, ∀ a < t.A, ∀ w < t.J2 * t.rows / 2, L.word M t j1 a w = .ofB (T t j1 a w)) ∧
    ∀ q ∈ (L.islands.zip folded).zipIdx, ∀ i < q.1.2, islandAt M q.1.1 i = g q.2 i
theorem RootLayout.Fits.lays {L : RootLayout} {tails tables folded narrow} (ok : L.Fits tails tables folded) (made : L.blocks = wordStream tables narrow)
    (some : 0 < narrow) (nodup : tables.Nodup) (T g) : ∃ N, L.Lays tails tables folded T g N := by
  obtain ⟨-, apart, same⟩ := blocks_addressed ((tables.flatMap (·.blocksOfWords narrow)).sortBy fun b c => b.size + b.width ≥ c.size + c.width) 0
  obtain ⟨S, hS⟩ := exists_filled (l := L.blocks) (·.address) (·.words) (fun b j => let n := j / 2 ^ (b.size + b.width); let l := j % 2 ^ (b.size + b.width)
    T b.table (n / b.many / b.slices) (b.a + 2 ^ b.size * (n % b.many) + l / 2 ^ b.width) (b.first + 2 ^ b.width * (n / b.many % b.slices) + l % 2 ^ b.width))
    (made ▸ apart.imp .inl)
  obtain ⟨N, hN⟩ := exists_filled (α := (ℕ × ℕ) × (ℕ → Bf)) (64 * ·.1.1) (64 * ·.1.2) (·.2) (l := (L.parts.zip L.firsts).map (fun q => (q.1, (S <| q.2 + ·))) ++
      (L.islands.zip folded).zipIdx.flatMap fun q => [((q.1.1.1, q.1.2 / 64), (g q.2 · |>.c0)), ((q.1.1.2, q.1.2 / 64), (g q.2 · |>.c1))]) <| by
    refine (List.pairwise_map.1 (?_ : List.Pairwise (fun a b : ℕ × ℕ => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1) (List.map Prod.fst _))).imp (by omega)
    convert ok.apart
    rw [List.map_append, List.map_map, List.map_flatMap, rooms]
    refine congrArg₂ _ (List.map_fst_zip (by simp [firsts])) ?_
    conv_rhs => rw [← List.zipIdx_map_fst 0 (L.islands.zip folded), List.flatMap_map]
    rfl
  obtain ⟨parts, halves⟩ := List.forall_mem_append.1 hN
  refine ⟨N, fun M hM => ⟨fun t ht j1 h1 a ha w hw => ?_, fun q m i hi => ?_⟩⟩
  · have stream' (a) (h : a < L.firsts.getLast!) : L.streamed M a = .ofB (S a) := by
      rw [firsts, scanl_last] at h
      refine (congrArg _ (List.map_congr_left fun q m => if_ctx_congr .rfl (fun u => ?_) fun _ => rfl)).trans ((end_to_end (64 * Prod.snd ·) a _ _ 0).trans (if_pos ⟨by omega, h⟩))
      have := ok.inside _ (List.mem_append_left _ (List.of_mem_zip m).1)
      rw [hM _ (by omega) (by omega), parts _ (List.mem_map_of_mem m) _ (by dsimp only; omega)]; simp [u.1]
    rw [word, List.map_congr_left (g := fun b : WordBlock => if b.table = t then if b.holds a w then Ef.ofB (T t j1 a w) else 0 else 0) fun b m => if_ctx_congr .rfl (fun e => ?_) fun _ => rfl,
      made, wordStream, same _ fun _ _ => rfl, List.sortBy, ((List.perm_insertionSort ..).map _).sum_eq, List.map_flatMap, List.flatMap, List.sum_flatten, List.map_map,
      ← List.sum_toFinset _ nodup, sum_eq_single_of_mem t (List.mem_toFinset.2 ht) fun u _ ne => by
        exact List.sum_eq_zero (List.forall_mem_map.2 fun b m => if_neg fun e => ne ((Hashed.own b m).symm.trans e))]
    · exact (congrArg _ (List.map_congr_left fun b m => if_pos (Hashed.own b m))).trans (t.covered some (by omega) ha hw _)
    subst e
    simp only [WordBlock.holds, ite_and (_ ∧ _), ← one_digit, WordBlock.word]
    refine sum_congr rfl fun run h3 => sum_congr rfl fun i h4 => ?_
    split; swap; · simp [*]
    refine sum_congr rfl fun s h2 => sum_congr rfl fun k h5 => if_ctx_congr (by simp [*, eq_comm]) (fun e => ?_) fun _ => rfl
    rw [mem_range] at h2 h3 h4 h5
    obtain ⟨low, lt⟩ := b.at_lt h1 h2 h3 h4 h5
    have cut {n h l : ℕ} (u : l < n) : (n * h + l) / n = h ∧ (n * h + l) % n = l :=
      ⟨by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt u, add_zero], by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt u]⟩
    rw [stream' _ (lt.trans_le (ok.blocks b m).2.2.2.1), WordBlock.at, hS b m _ (Nat.lt_of_add_lt_add_left lt)]
    simp only [WordBlock.number, cut low, cut h2, cut h3, cut h5, *]
  have mem := List.fst_mem_of_mem_zipIdx m
  obtain ⟨-, whole, le, -⟩ := ok.islands _ mem
  have top := ok.island_in mem
  have low := (ok.inside (q.1.1.1, q.1.2 / 64) (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, mem, by simp⟩))).1
  obtain ⟨u, v, -⟩ := by simpa only [List.forall_mem_cons] using List.forall_mem_flatMap.1 halves q m
  rw [islandAt, hM _ (by omega) (by omega), hM _ (by omega) (by omega), u i (by omega), v i (by omega)]
  simpa [sum_range_succ, extTop, Ef.of_co, Ef.co, Bin.y] using (Ef.of_sum (g q.2 i).co).symm
theorem layOut_blocks (tails narrow tables folded) : (layOut tails narrow tables folded).blocks = wordStream tables narrow := rfl
end Readable
