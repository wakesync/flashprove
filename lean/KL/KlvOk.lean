-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvOk.lean: the program's answers are those of the compiled verifiers. -/
import KL.Klv
import KL.ActOk
import KL.GuardForm
import KL.GuardNear
import KL.GuardWork
import KL.GuardTail
namespace KL.Klv
open KL.Run KL.File KL.Hash KL.Word KL.Act KL.Ends HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L L_toByteArray)
open scoped NNRat

theorem both_ok {α : Type} {t : Option α} {f q} (same : t = none → f true = f false) (h : both t.isSome f = some q) (b) : f b = .ok (pick q b) := by
  have ok {x : Except ℕ Ahead} {a} (h : x.toOption = some a) : x = .ok a := match x, h with | .ok _, h => congrArg _ (Option.some.inj h)
  cases t <;> simp only [both, Task.spawn, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.isSome, if_true, Bool.false_eq_true, if_false] at h
  · obtain ⟨a, h, rfl⟩ := h; cases b; exacts [ok h, (same rfl).trans (ok h)]
  · obtain ⟨a, h, c, h', rfl⟩ := h; cases b; exacts [ok h, ok h']
theorem at_same {α : Type} {t : Tries α} (e : t.2 = none) : t.at true = t.at false := by simp [Tries.at, e]
theorem linked {S : Programs} (e : S.link = S.offline) {b A} (h : S.aheadTie false b = .ok A) (l) : S.aheadTie l b = .ok A := by
  cases l; exact h
  simp only [Programs.aheadTie, Programs.tie, e, ite_self, Swift.ahead, Swift.counted, if_true, Bool.false_eq_true, if_false] at h ⊢
  split at h <;> rename_i o
  · split at h <;> cases h
    rename_i k; obtain ⟨a, y, b, c, d, f⟩ := Door.ok k
    rw [if_pos o, if_pos (Door.more o ⟨a, y, b, c, fun g m => ⟨(d g m).1, nofun⟩, f⟩)]; rfl
  split at h; cases h
  rw [if_neg o, if_neg ‹_›]
  split at h; cases h
  split at h <;> cases h
  rename_i g
  refine congrArg (Except.map _) (if_pos ⟨g.1, ?_, g.2.2⟩)
  have := g.2.1
  simp only [Swift.meets, List.all_eq_true, Bool.and_eq_true] at this ⊢
  exact fun x hx => ⟨(this x hx).1, rfl⟩
variable {T : Papers} {M : Meaning} {round total : ℚ≥0} {R : Ready} {safe : Bool}
theorem ties_ok {S : Programs} {h : Half} {A} (e : ∀ l, S.tie l = (h.tries l).at) (g : ties S h = some A) (l b) : S.aheadTie l b = .ok (pick (A l) b) := by
  simp only [ties, Option.bind_eq_some_iff, Option.map_eq_some_iff] at g
  obtain ⟨a, ha, c, hc, rfl⟩ := g
  have same (l) (n : (h.tries l).2 = none) : S.aheadTie l true = S.aheadTie l false := by simp only [Programs.aheadTie, e, at_same n]
  have x := both_ok (same false) ha b
  cases l; exact x
  split at hc <;> rename_i k
  · exact both_ok (same true) hc b
  · cases hc; exact linked ((e true).trans (by rw [show S.offline = _ from e false]; simp [Half.tries, Option.not_isSome_iff_eq_none.1 k])) x true
theorem ready_bare (h : ready T safe round total = some R) : T.index = {} ∧ prepared T safe round total = some R := Option.ite_none_right_eq_some.1 h
theorem grounded {S : Guarded p128} (bare : T.index = {}) (far : Certified S.toGround S.certs) (pair : S.toPair = T.pair) (spans) (room : S.Mode → Array ℕ)
    (inputs : ∀ mode, S.inputs mode = T.terms.packedInputs spans (room mode) T.own) (unveil : ∀ mode, S.unveil mode = T.terms.unveil T.own) : S.Grounded := by
  have m : S.mute = T.pair.mute := congrArg (·.mute) pair
  have x : S.index = {} := (congrArg (·.index) pair).trans bare
  refine ⟨far, ⟨fun i a => ?_, fun _ => by simp [Guarded.Carries, Index.sure, x]⟩, fun mode slot p o mine a i b => funext fun l => ?_, fun mode slot v i b => funext fun l => ?_⟩ <;> rw [m] at *
  · rw [show S.batch = T.part from congrArg (·.batch) pair]; exact (List.mem_append.1 a).elim List.mem_of_mem_filter List.mem_of_mem_filter
  · simp only [System.input, inputs, Terms.packedInputs, Option.mem_def, Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at a
    obtain ⟨_, ⟨-, rfl⟩, rfl⟩ := a
    have := of_decide_eq_true (List.mem_filter.1 b).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with e | e <;> simp [Terms.leaves, Papers.own, -List.getD_eq_getElem?_getD, e, Request.ownIn, Request.ownAt, Request.own]
  · have := of_decide_eq_true (List.mem_filter.1 b).2
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    rw [Guarded.reading, Function.update_of_ne ((show S.told = T.told from congrArg (·.told) pair) ▸ this.2), unveil]
    simp [Terms.unveil, Terms.leaves, unveilOwn, Papers.own, -List.getD_eq_getElem?_getD, this.1]
theorem ready_plain (h : ready T false round total = some R) : (T.system M).accepts ∧ (T.system M).within round total ∧
    (∀ l b, (T.programs T.model).aheadTie l b = .ok (pick (R.model l) b)) ∧ ∀ b, (T.programs T.model).aheadBatch b = .ok (pick R.batch b) := by
  replace h := (ready_bare h).2
  simp only [prepared, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.false_eq_true, if_false] at h
  obtain ⟨c, hc, a, ha, b, -, g, ⟨⟩⟩ := h
  have x := ties_ok (S := T.programs T.model) (fun l => by cases l <;> rfl) ha
  have y := both_ok (fun e => by simp [Programs.aheadBatch, Papers.programs, at_same e]) hc
  exact ⟨Programs.accepts_of g.1 x y, Programs.within_of x y g.2, x, y⟩
theorem prepared_safe (h : prepared T true round total = some R) : (T.guarded M).passes ∧ (T.guarded M).bounded round total ∧
    (∀ g l b, (T.pair.side g).aheadTie l b = .ok (pick ((if g then R.guard else R.model) l) b)) ∧ ∀ b, T.pair.ahead b = .ok (pick R.batch b) := by
  simp only [prepared, told_eq, Task.spawn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, if_true] at h
  obtain ⟨c, hc, a, ha, b, hb, g, ⟨⟩⟩ := h
  have x := ties_ok (S := T.pair.side false) (fun l => by cases l <;> rfl) ha
  have w := ties_ok (S := T.pair.side true) (fun l => by cases l <;> rfl) hb
  have y := both_ok (fun e => by simp [Pair.ahead, Pair.path, Papers.programs, Papers.pair, at_same e]) hc
  have v (g l s) : (T.pair.side g).aheadTie l s = .ok (pick ((if g then b else a) l) s) := by cases g; exacts [x l s, w l s]
  have s : T.pair.sane := let g := of_decide_eq_true g.1; decide_eq_true ⟨fun b => by cases b; exacts [g.1 false, g.1 true], g.2⟩
  exact ⟨Pair.passes_of s v y, Pair.bounded_of v y g.2, v, y⟩
theorem ready_safe (h : ready T true round total = some R) : (T.guarded M).passes ∧ (T.guarded M).bounded round total ∧
    (∀ g l b, (T.pair.side g).aheadTie l b = .ok (pick ((if g then R.guard else R.model) l) b)) ∧ ∀ b, T.pair.ahead b = .ok (pick R.batch b) := prepared_safe (ready_bare h).2

theorem bytes_bit (c : Drawn) (n) {f} (h : f < 256 * n) : bitAt (c.bytes 0 n) f = (c.num (f / 256)).testBit (f % 256) := by
  have e := c.ok 0 n
  have := chunk_at (f := fun i => littleEndian 32 (c.num i)) (fun _ => littleEndian_length ..) [] (List.range' 0 n) (f / 256) (a := f / 256) (by rw [List.getElem?_range' (by omega)]; simp)
  rw [List.append_nil, ← e] at this
  have g := congrArg (·[f / 8 % 32]?) this
  simp only [List.getElem?_take, List.getElem?_drop, show f / 8 % 32 < 32 by omega, if_true, show 32 * (f / 256) + f / 8 % 32 = f / 8 by omega, littleEndian, List.getElem?_map, List.getElem?_range, Option.map_some, Array.getElem?_toList] at g
  have (b : ByteArray) (i) : b.get! i = b.data[i]?.getD default := by cases b; simp [ByteArray.get!, getElem!_def]; split <;> simp [*]
  simp only [bitAt, this, g, Option.getD_some, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show f % 8 < 8 by omega, decide_true, Bool.true_and]
  congr 1; omega
theorem byteIn_eq (c : Drawn) (lo n) : byteIn c lo n (c.bytes lo n) = byteOf c.num := funext fun b => by
  unfold byteIn; split; swap; rfl
  have := chunk_at (f := fun i => littleEndian 32 (c.num i)) (fun _ => littleEndian_length ..) [] (List.range' lo n) (b / 32 - lo) (a := b / 32) (by rw [List.getElem?_range' (by omega)]; congr 1; omega)
  rw [List.append_nil, ← c.ok] at this
  have g := congrArg (·[b % 32]?) this
  simp only [List.getElem?_take, List.getElem?_drop, show b % 32 < 32 by omega, if_true, show 32 * (b / 32 - lo) + b % 32 = b - 32 * lo by omega, littleEndian, List.getElem?_map, List.getElem?_range, Option.map_some, Array.getElem?_toList] at g
  have (b : ByteArray) (i) : b.get! i = b.data[i]?.getD default := by cases b; simp [ByteArray.get!, getElem!_def]; split <;> simp [*]
  simp only [this, g, Option.getD_some, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, byteOf]
theorem cellList_congr {n cell x y} : ∀ q, (∀ i < q, x i % (n - i * cell) = y i % (n - i * cell)) → cellList n cell x q = cellList n cell y q
  | 0, _ => rfl
  | q + 1, h => by rw [cellList, cellList, h q q.lt_succ_self, cellList_congr q fun i hi => h i (by omega)]
theorem dealt_eq (d : Lot) (β) : dealt d β = (Array.range (d.rows - 1 + 1)).map (d.place (digitAt d.packed β)) := by
  unfold dealt; dsimp only; split <;> rename_i h
  · rw [h]; simp [← Array.toList_inj]
  rw [Nat.sub_add_cancel (by omega), ← Array.toList_inj, Array.toList_map, Array.toList_range, Array.mkEmpty_eq, Lot.rows]
  induction d.S * d.J1 * d.J2 * d.j with
  | zero => simp
  | succ o ih =>
    rw [Nat.fold_succ, pushAll_eq, ih, add_one_mul, List.range_add, List.map_append, List.map_map]
    refine congrArg _ (List.map_congr_left fun i hi => ?_)
    have := div_add (q := o) (List.mem_range.1 hi)
    simp only [comp, Lot.place, mul_comm o, this.1, this.2, zero_add, show ∀ s c k, d.byte s c k 0 + d.S * i = d.byte s c k i from fun _ _ _ => by unfold Lot.byte; ring, show digitIn = digitAt from rfl]
    split; swap; rfl
    rw [Lot.drawn, Nat.mod_eq_of_lt (b := d.g) (by omega), Nat.mod_eq_of_lt (b := min ..) (by omega)]
theorem swapped_eq {n cell r} : ∀ t q (m : Std.HashMap ℕ ℕ) a, (∀ k ≥ q, m.getD k k = cellList n cell (r.getD · 0) q k) → swapped n cell r t q m a = pushAll (cellPlace n cell (r.getD · 0)) t q a
  | 0, _, _, _, _ => rfl
  | t + 1, q, m, a, h => by
    rw [swapped, swapped_eq t _ _ _ fun k hk => ?_, h _ (Nat.le_add_right ..)]
    · simp [pushAll, cellPlace, cellList]
    · rw [Std.HashMap.getD_insert, cellList, comp, h q le_rfl, h k (by omega)]
      split <;> rename_i e
      · rw [← eq_of_beq e, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne (by omega) fun c => e (beq_of_eq c.symm)]
theorem made_seen (gen) (c : Drawn) {m : Made} (h : ∀ k s B, m ≠ .matrix k s B) : seen (made c m) = m.val gen c.num := funext fun l => by
  unfold made
  split
  iterate 3
    simp only [seen, Rep.val, Made.val, clip, Made.shape, inB_iff, apply_ite Word.toZ, toZ0, toZ1, c.rems_ok, groupPlace, byteIn_eq, dealt_eq]
    split
    · rename_i h; obtain ⟨i, hi, j, -, rfl⟩ := In.two h; simp [Nat.lt_succ_of_le hi]
    · rfl
  · simp only [seen, Rep.val, Made.val, clip, Made.shape, inB_iff, apply_ite Word.toZ, toZ0, toZ1]
    split
    · rename_i h; rw [bytes_bit c _ (by have := flat_lt h; omega)]
    · rfl
  · refine Word.lanes_val (fun i hi => bytes_bit c _ ?_) ..; omega
  · simp only [seen, Rep.val, Made.val, clip, Made.shape, inB_iff, apply_ite Word.toZ, toZ0, toZ1, c.rems_ok, swapped_eq _ 0 {} _ fun _ _ => Std.HashMap.getD_empty,
      show ∀ f n, pushAll (F := ℕ) f n 0 #[] = (Array.range n).map f from fun _ _ => by simp [← Array.toList_inj, pushAll_eq]]
    split
    · rename_i n t cell h; obtain ⟨i, hi, j, -, rfl⟩ := In.two h
      have e k (hk : k < i + 1) : ((Array.range (t - 1 + 1)).map fun i => c.num (0 + i) % (n - i * cell)).getD k 0 % (n - k * cell) = c.num k % (n - k * cell) := by simp [show k < t - 1 + 1 by omega]
      simp only [List.headD_cons, Array.getD_eq_getD_getElem? (i := i), Array.getElem?_map, Array.getElem?_range, Nat.lt_succ_of_le hi, if_true, Option.map_some, Option.getD_some]
      exact if_congr (by unfold cellPlace; rw [cellList_congr _ e, e i i.lt_succ_self]) rfl rfl
    · rfl
  · simp only [seen, Rep.val, Made.val, clip, Made.shape, inB_iff, apply_ite Word.toZ, toZ0, toZ1, c.rems_ok, wireOf]
    split
    · rename_i h; obtain ⟨i, hi, j, -, rfl⟩ := In.two h; simp [Nat.lt_succ_of_le hi, Nat.lt_succ_of_le (Nat.div_le_div_right hi)]
    · rfl
  · rename_i n m packed
    simp only [seen, Rep.val, Made.val, clip, Made.shape, byteTiles_f, byteMat, hotMat, apply_ite Word.toZ, toZ0, toZ1, ← byteIn_eq c 0 ((digitBytes packed (n - 1 + 1) + 31) / 32)]
    by_cases g : In l [n - 1, m - 1]
    · obtain ⟨i, hi, j, hj, rfl⟩ := In.two g
      have e b (h : b < digitBytes packed (n - 1 + 1)) (s) : byteIn c 0 ((digitBytes packed (n - 1 + 1) + 31) / 32) s b = byte s b := if_pos (by omega)
      simp only [g, List.length_cons, List.length_nil, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Nat.lt_succ_of_le hi, Nat.lt_succ_of_le hj, if_true, true_and, digitAt]
      cases packed <;> simp only [digitBytes, if_true, Bool.false_eq_true, if_false] at e ⊢
      · rw [e _ (by omega)]
      · split
        · rw [e _ (by omega)]
        · rw [e _ (by omega), e _ (by omega), e _ (by omega)]
    · rw [if_neg g]; split; swap; rfl
      obtain ⟨k, j, rfl⟩ := List.length_eq_two.1 ‹_›
      exact if_neg fun c => g (by simp at c ⊢; omega)
  iterate 2
    simp only [seen, Rep.val, Made.val, clip, Made.shape, inB_iff, apply_ite Word.toZ, toZ0, c.coins_ok]
    refine if_ctx_congr .rfl (fun g => ?_) fun _ => rfl
    obtain _ | @⟨i, _, _, _, hi, _ | _⟩ := g
    simp [flat, volume, Nat.lt_succ_of_le hi, toZ_mul, toZ_ofNat, coinW_eq, sq]
  · simp only [seen, Rep.val, Made.val, clip, Made.shape, inB_iff, apply_ite Word.toZ, toZ0, c.coins_ok]
    refine if_ctx_congr .rfl (fun g => ?_) fun _ => rfl
    obtain _ | @⟨i, _, _, _, hi, _ | _⟩ := g
    simp [flat, volume, Nat.lt_succ_of_le hi, apply_ite Word.toZ, toZ_mul, toZ_ofNat, coinW_eq, sq, farPoint]
  · rename_i n
    refine congrFun (tab_seen fun l g => ?_) l
    obtain ⟨i, hi, j, hj, rfl⟩ := In.two g
    have := chunk_at (f := fun i => littleEndian 32 (c.num i)) (fun _ => littleEndian_length ..) [] (List.range' 0 (n - 1 + 1)) i (a := i) (by rw [List.getElem?_range' (by omega)]; simp)
    rw [List.append_nil, ← c.ok] at this
    have e := congrArg HashCore.ofLE this
    rw [Quick.Run.ofLE_take, littleEndian_eq, Quick.Run.ofLE_le] at e
    rw [pushAll_get _ ((flat_lt g).trans_eq (by simp [volume])), show flat _ [i, j] = (extTop + 1) * i + j by simp [flat, volume, mul_comm], (div_add (Nat.lt_succ_of_le hj)).1, (div_add (Nat.lt_succ_of_le hj)).2, Word.toZ, low_val, cast_mod]
    simp only [apply_ite UInt64.toNat, UInt64.toNat_add, UInt64.toNat_mod, Quick.Run.rd8_add, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, extWord, extTop] at hj ⊢
    congr 1; interval_cases j <;> simp at e ⊢ <;> omega
  · refine congrFun (tab_seen fun l hl => ?_) l
    obtain _ | @⟨i, n, _, _, hi, _ | _⟩ := hl
    rw [show flat _ [i] = i by simp [flat, volume], pushAll_get _ (Nat.lt_succ_of_le hi)]; split; swap; · exact toZ_ofNat _
    have j : (2 * i.toUInt64).toNat = 2 * i := by simp; omega
    have word (o) (ho : o < 2) : bytes (c.bytes 0 _) 8 (16 * (2 * i) + 8 * o) = c.num i / 2 ^ (64 * o) % 2 ^ 64 := Nat.eq_of_testBit_eq fun p => by
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      by_cases g : p < 64
      · rw [Word.bytes_bit _ _ _ _ g, bytes_bit c _ (show _ < 256 * (_ + 1) from Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hi)))]; simp only [g, decide_true, Bool.true_and]; congr 2 <;> omega
      · rw [Nat.testBit_lt_two_pow ((bytes_lt ..).trans_le (Nat.pow_le_pow_right (n := 2) (i := 64) (by omega) (by omega)))]; simp [g]
    refine congrArg Nat.cast ?_
    rw [val_add, low_val, low_val, UInt64.toNat_and, lo_n, hi_n, j, show bytes _ 8 (16 * _) = _ from word 0 (by omega), show bytes _ 8 (_ + 8) = _ from word 1 (by omega), show (0x1FFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 61 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [lateCoin, List.headD_cons, UInt64.reduceToNat, mul_zero, mul_one, pow_zero, Nat.div_one, add_zero]
    rw [Nat.mod_mod_of_dvd _ (show 2 ^ 61 ∣ 2 ^ 64 by decide), ← Nat.mod_mul, ← pow_add]; omega
  · rw [tab_seen fun l hl => by rw [pushAll_get _ (flat_lt hl), toZ_ofZ, unflat_flat hl], Made.val, clip_clip]
    cases m <;> first | rfl | exact (h _ _ _ rfl).elim
attribute [local irreducible] Kinds.rep in
theorem makes (kinds : Kinds) {G : Ground p128} (e : G.gen = kinds.gen p128) : Makes G (maker kinds) := fun c all => by
  unfold maker; split
  · simp_all
  rw [List.map_map]
  refine List.map_congr_left fun q _ => Prod.ext rfl ?_
  dsimp only [comp]; split <;> rename_i h
  · rw [h, e]; exact funext fun l => Kinds.rep_val _ _ (funext₂ fun _ _ => Quick.Run.L_inj ((Drawn.ok ..).trans (L_toByteArray _).symm)) ..
  · rw [soon_get]; exact made_seen _ _ h
theorem bytes_seen (shape bytes) : seen (bytesRep shape bytes).get = readLeaf shape bytes := (read_seen ..).trans (by rw [L_toByteArray])
theorem graph {β : Type} (f : ℕ → β) (m : Std.HashMap ℕ β) (l : List ℕ) (i d) : (mapOf (l.map fun i => (i, f i)) m).getD i d = if i ∈ l then f i else m.getD i d := by
  rw [inserted]; split <;> rename_i h
  · rw [lookup_graph f h]; rfl
  · rw [List.lookup_eq_none_iff.2 (by simpa using fun a ha (e : i = a) => h (e ▸ ha))]; rfl
theorem lookup_filter {β : Type} {f : ℕ → Bool} {i} (h : f i) : ∀ l : List (ℕ × β), (l.filter (f ·.1)).lookup i = l.lookup i
  | [] => rfl
  | (b, q) :: l => by have := lookup_filter h l; by_cases g : i = b <;> cases g' : f b <;> simp_all [List.lookup_cons, beq_false_of_ne]
/-- The data beside the leaves of the string. -/
def fed (G : Ground p128) (I : Index) : Leaves Z → Leaves Z := make G (fun l => (strands I.labels l).num) I.made
theorem start_core {kinds} (G : Ground p128) (pt : G.pt = point) (gen : G.gen = Kinds.gen kinds p128) (I need) (part : KL.Part) (D : Data) (rows z ans) :
    Agree need (start kinds I need part D rows z ans) (fun i => if i = dom then domLeaf G else if i = givenAns then readLeaf [1, rows - 1] ans else if i = givenZ then readLeaf [1] z else
      if i ∈ part.book.base then fed G I (D.leaves part) i else 0) 0 := by
  refine ⟨fun i hi => ?_, fun k _ => funext fun j => by simp [Held.ρ, Held.coin, noCoin, start, Held.set, toZ0]⟩
  simp only [start, set_σ, bytes_seen, update_apply]
  refine if_congr .rfl (funext (domain_val _ pt)) (if_congr .rfl rfl (if_congr .rfl rfl ?_))
  simp only [Held.σ, Held.task, graph, List.mem_filter, show need.ids.contains i from hi, and_true]; split
  · have := congrArg (List.lookup i) (makes kinds gen (strands I.labels) (I.made.filter (need.ids.contains ·.1)))
    rw [lookup_map fun t : Task _ => seen t.get, lookup_map fun q : ℕ × Made => q.2.val G.gen (strands I.labels q.1).num, lookup_filter (f := need.ids.contains) hi] at this
    rw [fed, make]
    cases g : I.made.lookup i <;> rw [g] at this
    · rw [Option.map_eq_none_iff.1 this]; rfl
    · obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 this
      rw [h1]; exact h2
  · exact funext fun _ => by simp [seen, nothing, Rep.val, toZ0]
theorem start_ok {kinds} (S : System p128) (pt : S.pt = point) (gen : S.gen = Kinds.gen kinds p128) (I need) (D : Data) (z ans) :
    Agree need (start kinds I need S.batch D S.rows z ans) (S.seen true (fed S.toGround I (D.leaves S.batch)) (readLeaf [1] z) (readLeaf [1, S.rows - 1] ans)) 0 := start_core S.toGround pt gen I need S.batch D S.rows z ans
theorem pointed_ok {kinds} (S : System p128) (pt : S.pt = point) (gen : S.gen = Kinds.gen kinds p128) (I need) {h : Half} (e : h.part = S.once) (e' : h.bound = S.bound) (z ans) :
    Agree need (h.pointed (start kinds I need S.once h.data S.rows z ans)) (S.seen false (fed S.toGround I (h.data.leaves S.once)) (readLeaf [1] z) (readLeaf [1, S.rows - 1] ans)) 0 := by
  have k := start_core S.toGround pt gen I need S.once h.data S.rows z ans
  generalize start kinds I need S.once h.data S.rows z ans = s at k ⊢
  unfold Half.pointed; rw [e, e']; split <;> rename_i c <;> refine ⟨fun i hi => ?_, k.2⟩
  · rw [set_σ, bytes_seen, update_apply]; split <;> rename_i u
    · subst u; exact ((if_neg c.1).trans ((S.beyond_eq ..).trans (if_pos ⟨rfl, c.2⟩))).symm
    · rw [k.1 i hi]; simp only [System.seen, System.beyond_eq, u, false_and, if_false]; rfl
  · rw [k.1 i hi]; refine ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun _ => ite_congr rfl (fun _ => rfl) fun a => ?_
    exact ((S.beyond_eq ..).trans (if_neg fun ⟨x, y⟩ => c ⟨x ▸ a, y⟩)).symm
theorem getD_list (l : List ℕ) (j) : l.toArray.getD j 0 = l.getD j 0 := by simp
def Fits (T : Papers) (S : System p128) (I : Index) (h : Half) : Prop := S.pt = point ∧ S.gen = T.kinds.gen p128 ∧ h.part = S.once ∧ h.rows = S.rows ∧ (∀ l, (h.tries l).at = S.tie l) ∧ fed S.toGround I (h.data.leaves S.once) = S.onceData ∧ h.bound = S.bound
theorem tied_eq {S : System p128} {I h string} (e : Fits T S I h) {l A} (a : ∀ b, S.aheadTie l b = .ok (pick A b)) (log o) : S.scheme.rounds S.schemeLayout l string o = (tied T log I h l A o).rounds := by
  obtain ⟨pt, gen, e⟩ := e
  simp only [tied, Q.rounds, List.map_map, comp_def, L_toByteArray, List.map_id', e.1, e.2.1, e.2.2.1]
  refine congrArg _ (funext fun found => ?_)
  have := (Programs.aheadTie_ok (a (Iop.isSecond o))).2
  rw [this.ops, this.works]
  refine Eq.trans ?_ (rounds_eq (makes _ gen) (out' := fun σ _ => S.index (S.tie l (Iop.isSecond o)) σ) _ _ _ (fun s σ ρ g => ?_) _ _ _ _ _ 0 (pointed_ok S pt gen I _ e.1 e.2.2.2.2 ..)).symm
  · have (x : Bytes) : readLeaf [1] x = samplePoints p128 x := clip_congr fun l hl => by rcases hl with _ | ⟨_, _ | _⟩; simp [flat]
    simp only [Act.layout, this, getD_list, e.2.2.2.1]; cases l <;> rfl
  · rw [g.1 _ (by simp [add_ids]), g.1 _ (by simp [add_ids])]; rfl
theorem once_eq {S : System p128} {I h string} (e : Fits T S I h) {A} (a : ∀ b, S.aheadTie false b = .ok (pick A b)) (log o) : (S.scheme.dress S.schemeLayout).rounds string o = (once T log I h A o).rounds := by
  rw [once, apply_ite Q.rounds]; exact if_congr .rfl (tied_eq e a log o) rfl
theorem fed_eq (S : Guarded p128) (rule) : fed S.toGround S.index = S.feed ((drawString S.index.pieces).evaluate (hashBy rule)) := congrArg (make _ · _) (strands_eq rule _)
theorem fits {inp} : Fits T (T.reading M inp).toSystem {} T.model ∧ Fits T (T.reading M inp).model {} T.model ∧ (T.index = {} → Fits T (T.reading M inp).safe T.index T.guard) ∧
    ∀ rule, Fits T ((T.reading M inp).at ((drawString T.index.pieces).evaluate (hashBy rule))).safe T.index T.guard := by
  refine ⟨?_, ?_, fun e => ?_, fun rule => ?_⟩ <;> refine ⟨rfl, rfl, rfl, rfl, fun l => by cases l <;> rfl, ?_⟩
  exacts [⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨by rw [e]; rfl, rfl⟩, ⟨congrFun (fed_eq (T.reading M inp) rule) _, rfl⟩]
theorem mapped_eq {α β : Type} (f : α → β) (cfg G) (out : Leaves Z → Coins Z → α) (works tree ms z σ ρ i j k) :
    mapped f ((verifier cfg G out ms z σ ρ).dress (layout works tree) i j k) = (verifier cfg G (fun σ ρ => f (out σ ρ)) ms z σ ρ).dress (layout works tree) i j k := by
  induction ms generalizing z σ ρ i j k with
  | nil => simp only [verifier]; split <;> rfl
  | cons m ms ih =>
    rw [verifier, verifier]
    cases step cfg z m with
    | none => rfl
    | some z' => cases m <;> simp only [Iop.Verifier.dress, apply_ite (mapped f), mapped, ih, show ∀ j, (layout works tree).cells j = some .place from fun _ => rfl, Option.elim_some]
theorem passes_eq {cs s σ ρ} (a : Agree (Need.all {} (bodies cs)) s σ ρ) (log masks rep) {cfg : Config} (own : cfg.own = mask :: T.own) {mine} (e : ∀ i, seen (rep i) = mine i) :
    passes T log (bodies cs) s masks rep = cs.all (·.check (withOwn cfg σ (update mine mask (readLeaf T.maskShape masks))) ρ) := by
  refine here_ok log fun c hc => ⟨fun i hi => ?_, (a.all.1 c hc).2⟩
  simp only [owning, set_σ, bytes_seen, withOwn, own, update_apply, List.mem_cons, ← (a.all.1 c hc).1 i hi]
  by_cases g : i = mask <;> simp only [g, if_true, if_false, true_or, false_or, Held.σ, Held.task, graph]
  split; exacts [e i, rfl]
theorem firstPass_eq (log mine s masks rep) : firstPass T log mine s masks rep = (List.range T.verdicts).find? fun v => passes T log mine s masks fun i => if i = T.told then .fn fun _ => ofNat v else rep i := by
  unfold firstPass; split; swap; rfl
  rename_i g
  refine congrArg (List.find? · _) (funext fun v => ?_)
  have (h : Held) (q x) : (match h.slope T.told q with | some s => decide (x * s.1 + s.2 = 0) | none => h.tries T.told (.fn fun _ => x) q) = h.tries T.told (.fn fun _ => x) q := by split; exacts [(slope_eq ‹_› x).symm, rfl]
  simp only [List.all_map, comp_def, passes, Held.checkHere, say_eq]
  refine congrArg _ (funext fun b => (this ..).trans ((tries_eq ..).trans (congrArg (holdsW · _) (congrArg₂ Run.View.mk (funext fun i => ?_) rfl))))
  simp only [owning, Held.task, Held.set, Std.HashMap.getD_insert, graph, beq_iff_eq]
  by_cases a : T.told = i
  · subst a; simp [g, g.2.symm]
  · simp [a, Ne.symm a]
/-- The tests of an outcome, on the claims that the run leaves. -/
def meant (S : Guarded p128) (mode : S.Mode) (cs : Bool → List Claim) (o : System.Outcome p128) : Tests ℕ :=
  let pass (mine masks) := ((cs o.1).filter (!·.shared S.config)).all (·.check (withOwn S.config o.2.1 (update mine mask (readLeaf S.maskShape masks))) o.2.2)
  ⟨fun slot masks prompt output => S.wellFormed prompt output ∧ (S.input mode slot prompt output).any (pass · masks), fun slot masks => (List.range S.verdicts).find? fun v => pass (S.reading mode slot v) masks⟩
variable {inp} (hin : inp = T.terms.packedInputs (F := Z) T.spans T.room T.own)
include hin in
theorem tests_eq {cs : Bool → List Claim} {b s σ ρ} (log) (a : Agree (Need.all {} (bodies ((cs b).filter (!·.shared ((T.programs T.model).cfg true))))) s σ ρ) :
    tests T log (bodies ((cs b).filter (!·.shared ((T.programs T.model).cfg true)))) s = meant (T.reading M inp) () cs (b, σ, ρ) := by
  replace a := a.just
  refine congrArg₂ Tests.mk (funext₂ fun slot masks => funext₂ fun prompt output => ?_) (funext₂ fun slot masks => (firstPass_eq ..).trans (congrArg (List.find? · _) (funext fun v => passes_eq a log _ _ rfl fun i => ?_)))
  · dsimp only
    rw [passes_eq a log _ _ (cfg := (T.reading M inp).config) rfl (mine := T.terms.leaves T.own ((request prompt output).ownIn T.terms T.spans T.room slot)) fun i => ?_]
    · by_cases v : (request prompt output).Valid T.terms <;> simp [System.wellFormed, System.input, Papers.reading, hin, Terms.packedInputs, v] <;> rfl
    · funext l; split <;> rename_i k
      · simp only [Terms.leaves, show T.terms.keys.getD _ _ = _ from k, seen, Word.noise, down, rightMat, Rep.val, Request.ownIn, Request.ownAt, apply_ite Word.toZ, toZ_int, toZ0]
        cases l with
        | nil => simp
        | cons t l => cases l <;> simp [Request.own]
      · split; · rename_i k; simp [Terms.leaves, show T.terms.keys.getD _ _ = _ from k, seen, Rep.val, Request.ownIn, Request.ownAt, Request.own, apply_ite Word.toZ, toZ0, toZ1, -List.getD_eq_getElem?_getD]
        split; · exact toZ_int _
        rw [Request.ownFrom_eq]; exact (toZ_int _).trans (congrArg _ (if_neg fun h => ‹¬ _ = "G"› h.1).symm)
  · funext l
    simp only [Guarded.reading, update_apply, apply_ite seen, ite_apply]
    refine if_congr .rfl (toZ_ofNat _) ?_
    split <;> rename_i k
    · simp [seen, Rep.val, apply_ite Word.toZ, toZ0, toZ1, Papers.reading, Terms.unveil, Terms.leaves, unveilOwn, show T.terms.keys.getD _ _ = _ from k, -List.getD_eq_getElem?_getD]
    · simp [seen, Rep.val, toZ0, Papers.reading, Terms.unveil, Terms.leaves, unveilOwn, show T.terms.keys.getD _ _ ≠ _ from k, -List.getD_eq_getElem?_getD]
include hin in
theorem online_eq {log A cfg z index index' σ} {last : Bool → State} {dues : Bool → _} (o) (a : ∀ b, (pick A b).Of cfg (T.moves.at b) z (last b) (dues b))
    (s : ∀ need, let s := start T.kinds T.index need T.part T.data T.model.rows index (index.drop 32)
      Agree need (if safe then (s.set guardZ (bytesRep [1] index')).set guardAns (bytesRep [1, T.guard.rows - 1] (index'.drop 32)) else s) σ 0) : let b := Iop.isSecond o
    (online T safe log A o index index').rounds = mapped (meant (T.reading M inp) () fun b => (last b).checks) ((verifier cfg (T.reading M inp).toGround (fun σ ρ => (b, σ, ρ)) (T.moves.at b) z σ 0).dress
      ⟨fun i => treeOf ((cardsAt T.cards b).getD i 0), fun j => ((tosses cfg (T.moves.at b) z).map (·.1)).getD j 0, fun _ => some .place, fun _ => false⟩ 0 0 0) := by
  simp only [online, (a _).ops, (a _).works, (a _).checks, ← getD_list (List.map _ _)]
  rw [← layout, mapped_eq]
  exact rounds_eq (G := (T.reading M inp).toGround) (makes T.kinds rfl) _ _ _ (fun _ _ _ => tests_eq hin (cs := fun b => (last b).checks) log) _ _ _ _ _ 0 (s _)
theorem both_fed {data} (e : fed (T.reading M inp).toGround T.index (T.data.leaves T.part) = data) (d d' need) : Agree need (((start T.kinds T.index need T.part T.data T.model.rows d (d.drop 32)).set guardZ (bytesRep [1] d')).set guardAns
    (bytesRep [1, T.guard.rows - 1] (d'.drop 32))) (Guarded.seenBoth { T.reading M inp with batchData _ := data } () d d') 0 := by
  have := start_ok (T.reading M inp).toSystem rfl rfl T.index need T.data d (d.drop 32)
  have put {h : Held} {σ : Leaves Z} (a : Agree need h σ 0) (id t) : Agree need (h.set id t) (update σ id (seen t.get)) 0 := ⟨fun i hi => by simp only [set_σ, update_apply, a.1 i hi], a.2⟩
  refine (congrArg (Agree need _ · 0) (funext fun i => ?_)).mp (put (put this ..) ..)
  subst e; simp only [bytes_seen, update_apply]; rfl
theorem both_ok' (bare : T.index = {}) (d d' need) : Agree need (((start T.kinds T.index need T.part T.data T.model.rows d (d.drop 32)).set guardZ (bytesRep [1] d')).set guardAns
    (bytesRep [1, T.guard.rows - 1] (d'.drop 32))) ((T.reading M inp).seenBoth () d d') 0 := both_fed (by rw [bare]; rfl) ..
theorem verify_of {W S V : Type} {P Q : Protocol W S V} (h : P = Q) {c prompt output f g} (e : P.files f = Q.files g) : P.verify c prompt output f = Q.verify c prompt output g := by
  subst h; simp only [Protocol.verify, e]
def Shared.files (f : Shared) (c' : Commitment) (client : ByteArray) : ProofFiles := ⟨L f.weights, L f.names, L f.batch, L client, c', L f.guardWeights, L f.guardNames⟩
section
variable (U : ServiceTypes) (proof : U.Package → ProofFiles) (S : Guarded p128) (mode : S.Mode)
noncomputable abbrev plain (S : System p128) (mode) := (Iop.Family.at (T := S.types U proof) S.family mode).laidOut (Iop.FamilyLayout.at (T := S.types U proof) S.family S.layout mode)
noncomputable abbrev bitChecked := (Iop.Family.at (T := S.kinds U proof) S.bitChecked mode).laidOut (Iop.FamilyLayout.at (T := S.kinds U proof) S.bitChecked S.laid mode)
theorem plain_shape (c prompt output g) : (plain U proof S.toSystem mode).verify c prompt output g =
    (shaped (S := Unit) _ (S.scheme.dress S.schemeLayout).salted none (S.describe mode) S.slots (16 * volume S.maskShape) 0 (fun _ o d _ => let b := Iop.isSecond o
      (verifier (S.cfg true) S.toGround (fun σ ρ => (b, σ, ρ)) (S.online b) (S.start true) (S.seenBatch mode d) 0).dress (S.toSystem.batchLayout b) 0 0 0)
      (meant S mode fun b => (S.last true (S.online b)).checks)).verify c prompt output g := rfl
theorem safe_shape : bitChecked U proof S mode = shaped _ (S.model.scheme.dress S.model.schemeLayout).salted (some (S.guardScheme.dress S.guardLayout).salted) (S.describe mode) S.slots
    (16 * volume S.maskShape) (16 * volume S.maskShape) (fun _ o d d' => let b := Iop.isSecond o; (S.proofBatch mode b d d').dress (S.batchLayout b) 0 0 0) (meant S mode fun b => (S.final b).checks) := rfl
variable {h : Half} {q} {string : List Bytes} (rule c w n)
theorem model_link (S : System p128) (e : h.code = S.code ∧ h.rows = S.rows ∧ h.frame = S.frame ∧ h.longer = S.longer ∧ h.bound = S.bound) (g : ∀ o, (S.scheme.dress S.schemeLayout).rounds string o = (q o).rounds) :
    Check.at (hashBy rule) ((S.scheme.dress S.schemeLayout).salted.check string c (L w) (L n) none) = link (blake rule) (Hash.drawn rule) (h.committed false) q c w n :=
  (link_eq (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.scheme.dress S.schemeLayout).salted g c w n).trans (by simp only [Half.committed, e]; rfl)
theorem guard_link (e : h.code = S.safe.code ∧ h.rows = S.safe.rows ∧ h.frame = S.safe.frame ∧ h.longer = S.safe.longer ∧ h.bound = S.safe.bound) (g : ∀ o, (S.safe.scheme.dress S.safe.schemeLayout).rounds string o = (q o).rounds) :
    Check.at (hashBy rule) ((S.guardScheme.dress S.guardLayout).salted.check string c (L w) (L n) none) = link (blake rule) (Hash.drawn rule) (h.committed true) q c w n :=
  (link_eq (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.guardScheme.dress S.guardLayout).salted g c w n).trans (by simp only [Half.committed, e]; rfl)
end
variable (log rule : Bool) (c c' : Commitment) (f : Shared) (U : ServiceTypes) (proof : U.Package → ProofFiles)
include hin in
theorem plain_eq (h : ready T false round total = some R) (all : List Client) : clients T rule (checked T false log rule R c c' f) all =
    all.map fun x => ((plain U proof (T.reading M inp).toSystem ()).verify c x.1 x.2.1 (f.files c' x.2.2)).evaluate (hashBy rule) := by
  obtain ⟨-, -, a, b⟩ := ready_plain (M := M) h
  refine List.map_map.trans (List.map_congr_left fun x _ => Eq.symm ((congrArg _ (plain_shape U proof (T.reading M inp) () ..)).trans (receipt_eq (blake_eq rule) ?_ rfl)))
  refine batch_eq (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (fun o _ _ => ?_) rfl rfl
    (model_link rule c _ _ (T.reading M inp).toSystem ⟨rfl, rfl, rfl, rfl, rfl⟩ (once_eq fits.1 (a false) log)) rfl
  exact online_eq hin o (fun s => (Programs.aheadBatch_ok (b s)).2) fun need => by rw [(ready_bare h).1]; exact start_ok (T.reading M inp).toSystem rfl rfl {} need ..
include hin in
theorem safe_eq (h : ready T true round total = some R) (all : List Client) (evidence x) : let P := bitChecked U proof (T.reading M inp) (); let found := checked T true log rule R c c' f
    clients T rule found all = all.map (fun x => (P.verify c x.1 x.2.1 (f.files c' x.2.2)).evaluate (hashBy rule)) ∧
    readings T rule found evidence = Check.at (hashBy rule) (P.bitCheck (c, c') (f.files c' x) (evidence.map L)) := by
  obtain ⟨-, -, a, b⟩ := ready_safe (M := M) h
  refine ⟨List.map_map.trans <| List.map_congr_left fun x _ => ((congrArg _ (verify_of (safe_shape U proof (T.reading M inp) ()) rfl)).trans (receipt_eq (blake_eq rule) ?_ rfl)).symm, ?_⟩
  on_goal 2 => rw [safe_shape]; refine (reports_eq (blake_eq rule) ?_ _).symm
  all_goals
    refine batch_eq (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (fun o d d' => ?_) rfl rfl
      (model_link rule c _ _ (T.reading M inp).model ⟨rfl, rfl, rfl, rfl, rfl⟩ (once_eq fits.2.1 (a false false) log))
      (guard_link (T.reading M inp) rule c' _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩ (once_eq (fits.2.2.1 (ready_bare h).1) (a true false) log))
    exact online_eq hin o (fun s => (Pair.ahead_ok (b s)).1) (both_ok' (ready_bare h).1 _ _)
theorem tied_light (I) (h : Half) : tied T.thin log I h.light = tied T log I h := by
  funext l A o; obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> unfold tied <;> cases Iop.isSecond o <;> cases l <;> rfl
theorem once_light (I) (h : Half) : once T.thin log I h.light = once T log I h := by funext A o; rw [once, once, tied_light]
theorem light_eq : checked T.thin safe log rule R c c' f = checked T safe log rule R c c' f := by
  simp only [checked, ← once_light (T := T)]; rfl
theorem linked_light (later) : checkedLinked T.thin log rule R c c' f later = checkedLinked T log rule R c c' f later := by
  simp only [checkedLinked, ← once_light (T := T), ← tied_light (T := T)]; rfl
include hin in
theorem linked_eq (h : ready T true round total = some R) (later : Option ByteArray × Option ByteArray) : let S := T.reading M inp
    let P := Iop.Family.linked (T := S.kinds U proof) S.bitChecked S.laid (); let found := checkedLinked T log rule R c c' f later; let later := (later.1.map L, later.2.map L)
    (∀ x : Client, Check.at (hashBy rule) (P.check false c x.1 x.2.1 (f.files c' x.2.2, later)) = found.bind fun q => receipt (blake rule) T.slots (16 * volume T.maskShape) q x.1 x.2.1 x.2.2) ∧
    ∀ evidence x, Check.at (hashBy rule) (P.bitCheckLinked P.links (c, c') (f.files c' x) later (List.map L evidence)) = readings T rule found evidence := by
  obtain ⟨-, -, a, b⟩ := ready_safe (M := M) h
  intro S
  have m := (File.linked_eq (s := []) (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.model.scheme.dress S.model.schemeLayout).salted ⟨"link", S.model.scheme.rounds S.model.schemeLayout true⟩
    (once_eq fits.2.1 (a false false) log) (tied_eq fits.2.1 (a false true) log) c f.weights later.1 f.names).trans (show _ = File.linked _ _ (T.model.committed false) _ _ _ _ _ _ _ from rfl)
  have g := (File.linked_eq (s := []) (C := Hash.drawn rule) (blake_eq rule) (coin_eq rule) (S.guardScheme.dress S.guardLayout).salted ⟨"link2", S.guardScheme.rounds S.guardLayout true⟩
    (once_eq (fits.2.2.1 (ready_bare h).1) (a true false) log) (tied_eq (fits.2.2.1 (ready_bare h).1) (a true true) log) c' f.guardWeights later.2 f.guardNames).trans (show _ = File.linked _ _ (T.guard.committed true) _ _ _ _ _ _ _ from rfl)
  have e (o d d') := online_eq (M := M) hin (safe := true) (log := log) (index := d) (index' := d') o (fun s => (Pair.ahead_ok (b s)).1) (both_ok' (M := M) (inp := inp) (ready_bare h).1 d d')
  let r (_ : List Bytes) (o d d') := let b := Iop.isSecond o; (S.proofBatch () b d d').dress (S.batchLayout b) 0 0 0
  exact ⟨fun x => receipt_linked (pieces := []) (rounds := r) (cs := (c, c')) (later := (later.1.map L, later.2.map L)) (g := f.files c' x.2.2) (blake_eq rule) (coin_eq rule) e rfl rfl m g rfl rfl,
    fun evidence x => reports_linked (pieces := []) (rounds := r) (cs := (c, c')) (later := (later.1.map L, later.2.map L)) (g := f.files c' x) (masks := 16 * volume T.maskShape) (blake_eq rule) (coin_eq rule) e rfl rfl m g evidence⟩
theorem one_span : T.terms.inputs (F := Z) T.own = T.terms.packedInputs 1 #[] T.own := funext₂ fun _ _ => (Terms.packed_one ..).symm
end KL.Klv
