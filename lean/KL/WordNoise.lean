-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/WordNoise.lean: a client's noise on words. -/
import KL.WordOk
import KL.RequestFast
namespace KL.Word
open KL.Run HashCore HashCore.F128 Finset KL.Ends

@[inline] def small (x : UInt64) : W := ⟨x, 0, by have := x.toNat_lt; simp; omega⟩
def running (w : @& Array W) : (n i : ℕ) → W → Array W → Array W
  | 0, _, s, acc => acc.push s
  | n + 1, i, s, acc => running w n (i + 1) (s + w.getD i 0) (acc.push s)
section
open Quick.Nz Quick.Nets
def ofWide (x : HashCore.F) : W := small x.w0 + small 18014398509481984 * (small x.w1 + small 18014398509481984 * small x.w2)
@[inline] def block (f : ℕ → ℕ → UInt64) : Blk := ⟨
  f 0 0, f 1 0, f 2 0, f 3 0, f 4 0, f 5 0, f 6 0, f 7 0, f 8 0, f 9 0, f 10 0, f 11 0, f 12 0, f 13 0, f 14 0, f 15 0,
  f 0 1, f 1 1, f 2 1, f 3 1, f 4 1, f 5 1, f 6 1, f 7 1, f 8 1, f 9 1, f 10 1, f 11 1, f 12 1, f 13 1, f 14 1, f 15 1,
  f 0 2, f 1 2, f 2 2, f 3 2, f 4 2, f 5 2, f 6 2, f 7 2, f 8 2, f 9 2, f 10 2, f 11 2, f 12 2, f 13 2, f 14 2, f 15 2,
  f 0 3, f 1 3, f 2 3, f 3 3, f 4 3, f 5 3, f 6 3, f 7 3, f 8 3, f 9 3, f 10 3, f 11 3, f 12 3, f 13 3, f 14 3, f 15 3,
  f 0 4, f 1 4, f 2 4, f 3 4, f 4 4, f 5 4, f 6 4, f 7 4, f 8 4, f 9 4, f 10 4, f 11 4, f 12 4, f 13 4, f 14 4, f 15 4⟩
@[inline] def limbOf (x : W) (l : ℕ) : UInt64 := if l = 0 then x.lo % 4294967296 else if l = 1 then x.lo / 4294967296 else if l = 2 then x.hi % 4294967296 else if l = 3 then x.hi / 4294967296 else 0
/-- The weights of run q of 512 words, for a field that holds a run's sum as a whole number. -/
def run (w : Array W) (n q : ℕ) : List Bl := (List.range' 0 (4 * min 8 (n / 64 - 8 * q))).map fun i => blOf (block fun j => limbOf (w.getD (512 * q + (16 * i + j)) 0))
theorem run_eq (w n q) : run w n q = (List.range' 0 (4 * min 8 (n / 64 - 8 * q))).map fun i => blOf (blkOf (Array.ofFn (n := 512) fun j => .ofNat (w.getD (512 * q + j) 0).val) (16 * i)) := by
  have a (x : W) (l) (h : l < 5) : limbOf x l = limb (.ofNat x.val) l := by
    have := x.lo.toNat_lt; have := x.hi.toNat_lt
    rw [limb, HashCore.F.val_ofNat, Nat.mod_eq_of_lt (x.val_lt.trans (by rw [HashCore.F.p_lit]; decide)), ← UInt64.toNat_inj]; interval_cases l <;> simp [limbOf, W.val] <;> omega
  refine List.map_congr_left fun i m => congrArg _ ?_
  have b (j) (h : j < 16) : (Array.ofFn (n := 512) fun j => HashCore.F.ofNat (w.getD (512 * q + j) 0).val)[16 * i + j]! = .ofNat (w.getD (512 * q + (16 * i + j)) 0).val := by
    simp [show 16 * i + j < 512 by simp at m; omega]
  simp (disch := decide) only [block, blkOf, a, b]
def part (T : @& Tb) (K : @& Key) (t q : ℕ) (L : @& List Bl) : W := let a := Quick.Nz.lo t.toUInt64; ofWide (goH T K.m0 K.m1 K.m2 K.m3 a L (32 * q).toUInt64 (ix0 a) (sm0 a)).s.val
/-- The sums of noise times weight over n words, for the judged rows. A task has 32 rows and takes each run once; 32 tasks start when one of their rows is first read. -/
def dots (r : Request) (table : Option Tb) (w : Array W) (n : ℕ) : Vec W := let rest (m t : ℕ) : W := sumFrom (fun v => small (r.noise t v).toUInt64 * w.getD v 0) (n - m) m 0
  match table with
  | none => .of (rest 0)
  | some T => let K := keyOf r.seed; let runs := (List.range (n / 512 + 1)).map fun q => (q, run w n q); let o := r.promptLength - 1; let count := r.length - 1 - o
    let all := Array.ofFn (n := count / 1024 + 1) fun g => Thunk.mk fun _ => Array.ofFn (n := 32) fun c => Task.spawn (prio := .max) fun _ =>
      runs.foldl (fun (a : Array W) q => a.mapIdx fun i x => x + part T K (o + 32 * (32 * g + c) + i) q.1 q.2) (.replicate (min 32 (count - 32 * (32 * g + c))) 0)
    .of fun t => ((all.getD ((t - o) / 1024) (.pure #[])).get.getD ((t - o) / 32 % 32) (.pure #[])).get.getD ((t - o) % 32) 0 + rest (n / 64 * 64) t
end
def leads (r : Request) (a : Array ℕ) (dot : Vec W) (sums : Array W) (n t : ℕ) : W :=
  if r.promptLength - 1 ≤ t ∧ t < a.size - 1 then let next := a.getD (t + 1) 0; dot.get t - ofNat (r.noise t next) * sums.getD n 0 + sums.getD (min n next) 0 else 0
theorem running_eq (w : Array W) : ∀ n i acc, running w n i (∑ j ∈ range i, w.getD j 0) acc = pushAll (fun k => ∑ j ∈ range k, w.getD j 0) (n + 1) i acc
  | 0, _, _ => rfl
  | n + 1, i, _ => by rw [running, ← sum_range_succ fun j => w.getD j 0, running_eq w n]; rfl
theorem small_eq {x : ℕ} (h : x < 2 ^ 62) : small x.toUInt64 = (x : W) := W.ext (by
  rw [show ((x : W)).val = _ from val_ofNat x, Nat.mod_eq_of_lt (by omega)]; simp only [small, W.val, to64 h]; rfl)
theorem cast_val (a : W) : ((a.val : ℕ) : W) = a := W.ext ((val_ofNat _).trans (Nat.mod_eq_of_lt a.val_lt))
theorem ofWide_eq (x : HashCore.F) : ofWide x = (x.val : W) := by
  have s (y : UInt64) : small y = (y.toNat : W) := (cast_val _).symm.trans (by simp [small, W.val])
  simp only [ofWide, s, HashCore.F.val]; push_cast; ring
open Quick.Nz Quick.Nets Quick.Run in
theorem part_eq {r : Request} {T} (hT : tbOf (tempered r.temperature) = some T) (h : r.temperature ≤ 320) (w n t q) :
    part T (keyOf r.seed) t q (run w n q) = ∑ j ∈ range (64 * min 8 (n / 64 - 8 * q)), (r.noise t (512 * q + j) : W) * w.getD (512 * q + j) 0 := by
  have e (v) : ent (tempered r.temperature) ((keyOf r.seed).at t v) = r.noise t v := by rw [ent, show ∀ V, slotQ V = slotU V from fun V => by simp only [slotQ, slotU, lenQ_eq], slot_at, tempered_at, Request.noise, noiseAt_slot]
  have b : ∑ j ∈ range (64 * min 8 (n / 64 - 8 * q)), (w.getD (512 * q + j) 0).val * r.noise t (512 * q + j) ≤ #(range (64 * min 8 (n / 64 - 8 * q))) • (2 ^ 128 * 2 ^ 17) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.mul_le_mul ((W.val_lt _).le.trans (by decide)) (noiseAt_le h)
  rw [part, run_eq, goH_val hT _ _ _ _ (min_le_left ..), ofWide_eq, sum_congr (g := fun j => (((w.getD (512 * q + j) 0).val * r.noise t (512 * q + j) : ℕ) : HashCore.F)) rfl fun j m => ?_, ← Nat.cast_sum,
    show ∀ x : ℕ, (x : HashCore.F).val = x % HashCore.p from HashCore.F.val_ofNat, Nat.mod_eq_of_lt (by rw [HashCore.F.p_lit]; rw [card_range, smul_eq_mul] at b; omega)]
  · simp only [Nat.cast_sum, Nat.cast_mul, cast_val, mul_comm]
  · have : j < 512 := by have := mem_range.1 m; omega
    rw [e, ← mul_assoc, Nat.cast_mul]; simp [this]
theorem fold_at {α : Type} (f : ℕ → α → W) {i} : ∀ (l : List α) (a : Array W), i < a.size → (l.foldl (fun a q => a.mapIdx fun i x => x + f i q) a).getD i 0 = a.getD i 0 + (l.map (f i)).sum
  | [], _, _ => by simp
  | q :: l, a, h => by rw [List.foldl_cons, fold_at f l _ (by simpa)]; simp [h, add_assoc]
theorem sum_runs (f : ℕ → W) (g) : ∀ k, ∑ q ∈ range k, ∑ j ∈ range (64 * min 8 (g - 8 * q)), f (512 * q + j) = ∑ v ∈ range (min (g * 64) (512 * k)), f v
  | 0 => by simp
  | k + 1 => by
    rw [sum_range_succ, sum_runs f g k, show min (g * 64) (512 * (k + 1)) = min (g * 64) (512 * k) + 64 * min 8 (g - 8 * k) by omega, sum_range_add]
    exact congrArg _ (sum_congr rfl fun j m => by have := mem_range.1 m; congr 2; omega)
theorem dots_eq {r : Request} (h : r.temperature ≤ 320) {table} (hT : Quick.Nz.tbOf (tempered r.temperature) = table) (w n) {t} (ht : r.promptLength - 1 ≤ t ∧ t < r.length - 1) : (dots r table w n).get t = ∑ v ∈ range n, (r.noise t v : W) * w.getD v 0 := by
  have s (v) : small (r.noise t v).toUInt64 = r.noise t v := small_eq ((noiseAt_le h).trans_lt (by norm_num))
  have k {T} := part_eq (r := r) (T := T) (h := h) (w := w) (n := n) (t := t)
  rw [hT] at k; clear hT
  unfold dots; split <;> simp only [Vec.of, sumFrom_eq, s, zero_add, Nat.sub_zero]
  rw [Array.getD_eq_getD_getElem? (i := _ / 1024), Array.getElem?_ofFn, dif_pos (by omega), Option.getD_some, Thunk.get, Array.getD_eq_getD_getElem? (i := _ / 32 % 32), Array.getElem?_ofFn, dif_pos (by omega), Option.getD_some, Task.spawn, fold_at _ _ _ (by simp; omega), List.map_map, ← Nat.add_sub_cancel' (Nat.div_mul_le_self n 64), sum_range_add]
  simp only [Function.comp_def, k rfl, show r.promptLength - 1 + 32 * (32 * ((t - (r.promptLength - 1)) / 1024) + (t - (r.promptLength - 1)) / 32 % 32) + (t - (r.promptLength - 1)) % 32 = t by omega, Nat.add_sub_cancel' (Nat.div_mul_le_self n 64)]
  rw [show ∀ (k) (f : ℕ → W), ((List.range k).map f).sum = ∑ i ∈ range k, f i from fun _ _ => rfl, sum_runs fun v => (r.noise t v : W) * w.getD v 0, min_eq_left (show n / 64 * 64 ≤ _ by omega)]
  simp [Array.getD]
theorem leads_eq {r : Request} {Z : Terms} {slot n : ℕ} {w : Array W} (h : r.temperature ≤ 320) (cold : Z.heats = 0) (t) : let m := min n Z.vocabulary
    leads r r.text.toArray (dots r (Quick.Nz.tbOf (tempered r.temperature)) w m) (running w m 0 0 #[]) m t = ∑ v ∈ range n, (r.own Z slot "D" [t, v] : W) * w.getD v 0 := by
  intro m
  have own (v) : r.own Z slot "D" [t, v] = if (r.promptLength - 1 ≤ t ∧ t < r.length - 1) ∧ v < Z.vocabulary then r.lead t v else 0 := by simp [Request.own, Request.dealt, cold, ite_and]
  have run := running_eq w m 0 #[]
  rw [sum_range_zero] at run
  simp only [leads, own, run, show r.text.toArray.size = r.length from rfl, show r.text.toArray.getD (t + 1) 0 = r.token (t + 1) by simp [Request.token]]
  split; swap; · simp only [*, false_and, if_false]; simp
  rw [pushAll_get _ (by omega), pushAll_get _ (by omega), dots_eq h rfl _ _ ‹_›, show range (min m _) = filter (· < r.token (t + 1)) (range m) by ext; simp, sum_filter, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  simp only [*, true_and, apply_ite (Int.cast : ℤ → W), Int.cast_zero, ite_mul, zero_mul, ← sum_filter]
  refine sum_congr (by ext; simp [m]) fun v hv => ?_
  rw [show ofNat (r.noise t _) = (r.noise t _ : W) from rfl, Request.lead]
  split <;> push_cast <;> ring
def entrants (r : Request) (a : Array ℕ) (dot : Vec W) (sums w : Array W) (H m t : ℕ) : W :=
  if r.promptLength - 1 ≤ t ∧ t < a.size - 1 then let y := a.getD (t + 1) 0; dot.get t + sums.getD (y % H) 0 + (sums.getD (min m (H + y / H)) 0 - sums.getD H 0) + ofNat r.temperature * w.getD m 0 else 0
theorem entrants_eq {r : Request} {Z : Terms} {slot : ℕ} {w : Array W} (h : r.temperature ≤ 320) (hot : Z.heats ≠ 0) (t) : let m := Z.heats + Z.members
    entrants r r.text.toArray (dots r (Quick.Nz.tbOf (tempered r.temperature)) w m) (running w m 0 0 #[]) w Z.heats m t = ∑ v ∈ range (m + 1), (r.own Z slot "D" [t, v] : W) * w.getD v 0 := by
  intro m
  have own (v) : r.own Z slot "D" [t, v] = if r.promptLength - 1 ≤ t ∧ t < r.length - 1 then if v < m then r.entered Z.heats t v else if v = m then r.temperature else 0 else 0 := by simp [Request.own, Request.dealt, hot, m]
  have run := running_eq w m 0 #[]
  rw [sum_range_zero] at run
  simp only [entrants, own, run, show r.text.toArray.size = r.length from rfl, show r.text.toArray.getD (t + 1) 0 = r.token (t + 1) by simp [Request.token], Request.entered]
  split; swap; · simp
  have := Nat.mod_lt (r.token (t + 1)) (Nat.pos_of_ne_zero hot)
  generalize r.token (t + 1) % Z.heats = a, r.token (t + 1) / Z.heats = b at *
  have cut (k) (g : k ≤ m) : ∑ j ∈ range k, w.getD j 0 = ∑ j ∈ range m, if j < k then w.getD j 0 else 0 := by rw [← sum_filter]; congr 1; ext; simp; omega
  rw [pushAll_get _ (by omega), pushAll_get _ (by omega), pushAll_get _ (by omega), dots_eq h rfl _ _ ‹_›, sum_range_succ, cut a (by omega), cut (min _ _) (by omega), cut Z.heats (by omega), ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine congrArg₂ _ (sum_congr rfl fun v hv => ?_) (by simp; exact .inl rfl)
  have := mem_range.1 hv
  split_ifs <;> first | omega | (push_cast; ring)
/-- A matrix that is multiplied on the right only, quickly where c holds. -/
def rightMat (f : ℕ → ℕ → W) (n : ℕ) (c : Array W → Prop) [DecidablePred c] (u : Array W → Vec W) (h : ∀ w, c w → ∀ t, (u w).get t = ∑ v ∈ range n, f t v * w.getD v 0) : Mat W where
  f := f
  size left := if left then 0 else n
  times left w := if left = false ∧ c w then u w else .of fun t => sumFrom (fun v => f t v * w.getD v 0) (if left then 0 else n) 0 0
  ok left w t := by
    split; swap; · cases left <;> simp only [Vec.of, sumFrom_zero, if_true, sum_range_zero, Bool.false_eq_true, if_false]
    rename_i g; obtain ⟨rfl, g⟩ := g
    exact (h w g t).trans (sumFrom_zero ..).symm
/-- A client's leaf D, read in n columns. -/
def noise (r : Request) (Z : Terms) (slot n : ℕ) : Rep W := .wide (rightMat (fun t v => r.own Z slot "D" [t, v]) n (fun _ => r.temperature ≤ 320 ∧ (Z.heats ≠ 0 → n = Z.heats + Z.members + 1))
  (fun w => let m := if Z.heats = 0 then min n Z.vocabulary else Z.heats + Z.members; let a := r.text.toArray; let d := dots r (Quick.Nz.tbOf (tempered r.temperature)) w m; let s := running w m 0 0 #[]
    if Z.heats = 0 then .of (leads r a d s m) else .of (entrants r a d s w Z.heats m)) fun _ h t => by
      by_cases c : Z.heats = 0 <;> simp only [c, if_true, if_false]; exacts [leads_eq h.1 c t, h.2 c ▸ entrants_eq h.1 c t]) (r.own Z slot "D" [] : ℤ)
theorem noise_val (r Z slot n l) : toZ ((noise r Z slot n).val l) = r.own Z slot "D" l := by cases l <;> exact toZ_int _
end KL.Word
