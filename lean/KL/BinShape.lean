-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinShape.lean: the terms of a root's weights, known by their shape. -/
import KL.BinRoot
import KL.RunTermOk
namespace KL.Late
open HashCore Finset Function

/-- What the shapes read: tables of terms, one-hot factors, elements. -/
structure Src where
  table : List Var → List Term → Array Ef
  pick : Factor → Option (Array ℕ × Aff × Aff)
  elt : ℕ → List ℕ → Ef
  odd : Factor → Bool := fun _ => false
  more : Var → Term → Option (Array Ef → Array Ef) := fun _ _ => none
  scalar : Bool := false
structure Src.Fine (s : Src) (τ : Leaves Ef) (ρ : Coins Ef) : Prop where
  table : ∀ vs ts e, Ok e → (∀ v ∉ vs, e v = 0) → val (s.table vs ts) (flat (tops vs) (vs.map e)) = sumT τ e ts ρ
  pick : ∀ f q e, s.pick f = some q → Ok e → f.1.val τ ρ (f.2.map (Aff.val e)) = if q.2.2.val e = q.1.getD (q.2.1.val e) 0 then 1 else 0
  four : ∀ id c l, id % 8 = 4 → τ id (c :: l) = Bin.basis c (s.elt id l)
  seven : ∀ id c i, id % 8 = 7 → τ id [c, i] = Bin.basis c (Bin.point i)
  more : ∀ u t g, s.more u t = some g → ∀ out, ∀ i ≤ u.top, val (g out) i = val out i + t.val τ ρ (update (fun _ => 0) u i) := by intro _ _ _ h; cases h
def point (i : ℕ) : Ef := total (fun l => if i.testBit l then .ofB (HashPts.be l) else 0) 0 32
theorem point_eq (i) : point i = Bin.point i := by rw [point, total_eq, zero_add]; rfl

/-- A variable, and the factors that read it alone. -/
abbrev Level := Var × List Factor
instance : DecidableEq Level := inferInstance
structure Job where
  (lv : List Level) (last : List Factor)
def Job.term (J : Job) : Term := ⟨1, J.lv.map (·.1), J.lv.flatMap (·.2) ++ J.last⟩
def Job.fine (J : Job) (u : Var) : Bool := (u :: J.lv.map (·.1)).Nodup ∧ ∀ l ∈ J.lv, ∀ v ∈ varsOf l.2, v = l.1
def only (u : Var) (i : ℕ) : Env := update (fun _ => 0) u i
def like (a : Aff) (c : ℕ) (ms : List (ℕ × Var)) : Bool := a.norm.same (Aff.norm ⟨c, ms⟩)
theorem like_val {a c ms e} (h : like a c ms) (he : Ok e) : a.val e = c + (ms.map fun m => m.1 * e m.2).sum := by
  rw [← Run.norm_val he, Aff.same_val h, Run.norm_val he]; rfl
structure Kept {κ α : Type} (f : κ → α) where
  (key : κ) (v : Task α) (ok : v.get = f key)
def keep {κ α : Type} (f : κ → α) (k : κ) : Kept f := ⟨k, .spawn (prio := .max) fun _ => f k, rfl⟩
@[inline] def Kept.get {κ α : Type} [DecidableEq κ] {f : κ → α} (c : Kept f) (k : κ) : α := if k = c.key then c.v.get else f k
@[simp] theorem Kept.get_eq {κ α : Type} [DecidableEq κ] {f : κ → α} (c : Kept f) (k) : c.get k = f k := by unfold get; split <;> simp [c.ok, *]

variable (s : Src)
def col (l : Level) : Array Ef := s.table [l.1] [⟨1, [], l.2⟩]
def sharesOf (k : Level × Level × Level) : Memo := shares (k.2.2.1.top + 1) (k.2.1.1.top + 1) (k.1.1.top + 1) (col s k.2.2) (col s k.2.1) (col s k.1)
def runOf (G : Kept (sharesOf s)) (k : Level × ℕ × Level × Level × Level) : Memo := run ((k.2.2.2.2.1.top + 1) * (k.2.2.2.1.1.top + 1)) (k.1.1.top + 1) k.2.1 (col s k.1) (G.get k.2.2)
/-- What cards may share. -/
abbrev Cache := Kept (col s) × (G : Kept (sharesOf s)) × Kept (runOf s G)
def cache (J : Job) : Cache s := let l (i : ℕ) := (if J.lv.length < 5 ∨ i = 1 ∧ J.last.length > 1 then [] else J.lv).getD i (⟨0, 0⟩, []); let G := keep (sharesOf s) (l 2, l 3, l 4)
  ⟨keep _ (l 0), G, keep _ (l 1, ((J.last.headD (.tie 0, [])).2.getD 1 (num 0)).weight (l 1).1, l 2, l 3, l 4)⟩
/-- x q if the one-hot p q lies in c .. c + top. -/
@[inline] def hit (x : Array Ef) (p : ℕ → ℕ) (c top q : ℕ) : Ef := if c ≤ p q ∧ p q - c ≤ top then val x q else 0
def drawn (B n o w c top x₀ dx : ℕ) (x : @& Array Ef) (places : @& Array ℕ) (G : @& Memo) (out : Array Ef) : Array Ef :=
  scatter B n (hit x (fun q => places.getD (x₀ + dx * q) 0) c top) (fun q => o + w * (places.getD (x₀ + dx * q) 0 - c)) G out
def opens (u r : Var) (x : Aff) (g f l : ℕ) : Bool := r.top + 1 = 2 ^ f ∧ x.c < 2 ^ g ∧ u.top < 2 ^ l ∧ g + f + l ≤ 32 ∧ like x x.c [(2 ^ g * 2 ^ f, u), (2 ^ g, r)]
def logs (u r : Var) (x : Aff) : ℕ × ℕ × ℕ := let f := (r.top + 1).log2
  (if u.top > 0 then (x.weight u).log2 - f else if r.top > 0 then (x.weight r).log2 else x.c.log2 + 1, f, if u.top = 0 then 0 else u.top.log2 + 1)
def bitsOn (v : Var) (b : ℕ) : List Name → List Factor | [] => [] | k :: ks => (.bit k b, [var v]) :: bitsOn v (b + 1) ks
def cuts (u r : Var) (i : Level) (x : Aff) (g : ℕ) (ks : List Name) : Bool := u.top = 0 ∧ r.top + 1 = 2 ^ g ∧ i.1.top < 2 ^ ks.length ∧ g + ks.length ≤ 32 ∧ i.2 = bitsOn i.1 0 ks ∧ like x 0 [(2 ^ g, i.1), (1, r)]
def coins (ks : List Name) : List Ef := ks.map fun k => val (s.table [] [⟨1, [], [coin k]⟩]) 0
def slow (u : Var) (J : Job) (out : Array Ef) : Array Ef := addScaled out 0 1 (s.table [u] [J.term])
/-- Adds the term's table over u. -/
def Job.add (u : Var) (C : Cache s) (J : Job) (out : Array Ef) : Array Ef := if J.fine u then match J with
  | ⟨[a, b, j, r', r], [(.tie 0, [x, y])]⟩ => let A := r.1.top + 1; let B := A * (r'.1.top + 1); let wa := y.weight a.1; let wb := y.weight b.1
      if like x 0 [(B, u), (A, r'.1), (1, r.1)] ∧ like y y.c [(wa, a.1), (wb, b.1), (1, j.1)] then stride B (a.1.top + 1) wa y.c (C.1.get a) (C.2.2.get (b, wb, j, r', r)) out
      else slow s u J out
  | ⟨[q, (v, []), j, r', r], [(.tie 0, [x, y]), M]⟩ => let A := r.1.top + 1; let B := A * (r'.1.top + 1); let w := y.weight v
      match s.pick M with
      | some p => let dx := p.2.1.weight q.1
        if like x 0 [(B, u), (A, r'.1), (1, r.1)] ∧ like y y.c [(w, v), (1, j.1)] ∧ like p.2.1 p.2.1.c [(dx, q.1)] ∧ like p.2.2 p.2.2.c [(1, v)]
        then drawn B (q.1.top + 1) y.c w p.2.2.c v.top p.2.1.c dx (C.1.get q) p.1 (C.2.1.get (j, r', r)) out else slow s u J out
      | none => slow s u J out
  | ⟨[j, r], [(.tie 0, [x, y])]⟩ => let B := r.1.top + 1
      if like x 0 [(B, u), (1, r.1)] ∧ like y y.c [(1, j.1)] then foldArr B (col s r) (col s j) (j.1.top + 1) y.c out else slow s u J out
  | ⟨[q, (v, []), r], [(.leaf id, [x, y]), M]⟩ => let n := logs u r.1 x
      match s.pick M with
      | some p => let dx := p.2.1.weight q.1
        if id % 8 = 7 ∧ opens u r.1 x n.1 n.2.1 n.2.2 ∧ like y 0 [(1, v)] ∧ like p.2.1 p.2.1.c [(dx, q.1)] ∧ like p.2.2 p.2.2.c [(1, v)] then
          let eta := C.1.get q; let at' (i : ℕ) := p.1.getD (p.2.1.c + dx * i) 0
          addScaled out 0 1 (opened (ready ((List.range (q.1.top + 1)).map fun i => (hit eta at' p.2.2.c v.top i, point (at' i - p.2.2.c))) n.1 n.2.1 (col s r)) n.1 n.2.1 n.2.2 x.c)
        else slow s u J out
      | none => slow s u J out
  | ⟨[r], [(.leaf id, x :: xs)]⟩ => let n := logs u r.1 x
      if id % 8 = 4 ∧ opens u r.1 x n.1 n.2.1 n.2.2 ∧ ∀ a ∈ xs, like a a.c [] then
        addScaled out 0 1 (opened (ready [(1, s.elt id (xs.map (·.c)))] n.1 n.2.1 (col s r)) n.1 n.2.1 n.2.2 x.c)
      else slow s u J out
  | ⟨[q, (v, []), r, i], [(.leaf id, [x, y]), M]⟩ => let g := (r.1.top + 1).log2; let ks := i.2.flatMap (·.1.names)
      match s.pick M with
      | some p => let dx := p.2.1.weight q.1
        if id % 8 = 7 ∧ cuts u r.1 i x g ks ∧ like y 0 [(1, v)] ∧ like p.2.1 p.2.1.c [(dx, q.1)] ∧ like p.2.2 p.2.2.c [(1, v)] then
          let eta := C.1.get q; let at' (i : ℕ) := p.1.getD (p.2.1.c + dx * i) 0
          addAt out 0 (valued ((List.range (q.1.top + 1)).map fun i => (hit eta at' p.2.2.c v.top i, point (at' i - p.2.2.c))) g (i.1.top + 1) (col s r) (coins s ks))
        else slow s u J out
      | none => slow s u J out
  | ⟨[q, r, i], [(.leaf id, [x, y])]⟩ => let g := (r.1.top + 1).log2; let ks := i.2.flatMap (·.1.names)
      if id % 8 = 4 ∧ cuts u r.1 i x g ks ∧ like y y.c [(1, q.1)] then let eta := C.1.get q
        addAt out 0 (valued ((List.range (q.1.top + 1)).map fun i => (val eta i, s.elt id [y.c + i])) g (i.1.top + 1) (col s r) (coins s ks))
      else slow s u J out
  | _ => match s.more u J.term with | some g => g out | none => slow s u J out
  else slow s u J out

variable {s} {τ : Leaves Ef} {ρ : Coins Ef} (ok : s.Fine τ ρ)
theorem only_ok {u i} (h : i ≤ u.top) : Ok (only u i) := ok_zero.update h
include ok in
theorem table_one (u ts) {i} (h : i ≤ u.top) : val (s.table [u] ts) i = sumT τ (only u i) ts ρ := by
  simpa [flat, only] using ok.table [u] ts _ (only_ok h) fun v hv => update_of_ne (by simpa using hv) ..
variable (s) in
noncomputable def nest : List Level → (Env → Ef) → Env → Ef
  | [], g, e => g e
  | l :: ls, g, e => ∑ i ∈ range (l.1.top + 1), val (col s l) i * nest ls g (update e l.1 i)
include ok in
theorem nest_eq {last g} (hg : ∀ e, Ok e → prodF τ ρ last e = g e) : ∀ (lv : List Level) (e), Ok e → (lv.map (·.1)).Nodup → (∀ l ∈ lv, ∀ v ∈ varsOf l.2, v = l.1) →
    sumOver (lv.map (·.1)) (prodF τ ρ (lv.flatMap (·.2) ++ last)) e = nest s lv g e
  | [], e, he, _, _ => hg e he
  | l :: ls, e, he, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.map_cons, sumOver_cons, nest, List.flatMap_cons, List.append_assoc, prodF_append_fun]
    refine sum_congr rfl fun i hi => ?_
    have hi := Nat.le_of_lt_succ (mem_range.1 hi)
    rw [sumOver_mul_left _ _ _ _ fun e' q => prodF_env _ fun v hv => q v (h l (by simp) v hv ▸ hn.1), nest_eq hg ls _ (he.update hi) hn.2 fun x hx => h x (by simp [hx]), col, table_one ok _ _ hi]
    simp only [sumT_cons, Term.val_flat, sumT_nil, Int.cast_one, one_mul, add_zero]
    exact congrArg (· * _) (prodF_env _ fun v hv => by simp [h l (by simp) v hv, only])
include ok in
theorem col_nil (v) {i} (h : i ∈ range (v.top + 1)) : val (col s (v, [])) i = 1 := by simp [col, table_one ok _ _ (Nat.le_of_lt_succ (mem_range.1 h))]
include ok in
theorem picked (v : Var) (x p c q) (F : ℕ → Ef) : val x q * ∑ i ∈ range (v.top + 1), val (col s (v, [])) i * ((if c + i = p q then 1 else 0) * F i) = hit x p c v.top q * F (p q - c) := by
  rw [sum_congr rfl fun i hi => by rw [col_nil ok v hi], hit]
  split
  · rw [sum_eq_single (p q - c) (fun i _ h => by rw [if_neg (by omega)]; simp) (by simp; omega), if_pos (by omega)]; simp
  · rw [sum_eq_zero fun i hi => by rw [if_neg (by have := mem_range.1 hi; omega)]; simp]; simp
theorem shift_clip (p n) (d : Wt) (x) : shift p (clip n d) x = ∑ j ∈ range n, d j * if x = p + j then 1 else 0 := by
  rw [← laid_unit, shift_laid, laid, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, shift_apply, unit, smul_eq_mul]
  split_ifs <;> first | omega | simp
theorem fold_clip' (B m p n) (d : Wt) (u) : fold B m (shift p (clip n d)) u = ∑ j ∈ range n, d j * ∑ r ∈ range B, m r * if B * u + r = p + j then 1 else 0 := by
  simp only [fold_apply, shift_clip, mul_sum]; rw [sum_comm]; simp only [mul_left_comm]
theorem twice_clip (A B m m' p n) (d : Wt) (u) : twice A B m m' (shift p (clip n d)) u =
    ∑ j ∈ range n, d j * ∑ r' ∈ range B, val m' r' * ∑ r ∈ range A, val m r * if A * B * u + (A * r' + r) = p + j then 1 else 0 := by
  simp only [twice, LinearMap.comp_apply, fold_apply B, fold_clip', mul_sum _ _ (val m' _), mul_sum (range B), mul_add, mul_assoc, add_assoc]; rw [sum_comm]; simp only [mul_left_comm, mul_sum]
theorem opened_at {u r x g f l} (h : opens u r x g f l) (L m) {i} (hi : i ≤ u.top) : val (opened (ready L g f m) g f l x.c) i =
    (L.map fun q => q.1 * ∑ j ∈ range (r.top + 1), val m j * Bin.basis (x.c + (2 ^ g * 2 ^ f * i + 2 ^ g * j)) q.2).sum := by
  obtain ⟨h1, h2, h3, h4, -⟩ := of_decide_eq_true h
  rw [opened_val _ _ h2 h4, clip_apply, if_pos (by omega), opening, h1]
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, map_add, map_smul, Pi.add_apply, ih, Pi.smul_apply, smul_eq_mul, fold_apply _ _ fun i => Bin.basis _ _]
    congr! 5; ring
include ok in
theorem valued_at {u r i x g ks} (h : cuts u r i x g ks) (L m out) {n} (hn : n ≤ u.top) : val (addAt out 0 (valued L g (i.1.top + 1) m (coins s ks))) n =
    val out n + (L.map fun q => q.1 * ∑ j ∈ range (r.top + 1), val m j * ∑ a ∈ range (i.1.top + 1), val (col s i) a * Bin.basis (2 ^ g * a + j) q.2).sum := by
  obtain ⟨h0, h1, h2, h3, h4, -⟩ := of_decide_eq_true h
  have c : coins s ks = ks.map (ρ · 0) := List.map_congr_left fun k _ => by simpa [flat] using ok.table [] [⟨1, [], [coin k]⟩] _ ok_zero fun _ _ => rfl
  have bits (a) : ∀ ks b, prodF τ ρ (bitsOn i.1 b ks) (only i.1 a) = byBits ((ks.map (ρ · 0)).map fun k => (1 - k, k)) (a / 2 ^ b) := fun ks => by
    unfold only; induction ks <;> simp [bitsOn, byBits, Head.val, Nat.div_div_eq_div_mul, pow_succ, -List.map_map, *]
  rw [addAt_val, c, valued_eq _ _ _ (by simpa using h2) (by simpa using h3), h1, show n = 0 by omega]
  simp only [Pi.add_apply, Pi.smul_apply, shift_zero, unit, smul_eq_mul, if_true, mul_one]
  refine congrArg (_ + List.sum ·) (List.map_congr_left fun q _ => congrArg _ (sum_congr rfl fun j _ => congrArg _ (sum_congr rfl fun a ha => congrArg (· * _) ?_)))
  rw [col, table_one ok _ _ (mem_range_succ_iff.1 ha), h4]; simp [bits]
theorem list_range (f : ℕ → Ef) (n) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by induction n <;> simp [List.sum_range_succ, sum_range_succ, *]
include ok in
theorem Job.add_val (u C) (J : Job) (out) {i} (hi : i ≤ u.top) : val (J.add s u C out) i = val out i + J.term.val τ ρ (only u i) := by
  have sl : val (slow s u J out) i = val out i + J.term.val τ ρ (only u i) := by simp [slow, addScaled_val, table_one ok _ _ hi]
  unfold Job.add
  split; swap; exact sl
  obtain ⟨hn, hv⟩ := of_decide_eq_true ‹J.fine u›
  have key {g} (hg : ∀ e, Ok e → prodF τ ρ J.last e = g e) : J.term.val τ ρ (only u i) = nest s J.lv g (only u i) := by
    simpa [Term.val, Job.term] using nest_eq ok hg J.lv _ (only_ok hi) hn.of_cons hv
  have hf (A B : Var) (m m') := folds_twice A.top.succ_pos B.top.succ_pos m m'
  have hs (A B : Var) (w m m' d) := shares_has A.top.succ_pos B.top.succ_pos w m m' d
  split <;> (try dsimp only) <;> (repeat' split) <;> try exact sl
  all_goals try simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at hn
  · rename_i h
    rw [key fun e he => by simp only [prodF_cons, List.map_cons, List.map_nil, Head.val_tie]; rw [like_val h.1 he, like_val h.2 he], stride, Kept.get_eq, Kept.get_eq, runOf, Kept.get_eq, sharesOf,
      scatter_val (hf ..) (run_has (hf ..) (hs _ _ _ _ _ _) _ _ _)]
    simp [laid, shift_shift, twice_clip, nest, only, update_of_ne, hn, add_assoc]
  · rename_i p hp h
    rw [key fun e he => by simp only [prodF_cons, List.map_cons, List.map_nil, Head.val_tie]; rw [ok.pick _ _ e hp he, like_val h.1 he, like_val h.2.1 he, like_val h.2.2.1 he, like_val h.2.2.2 he],
      drawn, Kept.get_eq, Kept.get_eq, sharesOf, scatter_val (hf ..) (hs _ _ _ _ _ _)]
    simp only [laid, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nest]
    refine congrArg _ (sum_congr rfl fun q _ => (picked ok _ _ _ _ q fun n => twice _ _ _ _ (shift (_ + _ * n) _) i).symm.trans ?_)
    simp [twice_clip, only, update_of_ne, hn, add_assoc, mul_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  · rename_i h
    rw [key fun e he => by simp only [prodF_cons, List.map_cons, List.map_nil, Head.val_tie]; rw [like_val h.1 he, like_val h.2 he], foldArr_val (Nat.succ_pos _)]
    simp [fold_clip', nest, only, update_of_ne, hn]
  · rename_i r _ x _ _ _ _ p hp h
    generalize logs u r.1 x = n at h ⊢
    rw [key fun e he => by
        simp only [prodF_cons, List.map_cons, List.map_nil, Head.val_leaf]
        rw [ok.pick _ _ e hp he, ok.seven _ _ _ h.1, like_val (of_decide_eq_true h.2.1).2.2.2.2 he, like_val h.2.2.1 he, like_val h.2.2.2.1 he, like_val h.2.2.2.2 he],
      addScaled_val, one_smul, shift_zero, Pi.add_apply, opened_at h.2.1 _ _ hi, List.map_map, Kept.get_eq, list_range, nest]
    refine congrArg _ (sum_congr rfl fun q _ => (picked ok _ _ _ _ q fun k => ∑ j ∈ range (r.1.top + 1), val (col s r) j * Bin.basis (x.c + (2 ^ n.1 * 2 ^ n.2.1 * i + 2 ^ n.1 * j)) (point k)).symm.trans ?_)
    simp [nest, only, update_of_ne, hn, point_eq, mul_sum]
  · rename_i h
    rw [key fun e he => by
        simp only [prodF_cons, List.map_cons, Head.val_leaf]
        rw [ok.four _ _ _ h.1, like_val (of_decide_eq_true h.2.1).2.2.2.2 he, List.map_congr_left fun a ha => like_val (h.2.2 a ha) he],
      addScaled_val, one_smul, shift_zero, Pi.add_apply, opened_at h.2.1 _ _ hi]
    simp [nest, only, update_of_ne, hn]
  · rename_i r a _ x _ _ _ _ p hp h
    rw [key fun e he => by
        simp only [prodF_cons, List.map_cons, List.map_nil, Head.val_leaf]
        rw [ok.pick _ _ e hp he, ok.seven _ _ _ h.1, like_val (of_decide_eq_true h.2.1).2.2.2.2.2 he, like_val h.2.2.1 he, like_val h.2.2.2.1 he, like_val h.2.2.2.2 he],
      valued_at ok h.2.1 _ _ _ hi, List.map_map, Kept.get_eq, list_range, nest]
    refine congrArg _ (sum_congr rfl fun q _ => (picked ok _ _ _ _ q fun k => ∑ j ∈ range (r.1.top + 1), val (col s r) j * ∑ b ∈ range (a.1.top + 1), val (col s a) b * Bin.basis (_ * b + j) (point k)).symm.trans ?_)
    simp [nest, only, update_of_ne, hn, point_eq, mul_sum]
  · rename_i h
    rw [key fun e he => by
        simp only [prodF_cons, List.map_cons, List.map_nil, Head.val_leaf]
        rw [ok.four _ _ _ h.1, like_val (of_decide_eq_true h.2.1).2.2.2.2.2 he, like_val h.2.2 he],
      valued_at ok h.2.1 _ _ _ hi, List.map_map, Kept.get_eq, list_range]
    simp [nest, only, update_of_ne, hn]
  · exact ok.more _ _ _ ‹_› _ _ hi
end KL.Late
