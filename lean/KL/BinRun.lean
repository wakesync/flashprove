-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BinRun.lean: how E reads leaves that are held in words, and the leaf of a sum over E. -/
import KL.ThirdShape
import KL.WordOk
import KL.BinField
set_option linter.unusedSectionVars false
namespace KL.Late
open HashCore Finset Function Run Word F128

/-! ## Views -/

def odd (a : W) : Bool := if a.hi = 0 then a.lo &&& 1 = 1 else (toZ a).valMinAbs % 2 = 1
def parity (a : W) : Ef := if odd a then 1 else 0
@[inline] def low (a : W) : Ef := .ofB ⟨a.lo⟩
@[inline] def lows (a : ℕ → W) : Ef := .of fun h => ⟨(a h).lo⟩
def elt (r : Rep W) (l : List ℕ) : Ef := lows fun h => r.val (l ++ [h])
def pw (a : Ef) : ℕ → Ef | 0 => 1 | n + 1 => mul (pw a n) a
def monos : Array Ef := .ofFn (n := 128) fun k => mul (pw .Y (k / 64)) (pw (.ofB ⟨2⟩) (k % 64))
@[inline] def column (f : ℕ → W) : Ef := total (fun k => if odd (f k) then val monos k else 0) 0 128
def twos (h : ℕ) : Array W := .ofFn (n := 128) fun k => if k / 64 = h then ofNat (2 ^ (k.val % 64)) else 0
def columns (M : Mat W) : Array Ef := if M.bits ∧ M.size true = 128 then
    let lo := M.times true (twos 0); let hi := M.times true (twos 1); .ofFn (n := M.size false) fun j => lows fun h => if h = 0 then lo.get j else if h = 1 then hi.get j else 0
  else #[]
def basisAt (j : ℕ) (v : Ef) : Ef := let σ := subs v; Nat.fold 32 (fun l _ a => if j.testBit l then mul a (val σ l) else a) 1
@[inline] def elts (r : Rep W) (shape : List ℕ) (g : ℕ → W) : Rep X :=
  if shape.getLast? = some extTop then .tab shape.dropLast (.ofFn (n := volume shape.dropLast) fun i => lows fun h => g ((extTop + 1) * i + h)) else .fn (elt r)
def viewRep (r : Rep W) : ℕ → Rep X
  | 0 => match r with
    | .pick t n p => .pick t n p | .picks shape p => .picks shape p | .bits shape d => .bits shape d | .tab shape d => .tab shape (d.map parity)
    | .third f b _ => .vec (f.room b) (.of fun j => parity (f.entry b j))
    | _ => .fn (parity <| r.val ·)
  | 1 => match r with | .tab shape d => .tab shape (d.map low) | _ => .fn fun l => low (r.val l)
  | 2 => match r with | .tab shape d => elts r shape (d.getD · 0) | .vec shape u => elts r shape u.get
                      | .ext f _ => if volume (tops f.params) ≤ 4096 then .tab (tops f.params) f.t.get.get else .form f | _ => .fn (elt r)
  | 3 => match r with
    | .mat M => let a := columns M
      .fn fun l => match l with | [j] => if h : j < a.size then a[j] else column (M.f · j) | _ => 0
    | _ => .fn fun l => column fun k => r.val (k :: l)
  | 4 => .fn fun l => basisAt (l.headD 0) (elt r l.tail)
  | 5 => .fn fun _ => Ef.ofB ⟨2⟩
  | 6 => .fn fun _ => Ef.Y
  | _ => .fn fun l => basisAt (l.headD 0) (point (l.getD 1 0))
def viewOf (s : View W) (is : List ℕ) : View X :=
  let f (i : ℕ) := viewRep (s.rep (i / 8)) (i % 8); let kept := is.map fun k => (⟨k, .pure (f k), rfl⟩ : Kept f)
  let rep (i : ℕ) := match kept.find? (·.key = i) with | some c => c.v.get | none => f i
  ⟨rep, fun k => (#[], (rep k.2).val [0])⟩
def tableX (v : View X) (vs : List Var) (ts : List Term) : Array Ef := v.table vs ts
def src₀ (s : View W) (v : View X) : Src where
  table := tableX v
  pick f := match f.1 with
    | .leaf id => if id % 8 = 0 then match (v.rep id).node f.2 with | ⟨.pick p, x, y⟩ => some (p, x, y) | _ => none else none
    | _ => none
  elt id := elt (s.rep (id / 8))
/-- The bits of a large element of G that is not laid out. -/
def bitsOf (s : View W) : Factor → Option Third.Bits
  | (.leaf id, a :: as) => match s.rep (id / 8) with
    | .third f true _ => let args := as.dropLast
      if id % 8 = 0 ∧ as ≠ [] ∧ inB (args.map Aff.most) (tops f.params) then some (a, as.getLastD (num 0), match f.parts with
        | [([], ns)] => ns.map (Node.sub fun v => args.getD (f.params.idxOf v) (num 0))
        | _ => [Node.sub var ⟨.look f.t.get.get, flatAff (tops f.params) args, num 0⟩]) else none
    | _ => none
  | _ => none
def src (s : View W) (v : View X) : Src := let S := src₀ s v; { S with odd f := (bitsOf s f).isSome, more := Third.switched S (bitsOf s) }
/-- Vectors of coins are leaves, and a tie names u first. -/
def plain (u : Var) : Factor → Factor
  | (.vec k, as) => (.leaf k.2, [as.getD 0 (num 0)])
  | (.tie b, [x, y]) => (.tie b, if u ∈ y.vars then [y, x] else [x, y])
  | f => f
@[inline] def stored (shape : List ℕ) (g : ℕ → Ef) : Rep W := .vec (shape ++ [extTop]) (.of fun i => extWordOf (g (i / (extTop + 1))) (i % (extTop + 1)))
def formed (v : View X) (params : List Var) (ts : List Term) (h : params.Nodup) : Form X := let qs := v.parts params ts
  if 4096 < volume (tops params) then let qs := (qs.map (steps true ⟨0, 0⟩ 9999)).filter (!·.2.any Node.nil); ⟨params, qs, .mk fun _ => .spawn (prio := .max) fun _ => Run.lay params qs, h, rfl⟩
  else ⟨params, qs, .pure (.pure (Run.lay params qs)), h, rfl⟩
def inRuns (a h l : Var) (A B : ℕ) : Term := ⟨1, [h, l], [(.tie 0, [var a, ⟨0, [(l.top + 1, h), (1, l)]⟩]), (.leaf A, [var l]), (.leaf B, [var h])]⟩
/-- Whole runs and a last short one are runs. -/
def whole (ps : List Var) (ts : List Term) : List Term := match ps, ts with
  | [a], [s@⟨_, [h, l], [_, (.leaf A, _), (.leaf B, _)]⟩, t@⟨_, [w], _⟩] => let c := (l.top + 1) * (h.top + 1)
    if s = inRuns a h l A B ∧ t = ⟨1, [w], [(.tie 0, [var a, KL.shift c w]), (.leaf A, [var w]), (.leaf B, [num (h.top + 1)])]⟩ ∧ a.top = c + w.top ∧ w.top ≤ l.top ∧ [a.name, h.name, l.name, w.name].Nodup
    then [inRuns a ⟨h.top + 1, h.name⟩ l A B] else ts
  | _, _ => ts
/-- **The program**: the leaf of a sum over E. -/
def sumW (s : View W) (params : List Var) (body : List Term) : Rep W :=
  let u := params.getLastD ⟨0, 0⟩; let ts := (whole params body).map fun t => ⟨t.coef, t.bound, t.fs.map (plain u)⟩
  let v := viewOf s (Std.HashSet.ofList (ids ts ++ (names ts).map (·.2))).toList; let S := src s v
  if h : params.Nodup ∧ params ≠ [] ∧ ts.all (sorted S params u · |>.isNone) then .ext (formed v params ts h.1) rfl else
  if params = [] then let x := lay { S with scalar := true } [] ⟨0, above (ts.flatMap (·.bound))⟩ ts; stored [] x.get else let x := lay S params.dropLast u ts; stored (tops params) x.get

variable [Big p128]
theorem toZ_val (a : W) : (toZ a).val = a.val := ZMod.val_cast_of_lt (p128_eq ▸ a.val_lt)
theorem parity_eq (a : W) : parity a = (toZ a).valMinAbs := by
  rw [← cast_odd, parity, odd]
  refine if_congr ?_ rfl rfl
  split; swap; simp
  have := a.lo.toNat_lt
  have e : (toZ a).val = a.lo.toNat := by simp [toZ_val, W.val, *]
  have : NeZero p128 := ⟨p128_prime.ne_zero⟩
  rw [ZMod.valMinAbs_def_pos, e, if_pos (by rw [p128_eq]; omega), decide_eq_true_iff, ← UInt64.toNat_inj, UInt64.toNat_and]
  simp; omega
theorem word_eq (a : W) : Bin.word (toZ a).val = low a := by
  rw [toZ_val]; refine congrArg Ef.ofB (Bf.ext_v ?_)
  have := a.lo.toNat_lt
  simp [Bf.ofNat, W.val]
theorem lows_eq (a : ℕ → W) : lows a = ∑ h ∈ range (extTop + 1), Bin.y ^ h * low (a h) := Ef.of_sum _
theorem elt_eq (r : Rep W) (l) : elt r l = Bin.ext (fun l => toZ (r.val l)) l := by
  simp only [Bin.ext, word_eq, elt, lows_eq]
theorem basisAt_eq (j v) : basisAt j v = Bin.basis j v := by
  have (n : ℕ) (h : n ≤ 32) : Nat.fold n (fun l _ a => if j.testBit l then mul a (val (subs v) l) else a) 1 = ten (sub v) n j := by
    induction n with
    | zero => simp [ten]
    | succ n ih => rw [Nat.fold_succ, ih (by omega), subs_val _ h]; simp only [ten, prod_range_succ]; split <;> simp
  rw [basis_eq, ← this _ le_rfl]; rfl
theorem column_eq (f : ℕ → W) : column f = ∑ k ∈ range 128, (toZ (f k)).valMinAbs * (Bin.y ^ (k / 64) * Bin.x ^ (k % 64)) := by
  rw [column, total_eq, zero_add]
  refine sum_congr rfl fun k hk => ?_
  have (a : Ef) (n : ℕ) : pw a n = a ^ n := by induction n <;> simp [pw, pow_succ, *]
  rw [← parity_eq, parity]
  split <;> simp [monos, val, mem_range.1 hk, this, Bin.x, Bin.y]
theorem spelled (b : ℕ → Bool) (n) : ∃ N : ℕ, N < 2 ^ n ∧ (∀ i < n, N.testBit i = b i) ∧ (N : ZMod p128) = ∑ i ∈ range n, (if b i then 1 else 0) * 2 ^ i := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨N, h1, h2, h3⟩ := ih
    refine ⟨2 ^ n * (b n).toNat + N, by cases b n <;> simp <;> omega, fun i hi => ?_, by rw [sum_range_succ, ← h3]; cases b n <;> simp [add_comm]⟩
    rw [Nat.testBit_two_pow_mul_add _ h1]
    split
    · exact h2 i ‹_›
    · rw [show i = n by omega]; cases b n <;> simp
theorem columns_eq (M : Mat W) {j} (h : j < (columns M).size) : (columns M)[j] = column (M.f · j) := by
  unfold columns at h ⊢
  split at h; swap; simp at h
  rename_i q
  have bit (k) : toZ (M.f k j) = if odd (M.f k j) then 1 else 0 := by rcases M.bits_ok q.1 k j with e | e <;> rw [e] <;> [exact Nat.cast_zero; exact Nat.cast_one]
  have half (c) (hc : c < 2) : low ((M.times true (twos c)).get j) = ∑ i ∈ range 64, parity (M.f (64 * c + i) j) * Bin.x ^ i := by
    obtain ⟨N, h1, h2, h3⟩ := spelled (fun i => odd (M.f (64 * c + i) j)) 64
    have : toZ ((M.times true (twos c)).get j) = N := by
      rw [M.ok, sumFrom_zero, q.2, h3, show 128 = 2 * 64 from rfl, sum_range_mul]
      refine (map_sum words ..).trans ((sum_eq_single c (fun a ha ne => ?_) (by simp [hc])).trans ?_) <;> rw [map_sum]
      · refine sum_eq_zero fun i hi => ?_
        have := mem_range.1 hi; have := mem_range.1 ha
        simp [twos, show 64 * a + i < 128 by omega, show (64 * a + i) / 64 ≠ c by omega]
      · refine sum_congr rfl fun i hi => (toZ_mul ..).trans ?_
        have := mem_range.1 hi
        simp [bit, twos, toZ_ofNat, show 64 * c + i < 128 by omega, show (64 * c + i) / 64 = c by omega, Nat.mod_eq_of_lt this]
    rw [← word_eq, this, ZMod.val_cast_of_lt (by rw [p128_eq]; omega), Bin.word_bits]
    exact sum_congr rfl fun i hi => by rw [h2 i (mem_range.1 hi), parity]
  simp only [if_pos q, Array.getElem_ofFn, column_eq, ← parity_eq]
  rw [lows_eq, ← sum_subset (range_mono (show 2 ≤ extTop + 1 by decide)) fun h _ out => by rw [mem_range] at out; rw [if_neg (by omega), if_neg (by omega)]; exact mul_zero _,
    show 128 = 64 + 64 from rfl, sum_range_add _ 64, sum_range_succ _ 1, sum_range_one]
  refine (congrArg₂ (_ * · + _ * ·) (half 0 (by omega)) (half 1 (by omega))).trans ?_
  rw [pow_zero, one_mul, pow_one, mul_comm Bin.y, sum_mul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_) <;> simp [Nat.div_eq_of_lt (mem_range.1 hi), Nat.mod_eq_of_lt (mem_range.1 hi), Bin.y, mul_assoc, mul_comm]
theorem elts_val {r : Rep W} {shape g} (h : ∀ l, r.val l = if inB l shape then g (flat shape l) else 0) (l) : (elts r shape g).val l = elt r l := by
  unfold elts
  split; swap; rfl
  obtain ⟨ns, rfl⟩ := List.getLast?_eq_some_iff.1 ‹_›
  have (i : ℕ) (hi : i ≤ extTop) : In (l ++ [i]) (ns ++ [extTop]) ↔ In l ns := by
    rw [In, ← List.forall₂_reverse_iff]; simp [hi]
  simp only [elt, h, lows_eq]
  by_cases q : In l ns <;> simp [Rep.val, q]
  · simp [flat_lt q]; exact sum_congr rfl fun i hi => by simp [this i (mem_range_succ_iff.1 hi), q, flat_last]
  · exact (sum_eq_zero fun i hi => by rw [if_neg (mt (this i (mem_range_succ_iff.1 hi)).1 q), show low 0 = 0 from rfl, mul_zero]; rfl).symm
theorem ext_elt (f : Form X) (e l) : (Rep.form f).val l = elt (.ext f e) l := by
  have size : f.t.get.get.size = volume (tops f.params) := f.ok ▸ (@has_lay _ _ _ loops _ _ ok_zero _ (fun _ _ => rfl) _).1
  rw [← elts_val (shape := tops f.params ++ [extTop]) (g := f.word) fun _ => rfl]
  simp only [elts, List.getLast?_concat, if_true, List.dropLast_concat, Rep.val]
  refine if_ctx_congr .rfl (fun q => ?_) fun _ => rfl
  rw [Array.getD_eq_getD_getElem? (xs := .ofFn _), Array.getElem?_ofFn, dif_pos (by simpa using flat_lt (inB_iff.1 q)), Option.getD_some, lows_eq]
  refine ((Ef.of_co _).symm.trans (Ef.of_sum _)).trans (sum_congr rfl fun i hi => ?_)
  rw [Form.word, (div_add (mem_range.1 hi)).1, (div_add (mem_range.1 hi)).2]; rfl
theorem viewRep_val (s : View W) (i l) : (viewRep (s.rep (i / 8)) (i % 8)).val l = Bin.view (σW s) i l := by
  unfold σW View.σ Bin.view
  dsimp only
  generalize s.rep (i / 8) = r, i % 8 = v
  have p0 : parity 0 = 0 := rfl
  have p1 : parity 1 = 1 := rfl
  have t0 : low 0 = 0 := rfl
  have mapped (f : W → Ef) (h : f 0 = 0) (d : Array W) (j) : (d.map f).getD j 0 = f (d.getD j 0) := by by_cases q : j < d.size <;> simp [q, h]
  unfold viewRep
  split
  · simp only [← parity_eq]
    split <;> simp only [Rep.val, apply_ite parity, p0, p1] <;> first | rfl | exact if_congr .rfl (mapped _ p0 ..) rfl
  · simp only [word_eq]
    split; swap; rfl
    simp only [Rep.val, apply_ite low, t0]; exact if_congr .rfl (mapped low t0 ..) rfl
  · refine .trans ?_ (elt_eq r l)
    split; exacts [elts_val (r := .tab ..) (fun _ => rfl) l, elts_val (r := .vec ..) (fun _ => rfl) l, by split <;> exact ext_elt .., rfl]
  · refine .trans ?_ (column_eq _)
    split; swap; rfl
    have z : column (fun _ => 0) = 0 := by rw [column, total_eq]; simp [show odd 0 = false from rfl]
    rcases l with _ | ⟨j, _ | _⟩ <;> simp only [Rep.val]
    exacts [z.symm, by split <;> simp [columns_eq], z.symm]
  · exact (basisAt_eq ..).trans (congrArg _ (elt_eq r _))
  · rfl
  · rfl
  · refine (basisAt_eq ..).trans ?_
    split <;> first | contradiction | rw [point_eq]
theorem viewOf_σ (s : View W) (is) : (viewOf s is).σ = Bin.view (σW s) := by
  funext i l
  rw [← viewRep_val]
  simp only [viewOf, View.σ]
  split; swap; rfl
  rename_i c h
  rw [c.ok, show c.key = i by simpa using List.find?_some h]
theorem src₀_fine (s : View W) (is) : (src₀ s (viewOf s is)).Fine (Bin.view (σW s)) fun k _ => Bin.view (σW s) k.2 [0] where
  table vs ts e he h0 := by
    have := (congrArg (·.getD 0) (@View.table_env X _ _ loops _ _ he _ h0 (viewOf s is) ts)).trans (map_sumT same ..)
    rw [← viewOf_σ s is]
    exact (Array.getD_eq_getD_getElem? ..).trans this
  pick f q e h he := by
    obtain ⟨hd, as⟩ := f
    simp only [src₀] at h
    split at h; swap; cases h
    split at h; swap; cases h
    split at h; swap; cases h
    rename_i id _ _ _ _ _ e1
    cases h
    rw [← viewOf_σ s is]
    exact (@Rep.node_val X _ _ loops _ _ he ((viewOf s is).rep id) as).symm.trans (congrArg (Node.val e) e1)
  four id c l h := by simp [Bin.view, h, src₀, elt_eq]; rfl
  seven id c i h := by simp [Bin.view, h]
theorem entry_bit (f : Form Third.Y) {i h l} (hi : i < 64) (hl : In l (tops f.params)) (hh : h ≤ 1) :
    f.entry true (flat (f.room true) (i :: (l ++ [h]))) = if ((f.t.get.get.getD (flat (tops f.params) l) 0).word h).toNat.testBit i then 1 else 0 := by
  have size : f.t.get.get.size = volume (tops f.params) := f.ok ▸ (@has_lay _ _ _ Third.loops _ _ ok_zero _ (fun _ _ => rfl) _).1
  have lt := flat_lt hl
  have v : volume (tops f.params ++ [1]) = 2 * volume (tops f.params) := by simp [volume, mul_comm]
  have a : 2 * flat (tops f.params) l + h < 2 * volume (tops f.params) := by omega
  simp only [Form.entry, Form.room, if_true, List.singleton_append, flat, flat_last _ _ hl, size, v, mul_comm i, (div_add a).1, (div_add a).2, Nat.reduceAdd]
  rw [show (2 * flat (tops f.params) l + h) / 2 = flat (tops f.params) l by omega, mul_assoc, Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (show h < 2 by omega)]
  refine if_congr ?_ rfl rfl
  rw [← UInt64.toNat_inj, UInt64.toNat_and, Third.shr _ _ i (by rw [to64 (by omega)]; omega), Nat.testBit_eq_decide_div_mod_eq]; simp
theorem bitsOf_val (s : View W) (ρ f q) (h : bitsOf s f = some q) (e) (he : Ok e) (h1 : q.1.val e < 64) (h2 : q.2.1.val e ≤ 1) :
    f.1.val (Bin.view (σW s)) ρ (f.2.map (Aff.val e)) = if (prodN q.2.2 e).g.bit (64 * q.2.1.val e + q.1.val e) then 1 else 0 := by
  unfold bitsOf at h
  split at h; swap; cases h
  split at h; swap; cases h
  rename_i id a as _ g _ hr
  simp only [Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨⟨h8, ne, fit⟩, rfl⟩ := h
  obtain ⟨as, w, rfl⟩ := (List.eq_nil_or_concat' as).resolve_left ne
  simp only [List.dropLast_concat, List.getLastD_concat] at *
  have hl := in_most he (inB_iff.1 fit)
  obtain ⟨k1, k2, k3⟩ := envAt_ok g.nodup hl
  have t := (@has_lay _ _ _ Third.loops _ _ k1 _ k2 g.parts).2
  rw [Head.val_leaf, ← viewRep_val, hr, h8, List.map_cons, List.map_append]
  simp only [viewRep, Rep.val, List.map_cons, List.map_nil, Vec.of]
  rw [if_pos (inB_iff.2 (by exact .cons (by omega) (List.rel_append hl (.cons h2 .nil)))), entry_bit _ h1 hl h2, Third.Y.word_bit _ h2 h1, apply_ite parity]
  refine if_congr (Eq.to_iff (congrArg (Gf.bit · _ = true) (congrArg _ ?_))) rfl rfl
  split
  · rename_i ns hp
    erw [g.ok, Array.getD_eq_getD_getElem?, ← k3, t, hp, @prodN_sub _ _ _ Third.loops _ _ he]
    simp only [Option.getD_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Summand.val, sumOver_nil]
    exact congrArg _ (funext fun v => List.getD_map as (num 0) (Aff.val e))
  · rw [prodN, List.map_singleton, List.prod_singleton, @sub_val _ _ _ Third.loops _ he]; simp [Node.val, Kind.at, flatAff_val]
theorem src_fine (s : View W) (is) : (src s (viewOf s is)).Fine (Bin.view (σW s)) fun k _ => Bin.view (σW s) k.2 [0] :=
  have ok := src₀_fine s is; ⟨ok.table, ok.pick, ok.four, ok.seven, fun _ _ _ h => Third.switched_val ok (bitsOf_val s _) h⟩
theorem plain_val (τ : Leaves Ef) (u e) (f : Factor) : (plain u f).1.val τ (fun k _ => τ k.2 [0]) ((plain u f).2.map (Aff.val e)) = f.1.val τ (coinsAt τ) (f.2.map (Aff.val e)) := by
  unfold plain
  split
  · rename_i as; cases as <;> simp [Head.val, coinsAt]
  · split <;> simp [eq_comm]
  · obtain ⟨h, as⟩ := f
    cases h <;> first | rfl | simp_all
theorem stored_val {shape g} {a : List ℕ → Ef} (h : ∀ l, In l shape → g (flat shape l) = a l) : (fun l => toZ ((stored shape g).val l)) = Bin.store (shape ++ [extTop]) a := by
  funext l
  simp only [stored, Rep.val, Bin.store, KL.clip, inB_iff, apply_ite toZ]
  refine if_ctx_congr .rfl (fun q => ?_) fun _ => Nat.cast_zero
  obtain ⟨l, i, rfl⟩ : ∃ l' i, l = l' ++ [i] := by
    rcases l.eq_nil_or_concat with rfl | ⟨l', i, rfl⟩
    · simpa using q.length_eq
    · exact ⟨l', i, List.concat_eq_append⟩
  obtain ⟨q1, q2⟩ : i ≤ extTop ∧ In l shape := by rw [← List.forall₂_reverse_iff] at q; simpa using q
  simp [flat_last _ _ q2, Vec.of, extWordOf, Word.toZ, W.val, Nat.mul_add_div, Nat.div_eq_of_lt (Nat.lt_succ_of_le q1), Nat.mod_eq_of_lt (Nat.lt_succ_of_le q1), h l q2, Bf.toNat]
theorem whole_eq {τ : Leaves Ef} {ρ e} (he : Ok e) (ps ts) : sumT τ e (whole ps ts) ρ = sumT τ e ts ρ := by
  unfold whole; split; swap; · rfl
  extract_lets c; split_ifs with k; swap; · rfl
  rename_i a _ h l _ A _ B _ _ w _
  obtain ⟨s, t, top, le, nd⟩ := k
  have ne {u v : Var} (h : u.name ≠ v.name) (e : Env) (i) : update e v i u = e u := update_of_ne (fun x => h (congrArg _ x)) ..
  have := he a
  simp only [List.nodup_cons, List.mem_cons, not_or] at nd
  rw [s, t]
  simp [sumT, Term.val, inRuns, sumOver, prodF, Aff.val, KL.shift, var, c, ne, nd, sum_range_succ _ (h.top + 1)]
  exact (sum_subset (range_subset_range.2 (by omega)) fun j _ m => if_neg (by simp at m; omega)).symm
/-- **It is the ghost's value.** -/
theorem sumW_eq (s : View W) {params} (hn : params.Nodup) (body) : (fun l => toZ ((sumW s params body).val l)) = (Ghost.sum params body).val (σW s) := by
  have back (u e) (he : Ok e) : sumT (Bin.view (σW s)) e ((whole params body).map fun t => ⟨t.coef, t.bound, t.fs.map (plain u)⟩) (fun k _ => Bin.view (σW s) k.2 [0]) = sumT (Bin.view (σW s)) e body (coinsAt (Bin.view (σW s))) :=
    .trans (sumT_map _ _ fun t _ => congrArg (_ * sumOver _ · e) (funext fun e => by simp only [prodF, List.map_map, comp_def, plain_val])) (whole_eq he ..)
  simp only [sumW, Ghost.val, Ghost.shape]
  split
  · have key (v ts) : (formed v params ts hn).params = params ∧ (Rep.form (formed v params ts hn)).val = (v.define params ts).val := by
      simp only [formed, View.define, hn, true_and]; split_ifs <;> exact ⟨rfl, rfl⟩
    generalize hf : formed .. = f
    obtain ⟨rfl, same'⟩ := hf ▸ key _ _
    refine stored_val (g := val f.t.get.get) fun l hl => ((if_pos (inB_iff.2 hl)).symm.trans (congrFun same' l)).trans ?_
    erw [@View.define_val X _ _ loops _ _ _ hn]
    simp only [bodyVal, KL.clip, cube_nil, if_pos hl]
    rw [← back _ _ (envAt_ok hn hl).1, ← viewOf_σ s]
    exact map_sumT same ..
  rcases params.eq_nil_or_concat with rfl | ⟨ks, u, rfl⟩ <;> [rw [if_pos rfl]; rw [if_neg (by simp)]] <;> refine stored_val fun l hl => ?_ <;>
    obtain ⟨k1, k2, k3⟩ := envAt_ok hn hl <;> rw [bodyVal, KL.clip, if_pos (by exact hl), cube_nil, ← back _ _ k1]
  · cases hl
    exact lay_scalar (src_fine s _) ..
  · simp only [List.concat_eq_append, List.dropLast_concat, List.getLastD_concat] at *
    rw [← lay_get (src_fine s _) k1 k2, k3]
end KL.Late
