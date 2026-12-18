-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdRun.lean: the leaves of sums in G and of powers of T, from leaves that are held in words. -/
import KL.ExactRun
import KL.ThirdLog
set_option linter.unusedSectionVars false
namespace KL.Third
open HashCore Function Run Word F128 Late

section
variable {F : Type} [Add F] [Mul F] [Sub F] [Zero F] [One F] [Loops F] [DecidableEq F]
/-- f of the first two entries along the last index. -/
@[specialize] def twos (f : W → W → F) (r : Rep W) : Rep F :=
  let lay (shape : List ℕ) (g : ℕ → W) : Rep F := let k := shape.getLastD 0 + 1
    if 1 < k then .tab shape.dropLast (pushAll (fun i => f (g (k * i)) (g (k * i + 1))) (volume shape.dropLast) 0 #[]) else .fn fun l => f (r.val (l ++ [0])) (r.val (l ++ [1]))
  match r with | .tab shape d => lay shape (d.getD · 0) | .vec shape u => lay shape u.get | _ => .fn fun l => f (r.val (l ++ [0])) (r.val (l ++ [1]))
@[specialize] def viewBy (f : ℕ → Rep F) (ts : List Term) : View F :=
  let kept := (Std.HashSet.ofList (ids ts)).toList.map fun k => (⟨k, .pure (f k), rfl⟩ : Kept f)
  let rep (i : ℕ) := match kept.find? (·.key = i) with | some c => c.v.get | none => f i
  ⟨rep, fun k => (#[], (rep k.2).val [0])⟩
end
@[inline] def oddY (a : W) : Y := if odd a then 1 else 0
/-- A pure product keeps one part, so it reads sums as tables. -/
def tabled (pure : Bool) (f : Form Y) : Bool := let n := volume (tops f.params)
  n ≤ 4096 || match f.parts with | [([], ns)] => ns.length = 1 && (ns.all fun n => n.k matches .look _) | _ => pure && n ≤ 2 ^ 24
def repG (pure : Bool) (r : Rep W) : ℕ → Rep Y
  | 0 => match r with
    | .pick t n p => .pick t n p | .picks shape p => .picks shape p | .bits shape d => .bits shape d | .tab shape d => .tab shape (d.map oddY)
    | .form f => .tab (tops f.params) (f.t.get.get.map oddY) | .third f b _ => .vec (f.room b) (.of fun j => oddY (f.entry b j)) | _ => .fn (oddY <| r.val ·)
  | 2 => match r with
    | .third f false _ => if tabled pure f then .tab (tops f.params) f.t.get.get else .form f
    | _ => twos (fun a b => .of a.lo b.lo) r
  | 3 => .fn fun l => if (r.val l.tail).val.testBit (l.headD 0) then 1 else 0
  | 5 => .fn fun _ => Y.T
  | _ => .fn fun _ => 0
@[inline] def zlOf (a : W) : Zl := if a.hi < 0x4000000000000000 then .ofWords a.lo a.hi else if (0 - a).hi < 0x4000000000000000 then 0 - .ofWords (0 - a).lo (0 - a).hi else intOf a
def repL (r : Rep W) : ℕ → Rep Zl
  | 0 => intRep zlOf (fun _ => none) 0 r 0
  | 1 => twos (fun a b => zlOf a + .ofWords 0 1 * zlOf b) r
  | 5 => .fn fun _ => 1 + 1
  | 7 => .fn fun l => .ofNat (l.headD 0)
  | _ => .fn fun _ => 0
theorem lay_whole {params : List Var} (hn : params.Nodup) {d : Array Y} (h : d.size = volume (tops params)) : d = Run.lay params [([], [⟨.look d, radix params, num 0⟩])] := by
  have size := (@has_lay _ _ _ loops _ _ ok_zero params (fun _ _ => rfl) [([], [⟨.look d, radix params, num 0⟩])]).1
  refine Array.ext' (List.ext_getElem? fun j => ?_)
  rw [Array.getElem?_toList, Array.getElem?_toList]
  by_cases hj : j < volume (tops params)
  · obtain ⟨a, b⟩ := flat_unflat hj
    obtain ⟨k1, k2, k3⟩ := envAt_ok hn a
    have := (@has_lay _ _ _ loops _ _ k1 _ k2 [([], [⟨.look d, radix params, num 0⟩])]).2
    rw [k3, b] at this
    erw [this]; simp [Summand.val, prodN, Node.val, Kind.at, val_radix, k3, b, h, hj]
  · rw [Array.getElem?_eq_none (by omega), Array.getElem?_eq_none (by erw [size]; omega)]
/-- A table as a leaf. -/
def whole (params : List Var) (d : Array Y) : Rep W :=
  if h : params.Nodup ∧ d.size = volume (tops params) then .third ⟨params, [([], [⟨.look d, radix params, num 0⟩])], .pure (.pure d), h.1, lay_whole h.1 h.2⟩ false rfl else .fn fun _ => 0
/-- **The programs**: a large sum is laid out only if a reader needs that. -/
def sumBy (pure : Bool) (s : View W) (params : List Var) (body : List Term) : Rep W := let ts := plainly body
  match (viewBy (fun i => repG pure (s.rep (i / 8)) (i % 8)) ts).define params ts with
  | .form f => .third f false rfl | .tab _ d => whole params d | _ => .fn fun _ => 0
def sumG (s : View W) (params : List Var) (body : List Term) : Rep W := sumBy (body matches [⟨_, [], _⟩]) s params body
def raised (a : Array Zl) : Array Y := if a.size < 4096 then a.map Zl.exp else (pieces (a.size - 1) fun lo top => (a.extract lo (lo + (top + 1))).map Zl.exp).foldl (· ++ ·.get) (.emptyWithCapacity a.size)
def expG (s : View W) (params : List Var) (body : List Term) : Rep W := let ts := plainly body
  whole params (raised ((viewBy (fun i => repL (s.rep (i / 8)) (i % 8)) ts).table params ts))

variable [Big p128]
section
variable {F : Type} [CommRing F] [Loops F] [Loops.Ok F] [DecidableEq F]
theorem twos_val {f : W → W → F} (h : f 0 0 = 0) (r l) : (twos f r).val l = f (r.val (l ++ [0])) (r.val (l ++ [1])) := by
  have lay (shape : List ℕ) (g : ℕ → W) (hg : ∀ l, r.val l = if inB l shape then g (flat shape l) else 0) : (let k := shape.getLastD 0 + 1
      if 1 < k then Rep.tab shape.dropLast (pushAll (fun i => f (g (k * i)) (g (k * i + 1))) (volume shape.dropLast) 0 #[]) else .fn fun l => f (r.val (l ++ [0])) (r.val (l ++ [1]))).val l = f (r.val (l ++ [0])) (r.val (l ++ [1])) := by
    dsimp only; split; swap; rfl
    rename_i k
    obtain rfl | ⟨ns, n, rfl⟩ := shape.eq_nil_or_concat'; · simp at k
    rw [List.getLastD_concat] at k ⊢
    have (i : ℕ) (hi : i ≤ n) : In (l ++ [i]) (ns ++ [n]) ↔ In l ns := by rw [In, ← List.forall₂_reverse_iff]; simp [hi]
    rw [hg, hg]
    by_cases q : In l ns
    · simp only [Rep.val, inB_iff, List.dropLast_concat, q, this 0 (by omega), this 1 (by omega), if_true, pushAll_get _ (flat_lt q), flat_last _ _ q, add_zero]
    · simp only [Rep.val, inB_iff, List.dropLast_concat, q, this 0 (by omega), this 1 (by omega), if_false, h]
  unfold twos; dsimp only; split
  · rename_i shape d; exact lay shape (d.getD · 0) fun _ => rfl
  · rename_i shape u; exact lay shape u.get fun _ => rfl
  · rfl
theorem viewBy_val (f : ℕ → Rep F) (body e) : let v := viewBy f (plainly body); sumT v.σ e (plainly body) v.ρ = sumT (fun i => (f i).val) e body (coinsAt fun i => (f i).val) := by
  unfold viewBy
  extract_lets kept rep v
  have same : (fun i => (rep i).val) = fun i => (f i).val := funext fun i => by
    simp only [rep]
    split; swap; rfl
    rename_i c h
    rw [c.ok, show c.key = i by simpa using List.find?_some h]
  rw [← same]
  refine sumT_map _ _ fun t _ => congrArg (_ * sumOver _ · _) (funext fun e => ?_)
  simp only [prodF, List.map_map, comp_def]
  refine congrArg _ (List.map_congr_left fun f _ => ?_)
  unfold plain
  split
  · rename_i as _; cases as <;> simp [Head.val, coinsAt, View.σ, v]
  · split <;> simp [eq_comm]
  · obtain ⟨h, as⟩ := f
    cases h <;> first | rfl | simp_all
end
theorem int_val {F : Type} [CommRing F] [DecidableEq F] (r : Rep W) (l) : (intRep (F := F) intOf (fun _ => none) 0 r 0).val l = (toZ (r.val l)).valMinAbs :=
  intRep_val (own := fun _ => none) (fun _ _ h => by cases h) (0 : F) ⟨fun _ => r, fun _ => (#[], 0)⟩ 0 l
theorem oddY_eq : oddY = intOf := funext fun a => by
  rw [@intOf_eq _ Y _ _, oddY]
  refine if_congr ?_ rfl rfl
  have := parity_eq a; rw [← cast_odd, parity] at this
  revert this; split <;> split <;> simp [*]
theorem zlOf_eq : zlOf = intOf := funext fun a => Zl.meant_inj (by
  have small (a : W) (h : a.hi < 0x4000000000000000) : (Zl.ofWords a.lo a.hi).meant = (toZ a).valMinAbs := by rw [Zl.meant_words, ← intOf_eq, intOf, if_pos h]; exact (Int.cast_natCast _).symm
  rw [zlOf, intOf_eq (F := Zl), apply_ite Zl.meant, apply_ite Zl.meant, Zl.meant_int]; split_ifs with h g
  exacts [small a h, by rw [Zl.meant_sub, small _ g, toZ_sub, show Word.toZ 0 = 0 from Nat.cast_zero, zero_sub, ZMod.valMinAbs_neg_of_ne_half (by have := p128_eq; omega),
    show Zl.meant 0 = 0 from map_zero Zl.same, Int.cast_neg, zero_sub, neg_neg], rfl])
theorem entry_word (f : Form Y) {l h} (hh : h ≤ 1) : (Rep.third f false rfl).val (l ++ [h]) = wordOf ((Rep.form f).val l) h := by
  have : In (l ++ [h]) (tops f.params ++ [1]) ↔ In l (tops f.params) := by rw [In, ← List.forall₂_reverse_iff]; simp [hh]
  simp only [Rep.val, Form.room, Form.entry, inB_iff, List.nil_append, this, cast_eq, Bool.false_eq_true, if_false]
  split
  · rw [flat_last _ _ ‹_›]; congr 2 <;> omega
  · interval_cases h <;> rfl
theorem repG_val (pure) (s : View W) (i l) : ((repG pure (s.rep (i / 8)) (i % 8)).val l).g = viewG (σW s) i l := by
  unfold σW View.σ viewG
  dsimp only
  generalize s.rep (i / 8) = r, i % 8 = v
  have c (z : ℤ) : (z : Y).g = z := map_intCast same z
  have pair (a b : W) : (Y.of a.lo b.lo).g = Gf.ofWords (toZ a).val (toZ b).val := by
    have := a.lo.toNat_lt; have := b.lo.toNat_lt
    rw [Y.of_g, toZ_val, toZ_val, Gf.ofWords, Gf.ofWords, W.val, W.val]; congr 1; omega
  unfold repG
  split
  · have p0 : oddY 0 = 0 := rfl
    have p1 : oddY 1 = 1 := rfl
    rw [← c, show ((Word.toZ _).valMinAbs : Y) = _ from (intOf_eq (F := Y) _).symm, ← oddY_eq]
    split <;> simp only [Rep.val, Vec.of, cast_eq, apply_ite oddY, p0, p1, mapped p0]
  · refine Eq.trans ?_ (pair ..)
    split; swap; exact congrArg _ (@twos_val _ Y _ _ loops _ (fun a b => .of a.lo b.lo) rfl ..)
    rw [entry_word _ (by omega), entry_word _ le_rfl]
    refine congrArg _ (Eq.trans (b := (Rep.form (F := Y) _).val l) (by split <;> rfl) ?_)
    generalize Rep.val (F := Y) _ _ = a
    exact Y.g_inj (by rw [Y.of_g, Gf.ofWords, Y.g]; have := a.ok; have := a.lo.toNat_lt; simp only [wordOf, Y.word]; congr 1; simp; omega)
  · simp only [Rep.val, toZ_val]; split <;> simp
  · exact Y.g_T
  · split <;> first | contradiction | exact Y.g_zero
theorem repL_val (s : View W) (i l) (h : i % 8 ≠ 3) : ((repL (s.rep (i / 8)) (i % 8)).val l).meant = viewL (σW s) i l := by
  unfold σW View.σ viewL
  dsimp only
  generalize s.rep (i / 8) = r, i % 8 = v at h ⊢
  unfold repL
  split
  · rw [zlOf_eq, int_val]; exact Zl.meant_int _
  · rw [twos_val (by decide +kernel), zlOf_eq, Zl.meant_add, Zl.meant_mul, Zl.meant_words, intOf_eq, intOf_eq, Zl.meant_int, Zl.meant_int, UInt64.toNat_one, UInt64.toNat_zero]; norm_num
  · exact (Zl.meant_add ..).trans (by rw [show Zl.meant 1 = 1 from map_one Zl.same]; norm_num)
  · exact Zl.meant_nat _
  · split <;> first | contradiction | exact map_zero Zl.same
theorem third_val (f : Form Y) {a : List ℕ → Gf} (h : ∀ l, In l (tops f.params) → ((Rep.form f).val l).g = a l) : (fun l => toZ ((Rep.third f false rfl).val l)) = storeG (tops f.params ++ [1]) a := by
  funext l
  rw [storeG, KL.clip]
  split; swap; · simp only [Rep.val, Form.room, inB_iff, List.nil_append, Bool.false_eq_true, if_false, *]; exact Nat.cast_zero
  rename_i q
  obtain rfl | ⟨l, i, rfl⟩ := l.eq_nil_or_concat'; · simpa using q.length_eq
  obtain ⟨q1, q2⟩ : i ≤ 1 ∧ In l (tops f.params) := by rw [← List.forall₂_reverse_iff] at q; simpa using q
  rw [entry_word _ q1, List.dropLast_concat, List.getLastD_concat, ← h l q2, ← Y.word_nat _ q1]; simp [Word.toZ, W.val, wordOf]
theorem whole_val {params : List Var} (hn : params.Nodup) {d : Array Y} (size : d.size = volume (tops params)) {a : List ℕ → Gf} (h : ∀ l, In l (tops params) → (d.getD (flat (tops params) l) 0).g = a l) :
    (fun l => toZ ((whole params d).val l)) = storeG (tops params ++ [1]) a := by
  rw [whole, dif_pos ⟨hn, size⟩]; exact third_val _ fun l q => by rw [← h l q, Rep.val, if_pos (inB_iff.2 q)]; rfl
/-- **They are the ghosts' values.** -/
theorem sumG_eq (s : View W) {params} (hn : params.Nodup) (body) : (fun l => toZ ((sumG s params body).val l)) = (Ghost.sumG params body).val (σW s) := by
  unfold sumG
  generalize (match body with | [⟨_, [], _⟩] => true | _ => false) = pure
  have key (l) : ((View.define (viewBy (fun i => repG pure (s.rep (i / 8)) (i % 8)) (plainly body)) params (plainly body)).val l).g = bodyVal (viewG (σW s)) (coinsAt (viewG (σW s))) params [] body l := by
    erw [@View.define_val Y _ _ loops _ _ _ hn]
    simp only [bodyVal, KL.clip, cube_nil]
    split; swap; · exact Y.g_zero
    exact (congrArg _ (@viewBy_val _ Y _ _ loops _ ..)).trans ((map_sumT same ..).trans (congrArg₂ (sumT · _ _ ·) (funext₂ (repG_val _ s)) (funext₂ fun _ _ => repG_val _ s ..)))
  simp only [sumBy, Ghost.val, Ghost.shape]
  revert key
  unfold View.define
  by_cases c : params.Nodup ∧ 4096 < volume (tops params) <;> simp only [c, dif_pos, and_self, dif_neg, not_false_eq_true] <;> intro key
  · exact third_val _ fun l _ => key l
  · exact whole_val hn (@View.table_size Y _ _ loops _ ..) fun l q => by rw [← key l, Rep.val, if_pos (inB_iff.2 q)]
theorem raised_eq (a : Array Zl) : raised a = a.map Zl.exp := by
  unfold raised; split; rfl
  have := pieces_fold (a.size - 1) (fun lo top => (a.extract lo (lo + (top + 1))).map Zl.exp) (· ++ ·) (fun k => (a.extract 0 k).map Zl.exp) fun lo top => by
    rw [← Array.map_append, Array.extract_append_extract]; simp
  rw [show a.size - 1 + 1 = a.size by omega] at this
  simpa using this
theorem expG_eq (s : View W) {params} (hn : params.Nodup) {body} (h : ∀ i ∈ ids body ++ (names body).map (·.2), i % 8 ≠ 3) :
    (fun l => toZ ((expG s params body).val l)) = (Ghost.exp params body).val (σW s) := by
  simp only [expG, Ghost.val, Ghost.shape, raised_eq]
  refine whole_val hn (by rw [Array.size_map]; exact View.table_size ..) fun l q => ?_
  obtain ⟨k1, k2, k3⟩ := envAt_ok hn q
  have := View.table_env k1 k2 (viewBy (fun i => repL (s.rep (i / 8)) (i % 8)) (plainly body)) (plainly body)
  rw [k3] at this
  erw [Array.getD_eq_getD_getElem?, Array.getElem?_map, this, Option.map_some, Option.getD_some, Zl.exp_g, bodyVal, KL.clip, if_pos q, cube_nil, viewBy_val]
  refine congrArg _ ((map_sumT Zl.same ..).trans (sumT_congr _ (fun i m => funext fun l => repL_val s i l (h i (List.mem_append_left _ m))) (fun k m => funext fun j => ?_) fun _ _ _ _ => rfl))
  exact repL_val s _ _ (h _ (List.mem_append_right _ (List.mem_map_of_mem m)))
end KL.Third
