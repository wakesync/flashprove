-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeKit.lean: the world that leaves give, and the rules that hold there. -/
import KL.Bridge
import KL.SceneLaw
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec
variable {p : ℕ} [IsDomain (ZMod p)] {σ τ : Leaves (ZMod p)} {e : Env} {i : ℕ} {N : Names} {U : Nm → List ℕ → ZMod p}

def plus (N : Names) (U : Nm → List ℕ → ZMod p) (σ : Leaves (ZMod p)) : Leaves (ZMod p) := fun i => if i < far then σ i else (N.all[i - far]?).elim 0 U
def least (U : Nm → List ℕ → ZMod p) : World := fun n l => (U n l).valMinAbs
theorem plus_id {n j} (h : N.id n = some j) : plus N U σ j = U n := by
  obtain ⟨a, ⟨rfl⟩⟩ := Option.ite_none_right_eq_some.1 h; simp [plus, a]
theorem plus_low {j} (h : j < far) : plus N U σ j = σ j := if_pos h
theorem vals_eq (ixs : List Ix) (s : Var → Aff) : (ixs.map fun x => (affOf x).sub s).map (Aff.val e) = vals (fun v => (s v).val e) ixs := by
  simp only [vals, List.map_map]; exact List.map_congr_left fun x _ => by cases x <;> simp [affOf, Ix.val, Aff.val_sub]
theorem times_val {A B C : List Term} (h : times A B = some C) : sumT σ e C 0 = sumT σ e A 0 * sumT σ e B 0 := by
  simp only [times, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨h, rfl⟩ := h
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons, sumT_append, ih fun x m => h x (by simp [m]), sumT_cons, add_mul, sumT_inside _ _ fun b m v c d => (h a (by simp) b m).1 v d c, Term.val, mul_assoc]
    congr 2
    simp only [mul_comm _ (sumT σ _ B 0)]
    exact sumOver_mul_left _ _ _ _ fun x hx => sumT_congr _ (fun _ _ => rfl) (fun _ _ => rfl) fun b m v hv => hx v fun c => (h a (by simp) b m).2 v c (Term.mem_free.1 hv).1
theorem affOf_vals (ixs : List Ix) : (ixs.map affOf).map (Aff.val e) = vals e ixs := by simp only [vals, List.map_map]; exact List.map_congr_left fun x _ => by cases x <;> simp [affOf, Ix.val]
theorem lower_at (H : ∀ n j, N.id n = some j → τ j = U n) : ∀ (a : Ex) {acc ts} (e : Env), lower p N a acc = some ts → sumT τ e ts 0 = a.val (least U) e + sumT τ e acc 0
  | .num c, _, _, e, h => by cases h; simp [Ex.val]
  | .leaf n ixs, _, _, e, h => by
    obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [sumT_cons, val_one, Head.val, H _ _ a, affOf_vals]; simp [Ex.val, least]
  | .tie a b, _, _, e, h => by cases h; simp [Ex.val, Head.val]
  | .add a b, _, _, e, h => by
    obtain ⟨x, c, d⟩ := Option.bind_eq_some_iff.1 h
    rw [lower_at H a e d, lower_at H b e c]; simp [Ex.val, add_assoc]
  | .sum v a, _, _, e, h => by
    obtain ⟨A, c, rfl⟩ := Option.map_eq_some_iff.1 h
    have := sumT_inside (σ := τ) (ρ := 0) (e := e) ⟨1, [v], []⟩ A (by simp [Term.vars])
    simp only [sumT_append, Ex.val, Int.cast_sum, add_left_inj]
    refine .trans (congrArg (sumT _ e · 0) (List.map_congr_left fun t _ => by simp [Term.inside])) (this.trans ?_)
    simp [sumOver, lower_at H a _ c]
  | .mul a b, _, _, e, h => by
    by_cases c : ∃ c, a = .num c
    · obtain ⟨c, rfl⟩ := c
      obtain ⟨B, k, rfl⟩ := Option.map_eq_some_iff.1 h
      have := sumT_inside (σ := τ) (ρ := 0) (e := e) ⟨c, [], []⟩ B (by simp [Term.vars])
      rw [sumT_append]; congr 1; refine this.trans ?_; simp [lower_at H b e k, Ex.val]
    rw [lower.eq_7 _ _ _ _ _ fun x k => c ⟨x, k⟩] at h
    simp only [ Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨A, h1, B, h2, A', h3, B', h4, C, h5, rfl⟩ := h
    rw [sumT_append, times_val h5, sumT_mapM (fun _ _ => re_var) h3, sumT_mapM (fun _ _ => re_var) h4, collect_val, collect_val, lower_at H a e h1, lower_at H b e h2]
    simp [Ex.val]
theorem lower_val (a : Ex) {acc ts} (e : Env) : lower p N a acc = some ts → sumT (plus N U σ) e ts 0 = a.val (least U) e + sumT (plus N U σ) e acc 0 := lower_at (fun _ _ => plus_id) a e
theorem zeroAt_ok {G S cond ps a} (H : ∀ n j, N.id n = some j → τ j = U n) (hS : Scene.Good τ i S) (h : zeroAt G p N S cond ps a = []) (he : At i cond e) : (p : ℤ) ∣ a.val (least U) fun v => (subBy ps v).val e := by
  unfold zeroAt at h; split at h
  swap; · cases h
  rename_i g c; obtain ⟨ts, c, d⟩ := Option.bind_eq_some_iff.1 c
  have := Scene.zero_ok hS h e he
  rw [Nil, (Eqn.sub_at (i := i) d e).2.2, lower_at H a _ c] at this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa using this
theorem sameEx_val {r} (H : ∀ n j, N.id n = some j → τ j = U n) : ∀ (a b : Ex) (e), sameEx N r a b → a.val (least U) e = b.val (least fun n => (N.id n).elim 0 (τ ∘ r)) e := fun a b => by
  fun_induction sameEx N r a b <;> intro e h <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true, Bool.false_eq_true] at h <;> simp only [Ex.val]
  · exact h
  · rw [h.1, h.2]
  · obtain ⟨⟨j, a, b⟩, c⟩ := h; simp only [least, a, ← H _ _ b, ← affOf_vals, c]; rfl
  iterate 2 rename_i x y; rw [x e h.1, y e h.2]
  · rename_i x; rw [h.1]; exact sum_congr rfl fun _ _ => x _ h.2
theorem entryDef_holds {E ok n q} {σ' : Leaves (ZMod p)} (h : entryDef N E ok n = some q) (hU : U n = read E σ' n) (h' : ∀ j, ok j → plus N U σ j = σ' j) :
    q.2.Holds (plus N U σ) i (plus N U σ q.1 · = ·) := fun e he => by
  simp only [entryDef, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨j, a, x, b, ⟨-, c, d⟩, rfl⟩ := h
  have (gs : List (List Var)) : (gs.zipWith digits ((gs.map radix).map (Aff.val e))).flatten = gs.flatten.map e := by induction gs <;> simp_all [digits_radix he.1]
  have inside : List.Forall₂ (fun g i => i < volume (tops g)) x.groups ((x.groups.map radix).map (Aff.val e)) := by simp [List.forall₂_map_right_iff, List.forall₂_same, radix_lt he.1]
  simp only [plus_id a, hU, read, b, Option.elim, this, if_pos inside]
  exact sumT_congr _ (fun j m => (h' j (List.all_eq_true.1 d j m)).symm) (fun _ _ => rfl) fun t m v hv => envAt_map e (c t m hv)
theorem read_congr {E n} (h : ∀ x ∈ E, x.n = n → ∀ j ∈ ids x.body, τ j = σ j) : read E τ n = read E σ n := funext fun l => by
  unfold read; cases c : E.find? (·.n = n) with
  | none => rfl
  | some x => exact if_congr .rfl (sumT_congr _ (h x (List.mem_of_find?_eq_some c) (by simpa using List.find?_some c)) (fun _ _ => rfl) fun _ _ _ _ => rfl) rfl
theorem allIn_at : ∀ {s l f}, allIn s f → In l s → f l
  | _, _, _, h, .nil => h
  | _, _, f, h, .cons (a := j) a b => allIn_at (f := fun l => f (j :: l)) (List.all_eq_true.1 h j (List.mem_range.2 (Nat.lt_succ_of_le a))) b
theorem least_cast {p} [Big p] {n : ℤ} (h : 2 * |n| < p) : (n : ZMod p).valMinAbs = n := (ZMod.valMinAbs_spec ..).2 ⟨rfl, by constructor <;> cases abs_cases n <;> omega⟩

def values (A : Stage) (cells : List Entry) (own : String → ℕ) (σ : Leaves (ZMod p)) (n : Nm) : List ℕ → ZMod p := match n.kind with
  | .data => (A.free.lookup n).elim (fun l => (datum A.data n l : ℤ)) (σ ·.1) | .own => σ (own n.key) | .cell => read cells σ n
  | .weight => read A.laid (fun _ => σ wts) n | .guard => read A.laid (fun _ => σ guardWts) n | .long => 0
def Stage.Reads (A : Stage) (σ : Leaves (ZMod p)) (U : Nm → List ℕ → ZMod p) : Prop := ∀ n, n.kind = .data → U n = (A.free.lookup n).elim (fun l => ((datum A.data n l : ℤ) : ZMod p)) (σ ·.1)
/-- The leaves that vary hold these data. -/
def Fill (σ : Leaves (ZMod p)) (free : Free) (E : Data) : Prop := ∀ q ∈ E, q.1.kind = .data ∧ ∃ x ∈ free.lookup q.1, ∀ l, In l q.2.1 → σ x.1 l = q.2.2 l ∧ 2 * |q.2.2 l| < p
def Picks (σ : Leaves (ZMod p)) (free : Free) : Prop := ∀ q ∈ free, (∀ a x y, σ q.2.1 [a, x] * σ q.2.1 [a, y] = (if x = y then 1 else 0) * σ q.2.1 [a, y]) ∧
  ∀ n, q.2.2.getD 1 pos = ⟨n, 2⟩ → q.1.key = "layout/depth" → ∀ f ∈ free.head?, ∀ a y, σ q.2.1 [a, y] = ∑ x ∈ Finset.range (n + 1), (if a % (n + 1) = y + x then 1 else 0) * σ f.2.1 [a, x]
/-- And they are maps. -/
def Gives (σ : Leaves (ZMod p)) (free : Free) (E : Data) : Prop := Fill σ free E ∧ Picks σ free
theorem values_reads {A cells own} : Stage.Reads A σ (values A cells own σ) := fun n h => by rw [values, h]
structure Stage.Firm (p : ℕ) (A : Stage) : Prop where
  m : A.m = p
  blocks : ∀ b, some b ∈ A.blocks → b.solid A.G p A.N A.defs
  kept : ∀ j, ∀ d ∈ A.defs.getD j [], ∀ k ∈ j :: ids d.terms, A.kept.contains k
structure Stage.Fine (p : ℕ) (A : Stage) : Prop extends A.Firm p where
  prime : (p : ℤ) = prime
  d : A.d < p
  word : ∀ j ∈ ids A.word, j = wts
  based : A.based = []
  defs : ∀ (σ : Leaves (ZMod p)) U i, A.Reads σ U → Pub σ A.pub → A.defs.Hold (plus A.N U σ) i
theorem pub_plus {pub} (h : Pub σ pub) (k : ∀ j ∈ pub.keys, j < far) : Pub (plus N U σ) pub := fun j f c => by
  rw [plus_low (k j (by simpa using Std.HashMap.mem_iff_isSome_getElem?.2 (by simp [c]))), h j f c]
theorem stage_defs {G data L d pub defs free blocks} {H : Hints} (k : ∀ j ∈ pub.keys, j < far) {A} (hA : A = stage G p N data L d pub (H.defs pub) defs free blocks) (hb : A.based = []) (σ : Leaves (ZMod p)) (U i)
    (hU : A.Reads σ U) (h : Pub σ A.pub) : A.defs.Hold (plus A.N U σ) i := by
  have kind : ∀ q ∈ A.data, q.1.kind = .data ∧ A.free.lookup q.1 = none := fun q m => by
    simp only [Stage.based, parAll_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq] at hb; exact (hb q m).1
  have hU' : ∀ q ∈ A.data, U q.1 = fun l => ((datum A.data q.1 l : ℤ) : ZMod p) := fun q m => by rw [hU _ (kind q m).1, (kind q m).2]; rfl
  subst hA
  refine ((Defs.hold_empty.addAll (publicDefs_all (pub_plus h k) _)).addAll (publicDefs_all (forall_foldl _ (pub_plus h k) fun P q m c => ?_) _)).addAll fun q m e _ => ?_
  swap
  · simp only [List.mem_filterMap, freeDef, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
    obtain ⟨x, -, j, a, ⟨b, c, f⟩, rfl⟩ := m
    have := hU _ b; simp only [stage, c, Option.elim] at this
    simp [stage, plus_id a, this, leaf, Head.val, plus_low f]
  cases a : N.id q.1 with
  | none => exact c
  | some j =>
    intro x f hx
    simp only [Option.map_some, Option.getD_some, Std.HashMap.getElem?_insert] at hx
    split_ifs at hx with b
    · cases hx; rw [← eq_of_beq b]; exact (plus_id a).trans (hU' q m)
    · exact c x f hx
theorem stage_blocks {G data L d pub D defs free blocks A} (hA : A = stage G p N data L d pub D defs free blocks) :
    (∀ b, some b ∈ A.blocks → b.solid A.G p A.N A.defs) ∧ ∀ j, ∀ d ∈ A.defs.getD j [], ∀ k ∈ j :: ids d.terms, A.kept.contains k := by
  subst hA
  refine ⟨fun b m => ?_, fun j x m k c => ?_⟩
  · simp only [stage, par_eq, List.mem_toArray, List.mem_map, Option.ite_none_right_eq_some, Option.some.injEq] at m
    obtain ⟨_, -, a, rfl⟩ := m; exact a
  · simp only [stage] at m ⊢; generalize Defs.addAll _ _ = D at m ⊢
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_flatMap]
    rw [Std.HashMap.getD_eq_getD_getElem?] at m
    cases a : D[j]? <;> rw [a] at m; · cases m
    exact ⟨(j, _), Std.HashMap.mem_toList_iff_getElem?_eq_some.2 a, (List.mem_cons.1 c).elim (by simp [·]) fun c => .tail _ (List.mem_flatMap.2 ⟨x, m, c⟩)⟩
theorem laid_all {A : Stage} {cells own} (hU : ∀ n, n.kind ≠ .cell → U n = values A cells own σ n) (l : List Nm) : All (plus A.N U σ) i (l.filterMap A.laidDef) := fun q m => by
  obtain ⟨n, -, k⟩ := List.mem_filterMap.1 m
  unfold Stage.laidDef at k; split at k
  iterate 2 exact entryDef_holds k (by rw [hU _ (by simp [*]), values]; simp only [*]; rfl) fun j c => by rw [of_decide_eq_true c]; exact plus_low (by decide)
  cases k
theorem own_all {A : Stage} {cells own} (hU : ∀ n, n.kind ≠ .cell → U n = values A cells own σ n) (l) : All (plus A.N U σ) i (List.filterMap (A.ownDef own) l) := fun q m => by
  obtain ⟨n, -, k⟩ := List.mem_filterMap.1 m
  simp only [Stage.ownDef, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at k
  obtain ⟨j, a, b, rfl⟩ := k
  intro e _; simp [plus_id a, hU, values, leaf, Head.val, plus_low b]
theorem Gives.congr {free E} (h : Gives σ free E) (k : ∀ q ∈ free, τ q.2.1 = σ q.2.1) : Gives τ free E := ⟨fun q m => (h.1 q m).imp_right fun ⟨x, a, b⟩ =>
  ⟨x, a, by obtain ⟨_, _, c, -⟩ := List.lookup_eq_some_iff.1 a; rwa [k (q.1, x) (by simp [c])]⟩, fun q m => k q m ▸ ⟨(h.2 q m).1, fun n x y f o => k f (List.mem_of_mem_head? o) ▸ (h.2 q m).2 n x y f o⟩⟩
theorem free_congr {A : Stage} {n f} (k : ∀ q ∈ A.free, τ q.2.1 = σ q.2.1) : (A.free.lookup n).elim f (τ ·.1) = (A.free.lookup n).elim f (σ ·.1) := by
  cases a : A.free.lookup n; rfl
  obtain ⟨_, _, c, -⟩ := List.lookup_eq_some_iff.1 a; exact k (n, _) (by simp [c])
theorem Stage.Fine.entry_val {A : Stage} {cond ps n first ixs g} (h : A.entry cond ps n first ixs = some g) : g.cond = cond ∧ ∀ e,
    sumT (plus A.N U σ) e g.terms 0 = U n (first.map (Aff.val e) ++ vals (fun v => (subBy ps v).val e) ixs) := by
  obtain ⟨j, a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨rfl, fun e => by simp only [sumT_cons, val_one, Head.val, plus_id a, List.map_append, vals_eq]; simp⟩
theorem Stage.Firm.copy_ok {A : Stage} (hA : A.Firm p) {S : Scene} (hS : S.Good τ i) (hD : A.defs.Hold τ i) {cond ps c q} (h : A.copied S cond ps c = some q) (he : At i cond e) :
    ∀ a ∈ q.1.goals, (p : ℤ) ∣ a.val (least fun n => (A.N.id n).elim 0 (τ ∘ reidBy q.2)) fun v => (subBy ps v).val e := fun a m => by
  simp only [Stage.copied, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨b, hb, ⟨rfl, rfl, fix, from'⟩, rfl⟩ := h
  have solid := hA.blocks b (by
    rw [Array.getD_eq_getD_getElem?] at hb
    cases k : A.blocks[c.1]? <;> rw [k] at hb <;> cases hb; exact Array.mem_of_getElem? k)
  have same (k) (m : A.kept.contains k) : (τ ∘ reidBy c.2.1) k = τ k := by
    unfold reidBy; cases x : c.2.1.lookup k with
    | none => simp [x]
    | some y => obtain ⟨_, _, z, -⟩ := List.lookup_eq_some_iff.1 x; exact absurd m (fix (k, y) (by simp [z]))
  refine zeroAt_ok (τ := τ ∘ reidBy c.2.1) (fun n j k => by rw [k]; rfl) (scene_good (hyps := b.hyps.toArray) (fun h m e he => ?_) (fun j d m e he => ?_) (laid := []) (named := []) nofun nofun b.route)
    (of_decide_eq_true (Array.all_eq_true'.1 solid a m)) he
  · obtain ⟨x, -, k⟩ := List.mem_map.1 (from' ▸ List.mem_map_of_mem m)
    rw [← sumT_reid]
    suffices Eqn.Holds τ i (Within h.2.1 h.2.2) ⟨h.1.cond, h.1.head, h.1.terms.map (.reid (reidBy c.2.1))⟩ from this e he
    cases x with
    | inl x => exact hS.hyps _ (Array.mem_toList_iff.2 (Array.mem_of_getElem? k))
    | inr x =>
      obtain ⟨d, y, z⟩ := Option.map_eq_some_iff.1 k
      rw [← (Prod.mk.inj z).1, ← (Prod.mk.inj z).2, within_zero]
      intro e he; simpa [Nil, Head.val, sub_eq_zero, ← sub_eq_add_neg] using hS.defs x d (List.mem_of_head? y) e he
  · dsimp only; rw [same j (hA.kept j d m j (by simp)), sumT_congr _ (fun k c => same k (hA.kept j d m k (.tail _ c))) (fun _ _ => rfl) fun _ _ _ _ => rfl]; exact hD j d m e he
theorem Stage.Firm.zeros {A : Stage} (hA : A.Firm p) {S : Scene} (hS : S.Good (plus A.N U σ) i) (hD : A.defs.Hold (plus A.N U σ) i) {cond ps l C} (h : A.zeros S cond ps l C = []) (he : At i cond e) :
    ∀ a ∈ l, (p : ℤ) ∣ a.val (least U) fun v => (subBy ps v).val e := fun a m => by
  simp only [Stage.zeros, hA.m, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map] at h
  obtain ⟨k, m⟩ : ∃ k, (a, k) ∈ l.zipIdx := by obtain ⟨k, x, rfl⟩ := List.getElem_of_mem m; exact ⟨k, by simp [List.mem_zipIdx_iff_getElem?, x]⟩
  have := h _ m
  split_ifs at this with c
  swap; · exact zeroAt_ok (fun _ _ => plus_id) hS this he
  simp only [Option.any_eq_true] at c
  obtain ⟨q, -, x, y, b, z, w⟩ := c
  rw [sameEx_val (U := U) (fun _ _ => plus_id (σ := σ)) a b _ w]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map] at y
  cases f : C.all[q.1]? <;> rw [f] at y; · cases y
  exact hA.copy_ok hS hD y he b (Array.mem_of_getElem? z)
namespace Stage.Fine
variable {p : ℕ} [Big p] {σ τ : Leaves (ZMod p)} {U : Nm → List ℕ → ZMod p} {A : Stage} (hA : A.Fine p) {cells : List Entry} {own : String → ℕ}
include hA
theorem basedOn {E} (hU : A.Reads σ U) (hE : Fill σ A.free E) : Based (A.data ++ E) (least U) := by
  refine ⟨fun n l => ?_, List.forall_mem_append.2 ⟨fun q m l hl => ?_, fun q m l hl => ?_⟩⟩
  · have := ZMod.valMinAbs_mem_Ioc (U n l); rw [hA.prime] at this
    unfold least; obtain ⟨a, b⟩ := this; norm_num [Spec.prime] at *; cases abs_cases (U n l).valMinAbs <;> omega
  · have := hA.based
    simp only [Stage.based, parAll_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq] at this
    have k := of_decide_eq_true (allIn_at (this q m).2 hl)
    simp only [least, hU _ (this q m).1.1, (this q m).1.2, Option.elim, k.1]; exact least_cast (hA.m ▸ k.2)
  · obtain ⟨a, x, b, c⟩ := hE q m
    simp only [least, hU _ a, Option.mem_def.1 b, Option.elim, (c l hl).1]; exact least_cast (c l hl).2
theorem basedPlain (hU : A.Reads σ U) : Based A.data (least U) := by simpa only [List.append_nil] using hA.basedOn hU (E := []) nofun
theorem isBased {E} (hE : Gives σ A.free E) : Based (A.data ++ E) (least (values A cells own σ)) := hA.basedOn values_reads hE.1
theorem good {hyps} {v : View} (hp : Pub σ A.pub) (h : True' σ i hyps) : (A.scene hyps own v).Good (plus A.N (values A v.cells own σ) σ) i := by
  rw [Stage.scene, hA.m]
  refine scene_good (fun x m e he => ?_) (hA.defs _ _ _ values_reads hp) (laid_all (fun _ _ => rfl) _) (fun q m => (List.mem_append.1 m).elim (fun m => ?_) (own_all (fun _ _ => rfl) _ q)) _
  · obtain ⟨m, k⟩ := List.mem_filter.1 m
    rw [sumT_congr _ (fun j c => plus_low (by simpa using List.all_eq_true.1 k j c)) (fun _ _ => rfl) fun _ _ _ _ => rfl]; exact h x m e he
  · obtain ⟨n, -, k⟩ := List.mem_filterMap.1 m
    obtain ⟨c, k⟩ := Option.ite_none_right_eq_some.1 k
    exact entryDef_holds k (by rw [values, c]) fun j c => plus_low (of_decide_eq_true c)
theorem rules {S : Scene} (hS : S.Good (plus A.N U σ) i) (hD : A.defs.Hold (plus A.N U σ) i) {cond ps R C} (h : A.rules S cond ps R C = []) :
    ((sumT (fun _ => σ wts) (fun _ => 0) A.word 0).val = A.d ∧ ∀ e, Ok e → sumT (fun _ => σ wts) e A.word 0 = A.d) ∧ ∀ e, At i cond e → Ok (fun v => (subBy ps v).val e) ∧ R.At (least U) fun v => (subBy ps v).val e := by
  simp only [Stage.rules, hA.m, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, need_nil, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have small : (2 : ℤ) ^ 127 < p := by have := Big.low (p := p); exact_mod_cast (by omega)
  refine ⟨?_, fun e he => ⟨subBy_ok h2 he.1, fun a m => ?_, fun q m k hk => ?_, fun q m => ?_⟩⟩
  · have (e) (he : Ok e) : sumT (fun _ => σ wts) e A.word 0 = A.d := by
      rw [← sumT_congr (σ := plus A.N U σ) _ (fun j c => by rw [hA.word j c]; exact plus_low (by decide)) (fun _ _ => rfl) fun _ _ _ _ => rfl, Scene.word_ok hS h1 he]
    exact ⟨by rw [this _ ok_zero, ZMod.val_cast_of_lt hA.d], this⟩
  · exact hA.prime ▸ hA.zeros hS hD h3 he a m
  · have := h4 q m; split at this
    swap; · cases this
    rename_i g c; obtain ⟨c, d⟩ := entry_val (U := U) (σ := σ) c
    simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.forall_mem_append] at this
    obtain ⟨n, x, y, z⟩ := Scene.ranged_ok hS this.2 (update e ⟨q.2 - 1, far⟩ k) ⟨he.1.update (by simp; omega), fun a ha => by
      rw [c] at ha; rw [a.val_update (this.1.1 a (by simpa using ha)), he.2 a ha]⟩
    rw [d, ← vals_eq, List.map_congr_left (l := q.1.ixs.map _) fun a ha => a.val_update (this.1.2 a ha) k, vals_eq] at z
    have : q.1.bits (least U) (fun v => (subBy ps v).val e) k = n := by
      rw [← least_cast (p := p) (n := n) (by rw [abs_of_nonneg x]; omega), ← z]; simp [Spec.Cell.bits, least]
    omega
  · have := h5 q m; split at this
    swap; · cases this
    rename_i g c; obtain ⟨c, d⟩ := entry_val (U := U) (σ := σ) c
    simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at this
    obtain ⟨n, x, y, z⟩ := Scene.ranged_ok hS this.2 e (c ▸ he)
    rw [d] at z
    have : least U q.1 (vals (fun v => (subBy ps v).val e) q.2.1) = n := by
      rw [← least_cast (p := p) (n := n) (by have := this.1; cases abs_cases n <;> cases abs_cases q.2.2.1 <;> cases abs_cases q.2.2.2 <;> omega), ← z]; rfl
    omega
end Stage.Fine
end KL.Bridge
