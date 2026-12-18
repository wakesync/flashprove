-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeOk.lean: the check's yes and the branches' debts give those of the system. -/
import KL.BridgeKit
import KL.Rules
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends
variable {p : ℕ} [Big p] {σ τ : Leaves (ZMod p)} {Gr : Ground p}

theorem exists_groups : ∀ {gs : List (List Var)} {xs}, List.Forall₂ (fun g x => x < volume (tops g)) gs xs → gs.flatten.Nodup → ∃ e, Ok e ∧ (gs.map radix).map (Aff.val e) = xs
  | _, _, .nil, _ => ⟨_, ok_zero, rfl⟩
  | _, _, .cons (a := g) (l₁ := gs) h k, n => by
    obtain ⟨a, b, c⟩ := List.nodup_append.1 n
    obtain ⟨x, hx, rfl⟩ := exists_groups k b
    obtain ⟨y, hy, rfl, f⟩ := exists_radix a _ h x hx
    refine ⟨y, hy, congrArg (_ :: ·) (List.map_congr_left fun a m => Aff.congr a fun v hv => f v fun k => ?_)⟩
    obtain ⟨r, m', rfl⟩ := List.mem_map.1 m
    exact c v k v (List.mem_flatten.2 ⟨r, m', by rwa [vars_radix] at hv⟩) rfl
theorem shape_ok {A : Stage} (hA : A.m = p) {Sc cell width T top rows h U U' i} {τ' : Leaves (ZMod p)} (c6 : shapeFaults A Sc cell width T top rows h = []) (S : Scene.Good (plus A.N U τ) i Sc) (S' : Scene.Good (plus A.N U' τ') i Sc)
    (hi : i ≤ top) (same : ∀ e, At i (some (tidyA (radix h.place))) e → ∀ k < width, cell.bits (least U') (fun v => (subBy h.ps v).val e) k = cell.bits (least U) (fun v => (subBy h.ps v).val e) k)
    (l) (hl : In l (tops rows)) : τ T (i :: l) = τ' T (i :: l) := by
  unfold shapeFaults at c6; dsimp only at c6
  split at c6
  swap; · cases c6
  rename_i vc vr vl g hg
  simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.map_cons, List.map_nil, List.cons.injEq, and_true] at c6
  obtain ⟨⟨⟨w, c3⟩, nd, shape, v0, v1, v3⟩, unused⟩ := c6
  obtain _ | ⟨l1, _ | ⟨l2, _ | ⟨l3, _ | _⟩⟩⟩ := hl
  rename_i lc lr ll
  by_cases used : lr < volume (tops h.row)
  · obtain ⟨e, he, at'⟩ := exists_groups (xs := [i, lc, lr, ll]) (.cons (by omega) (.cons (by omega) (.cons used (.cons (by omega) .nil)))) nd
    have cond : At i (some (tidyA (radix h.place))) e := ⟨he, by rintro _ ⟨rfl⟩; rw [tidyA_val]; exact (List.cons.inj at').1⟩
    have read {τ : Leaves (ZMod p)} {U} (S : Scene.Good (plus A.N U τ) i Sc) : τ T [i, lc, lr, ll] = U cell.table (e ⟨width - 1, far⟩ :: vals (fun v => (subBy h.ps v).val e) cell.ixs) := by
      have := congrArg (sumT (plus A.N U τ) e · 0) shape
      simp only [sumT_tidy, grow_val S.defs cond, (Stage.Fine.entry_val hg).2, sumT_cons, tidy_val, val_one, Head.val, plus_low c3] at this
      simp only [List.map_cons, List.map_nil] at at' this
      simpa [at'] using this.symm
    rw [read S, read S']; exact (ZMod.valMinAbs_inj.1 (same e cond (e ⟨width - 1, far⟩) (by have := he ⟨width - 1, far⟩; simp at this; omega))).symm
  · rw [if_neg (by omega), hA] at unused
    obtain ⟨e, he, at', -⟩ := In.exists_env (vs := [⟨top, 0⟩, ⟨vc.top, 1⟩, ⟨vr.top - volume (tops h.row), 2⟩, ⟨vl.top, 3⟩]) (by simp) (l := [i, lc, lr - volume (tops h.row), ll])
      (.cons hi (.cons l1 (.cons (Nat.sub_le_sub_right l2 _) (.cons l3 .nil)))) ok_zero
    simp only [List.map_cons, List.map_nil, List.cons.injEq] at at'
    have zero {τ : Leaves (ZMod p)} {U} (S : Scene.Good (plus A.N U τ) i Sc) : τ T [i, lc, lr, ll] = 0 := by
      simpa [Nil, Head.val, plus_low c3, at', Nat.add_sub_cancel' (not_lt.1 used)] using Scene.zero_ok S unused e ⟨he, by rintro _ ⟨rfl⟩; simp [at']⟩
    rw [zero S, zero S']
theorem table_ok {A : Stage} (hA : A.Fine p) {tb : Tab} {base t h F E} (c : tableFaults A tb base t h = []) (hp : ∀ τ : Leaves (ZMod p), (∀ j ∈ base, τ j = σ j) → Pub τ A.pub)
    (hE : Gives σ A.free E) (one : tb.One (A.data ++ E) F) (hF : Gr.Format (σ wts) → (sumT (fun _ => σ wts) (fun _ => 0) A.word 0).val = A.d → F (tensors .weight A.laid (σ wts)))
    (rests : t.rests.Holds Gr σ 0 0) {x x' i} (hi : i ≤ t.top) (hx : t.meets σ x i) (hx' : t.meets σ x' i) (l) (hl : In l (tops t.rows)) : x (i :: l) = x' (i :: l) := by
  simp only [tableFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, List.forall_mem_cons, List.cons_append, List.forall_mem_append] at c
  obtain ⟨⟨⟨c1, ⟨cw, cg, cb, cr⟩, fr, c4⟩, c5⟩, c6⟩ := c
  have good {x} (hx : t.meets σ x i) : ∃ τ : Leaves (ZMod p), τ t.T = x ∧ (∀ j ∉ t.T :: t.inner, τ j = σ j) ∧ A.defs.Hold (plus A.N (values A h.view.cells (fun _ => wts) τ) τ) i ∧ Scene.Good (plus A.N (values A h.view.cells (fun _ => wts) τ) τ) i (A.scene
      (said A.pub t.rests ++ t.rules.flatMap (saidBy (some (tidyA (radix t.ps)))) ++ t.wholes.map fun w => (⟨some (tidyA (radix t.ps)), [], w.1⟩, w.2)) (fun _ => wts) h.view) := by
    obtain ⟨τ, a, b, d⟩ := hx
    have pub := hp τ fun j m => b j (cb j m)
    have d (e) (he : At i (some (tidyA (radix t.ps))) e) := d e he.1 (by rw [← tidyA_val]; exact he.2 _ rfl)
    refine ⟨τ, a, b, hA.defs _ _ _ values_reads pub, hA.good pub fun y m => ?_⟩
    simp only [List.mem_append, List.mem_flatMap, List.mem_map] at m
    rcases m with (m | ⟨r, m, k⟩) | ⟨w, m, rfl⟩
    exacts [said_true pub ((Props.congr _ fun j m => b j (cr j m)).2 rests) y m, saidBy_true (fun e he => (d e he).1 r m) y k, fun e he => (d e he).2 w m]
  obtain ⟨τ, rfl, b, D, S⟩ := good hx
  obtain ⟨τ', rfl, b', D', S'⟩ := good hx'
  clear good; generalize A.scene _ _ _ = Sc at *
  obtain ⟨word, r⟩ := hA.rules S D c5
  refine shape_ok hA.m c6 S S' hi (fun e cond => one _ _ _ (r e cond).1 (hA.isBased (hE.congr fun q m => b _ (cb _ (fr q m)))) (hA.isBased (hE.congr fun q m => b' _ (cb _ (fr q m))))
    (by rw [b _ cw] at word; have := hF (rests.2 _ c1) word.1; rwa [← b _ cw] at this) (fun n hn => ?_) (r e cond).2 ((hA.rules S' D' c5).2 e cond).2) l hl
  unfold least values; rw [b _ cw, b _ cg, b' _ cw, b' _ cg, free_congr (σ := τ) fun q m => (b' _ (cb _ (fr q m))).trans (b _ (cb _ (fr q m))).symm, read_congr (σ := τ) fun y m k j d => ?_]
  have := (c4 y m).resolve_left (k ▸ hn) j d; rw [b j this, b' j this]

variable {G : Guide} {L : Layout} {part : KL.Part} {pub : Public} {H : Hints} {data : Leaves (ZMod p)}
@[simp] theorem tag_nil {s l} : tag s l = [] ↔ l = [] := by simp [tag]
theorem neat_val {laid q} (m : q ∈ neat laid) (e ρ) : sumT σ e q.1.terms ρ = sumT (fun _ => σ wts) e q.1.terms 0 := by
  obtain ⟨x, -, k⟩ := List.mem_filterMap.1 m
  obtain ⟨⟨-, -, a, b⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
  exact sumT_congr _ (fun j c => by rw [b j c]) (by simp [a]) fun _ _ _ _ => rfl
theorem defines_ok {R a s ts} (c : defines R a s ts) (h : R.Holds Gr σ 0 0) : ∃ vs : List Var, vs.Nodup ∧ tops vs = s ∧ ∀ e, Ok e → σ a (vs.map e) = sumT σ e ts 0 := by
  obtain ⟨x, m, k⟩ := List.any_eq_true.1 c
  split at k; swap; · cases k
  obtain ⟨-, a, b, k⟩ := of_decide_eq_true k
  exact ⟨_, a, b, fun e he => RulesKit.holds_leaf (k ▸ h.1 x m) he⟩
theorem only_ok {R : Props} {f} (h : R.Holds Gr σ 0 0) : (only R f).Holds Gr σ 0 0 := ⟨fun c m => h.1 c (List.mem_filter.1 m).1, h.2⟩
theorem shows_ok {R laid} (c : showsAll (neat laid) R) (h : R.Holds Gr σ 0 0) : Tidy (neat laid) (σ wts) := fun q m e he => by
  simp only [showsAll, List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem m), Bool.false_or, par_eq, List.all_map, Function.id_comp] at c
  replace h := only_ok (f := fun c => (ids c.terms.tail).all (· = wts)) h
  rw [← neat_val m e 0]
  rcases of_decide_eq_true (List.all_eq_true.1 c q m) with ⟨a, b⟩ | b
  · exact ⟨0, a.1, a.2, (h.1 _ b e he 0 fun _ _ => rfl).trans Int.cast_zero.symm⟩
  obtain ⟨d, k, b⟩ := List.any_eq_true.1 b
  split at b; swap; · cases b
  obtain ⟨a, b⟩ := of_decide_eq_true b
  obtain ⟨vs, -, rfl, is⟩ := defines_ok b (only_ok h)
  rw [← is e he, a]; exact h.2 _ k _ (In.env he vs)
theorem tidyLaw_ok {laid} {L : Law} (hp : Pub σ pub) (c : tidyLaw pub (neat laid) L) (t : Gr.Format (σ wts) → Tidy (neat laid) (σ wts)) (h : L.needs.Holds Gr σ 0 0) : L.gives.Holds Gr σ 0 0 := by
  simp only [tidyLaw, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at c
  replace t := t (h.2 _ c.1)
  have box {q a s f} (m : q ∈ neat laid) (d : defines (only L.needs f) a s q.1.terms) : withinF (σ a) s q.2.1 q.2.2 := by
    obtain ⟨vs, n, rfl, is⟩ := defines_ok d (only_ok h)
    exact RulesKit.all_env n fun e he => by rw [is e he, neat_val m]; exact t q m e he
  refine ⟨fun x m e he ρ _ => ?_, fun d m => ?_⟩
  · obtain ⟨q, k, a, rfl⟩ := c.2.1 x m
    obtain ⟨n, x, y, z⟩ := t q k e he
    rw [a] at x y; rw [show n = 0 from y.antisymm x, Int.cast_zero] at z
    exact (neat_val k e ρ).trans z
  have := c.2.2 d m
  split at this <;> simp only [List.any_eq_true, Option.any_eq_true, decide_eq_true_eq, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map, List.mem_range, reduceCtorEq] at this
  · obtain ⟨q, k, a, b⟩ := this
    have := box k b; rwa [a] at this
  obtain ⟨q, k, a, f, hf, b⟩ := this
  intro l hl
  obtain ⟨n, x, y, z⟩ := box k a l hl
  obtain ⟨v, hv, w⟩ := b (n - q.2.1).toNat (by omega)
  exact ⟨v, by omega, by rw [z, hp _ _ hf]; simp only [w]; congr 1; omega⟩
theorem spanLaw_ok {L : Law} (hp : Pub σ pub) (c : spanLaw pub L) (h : L.needs.Holds Gr σ 0 0) : L.gives.Holds Gr σ 0 0 := by
  simp only [spanLaw, decide_eq_true_eq, List.all_eq_true] at c
  refine ⟨by simp [c.1], fun d m => ?_⟩
  have := c.2 d m
  split at this; swap; · cases this
  simp only [decide_eq_true_eq, List.any_eq_true, Option.any_eq_true, List.all_eq_true, List.mem_range] at this
  obtain ⟨f, hf, b⟩ | ⟨x, k, b⟩ := this
  · rintro _ (_ | ⟨j, ⟨⟩⟩); exact ⟨_, (b _ (Nat.lt_succ_of_le j)).1, (b _ (Nat.lt_succ_of_le j)).2, by rw [hp _ _ hf]⟩
  split at b; swap; · cases b
  rename_i v _ u _ V _ y _ _ _
  simp only [decide_eq_true_eq, Option.any_eq_true, List.all_eq_true, List.mem_range] at b
  obtain ⟨⟨rfl, n, lo, hi⟩, ⟨f, hf, b⟩, q⟩ := b
  refine RulesKit.all_env (vs := [v]) (List.nodup_singleton v) fun e he => ?_
  have ne : v ≠ u := by rintro rfl; omega
  have z := h.1 x k; rw [q] at z
  rw [RulesKit.holds_leaf z he]
  have := he v
  by_cases c : e v = v.top
  · exact ⟨-y, lo, hi, by simp [one, Term.val, sumOver, Head.val, leaf, ne, c, ← n]⟩
  · exact ⟨_, (b (e v) (by omega)).1, (b (e v) (by omega)).2, by simp [one, Term.val, sumOver, Head.val, leaf, ne, c, hp _ _ hf, show e v ≤ u.top by omega]⟩
theorem laws_ok {D free laid} (c : lawsFaults G p part pub H D free (neat laid) = []) (hd : Pub data pub) : (∀ j ∈ pub.keys, j < far) ∧ ∀ σ : Leaves (ZMod p), (∀ j ∈ part.book.base, σ j = data j) →
    Pub σ pub ∧ (Picks σ free → Defs.Hold σ 0 D → (part.laws ≠ [] → Gr.Format (σ wts) → Tidy (neat laid) (σ wts)) → ∀ L ∈ part.laws, L.needs.Holds Gr σ 0 0 → L.gives.Holds Gr σ 0 0) := by
  simp only [lawsFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map] at c
  refine ⟨fun j m => (c.1 j m).2, fun σ h => ?_⟩
  have : Pub σ pub := fun j f k => by rw [h j (c.1 j (by simpa using Std.HashMap.mem_iff_isSome_getElem?.2 (by simp [k]))).1, hd j f k]
  refine ⟨this, fun maps hD tidy L m => ?_⟩
  have k := c.2 L m
  by_cases t : taped L; · exact fun _ => tapeLaw_ok this (need_nil.1 ((if_pos t).symm.trans k))
  rw [if_neg t] at k
  by_cases t : tidyLaw pub (neat laid) L; · exact tidyLaw_ok this t (tidy (List.ne_nil_of_mem m))
  rw [if_neg t] at k
  by_cases t : spanLaw pub L; · exact spanLaw_ok this t
  rw [if_neg t] at k
  split_ifs at k with a b b; rotate_left; · exact fun _ => dataLaw_ok this b
  · simp only [deep, decide_eq_true_eq, List.all_eq_true, Bool.and_eq_true, List.any_eq_true, Option.any_eq_true] at b
    refine fun _ => ⟨fun x m e he ρ _ => ?_, by simp [b.1]⟩
    obtain ⟨n, f, o, d, g, t, -, b⟩ := b.2 x m
    rw [n.1, cube, sumT_congr (ρ' := 0) _ (fun _ _ => rfl) (by simp [n.2]) fun _ _ _ _ => rfl]
    split at b; swap; · cases b
    rename_i a y
    obtain ⟨⟨key, two⟩, ⟨low, new⟩, b⟩ := of_decide_eq_true b
    have law := (maps d g).2 _ two key f o (a.val e) (y.val e)
    generalize (d.2.2.getD 1 pos).top = n, above x.terms = v at *
    have md : a.val e % (n + 1) = Aff.val e ⟨a.c, a.ms.filter (¬ n + 1 ∣ ·.1)⟩ := by
      rw [← Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((Aff.val_le he _).trans low))]
      refine Nat.ModEq.add_left _ ?_
      induction a.ms with
      | nil => rfl
      | cons z l ih => rw [List.filter_cons]; split_ifs with q; exacts [ih.add_left _, by simpa using ((Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right (by simpa using q) (e z.2))).add ih)]
    generalize Aff.mk a.c _ = u at *
    simp only [List.mem_append, not_or] at new
    have still {z : Aff} (h : ⟨n, v⟩ ∉ z.vars) (i) : z.val (Function.update e ⟨n, v⟩ i) = z.val e := z.congr fun w m => Function.update_of_ne (by rintro rfl; exact h m) ..
    have := (Eqn.opened_iff (σ := σ) (i := 0) Defs.hold_empty).1 (nil_of_terms b) e ⟨he, nofun⟩
    simpa [Nil, Head.val, Term.val, sumOver, prodF, law, md, still new.1.1, still new.1.2, still new.2] using this
  · exact lawFaults_ok this hD k
  simp only [twice, decide_eq_true_eq, List.all_eq_true, Bool.and_eq_true] at a
  refine fun _ => ⟨fun x m e he ρ _ => ?_, by simp [a.1]⟩
  obtain ⟨n, b⟩ := a.2 x m
  rw [n.1, cube, sumT_congr (ρ' := 0) _ (fun _ _ => rfl) (by simp [n.2]) fun _ _ _ _ => rfl]
  split at b; swap; · cases b
  obtain ⟨f, b⟩ := of_decide_eq_true b
  rename_i j _ _ _ _ _ _ _ _
  replace f (a x y) : σ j [a, x] * σ j [a, y] = (if x = y then 1 else 0) * σ j [a, y] := f.elim (fun f => by obtain ⟨q, g, rfl⟩ := List.mem_map.1 f; exact (maps q g).1 ..) fun f => by
    obtain ⟨s, g, f⟩ := (Option.any_eq_true ..).1 f
    obtain ⟨k, -⟩ := Option.isSome_iff_exists.1 f
    simp only [this _ _ g, k.2]; split_ifs <;> first | (simp; done) | omega
  have := (Eqn.opened_iff (σ := σ) (i := 0) Defs.hold_empty).1 (nil_of_terms b) e ⟨he, nofun⟩
  simp [Nil, Head.val, f] at this; split_ifs at this with k <;> simpa [k] using this
/-- The world of branch d. -/
def world (G : Guide) (L : Layout) (pub : Public) (H : Hints) (free : Free) (own : String → ℕ) (d : ℕ) (D : Data) (σ : Leaves (ZMod p)) : World :=
  least (values (stage G p (H.names d) D L d pub (H.defs pub) (H.data d) free (H.blocks d)) (H.views d).cells own σ)
theorem part_fine {free own owns} {bs : List Branch} {f : Branch → Data × List Tab × Rules} (c : partFaults G p L part pub H free own owns (bs.map f) = []) (hd : Pub data pub)
    (pr : (p : ℤ) = prime) (len : bs.length < p) (hw : ∀ j ∈ ids L.word, j = wts) : ((∀ j ∈ pub.keys, j < far) ∧ ∀ σ : Leaves (ZMod p), (∀ j ∈ part.book.base, σ j = data j) → Pub σ pub) ∧
    ∀ {d b}, bs[d]? = some b → (stage G p (H.names d) (f b).1 L d pub (H.defs pub) (H.data d) free (H.blocks d)).Fine p := by
  simp only [partFaults, parIdx_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at c
  obtain ⟨keys, laws⟩ := laws_ok (Gr := ⟨Nat.cast, fun a h b k => by
    have := Big.low (p := p); simp only [Set.mem_Iio] at h k; rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact id, 0, fun _ => True⟩) c.1.1.1 hd
  refine ⟨⟨keys, fun σ h => (laws σ h).1⟩, fun {d b} h => ?_⟩
  have := c.1.1.2 (_, (f b).2) (List.mem_of_getElem? (i := d) (by rw [List.getElem?_mapIdx, List.getElem?_map, h]; rfl))
  exact ⟨⟨rfl, (stage_blocks rfl).1, (stage_blocks rfl).2⟩, pr, (List.getElem?_eq_some_iff.1 h).1.trans len, hw, this, stage_defs keys rfl this⟩
theorem part_ok {free own owns} {bs : List Branch} {f : Branch → Data × List Tab × Rules} (c : partFaults G p L part pub H free own owns (bs.map f) = []) (hd : Pub data pub)
    (pr : (p : ℤ) = prime) (len : bs.length < p) (hw : ∀ j ∈ ids L.word, j = wts) (hF : ∀ w, Gr.Format w → Branched L bs w ∧ (part.laws ≠ [] → Tidy L.tidy w)) {E} (fr : ∀ q ∈ free, q.2.1 ∈ part.book.base) (hE : Gives data free E) (one : ∀ b ∈ bs, ∀ t ∈ (f b).2.1, t.One ((f b).1 ++ E) b.Format) :
    part.book.OneSetting Gr data ∧ ∀ σ : Leaves (ZMod p), (∀ j ∈ part.book.base, σ j = data j) → ∀ R ∈ part.rules, R.Holds Gr σ 0 0 → let d := L.branch (σ wts)
      ∃ b ∈ bs[d]?, ((∀ x ∈ (H.views d).cells, ∀ j ∈ ids x.body, j ∉ owns) ∧ R ∈ part.rules[d]? ∧ ∀ e, Ok e → sumT (fun _ => σ wts) e L.word 0 = d) ∧ Based ((f b).1 ++ E) (world G L pub H free own d (f b).1 σ) ∧ (f b).2.2.Hold (world G L pub H free own d (f b).1 σ) := by
  have fine := @(part_fine c hd pr len hw).2
  simp only [partFaults, parIdx_eq, List.append_eq_nil_iff, par_eq, List.flatten_eq_nil_iff, List.forall_mem_map, List.flatMap_eq_nil_iff, List.getElem?_mapIdx, List.getElem?_map] at c
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := c
  obtain ⟨keys, laws⟩ := laws_ok (Gr := Gr) c1 hd
  refine ⟨fun σ h => ⟨fun t m r x x' i hi => ?_, (laws σ h).2 (hE.congr fun q m => h _ (fr q m)).2 (Defs.hold_empty.addAll (publicDefs_all (laws σ h).1 _)) fun n f => (hF _ f).2 n⟩, fun σ h R m k => ?_⟩
  · have := c4 t m; split at this
    swap; · cases this
    rename_i A tb a
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at a
    obtain ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, _, a, rfl, rfl⟩ := a
    refine table_ok (fine hb) (tag_nil.1 this) (fun τ k => (laws τ fun j m => (k j m).trans (h j m)).1) (hE.congr fun q m => h _ (fr q m)) (one b (List.mem_of_getElem? hb) _ (List.mem_of_getElem? a)) (fun k w => ?_) r hi
    obtain ⟨b', x, y⟩ := (hF _ k).1
    have w : L.branch (σ wts) = (H.seats t).d := w
    rw [w, Option.mem_def, hb] at x; cases x; rwa [Layout.at, w] at y
  · obtain ⟨d, hd, rfl⟩ := List.getElem_of_mem m
    have := c3 _ (List.mem_mapIdx.2 ⟨d, hd, rfl⟩); split at this
    swap; · cases this
    rename_i A _ rules a
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at a
    obtain ⟨_, ⟨b, hb, rfl⟩, rfl, a⟩ := a
    simp only [tag_nil, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at this
    obtain ⟨w, r⟩ := (fine hb).rules ((fine hb).good (i := 0) (laws σ h).1 (said_true (laws σ h).1 k)) ((fine hb).defs _ _ _ values_reads (laws σ h).1) this.2
    obtain rfl : L.branch (σ wts) = d := w.1
    exact ⟨b, hb, ⟨this.1, List.getElem?_eq_getElem hd, w.2⟩, (fine hb).isBased (hE.congr fun q m => h _ (fr q m)), fun e he => by simpa [a, subBy, world] using (r e ⟨he, by simp⟩).2⟩

theorem keys_nodup (Z : Terms) : Z.keys.Nodup := by unfold Terms.keys; split_ifs <;> decide
theorem owns {Z : Terms} {ids : List ℕ} (pr : (p : ℤ) = prime) (n : ids.Nodup) (len : ids.length = Z.keys.length) {own} {U : Nm → List ℕ → ZMod p} (h : ∀ j ∈ ids, σ j = Z.leaves ids own j)
    (hU : ∀ key, U ⟨.own, 0, key⟩ = σ (ids.getD (Z.keys.idxOf key) mask) := by exact fun _ => rfl) : Owns Z (least U) own := fun key m l => by
  have a := List.idxOf_lt_length_of_mem m
  rw [← pr, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [least, hU, len, a, h, Terms.leaves, n.idxOf_getElem]
theorem reading_eq {Z : Terms} {ids : List ℕ} {told} (ol : ids.length = Z.keys.length) (h : Z.keys[ids.idxOf told]? = some "verdict") (slot v : ℕ) :
    ∀ j ∈ ids, update (Z.unveil ids slot : Leaves (ZMod p)) told (fun _ => v) j = Z.leaves ids (unveilOwn slot v) j := fun j m => by
  funext l
  by_cases c : j = told
  · simp [c, Terms.leaves, h, unveilOwn]
  · have : Z.keys[ids.idxOf j]?.getD "" ≠ "verdict" := fun k => c <| by
      obtain ⟨t, h⟩ := List.getElem?_eq_some_iff.1 h
      rw [List.getElem?_eq_getElem (ol ▸ List.idxOf_lt_length_of_mem m), Option.getD_some, ← h, (keys_nodup Z).getElem_inj_iff] at k
      exact (List.idxOf_inj m).1 k
    simp [c, Terms.leaves, Terms.unveil, unveilOwn, this]
/-- What a branch owes in all modes, each with these further data, if its worlds also have P and Q. -/
structure OwesIf (P Q : World → Prop) (b : Branch) (M : Modes p) (E : M.Mode → Data) (Z : Terms) (slots verdicts : ℕ) : Prop where
  format : ∀ W, Based b.onceData W → b.once.Hold W → P W → b.Format W.weights
  one : ∀ L, ∀ t ∈ b.tabs, t.One (b.data ++ E L) b.Format
  claim : ∀ L W i prompt reply, i < slots → (request prompt reply).Valid Z → Owns Z W (M.own L (request prompt reply) i) →
    Based (b.data ++ E L) W → b.Format W.weights → b.rules.Hold W → Q W → b.claim W.weights prompt reply
  right : ∀ L W W' i prompt reply verdict, i < slots → verdict < verdicts → (request prompt reply).Valid Z → Owns Z W (M.own L (request prompt reply) i) →
    Owns Z W' (unveilOwn i verdict) → (∀ n, n.kind ≠ .own → W' n = W n) → Based (b.data ++ E L) W → Based (b.data ++ E L) W' → b.Format W.weights →
    b.rules.Hold W → b.rules.Hold W' → Q W → b.IsRight W.weights W.guard prompt reply verdict
structure Owes (b : Branch) (M : Modes p) (E : M.Mode → Data) (Z : Terms) (slots verdicts : ℕ) : Prop where
  format : ∀ W, Based b.onceData W → b.once.Hold W → b.Format W.weights
  one : ∀ L, ∀ t ∈ b.tabs, t.One (b.data ++ E L) b.Format
  claim : ∀ L W i prompt reply, i < slots → (request prompt reply).Valid Z → Owns Z W (M.own L (request prompt reply) i) →
    Based (b.data ++ E L) W → b.Format W.weights → b.rules.Hold W → b.claim W.weights prompt reply
  right : ∀ L W W' i prompt reply verdict, i < slots → verdict < verdicts → (request prompt reply).Valid Z → Owns Z W (M.own L (request prompt reply) i) →
    Owns Z W' (unveilOwn i verdict) → (∀ n, n.kind ≠ .own → W' n = W n) → Based (b.data ++ E L) W → Based (b.data ++ E L) W' → b.Format W.weights →
    b.rules.Hold W → b.rules.Hold W' → b.IsRight W.weights W.guard prompt reply verdict
def Files.lawful (X : Files) (keep : Law → Bool) : Files := { X with batch := { X.batch with laws := X.batch.laws.filter keep } }
/-- The bridge, with some laws and two properties of the worlds shown apart. -/
theorem soundIf {keep} {P Q : ℕ → World → Prop} {X : Files} {h : X.modulus = p} {o g : Leaves (ZMod p)} {M : Modes p} {E Z bs h₁ h₂ h₃} (c : faults G (X.lawful keep) Z bs h₁ h₂ h₃ = []) (ho : Pub o X.onceData)
    (hb : ∀ L, Pub (M.data L) X.batchData ∧ Gives (M.data L) X.free (E L)) (hg : Pub g X.guardData) (forced : ∀ d : ℕ, ∀ b ∈ bs[d]?, OwesIf (P d) (Q d) b M E Z X.slots X.verdicts) {Fm Sh : (List ℕ → ZMod p) → Prop} (narrow : ∀ w, Fm w → Format X.layout bs w)
    (whole : ∀ w, Format X.layout bs w → (∀ e, Ok e → sumT (fun _ => w) e X.layout.word 0 = X.layout.branch w) → ∀ σ : Leaves (ZMod p), σ wts = w → ∀ R ∈ X.once.rules[X.layout.branch w]?, (∀ c ∈ R.claims, c.Holds σ 0 0) → Fm w)
    (shaped : ∀ σ : Leaves (ZMod p), (∀ j ∈ X.guard.once.book.base, σ j = g j) → ∀ R ∈ X.guard.once.rules, R.Holds { Gr with Format := Sh } σ 0 0 → Sh (σ wts))
    (laws : ∀ L (σ : Leaves (ZMod p)), (∀ j ∈ X.batch.book.base, σ j = M.data L j) → ∀ x ∈ X.batch.laws, ¬ keep x → x.needs.Holds { Gr with Format := Fm } σ 0 0 → x.gives.Holds { Gr with Format := Fm } σ 0 0)
    (hP : ∀ (σ : Leaves (ZMod p)) (d : ℕ), (∀ j ∈ X.once.book.base, σ j = o j) → ∀ b ∈ bs[d]?, ∀ R ∈ X.once.rules[d]?, R.Holds { Gr with Format := Fm } σ 0 0 → P d (world G X.layout X.onceData h₁ [] (fun _ => wts) d b.onceData σ))
    (hQ : ∀ L (σ : Leaves (ZMod p)) (d : ℕ), (∀ j ∈ X.batch.book.base, σ j = M.data L j) → ∀ b ∈ bs[d]?, ∀ R ∈ X.batch.rules[d]?, R.Holds { Gr with Format := Fm } σ 0 0 →
      Q d (world G X.layout X.batchData h₂ X.free (fun key => X.ownIds.getD (Z.keys.idxOf key) mask) d b.data σ)) :
    let S : Guarded p := { systemAt X h Gr o g M Z bs with Format := Fm, Shaped := Sh }; S.Settled ∧ S.Forces := by
  intro S
  simp only [faults, show (X.lawful keep).modulus = p from h, List.append_eq_nil_iff, tag_nil, need_nil, decide_eq_true_eq, List.forall_mem_cons] at c
  obtain ⟨⟨⟨⟨pr, len, hw, ⟨nd, tidy⟩, ol, ⟨cw, cg, cb⟩, told, nt, fr⟩, c1⟩, c2⟩, c3⟩ := c
  obtain ⟨a1, a2⟩ := part_ok (Gr := S.toGround) c1 ho pr len hw (narrow · · |>.imp_right fun t _ => t) (E := []) nofun ⟨nofun, nofun⟩ nofun
  have B (L) := part_ok (Gr := S.toGround) c2 (hb L).1 pr len hw (narrow · · |>.imp_right fun t _ => t) (fun q m => (fr q m).2) (hb L).2 fun b m => let ⟨d, k⟩ := List.getElem?_of_mem m; (forced d b k).one L
  have input {L slot prompt reply mine} (k : (systemAt X h Gr o g M Z bs).input L slot prompt reply = some mine) :
      (request prompt reply).Valid Z ∧ Z.leaves X.ownIds (M.own L (request prompt reply) slot) = mine := by simpa [System.input, systemAt] using k
  have format {w : List ℕ → ZMod p} {b} (k : Format X.layout bs w) (m : b ∈ bs[X.layout.branch w]?) : b.Format (X.layout.at .weight w w) := by
    obtain ⟨b', x, y⟩ := k.1; rwa [Option.mem_unique m x]
  refine ⟨⟨⟨a1, fun L σ k => ((B L).1 σ k).imp_right fun a x m => if y : keep x then a x (List.mem_filter.2 ⟨m, y⟩) else laws L σ k x m y⟩, fun σ k => ⟨?_, ((laws_ok (laid := []) c3 hg).2 σ k).2 nofun Defs.hold_empty fun _ _ => nofun⟩, nofun⟩, ⟨fun σ k R m r => ?_, fun L slot prompt reply mine σ s i k ow F R m r => ?_⟩, ⟨shaped, nofun⟩,
    fun L slot prompt reply mine v σ σ' s hv i k same ow F _ ⟨R, m, r⟩ ⟨R', m', r'⟩ => ?_⟩
  · intro t m; exact absurd (show t ∈ (X.lawful keep).guard.once.tables from m) (by simp [nt])
  · obtain ⟨b, x, ⟨-, u, v⟩, y, z⟩ := a2 σ k R m r
    exact whole _ ⟨⟨b, x, (forced _ b x).format _ (by rwa [List.append_nil] at y) z (hP σ _ k b x R u r)⟩, shows_ok (List.all_eq_true.1 tidy R m) r⟩ v σ rfl R u r.1
  · obtain ⟨b, x, ⟨-, u, -⟩, y, z⟩ := (B L).2 σ k R m r
    obtain ⟨valid, rfl⟩ := input (L := L) i
    exact ⟨b, x, (forced _ b x).claim L _ slot _ _ s valid (by exact owns pr nd ol (List.forall_mem_map.2 ow)) y (format (narrow _ F) x) z (hQ L σ _ k b x R u r)⟩
  · obtain ⟨b, x, ⟨cells, u, -⟩, y, z⟩ := (B L).2 σ k R m r
    obtain ⟨b', x', -, y', z'⟩ := (B L).2 σ' (fun j m => (same j (cb j m)).trans (k j m)) R' m' r'
    rw [same _ cw] at x' y' z'; cases Option.mem_unique x x'
    obtain ⟨valid, rfl⟩ := input (L := L) i
    refine ⟨b, x, (forced _ b x).right L _ _ slot _ _ v s hv valid (owns pr nd ol (List.forall_mem_map.2 fun q m => (ow q m).1))
      (owns pr nd ol (List.forall_mem_map.2 fun q m => (ow q m).2.trans ?_)) (fun n hn => ?_) y y' (format (narrow _ F) x) z z' (hQ L σ _ k b x R u r)⟩
    · exact reading_eq ol (told.resolve_left (Nat.ne_zero_of_lt hv)) slot v _ (List.mem_map_of_mem m)
    · unfold least values; rw [same _ cw, same _ cg, free_congr (σ := σ) fun q m => same _ (cb _ (fr q m).2), read_congr (σ := σ) fun y m _ j d => same j (cells y m j d)]
      cases k : n.kind <;> first | rfl | exact absurd k hn
/-- **The bridge.** -/
theorem soundWith {X : Files} {h : X.modulus = p} {o g : Leaves (ZMod p)} {M : Modes p} {E Z bs h₁ h₂ h₃} (c : faults G X Z bs h₁ h₂ h₃ = []) (ho : Pub o X.onceData)
    (hb : ∀ L, Pub (M.data L) X.batchData ∧ Gives (M.data L) X.free (E L)) (hg : Pub g X.guardData) (forced : ∀ b ∈ bs, Owes b M E Z X.slots X.verdicts) {Fm Sh : (List ℕ → ZMod p) → Prop} (narrow : ∀ w, Fm w → Format X.layout bs w)
    (whole : ∀ w, Format X.layout bs w → (∀ e, Ok e → sumT (fun _ => w) e X.layout.word 0 = X.layout.branch w) → ∀ σ : Leaves (ZMod p), σ wts = w → ∀ R ∈ X.once.rules[X.layout.branch w]?, (∀ c ∈ R.claims, c.Holds σ 0 0) → Fm w)
    (shaped : ∀ σ : Leaves (ZMod p), (∀ j ∈ X.guard.once.book.base, σ j = g j) → ∀ R ∈ X.guard.once.rules, R.Holds { Gr with Format := Sh } σ 0 0 → Sh (σ wts)) :
    let S : Guarded p := { systemAt X h Gr o g M Z bs with Format := Fm, Shaped := Sh }; S.Settled ∧ S.Forces :=
  soundIf (keep := fun _ => true) (P := fun _ _ => True) (Q := fun _ _ => True) (by rwa [Files.lawful, List.filter_true]) ho hb hg (fun _ b m => have := forced b (List.mem_of_getElem? m)
    ⟨fun W a b _ => this.format W a b, this.one, fun _ _ _ _ _ a b c d e f _ => this.claim _ _ _ _ _ a b c d e f, fun _ _ _ _ _ _ _ a b c d e f g h i j k _ => this.right _ _ _ _ _ _ _ a b c d e f g h i j k⟩)
    narrow whole shaped (fun _ _ _ _ _ a => absurd rfl a) (by simp) (by simp)
end KL.Bridge
