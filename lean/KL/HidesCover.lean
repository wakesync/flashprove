-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesCover.lean: every item has a seed, and the seeds are uniform. -/
import KL.HidesRows
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p] {cfg : Config} {G : Ground p} {tosses : Tosses} {slots size : ℕ} {ω : Leaves (ZMod p)}
variable {h : Mind} {σ₀ σ : Tape p slots size → Leaves (ZMod p)} {I : List ℕ} {S : Programs} {batch : Bool}
/-- Row r of a root, or a folded tree's message, and the point of word r of a leaf. -/
def Item.plain : Item → Prop | .value _ | .told .. => True | .rows id .. | .entry id _ => width id = 16 | .residue .. | .pair .. => False
theorem Priv.slotOf (a : Priv ω h σ₀ σ I) {x shape slot} (e : h.look.slotOf x shape = some slot) : slot < slots ∧ volume shape ≤ size ∧ ∀ t, σ t x = tapeLeaf t slot shape := by
  obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  cases how <;> try cases e2
  obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e2
  obtain ⟨-, _, _, -, ok, hx⟩ := a.made _ (mem_of_lookup e1)
  exact ⟨(of_decide_eq_true ok).1, (of_decide_eq_true ok).2, hx⟩
theorem Priv.lead (a : Priv ω h σ₀ σ I) {ts c now ρ} (e : h.look.lead ts = some c) (live : Lively now ρ) (past : ∀ k ∈ names ts, k.1 < now) : c.1 < slots ∧ volume [] ≤ size ∧
    ∀ t t', (∀ s < c.2, Same t t' s) → sumT (σ t) (fun _ => 0) ts ρ = sumT (σ t') (fun _ => 0) ts ρ → tapeLeaf t c.1 [] [] = tapeLeaf t' c.1 [] [] := by
  have key {x j rest} (e : ((h.made.lookup x).bind fun | .scalars slot top => if j ≤ top then (h.look.bound rest).map (slot + j, ·) else none | _ => none) = some c) :
      c.1 < slots ∧ volume [] ≤ size ∧ (∀ t, σ t x [j] = tapeLeaf t c.1 [] []) ∧ ∀ t t', (∀ s < c.2, Same t t' s) → sumT (σ t) (fun _ => 0) rest = sumT (σ t') (fun _ => 0) rest := by
    obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e2
    obtain ⟨le, e3⟩ := Option.ite_none_right_eq_some.1 e2
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e3
    obtain ⟨-, _, _, -, ok, hx⟩ := a.made _ (mem_of_lookup e1)
    have ok := of_decide_eq_true ok
    exact ⟨by omega, ok.2, fun t => (congrFun (hx t) _).trans (if_pos (In.single le)), fun t t' s => (a.bound hd).2 t t' s _ (fun _ x => x) _ ok_zero⟩
  unfold Look.lead at e; split at e
  · refine (key e).imp_right (.imp_right fun ⟨b, d⟩ t t' s eq => ?_)
    simpa [d t t' s, b, Aff.val] using eq
  · rename_i k _ _ _ _
    obtain ⟨rfl, e'⟩ := Option.ite_none_right_eq_some.1 e
    refine (key e').imp_right (.imp_right fun ⟨b, d⟩ t t' s eq => ?_)
    have := live k (past k (by simp [names, Head.names]))
    simp only [d t t' s, sumT_cons, Term.val_flat, prodF_cons, prodF_nil, val_coin, Head.val_pow, Head.val_leaf, List.map_cons, List.map_nil, Aff.val, num, List.sum_nil, add_zero, b] at eq
    refine mul_right_cancel₀ (mul_ne_zero this.1 (sub_ne_zero.2 this.2)) ?_
    push_cast at eq
    linear_combination eq
  · cases e
theorem Priv.cover (a : Priv ω h σ₀ σ I) (b : Based G h σ S batch) {all : List (Showing p)} {extra : ℕ → Finset ℕ}
    (showing : ∀ u ∈ all, ∀ q, h.look.rowsOf S batch u.f = some q → ∀ t, σ t u.id = encoded u.count q.2.1 (q.2.2.map (·.cnt)).sum u.x (beyond u.skip (σ t q.1)))
    {item : Item} (plain : item.plain) (few : ∀ f lo cnt T, item = .rows f lo cnt T → (pointsOf all f).length + #(extra f) ≤ T)
    (pad : ∀ f lo cnt T, item = .rows f lo cnt T → Padded all f T #(extra f)) {c} (e : h.look.cover S batch item = some c) :
    ∃ shape, c.1 < slots ∧ volume shape ≤ size ∧ ∃ y : Tape p slots size → List ℕ → ZMod p,
      (∀ t t', (∀ s < c.2, Same t t' s) → ∀ l, In l shape → y t l = y t' l → tapeLeaf t c.1 shape l = tapeLeaf t' c.1 shape l) ∧
      ∀ t seed, seed shape = clip shape (y t) → item.Fits h.z all (σ t) seed ∧ item.Spare G h.z extra (σ t) seed := by
  cases item
  case residue | pair => exact plain.elim
  case told id src spare =>
    obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    split at e2; swap; · cases e2
    obtain ⟨⟨rfl, hf⟩, e3⟩ := Option.ite_none_right_eq_some.1 e2
    obtain ⟨slot, e4, rfl⟩ := Option.map_eq_some_iff.1 e3
    obtain ⟨-, now, ρ, -, ok, val⟩ := a.made _ (mem_of_lookup e1)
    refine ⟨[], (a.slotOf e4).1, (a.slotOf e4).2.1, (tapeLeaf · slot []), fun _ _ _ _ _ x => x, fun t seed _ => ⟨?_, trivial⟩⟩
    rw [Item.Fits, show h.z.fixed.lookup id = _ from hf, show σ t id = _ from val t]
    exact clip_congr fun l hl => by simp [map_envAt (of_decide_eq_true ok).2.1 hl]
  case entry id n =>
    obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    replace plain : width id = 16 := plain
    cases how <;> simp only [if_pos plain, reduceCtorEq] at e2
    rename_i es
    obtain ⟨ts, e3, e4⟩ := Option.bind_eq_some_iff.1 e2
    obtain ⟨-, now, ρ, live, ok, val⟩ := a.made _ (mem_of_lookup e1)
    obtain ⟨h1, h2, h3⟩ := a.lead e4 live fun k hk => ((of_decide_eq_true ok).1 k (mem_names.2 ((mem_names.1 hk).imp fun _ => .imp_left fun x =>
      List.mem_flatten.2 ⟨_, List.mem_of_getElem? e3, x⟩))).resolve_right nofun
    have lt := (List.getElem?_eq_some_iff.1 e3).1
    refine ⟨[], h1, h2, fun t _ => sumT (σ t) (fun _ => 0) ts ρ, fun t t' s l hl => by cases hl; exact h3 t t' s, fun t seed hs => ⟨fun l => ?_, trivial⟩⟩
    rw [if_pos plain, hs, show σ t id = _ from val t]
    cases l
    · exact (if_pos (In.single (by omega))).trans (by simp [e3, clip])
    · exact (if_neg fun x => by simpa using x.length_eq).trans (if_neg nofun).symm
  case value id =>
    obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨hf, e3⟩ := Option.ite_none_left_eq_some.1 e2
    obtain ⟨-, now, ρ, live, ok, val⟩ := a.made _ (mem_of_lookup e1)
    replace val : ∀ t, σ t id = _ := val
    replace hf : h.z.fixed.lookup id = how.shape := not_not.1 hf
    have fits {shape} (x : how.shape = some shape) (t seed) (hs : seed shape = clip shape (σ t id)) : (Item.value id).Fits h.z all (σ t) seed ∧ (Item.value id).Spare G h.z extra (σ t) seed :=
      ⟨by simp only [Item.Fits, hf, x, Option.getD_some, hs]; rw [val, How.clip_val x], trivial⟩
    split at e3
    · cases e3; exact ⟨_, (of_decide_eq_true ok).1, (of_decide_eq_true ok).2, (σ · id), fun t t' _ l _ eq => by simpa only [val, How.val] using eq, fits rfl⟩
    · obtain ⟨h1, h2, h3⟩ := a.lead e3 live fun k hk => ((of_decide_eq_true ok).1.1 k hk).resolve_right nofun
      exact ⟨[], h1, h2, (σ · id), fun t t' s l hl eq => by cases hl; exact h3 t t' s ((congrFun (val t) _).symm.trans (eq.trans (congrFun (val t') _))), fits rfl⟩
    · rename_i ps x _ rest _
      simp only [Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e3
      obtain ⟨rfl, slot, e4, d, hd, rfl⟩ := e3
      obtain ⟨h1, h2, hx⟩ := a.slotOf e4
      refine ⟨_, h1, h2, (σ · id), fun t t' s l hl eq => ?_, fits rfl⟩
      dsimp only at eq
      rw [val t, val t'] at eq
      simpa [How.val, bodyVal, clip_in _ hl, (a.bound hd).2 t t' s _ (fun _ x => x) _ (ok_envAt hl), map_envAt (of_decide_eq_true ok).2.1 hl, hx] using eq
    · cases e3
  case rows f lo cnt T =>
    replace plain : ¬width f ≠ 16 := not_not.2 plain
    simp only [Look.cover, if_neg plain, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
    obtain ⟨q, e4, u, e6, ⟨rfl, rfl, pos⟩, slot, e7, d, hd, rfl⟩ := e
    obtain ⟨h1, h2, hx⟩ := a.slotOf e7
    refine ⟨_, h1, h2, ?_⟩
    obtain ⟨short, n, hn, coded⟩ := a.coded b e4
    have st (t) := stacked_at (len := q.2.1) (σ := σ t) (mem_of_lookup e6)
    obtain ⟨k, skips, room⟩ := pad _ _ _ _ rfl
    have part (g : Showing p → Bool) : (pointsOf (all.filter g) f).toFinset ⊆ (pointsOf all f).toFinset := fun x m =>
      let ⟨v, hv, m⟩ := List.mem_flatMap.1 (List.mem_toFinset.1 m); List.mem_toFinset.2 (List.mem_flatMap.2 ⟨v, List.mem_of_mem_filter hv, m⟩)
    have le : k ≤ u.T := by omega
    choose poly hpoly hpast using pad_reaches u.T k ((pointsOf (all.filter (!·.ans)) f).toFinset ∪ (extra f).image fun place => domLeaf G [place]) (pointsOf (all.filter (·.ans)) f).toFinset
      (room.imp (fun zero => ⟨zero, (card_le_card (union_subset (union_subset_union (part _) subset_rfl) ((part _).trans subset_union_left))).trans
        ((card_union_le _ _).trans ((add_le_add (List.toFinset_card_le _) card_image_le).trans (few _ _ _ _ rfl)))⟩) fun room =>
        ⟨(card_union_le _ _).trans ((add_le_add (List.toFinset_card_le _) card_image_le).trans room.1), (Nat.add_le_add_right (List.toFinset_card_le _) _).trans room.2⟩) (q.2.1 - u.T)
    refine ⟨fun t l => σ t u.τ l + poly (fun c => σ t u.load [c, l.getD 1 0]) (l.headD 0), fun t t' same l hl eq => ?_, fun t seed hs => ?_⟩
    · dsimp only at eq ⊢
      rwa [(a.deps hd _ List.mem_cons_self).2 t t' same, add_left_inj, hx, hx] at eq
    have key {r} (hr : r < u.cnt) {x j} (hj : j ≤ u.T) (reach : pastF (poly fun c => σ t u.load [c, r]) j u.T x = ∑ c ∈ range (q.2.1 - u.T), σ t u.load [c, r] * x ^ (u.T + c)) :
        pastF (fun c => σ t q.1 [c, lo + r]) j q.2.1 x = pastF (fun c => seed [u.T - 1, u.cnt - 1] [c, r]) j u.T x := by
      rw [(coded t).1, funext fun c => (st t).2.2 c r hr, past_joined (short _ (st t).1) hj hr, hs, ← reach, pastF, pastF, pastF, ← sum_add_distrib]
      refine sum_congr rfl fun c hc => ?_
      have := mem_range.1 hc
      rw [clip_in _ (In.pair (by omega) (by omega)), add_mul]; rfl
    refine ⟨fun v hv hf => (if_neg plain).mpr fun l r hr => ?_, fun place hp i j hf le r hr => (if_neg plain).mpr ?_⟩
    · rw [showing v hv q (hf ▸ e4)]
      refine encoded_shift hr (st t).2.1 (fun i hi => (CodesKit.pastF_cut ..).symm.trans (Eq.trans ?_ (CodesKit.pastF_cut ..))) l
      have mem (g : Showing p → Bool) (yes : g v) : v.x [i] ∈ (pointsOf (all.filter g) f).toFinset := List.mem_toFinset.2 (List.mem_flatMap.2 ⟨v, List.mem_filter.2 ⟨hv, yes⟩, by
        rw [if_pos hf]; exact List.mem_map_of_mem (List.mem_range.2 hi)⟩)
      rw [skips v hv hf]
      split
      · exact key hr le (hpast _ _ (mem _ ‹_›))
      · exact key hr (Nat.zero_le _) ((CodesKit.pastF_zero ..).trans (hpoly _ _ (mem_union_left _ (mem _ (by simpa using ‹¬v.ans = true›)))))
    · obtain rfl : i = n := (List.cons.inj (fixed_unique b.apart hf hn)).1
      have := (st t).2.1
      rw [(coded t).2, encoded_at (by omega) (by omega), ← CodesKit.pastF_zero, ← CodesKit.pastF_zero]
      exact key hr (Nat.zero_le _) ((CodesKit.pastF_zero ..).trans (hpoly _ _ (mem_union_right _ (mem_image_of_mem _ hp))))
theorem seed_vector {slot shape} (h1 : slot < slots) (h2 : volume shape ≤ size) (y : Tape p slots size → List ℕ → ZMod p) :
    ∃ v : Tape p slots size → Fin size → ZMod p × HashCore.Bf, (∀ t t', v t = v t' → (∀ l, In l shape → y t l = y t' l → tapeLeaf t slot shape l = tapeLeaf t' slot shape l) → Same t t' slot) ∧
      ∀ t {n} (seeds : Tape p n size) (j : Fin n), seeds j = v t → tapeLeaf seeds j shape = clip shape (y t) := by
  refine ⟨fun t n => (box shape)[n.1]?.elim (t ⟨slot, h1⟩ n) (y t ·, (t ⟨slot, h1⟩ n).2), fun t t' e g _ => funext fun n => ?_, fun t n seeds j e => clip_congr fun l hl => ?_⟩
  · have e := congrFun e n
    dsimp only at e
    cases u : (box shape)[n.1]? with
    | none => simpa only [u, Option.elim] using e
    | some l =>
      have hl := mem_box.1 (List.mem_of_getElem? u)
      have same : n.1 = flat shape l := (List.getElem?_inj (List.getElem?_eq_some_iff.1 u).1 (box_nodup _)).1 (u.trans (box_flat hl).symm)
      simp only [u, Option.elim, Prod.mk.injEq] at e
      exact Prod.ext (by simpa only [tapeLeaf, clip_in _ hl, ← same, dif_pos (And.intro h1 n.2)] using g l hl e.1) e.2
  · rw [dif_pos ⟨j.2, (flat_lt hl).trans_le h2⟩, e]
    simp only [box_flat hl, Option.elim]
theorem ext_words {a : List ℕ → ZMod p} {l} {b : ℕ → HashCore.Bf} (e : ∀ k < extTop + 1, a (l ++ [k]) = ((b k).toNat : ℕ)) : Bin.ext a l = .of b :=
  (sum_congr rfl fun k hk => by rw [e k (mem_range.1 hk), word_back]; rfl).trans (Ef.of_sum b).symm
theorem sumT_each {F : Type} [Field F] {τ τ' : Leaves F} {ρ ρ' ts} (g : ∀ u ∈ ts, ∀ e, Ok e → ∀ f ∈ Term.fs u, f.1.val τ ρ (f.2.map (Aff.val e)) = f.1.val τ' ρ' (f.2.map (Aff.val e))) :
    sumT τ (fun _ => 0) ts ρ = sumT τ' (fun _ => 0) ts ρ' :=
  congrArg List.sum (List.map_congr_left fun u hu => congrArg _ (sumOver_congr _ ok_zero fun e he _ => congrArg List.prod (List.map_congr_left (g u hu e he))))
theorem Priv.boundE (a : Priv ω h σ₀ σ I) {ts : List Term} {d} (hd : ((ts.flatMap (·.fs)).mapM h.look.reachE).map most = some d) {t t'} (s : ∀ s < d, Same t t' s) :
    sumT (Bin.view (σ t)) (fun _ => 0) ts (coinsAt (Bin.view (σ t))) = sumT (Bin.view (σ t')) (fun _ => 0) ts (coinsAt (Bin.view (σ t'))) := by
  refine sumT_each fun u hu e he f hf => ?_
  obtain ⟨n, le, g⟩ := most_some hd f (List.mem_flatMap_of_mem hu hf)
  unfold Look.reachE at g; split at g
  · rename_i i x slot top m
    obtain ⟨two, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 g
    obtain ⟨-, _, _, -, -, v⟩ := a.made _ (mem_of_lookup m)
    replace v : ∀ t, σ t (i / 8) = _ := v
    have := x.val_le he
    simp only [Head.val, Bin.view, two, Bin.ext, v, How.val, clip, List.map_cons, List.cons_append, List.headD_cons, wordsOf, (s (slot + x.val e) (by omega)).leaf]
  · have := under_congr fun i hi => (a.deps g i hi).2 t t' fun j hj => s j (hj.trans_le le)
    exact Head.congr _ (fun i hi => this i (List.mem_append_left _ hi)) (fun k hk => by unfold coinsAt; rw [this _ (List.mem_append_right _ (List.mem_map_of_mem hk))]) _
def pointsF (all : List (Showing p)) (f : ℕ) : List E := all.flatMap fun q => if q.f = f then
  if q.ans then (List.range (foldTop + 1)).map q.four else (List.range (q.count - 1 + 1)).flatMap fun a => (List.range 16).map fun r => .ofB (Fold.pt (q.place a) r) else []
theorem pointsF_cost (all : List (Showing p)) (f) : ∑ v ∈ (pointsF all f).toFinset, Fold.cost v ≤ 16 * (pointsOf all f).length := by
  refine (Fold.cost_list _).trans ?_
  induction all with
  | nil => rfl
  | cons q l ih =>
    simp only [pointsF, pointsOf, List.flatMap_cons, List.map_append, List.sum_append, List.length_append, mul_add] at ih ⊢
    refine add_le_add ?_ ih
    split_ifs
    · refine (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun v _ => Fold.cost_le v)).trans ?_
      have : (foldTop + 1) * (extTop + 1) ≤ 16 := by decide
      simp only [List.length_map, List.length_range, smul_eq_mul]; omega
    · refine (List.sum_le_card_nsmul _ 1 (List.forall_mem_map.2 (List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => (Fold.cost_word _).le))).trans ?_
      simp [List.length_flatMap, mul_comm]
    · rfl
theorem foldFrom_zero (w : List ℕ → ZMod p) (len) : foldFrom 0 w len = foldE w len := by rw [foldFrom, Fold.past_none, foldE]
theorem pointsF_part {all : List (Showing p)} {g f v} (m : v ∈ pointsF (all.filter g) f) : v ∈ pointsF all f :=
  let ⟨q, hq, m⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨q, List.mem_of_mem_filter hq, m⟩
theorem folds_congr {all : List (Showing p)} {q} (hq : q ∈ all) {len len' w w'}
    (h : ∀ v ∈ pointsF all q.f, foldFrom (p := p) (if q.ans then 16 * q.skip else 0) w len v = foldFrom (p := p) (if q.ans then 16 * q.skip else 0) w' len' v) : q.folds len w = q.folds len' w' := by
  replace h v (m) := h v (List.mem_flatMap.2 ⟨q, hq, (if_pos rfl).symm ▸ m⟩)
  unfold Showing.folds; split <;> rename_i c <;> refine clip_congr fun l hl => ?_ <;> obtain ⟨x, hx, y, hy, rfl⟩ := hl.two
  · simp only [if_pos c] at h
    exact congrArg (fun v : E => (((v.co y).toNat : ℕ) : ZMod p)) (h _ (List.mem_map_of_mem (List.mem_range.2 (by simpa using Nat.lt_succ_of_le hx))))
  · simp only [if_neg c, foldFrom_zero] at h
    exact congrArg (fun v : E => ((v.c0.toNat : ℕ) : ZMod p)) (h _ (List.mem_flatMap.2 ⟨x, List.mem_range.2 (by omega), List.mem_map_of_mem (List.mem_range.2 (by simpa using Nat.lt_succ_of_le hy))⟩))
theorem Priv.coverG (a : Priv ω h σ₀ σ I) {all : List (Showing p)} {extra : ℕ → Finset ℕ} {id n c} (e : h.look.cover S batch (.pair id n) = some c) :
    ∃ shape, (c.1 < slots ∧ volume shape ≤ size ∧ size ≤ 2 ^ 64) ∧ ∃ y : Tape p slots size → List ℕ → HashCore.Bf,
      (∀ t t', (∀ s < c.2, Same t t' s) → (∀ l, In l shape → y t l = y t' l) → ∀ l, In l shape → wordsOf (tapeLeaf t c.1) shape l = wordsOf (tapeLeaf t' c.1) shape l) ∧
      ∀ t seed, wordsOf seed shape = clip shape (fun l => ((y t l).toNat : ZMod p)) → (Item.pair id n).Fits h.z all (σ t) seed ∧ (Item.pair id n).Spare G h.z extra (σ t) seed := by
  obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
  cases how <;> try cases e2
  rename_i m es
  simp only [Option.bind_eq_some_iff] at e2
  obtain ⟨⟨j, u, rest⟩, e3, how, e4, e5⟩ := e2
  cases how <;> try cases e5
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e5
  obtain ⟨le, d, hd, rfl⟩ := e5
  rename_i slot top
  obtain ⟨-, _, _, -, -, val⟩ := a.made _ (mem_of_lookup e1)
  obtain ⟨-, _, _, -, ok, hx⟩ := a.made _ (mem_of_lookup e4)
  have ok := of_decide_eq_true ok
  have lt := (List.getElem?_eq_some_iff.1 e3).1
  have h1 : slot + j < slots := by omega
  have h2 : volume [1] ≤ size := ok.2.1
  have mask t : viewG (σ t) (8 * m + 2) [j] = maskG (tapeLeaf t (slot + j)) := by
    rw [RulesKit.viewG_pair, show σ t m = _ from hx t, How.val]
    exact (RulesKit.pair_store (shape := [top]) (In.single le) _).trans (by rw [List.headD_cons])
  let at' (t : Tape p slots size) (ts : List Term) := sumT (viewG (σ t)) (fun _ => 0) ts (coinsAt (viewG (σ t)))
  let V (t : Tape p slots size) := maskG (tapeLeaf t (slot + j)) * (if at' t u = 0 then 1 else at' t u) + at' t rest
  let w (t : Tape p slots size) (k : ℕ) := (wordsOf (tapeLeaf t (slot + j)) [1] [k]).val
  have low t k (x : k ≤ 1) : w t k < 2 ^ 64 := by
    simp only [w]; rw [words_at t h1 h2 ok.2.2 (In.single x), val_word]; exact HashCore.Bf.v_lt _
  have back (x : ℕ) : (HashCore.Bf.ofNat x).toNat = x % 2 ^ 64 := by simp [HashCore.Bf.ofNat, HashCore.Bf.toNat]
  refine ⟨[1], ⟨h1, h2, ok.2.2⟩, fun t l => .ofNat (if l.headD 0 = 0 then (V t).toNat else (V t).toNat / 2 ^ 64 + w t 1 / 2 ^ 63 * 2 ^ 63), fun t t' s eq l hl => ?_, fun t seed hs => ⟨fun l => ?_, trivial⟩⟩
  · have a0 := congrArg HashCore.Bf.toNat (eq [0] (In.single (Nat.zero_le _)))
    have a1 := congrArg HashCore.Bf.toNat (eq [1] (In.single le_rfl))
    simp only [back, List.headD_cons, if_true, one_ne_zero, if_false] at a0 a1
    have := (V t).toNat_lt; have := (V t').toNat_lt; have := low t 0 (by omega); have := low t 1 le_rfl; have := low t' 0 (by omega); have := low t' 1 le_rfl
    have same : V t = V t' := (Gf.ofNat_toNat _).symm.trans ((congrArg _ (by omega)).trans (Gf.ofNat_toNat _))
    simp only [V, at', (a.boundG hd).2 t t' s _ (List.subset_append_left ..), (a.boundG hd).2 t t' s _ (List.subset_append_right ..), add_left_inj] at same
    replace same := congrArg Gf.toNat (mul_right_cancel₀ (by split <;> simp [*]) same)
    simp only [maskG, pairOf, Gf.ofWords, Gf.toNat_ofNat, List.nil_append] at same
    obtain _ | @⟨k, _, _, _, b, ⟨⟩⟩ := hl
    refine ZMod.val_injective _ (show w t k = w t' k from ?_)
    simp only [w] at *
    interval_cases k <;> omega
  · have : maskG seed = V t := by
      have := (V t).toNat_lt; have := low t 1 le_rfl
      simp only [maskG, pairOf, hs, List.nil_append, clip_in _ (In.single (Nat.zero_le 1)), clip_in _ (In.single (le_refl 1)), val_word]
      simp only [back, List.headD_cons, if_true, one_ne_zero, if_false, Gf.ofWords]
      exact (congrArg _ (by omega)).trans (Gf.ofNat_toNat _)
    rw [this, show σ t id = _ from val t]
    by_cases x : In l [1]
    · obtain _ | ⟨b, ⟨⟩⟩ := x
      simp only [How.val, storeG, clip_in _ (In.single b), clip_in _ (In.pair (Nat.le_sub_one_of_lt lt) b), List.dropLast, List.headD_cons, if_pos lt, List.getD_eq_getElem?_getD, e3, Option.getD_some, mask]; rfl
    · exact (if_neg fun y => x (List.forall₂_cons.1 y).2).trans (if_neg x).symm
theorem Priv.coverRoot (a : Priv ω h σ₀ σ I) (apart : h.z.ids.Nodup) {all : List (Showing p)} {extra : ℕ → Finset ℕ} (rooted : Rooted h σ all) {f lo cnt T} (wide : width f ≠ 16) (one : lo ≠ 1)
    (few : (pointsOf all f).length + #(extra f) ≤ T) (pad : Padded all f T #(extra f)) {c} (e : h.look.cover S batch (.rows f lo cnt T) = some c) :
    ∃ shape, (c.1 < slots ∧ volume shape ≤ size ∧ size ≤ 2 ^ 64) ∧ ∃ y : Tape p slots size → List ℕ → HashCore.Bf,
      (∀ t t', (∀ s < c.2, Same t t' s) → (∀ l, In l shape → y t l = y t' l) → ∀ l, In l shape → wordsOf (tapeLeaf t c.1) shape l = wordsOf (tapeLeaf t' c.1) shape l) ∧
      ∀ t seed, wordsOf seed shape = clip shape (fun l => ((y t l).toNat : ZMod p)) → (Item.rows f lo cnt T).Fits h.z all (σ t) seed ∧ (Item.rows f lo cnt T).Spare G h.z extra (σ t) seed := by
  simp only [Look.cover, if_pos wide, if_neg one, Option.bind_eq_some_iff] at e
  obtain ⟨⟨w, len, u⟩, e4, how, e5, e⟩ := e
  cases how <;> try cases e
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
  obtain ⟨⟨rfl, rfl, hT, small, short'⟩, d, hd, rfl⟩ := e
  obtain ⟨-, _, _, -, ok, hx⟩ := a.made _ (mem_of_lookup e5)
  replace hx : ∀ t, σ t u.τ = wordsOf _ _ := hx
  have ok := of_decide_eq_true ok
  obtain ⟨⟨pos, short⟩, n, hn, coded⟩ := a.root e4
  obtain ⟨⟨light, said, asked, m, most, dvd⟩, shows⟩ := rooted.2 f _ wide e4
  dsimp only at pos short hn coded shows hT short'
  obtain ⟨k, skips, room⟩ := pad
  have more := Bin.cost_points (extra f) id
  have part (g : Showing p → Bool) : (pointsE (all.filter g) f).toFinset ⊆ (pointsE all f).toFinset := fun x m => List.mem_toFinset.2 (pointsE_part (List.mem_toFinset.1 m))
  have le : k ≤ T + 2 := by omega
  obtain ⟨n', m', c1, c2, c3, c4⟩ : ∃ n a, ∑ v ∈ (pointsE (all.filter (·.ans)) f).toFinset, Fold.cost v ≤ n ∧ n ≤ (pointsOf (all.filter (·.ans)) f).length + 1 ∧ n ≤ 2 ^ a ∧ 2 ^ a ∣ k := by
    by_cases some : ∃ v ∈ all.filter (·.ans), v.f = f
    · obtain ⟨v, hv, hf⟩ := some
      exact ⟨_, m, said, le_rfl, most, by simpa only [skips v (List.mem_of_mem_filter hv) hf, (List.mem_filter.1 hv).2, if_true] using dvd v hv hf⟩
    · refine ⟨0, 0, ?_, Nat.zero_le _, Nat.zero_le _, one_dvd _⟩
      rw [pointsE, List.flatMap_eq_nil_iff.2 fun v hv => if_neg fun hf => some ⟨v, hv, hf⟩]; rfl
  choose poly hpoly hpast using Bin.pad_reach (S := (pointsE (all.filter (!·.ans)) f).toFinset ∪ (extra f).image Bin.point) (Z := (pointsE (all.filter (·.ans)) f).toFinset) (T := T + 2) (k := k) (len := len)
    (room.imp (fun zero => ⟨zero, (sum_le_sum_of_subset (union_subset (union_subset_union (part _) subset_rfl) ((part _).trans subset_union_left))).trans
      ((Fold.cost_union _ _).trans ((add_le_add light more).trans (by omega)))⟩) fun room => ⟨(Fold.cost_union _ _).trans ((add_le_add asked more).trans room.1), c1, by omega, c3, c4, short'⟩) small
  refine ⟨_, ok, fun t l => .ofNat (σ t u.τ l).val + poly (fun c => .ofNat (σ t u.load [c - (T + 2), l.getD 1 0]).val) (l.headD 0),
    fun t t' same eq l hl => ?_, fun t seed hs => ?_⟩
  · have := eq l hl
    dsimp only at this ⊢
    rw [(a.deps hd _ List.mem_cons_self).2 t t' same, add_left_inj, hx, hx] at this
    rw [words_at _ ok.1 ok.2.1 ok.2.2 hl, words_at _ ok.1 ok.2.1 ok.2.2 hl] at this ⊢
    rw [Ef.ofB_injective ((word_back (p := p) _).symm.trans ((congrArg Ef.ofB this).trans (word_back _)))]
  have key {r} (hr : r < u.cnt) {x j} (hj : j ≤ T + 2) (this : Bin.enc (Bin.late j (poly fun c => .ofNat (σ t u.load [c - (T + 2), r]).val)) (T + 2) x =
      Bin.enc (Bin.late (T + 2) fun c => .ofNat (σ t u.load [c - (T + 2), r]).val) len x) : rowE (beyond j (σ t w)) len r x = rowE (beyond j (wordsOf seed [T + 1, u.cnt - 1])) (T + 2) r x := by
    unfold rowE; unfold Bin.enc at this ⊢; beta_reduce at this ⊢
    rw [hs, sum_congr (s₁ := range (T + 2)) rfl (g := fun c => Bin.late j (fun c => .ofNat (σ t u.τ [c, r]).val) c * Bin.basis c x +
        Bin.late j (poly fun c => .ofNat (σ t u.load [c - (T + 2), r]).val) c * Bin.basis c x) fun c hc => by
      simp only [beyond, Bin.late, List.headD_cons]; split; swap; · simp [show Bin.word 0 = 0 from rfl]
      rw [clip_in _ (In.pair (Nat.le_of_lt_succ (mem_range.1 hc)) (by omega)), word_back, Ef.ofB_add, add_mul]; rfl, sum_add_distrib, this,
      show range (T + 2) = (range len).filter (· < T + 2) by ext; simp; omega, sum_filter, ← sum_add_distrib, (coded t).1]
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.1 hc
    simp only [beyond, Bin.late, List.headD_cons]
    rw [show joined u.T len u.cnt _ _ [c, r] = if c < u.T then σ t u.τ [c, r] else σ t u.load [c - u.T, r] from clip_in _ (In.pair (by omega) (by omega)), hT]
    by_cases g : c < T + 2
    · by_cases g' : j ≤ c <;> simp [g, g', g.not_ge, Bin.word, show HashCore.Bf.ofNat 0 = 0 from rfl, Ef.ofB_zero]
    · simp [g, not_lt.1 g, hj.trans (not_lt.1 g), Bin.word]
  refine ⟨fun v hv hf => (if_pos wide).mpr ?_, fun place hp i j hf le r hr => (if_pos wide).mpr ?_⟩
  · have mem (g : Showing p → Bool) (yes : g v) {k} (x : k ≤ v.count - 1) : v.y k ∈ (pointsE (all.filter g) f).toFinset :=
      List.mem_toFinset.2 (List.mem_flatMap.2 ⟨v, List.mem_filter.2 ⟨hv, yes⟩, by rw [if_pos hf]; exact List.mem_map_of_mem (List.mem_range.2 (by omega))⟩)
    rw [shows v hv hf, Showing.thin, if_neg one]
    unfold Showing.words; split <;> rename_i ans <;> refine clip_congr fun l hl => ?_ <;> obtain ⟨x, hx, y, hy, rfl⟩ := hl.two
    · rw [skips v hv hf, if_pos ans]
      exact congrArg (fun v : E => (((v.co y).toNat : ℕ) : ZMod p)) (key (Nat.mod_lt _ pos) le (hpast _ _ (mem _ ans (min_le_right ..))))
    · exact congrArg (fun v : E => ((v.c0.toNat : ℕ) : ZMod p)) (by
        have := key (r := y) (by omega) (Nat.zero_le _) (hpoly _ _ (mem_union_left _ (mem _ (by simpa using ans) hx)))
        rwa [beyond_zero, beyond_zero] at this)
  · obtain rfl : i = n := (List.cons.inj (fixed_unique apart hf hn)).1
    have := key hr (Nat.zero_le _) (hpoly _ _ (mem_union_right _ (mem_image_of_mem _ hp)))
    rw [beyond_zero, beyond_zero] at this
    rw [(coded t).2 _ le _ hr, this, thinRow, spotOf, if_neg one, if_neg one]
theorem Priv.coverTree (a : Priv ω h σ₀ σ I) (apart : h.z.ids.Nodup) {all : List (Showing p)} {extra : ℕ → Finset ℕ} (rooted : Rooted h σ all) {f cnt T} (wide : width f ≠ 16)
    (few : (pointsOf all f).length + #(extra f) ≤ T) (pad : Padded all f T #(extra f)) {c} (e : h.look.cover S batch (.rows f 1 cnt T) = some c) :
    ∃ shape, (c.1 < slots ∧ volume shape ≤ size ∧ size ≤ 2 ^ 64) ∧ ∃ y : Tape p slots size → List ℕ → HashCore.Bf,
      (∀ t t', (∀ s < c.2, Same t t' s) → (∀ l, In l shape → y t l = y t' l) → ∀ l, In l shape → wordsOf (tapeLeaf t c.1) shape l = wordsOf (tapeLeaf t' c.1) shape l) ∧
      ∀ t seed, wordsOf seed shape = clip shape (fun l => ((y t l).toNat : ZMod p)) → (Item.rows f 1 cnt T).Fits h.z all (σ t) seed ∧ (Item.rows f 1 cnt T).Spare G h.z extra (σ t) seed := by
  simp only [Look.cover, if_pos wide, if_true, Option.bind_eq_some_iff] at e
  obtain ⟨⟨w, len, τ, top, load⟩, e4, how, e5, e⟩ := e
  cases how <;> try cases e
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at e
  obtain ⟨⟨rfl, hT, rfl⟩, d, hd, rfl⟩ := e
  obtain ⟨-, _, _, -, ok, hx⟩ := a.made _ (mem_of_lookup e5)
  replace hx : ∀ t, σ t τ = wordsOf _ _ := hx
  have ok := of_decide_eq_true ok
  obtain ⟨-, short, n, top', hn, coded⟩ := a.fold e4
  have shows := rooted.1 f _ wide e4
  dsimp only at short hn coded shows hT
  obtain ⟨k, skips, room⟩ := pad
  have more := (Fold.cost_words (extra f ×ˢ range 16) fun q => Fold.pt q.1 q.2).trans_eq ((card_product ..).trans (by rw [card_range]))
  have part (g : Showing p → Bool) : (pointsF (all.filter g) f).toFinset ⊆ (pointsF all f).toFinset := fun x m => List.mem_toFinset.2 (pointsF_part (List.mem_toFinset.1 m))
  have le : 16 * k ≤ 16 * T := by omega
  choose poly hpoly hpast using Fold.pad_reach (S := (pointsF (all.filter (!·.ans)) f).toFinset ∪ (extra f ×ˢ range 16).image fun q => .ofB (Fold.pt q.1 q.2)) (Z := (pointsF (all.filter (·.ans)) f).toFinset)
    (T := 16 * T) (k := 16 * k) (len := len) (room.imp (fun zero => ⟨by omega, (sum_le_sum_of_subset (union_subset (union_subset_union (part _) subset_rfl) ((part _).trans subset_union_left))).trans
      ((Fold.cost_union _ _).trans ((add_le_add (pointsF_cost all f) more).trans (by omega)))⟩) fun room =>
      ⟨(Fold.cost_union _ _).trans ((add_le_add (pointsF_cost _ f) more).trans (by omega)), (Nat.add_le_add_right (pointsF_cost _ f) _).trans (by omega)⟩) (by omega)
  let rest (t) (c : ℕ) : HashCore.Bf := .ofNat (if c / 2 - (top + 1) ≤ top' then σ t load [c / 2 - (top + 1), c % 2] else 0).val
  refine ⟨_, ok, fun t l => .ofNat (σ t τ l).val + poly (rest t) (2 * l.headD 0 + l.getD 1 0), fun t t' same eq l hl => ?_, fun t seed hs => ?_⟩
  · have := eq l hl
    dsimp only [rest] at this ⊢
    rw [(a.deps hd _ List.mem_cons_self).2 t t' same, add_left_inj, hx, hx] at this
    rw [words_at _ ok.1 ok.2.1 ok.2.2 hl, words_at _ ok.1 ok.2.1 ok.2.2 hl] at this ⊢
    rw [Ef.ofB_injective ((word_back (p := p) _).symm.trans ((congrArg Ef.ofB this).trans (word_back _)))]
  have key {x j} (hj : j ≤ 16 * T) (this : Fold.evK (16 * T) (Fold.past j (poly (rest t))) x = Fold.evK len (Fold.past (16 * T) (rest t)) x) :
      foldFrom j (σ t w) len x = foldFrom j (wordsOf seed [8 * T - 1, 1]) (16 * T) x := by
    unfold foldFrom; unfold Fold.evK at this ⊢; beta_reduce at this ⊢
    rw [hs, sum_congr (s₁ := range (16 * T)) rfl (g := fun c => .ofB (Fold.past j (fun c => .ofNat (σ t τ [c / 2, c % 2]).val) c) * x ^ c + .ofB (Fold.past j (poly (rest t)) c) * x ^ c) fun c hc => by
      unfold Fold.past; split; swap; · simp [Ef.ofB_zero]
      beta_reduce
      rw [clip_in _ (In.pair (by have := mem_range.1 hc; omega) (by omega)), show Ef.ofB (.ofNat _) = Bin.word _ from rfl, word_back, Ef.ofB_add, add_mul,
        List.headD_cons, List.getD_cons_succ, List.getD_cons_zero, Nat.div_add_mod], sum_add_distrib, this,
      show range (16 * T) = (range len).filter (· < 16 * T) by ext; simp; omega, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun c hc => ?_
    simp only [Fold.past, (coded t).1]
    by_cases g : c < 16 * T
    · rw [if_pos (show c / 2 ≤ top by omega), if_pos g, if_neg g.not_ge, Ef.ofB_zero, zero_mul, add_zero]
    · rw [if_neg (show ¬c / 2 ≤ top by omega), if_neg g, if_pos (show j ≤ c by omega), if_pos (not_lt.1 g), zero_add]
  refine ⟨fun v hv hf => (if_pos wide).mpr ?_, fun place hp i j hf le r hr => (if_pos wide).mpr ?_⟩
  · rw [shows v hv hf, Showing.thin, if_pos rfl]
    by_cases ans : v.ans
    · exact folds_congr (List.mem_filter.2 ⟨hv, ans⟩ : v ∈ all.filter (·.ans)) fun x m => by
        rw [if_pos ans, skips v hv hf, if_pos ans]; exact key le (hpast _ _ (List.mem_toFinset.2 (hf ▸ m)))
    · exact folds_congr (List.mem_filter.2 ⟨hv, by simpa using ans⟩ : v ∈ all.filter (!·.ans)) fun x m => by
        rw [if_neg ans]; exact key (Nat.zero_le _) (by rw [Fold.past_none]; exact hpoly _ _ (mem_union_left _ (List.mem_toFinset.2 (hf ▸ m))))
  · obtain rfl : i = n := (List.cons.inj (fixed_unique apart hf hn)).1
    have mem : Ef.ofB (Fold.pt place r) ∈ (extra f ×ˢ range 16).image fun q => Ef.ofB (Fold.pt q.1 q.2) := mem_image.2 ⟨(place, r), mem_product.2 ⟨hp, mem_range.2 hr⟩, rfl⟩
    have := key (Nat.zero_le _) (by rw [Fold.past_none]; exact hpoly (rest t) _ (mem_union_right _ mem))
    rw [foldFrom_zero, foldFrom_zero] at this
    rw [(coded t).2 _ le _ hr, this, thinRow, spotOf, if_pos rfl, if_pos rfl]
theorem Priv.coverE (a : Priv ω h σ₀ σ I) (apart : h.z.ids.Nodup) {all : List (Showing p)} {extra : ℕ → Finset ℕ} (rooted : Rooted h σ all)
    {item : Item} (wide : ¬item.plain) (few : ∀ f lo cnt T, item = .rows f lo cnt T → (pointsOf all f).length + #(extra f) ≤ T)
    (pad : ∀ f lo cnt T, item = .rows f lo cnt T → Padded all f T #(extra f)) {c} (e : h.look.cover S batch item = some c) :
    ∃ shape, (c.1 < slots ∧ volume shape ≤ size ∧ size ≤ 2 ^ 64) ∧ ∃ y : Tape p slots size → List ℕ → HashCore.Bf,
      (∀ t t', (∀ s < c.2, Same t t' s) → (∀ l, In l shape → y t l = y t' l) → ∀ l, In l shape → wordsOf (tapeLeaf t c.1) shape l = wordsOf (tapeLeaf t' c.1) shape l) ∧
      ∀ t seed, wordsOf seed shape = clip shape (fun l => ((y t l).toNat : ZMod p)) → item.Fits h.z all (σ t) seed ∧ item.Spare G h.z extra (σ t) seed := by
  cases item
  case value | told => exact absurd trivial wide
  case pair => exact a.coverG e
  case residue id i q n =>
    obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> try cases e2
    rename_i m slot _ es
    simp only [Option.bind_eq_some_iff] at e2
    obtain ⟨⟨j, u, rest⟩, e3, how, e4, e5⟩ := e2
    cases how <;> try cases e5
    simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff, List.cons.injEq, and_true] at e5
    obtain ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, le⟩, d, hd, rfl⟩ := e5
    rename_i q slot top n
    obtain ⟨-, _, _, -, -, val⟩ := a.made _ (mem_of_lookup e1)
    obtain ⟨-, _, _, -, ok, hx⟩ := a.made _ (mem_of_lookup e4)
    have ok := of_decide_eq_true ok
    have lt := (List.getElem?_eq_some_iff.1 e3).1
    have h1 : slot + j < slots := by omega
    have h2 : volume [n / 64] ≤ size := by simp [volume]; omega
    have nz (x : ZMod p) : NeZero (oddPart x) := ⟨Nat.succ_ne_zero _⟩
    have low (t : Tape p slots size) h (x : h < n / 64 + 1) : (wordsOf (tapeLeaf t (slot + j)) [n / 64] [h]).val < 2 ^ 64 := by
      rw [words_at t h1 h2 ok.2.2 (In.single (by omega)), val_word]; exact HashCore.Bf.v_lt _
    let at' (t : Tape p slots size) (k : ℕ) (ts : List Term) : ZMod k := sumT (residues (σ t) k) (fun _ => 0) ts (coinsAt (residues (σ t) k))
    let f (t : Tape p slots size) := 2 ^ n * (long (n / 64) (wordsOf (tapeLeaf t (slot + j)) [n / 64]) / 2 ^ n) + turn (oddPart (σ t q [0])) (2 ^ n) (at' t _ u) (at' t _ rest) (longOf n (tapeLeaf t (slot + j)))
    have back t := long_words (p := p) (n := n / 64) (x := f t) (join_lt (long_lt ..) (turn_lt (longOf_lt ..)))
    refine ⟨[n / 64], ⟨h1, h2, ok.2.2⟩, fun t l => .ofNat (f t / (2 ^ 64) ^ l.headD 0), fun t t' s eq l hl => ?_, fun t seed hs => ⟨fun l => ?_, trivial⟩⟩
    · have : f t = f t' := by rw [← back t, ← back t']; exact congrArg _ (clip_congr fun l x => congrArg (fun b : HashCore.Bf => ((b.toNat : ℕ) : ZMod p)) (eq l x))
      simp only [f, at'] at this
      rw [((a.boundL hd).2 t t' s).1, a.sumL hd s _ (List.subset_append_left ..), a.sumL hd s _ (List.subset_append_right ..), digit_eq (turn_lt (longOf_lt ..)) (turn_lt (longOf_lt ..))] at this
      replace this := (Nat.div_add_mod _ _).symm.trans ((congrArg₂ (2 ^ n * · + ·) this.1 (turn_inj this.2)).trans (Nat.div_add_mod _ _))
      obtain _ | ⟨b, ⟨⟩⟩ := hl
      have := places_inj _ (fun _ _ => Nat.mod_lt _ (by norm_num)) (fun _ _ => Nat.mod_lt _ (by norm_num)) this _ (Nat.lt_succ_of_le b)
      exact ZMod.val_injective _ (by rwa [Nat.mod_eq_of_lt (low _ _ (by omega)), Nat.mod_eq_of_lt (low _ _ (by omega))] at this)
    · rw [longOf, hs, back, Nat.mul_add_mod, Nat.mod_eq_of_lt (turn_lt (longOf_lt ..)), show σ t id = _ from val t]
      cases l
      swap; · exact (if_neg fun x => by simpa using x.length_eq).trans (if_neg nofun).symm
      refine (if_pos (In.single (by omega))).trans ?_
      rw [List.nil_append, List.headD_cons, List.getD_eq_getElem?_getD, e3, Option.getD_some, if_pos rfl, turn_mod, apply_ite Nat.cast, masked_val (N := longOf n (tapeLeaf t (slot + j))) ((congrFun (hx t) _).trans (if_pos (In.single le)))]
      split <;> rename_i x <;> dsimp only at x ⊢
  case entry id n =>
    replace wide : ¬width id = 16 := wide
    obtain ⟨how, e1, e2⟩ := Option.bind_eq_some_iff.1 e
    cases how <;> simp only [if_neg wide, reduceCtorEq] at e2
    rename_i es
    obtain ⟨ts, e3, e4⟩ := Option.bind_eq_some_iff.1 e2
    obtain ⟨-, _, _, -, -, val⟩ := a.made _ (mem_of_lookup e1)
    unfold Look.leadE at e4; split at e4; swap; · cases e4
    rename_i u j rest
    obtain ⟨how, e5, e6⟩ := Option.bind_eq_some_iff.1 e4
    cases how <;> try cases e6
    rename_i slot top
    obtain ⟨⟨two, le⟩, e7⟩ := Option.ite_none_right_eq_some.1 e6
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 e7
    obtain ⟨-, _, _, -, ok, hx⟩ := a.made _ (mem_of_lookup e5)
    have ok := of_decide_eq_true ok
    have lt := (List.getElem?_eq_some_iff.1 e3).1
    have h1 : slot + j < slots := by omega
    have h2 : volume [extTop] ≤ size := by simpa [volume] using ok.2.1
    refine ⟨[extTop], ⟨h1, h2, ok.2.2⟩, fun t l => (sumT (Bin.view (σ t)) (fun _ => 0) (es.getD n []) (coinsAt (Bin.view (σ t)))).co (l.headD 0), fun t t' s eq l hl => ?_, fun t seed hs => ⟨fun l => ?_, trivial⟩⟩
    · have := (Bin.words _).symm.trans ((sum_congr rfl fun k hk => congrArg (fun b => Bin.y ^ k * Bin.word b.toNat) (eq [k] (In.single (mem_range_succ_iff.1 hk)))).trans (Bin.words _))
      have at' (t) := ext_words (a := σ t (u / 8)) (l := [j]) (b := fun k => if x : k < extTop + 1 then (t ⟨_, h1⟩ ⟨_, (flat_lt (In.single (Nat.le_of_lt_succ x))).trans_le h2⟩).2 else 0) fun k x =>
        (congrFun (hx t) _).trans ((clip_in (fun l => wordsOf (tapeLeaf t (slot + l.headD 0)) [extTop] l.tail) (In.pair le (Nat.le_of_lt_succ x))).trans ((words_at t h1 h2 ok.2.2 (In.single (Nat.le_of_lt_succ x))).trans (by simp only [dif_pos x])))
      simp only [List.getD_eq_getElem?_getD, e3, Option.getD_some, sumT_cons, a.boundE hd s, add_left_inj] at this
      simp [Bin.view, two, Aff.val, at'] at this
      rw [words_at _ h1 h2 ok.2.2 hl, words_at _ h1 h2 ok.2.2 hl]
      obtain _ | @⟨k, _, _, _, b, ⟨⟩⟩ := hl
      simpa only [Ef.co_of _ b, dif_pos b] using congrArg (fun v : E => (((v.co k).toNat : ℕ) : ZMod p)) this
    · rw [if_neg wide, hs, show σ t id = _ from val t]
      by_cases x : In l [extTop]
      · obtain _ | ⟨b, ⟨⟩⟩ := x
        rw [clip_in _ (In.single b), How.val, Bin.store, clip_in _ (In.pair (by omega) b)]; rfl
      · exact (if_neg fun y => x (List.forall₂_cons.1 y).2).trans (if_neg x).symm
  case rows f lo cnt T =>
    replace wide : width f ≠ 16 := wide
    by_cases one : lo = 1
    · exact one ▸ a.coverTree apart rooted wide (few _ _ _ _ rfl) (pad _ _ _ _ rfl) (one ▸ e)
    exact a.coverRoot apart rooted wide one (few _ _ _ _ rfl) (pad _ _ _ _ rfl) e
theorem seed_words {slot shape} (h1 : slot < slots) (h2 : volume shape ≤ size) (h3 : size ≤ 2 ^ 64) (y : Tape p slots size → List ℕ → HashCore.Bf) :
    ∃ v : Tape p slots size → Fin size → ZMod p × HashCore.Bf, (∀ t t', v t = v t' →
      ((∀ l, In l shape → y t l = y t' l) → ∀ l, In l shape → wordsOf (tapeLeaf t slot) shape l = wordsOf (tapeLeaf t' slot) shape l) → Same t t' slot) ∧
      ∀ t {n} (seeds : Tape p n size) (j : Fin n), seeds j = v t → wordsOf (tapeLeaf seeds j) shape = clip shape fun l => ((y t l).toNat : ZMod p) := by
  refine ⟨fun t n => ((t ⟨slot, h1⟩ n).1, (box shape)[n.1]?.elim (t ⟨slot, h1⟩ n).2 (y t)), fun t t' e g _ => funext fun n => ?_, fun t n seeds j e => funext fun l => ?_⟩
  · replace g := g fun l hl => by simpa only [box_flat hl, Option.elim] using congrArg Prod.snd (congrFun e ⟨_, (flat_lt hl).trans_le h2⟩)
    have e := Prod.ext_iff.1 (congrFun e n)
    refine Prod.ext e.1 ?_
    cases u : (box shape)[n.1]? with
    | none => simpa only [u, Option.elim] using e.2
    | some l =>
      have hl := mem_box.1 (List.mem_of_getElem? u)
      have same : n.1 = flat shape l := (List.getElem?_inj (List.getElem?_eq_some_iff.1 u).1 (box_nodup _)).1 (u.trans (box_flat hl).symm)
      have := g l hl
      rw [words_at _ h1 h2 h3 hl, words_at _ h1 h2 h3 hl] at this
      simpa only [← same] using word_inj this
  · by_cases hl : In l shape
    · rw [words_at _ j.2 h2 h3 hl, e, clip_in _ hl]
      simp only [box_flat hl, Option.elim]
    · exact (words_out _ hl).trans (if_neg hl).symm
theorem Priv.seedsBy (a : Priv ω h σ₀ σ I) (b : Based G h σ S batch) {all : List (Showing p)} {extra : Item → ℕ → Finset ℕ}
    (showing : ∀ u ∈ all, ∀ q, h.look.rowsOf S batch u.f = some q → ∀ t, σ t u.id = encoded u.count q.2.1 (q.2.2.map (·.cnt)).sum u.x (beyond u.skip (σ t q.1)))
    (rooted : Rooted h σ all) {view : View} (hides : h.look.hides S batch view) (few : ∀ f lo cnt T, .rows f lo cnt T ∈ view.items → (pointsOf all f).length + #(extra (.rows f lo cnt T) f) ≤ T)
    (pad : ∀ f lo cnt T, .rows f lo cnt T ∈ view.items → Padded all f T #(extra (.rows f lo cnt T) f)) :
    ∃ seeds : Tape p slots size → Tape p view.items.length size, ((PMF.uniformOfFintype _).map seeds = PMF.uniformOfFintype _ ∧
      ∀ j, ∃ s : Fin slots, (∃ d, h.look.cover S batch view.items[j] = some (s.1, d)) ∧ SeedsApart seeds j s) ∧
      ∀ t (j : ℕ) (item : Item), view.items[j]? = some item → item.Fits h.z all (σ t) (tapeLeaf (seeds t) j) ∧ item.Spare G h.z (extra item) (σ t) (tapeLeaf (seeds t) j) := by
  obtain ⟨-, g⟩ := of_decide_eq_true hides
  obtain ⟨covers, hc, g'⟩ := (Option.any_eq_true _ _).1 g
  obtain ⟨rfl, some'⟩ := mapM_eq (0, 0) hc
  obtain ⟨below, apart, -⟩ := of_decide_eq_true g'
  choose c hc using fun j : Fin view.items.length => Option.isSome_iff_exists.1 (some' _ (List.getElem_mem j.2))
  have each (j : Fin view.items.length) : (c j).1 < slots ∧ ∃ v : Tape p slots size → Fin size → ZMod p × HashCore.Bf,
      (∀ t t', v t = v t' → (∀ s < (c j).2, Same t t' s) → Same t t' (c j).1) ∧ ∀ t (seeds : Tape p view.items.length size), seeds j = v t →
        view.items[j].Fits h.z all (σ t) (tapeLeaf seeds j) ∧ view.items[j].Spare G h.z (extra view.items[j]) (σ t) (tapeLeaf seeds j) := by
    by_cases plain : view.items[j.1].plain; swap
    · obtain ⟨shape, ⟨h1, h2, h0⟩, y, h3, h4⟩ := a.coverE (G := G) b.apart rooted (extra := extra view.items[j.1]) plain (fun f lo cnt T x => by rw [x]; exact few f lo cnt T (x ▸ List.getElem_mem _))
        (fun f lo cnt T x => by rw [x]; exact pad f lo cnt T (x ▸ List.getElem_mem _)) (hc j)
      obtain ⟨v, h5, h6⟩ := seed_words h1 h2 h0 y
      exact ⟨h1, v, fun t t' x s => h5 t t' x (h3 t t' s), fun t seeds x => h4 t _ (h6 t seeds j x)⟩
    obtain ⟨shape, h1, h2, y, h3, h4⟩ := a.cover b showing (extra := extra view.items[j.1]) plain (fun f lo cnt T x => by rw [x]; exact few f lo cnt T (x ▸ List.getElem_mem _))
      (fun f lo cnt T x => by rw [x]; exact pad f lo cnt T (x ▸ List.getElem_mem _)) (hc j)
    obtain ⟨v, h5, h6⟩ := seed_vector h1 h2 y
    exact ⟨h1, v, fun t t' x s => h5 t t' x (h3 t t' s), fun t seeds x => h4 t _ (h6 t seeds j x)⟩
  choose lt v inj fits using each
  have one : Injective fun j => (⟨_, lt j⟩ : Fin slots) := fun i j e => Fin.ext ((List.Nodup.getElem_inj_iff apart (hi := by simp) (hj := by simp)).1 (by
    simpa [hc] using congrArg Fin.val e))
  have same (t t') (e : ∀ j, v j t = v j t' ∨ t ⟨_, lt j⟩ = t' ⟨_, lt j⟩) (rest : ∀ s, (∀ j, ⟨_, lt j⟩ ≠ s) → t s = t' s) : t = t' := funext fun s => by
    refine (fun r => Nat.strong_induction_on (p := Same t t') r fun r ih => ?_) s.1 s.2
    by_cases x : ∃ j, (c j).1 = r
    · obtain ⟨j, rfl⟩ := x
      have := below _ (List.mem_map_of_mem (List.getElem_mem j.2))
      rw [hc] at this
      exact (e j).elim (inj j t t' · fun s hs => ih s (hs.trans_le this)) fun x _ => x
    · exact fun _ => rest _ fun j e => x ⟨j, congrArg Fin.val e⟩
  refine ⟨fun t j => v j t, ⟨seeds_uniform _ one _ fun t t' e => same t t' fun j => .inl (congrFun e j), fun j => ⟨⟨_, lt j⟩, ⟨_, hc j⟩, fun x => seeds_uniform _ one _ fun t t' e rest => ?_⟩⟩,
    fun t j item e => ?_⟩
  · have := same (update t ⟨_, lt j⟩ x) (update t' ⟨_, lt j⟩ x) (fun i => by
      by_cases a : i = j
      · exact .inr (by rw [a, update_self, update_self])
      · exact .inl (by simpa only [update_of_ne a] using congrFun e i)) fun s hs => by rw [update_of_ne (hs j).symm, update_of_ne (hs j).symm, rest s hs]
    funext s
    by_cases a : s = ⟨_, lt j⟩
    · simpa only [update_self, ← a] using congrFun e j
    · simpa only [update_of_ne a] using congrFun this s
  · obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 e
    exact fits ⟨j, lt⟩ t _ rfl
end KL
