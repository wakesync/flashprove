-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ActOk.lean: the rounds on words are the kernel's verifier with its layout. -/
import KL.Act
namespace KL.Act
open KL.Run KL.File KL.Hash KL.Word HashCore.F128 FlashProve FlashProve.Compiler Function
open Quick.Run (L L_toByteArray rd8)
theorem toZ0 : Word.toZ 0 = 0 := Nat.cast_zero
theorem toZ1 : Word.toZ 1 = 1 := Nat.cast_one
theorem say_eq {β : Type} (log s) (x : Unit → β) : say log s x = x () := by cases log <;> rfl
theorem after_get {α β : Type} (f : Unit → β) : ∀ ts : List (Task α), (after f ts).get = f ()
  | [] => rfl
  | _ :: ts => after_get f ts
theorem soon_get {α : Type} (now) (f : Unit → α) : (soon now f).get = f () := by cases now <;> rfl
theorem tab_seen {shape} {d : Array W} {x : List ℕ → Z} (h : ∀ l, In l shape → Word.toZ (d.getD (flat shape l) 0) = x l) : seen (.tab shape d) = clip shape x :=
  funext fun l => by by_cases hl : In l shape <;> simp [seen, Rep.val, clip, hl, ← h l, toZ0]

/-- What is read later is held. -/
def Agree (n : Need) (h : Held) (σ : Leaves Z) (ρ : Coins Z) : Prop := (∀ i ∈ n.ids, h.σ i = σ i) ∧ ∀ k, n.has k → h.ρ k = ρ k
variable {n : Need} {h : Held} {σ : Leaves Z} {ρ : Coins Z}
theorem add_ids (is ks i) : i ∈ (n.add is ks).ids ↔ i ∈ is ∨ i ∈ n.ids := by
  simp only [Need.add]; induction is with
  | nil => simp
  | cons a l ih => simp [ih, @eq_comm _ a, or_assoc]
theorem add_has (is ks k) : (n.add is ks).has k ↔ k ∈ ks ∨ n.has k := by
  simp only [Need.add, Need.has, decide_eq_true_eq]; induction ks with
  | nil => simp
  | cons a l ih =>
    rw [List.foldr_cons, Std.HashMap.getD_alter, List.mem_cons, or_assoc, ← ih, Prod.ext_iff]
    by_cases e : a.1 = k.1 <;> simp [e, @eq_comm _ k.1, Std.HashMap.getD_eq_getD_getElem?]
def Reads (h : Held) (ts : List Term) (σ : Leaves Z) (ρ : Coins Z) : Prop := (∀ i ∈ ids ts, h.σ i = σ i) ∧ ∀ k ∈ names ts, h.ρ k = ρ k
theorem Agree.add {ts} (a : Agree (n.add (body ts).ids (body ts).names) h σ ρ) : Reads h ts σ ρ ∧ Agree n h σ ρ :=
  ⟨⟨fun i hi => a.1 i ((add_ids ..).2 (.inl (by simpa [body] using hi))), fun k hk => a.2 k ((add_has ..).2 (.inl (by simpa [body] using hk)))⟩,
    fun i hi => a.1 i ((add_ids ..).2 (.inr hi)), fun k hk => a.2 k ((add_has ..).2 (.inr hk))⟩
theorem Agree.all : ∀ {cs}, Agree (n.all (bodies cs)) h σ ρ → (∀ c ∈ cs, Reads h c.terms σ ρ) ∧ Agree n h σ ρ
  | [], a => ⟨nofun, a⟩
  | _ :: _, a => let b := Agree.add a; let c := Agree.all b.2; ⟨List.forall_mem_cons.2 ⟨b.1, c.1⟩, c.2⟩
theorem inserted {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] (m : Std.HashMap α β) (d a) : ∀ l : List (α × β), (mapOf l m).getD a d = (l.lookup a).getD (m.getD a d)
  | [] => rfl
  | (b, x) :: l => by rw [mapOf, List.foldr_cons, Std.HashMap.getD_insert, ← mapOf, inserted m d a l, List.lookup_cons, BEq.comm]; cases a == b <;> rfl
theorem lookup_graph {α β : Type} [BEq α] [LawfulBEq α] (f : α → β) {a} : ∀ {l : List α}, a ∈ l → (l.map fun a => (a, f a)).lookup a = some (f a)
  | b :: l, h => by by_cases e : a = b <;> simp_all [List.lookup_cons, beq_false_of_ne]; exact lookup_graph f h
theorem eval_ok {β : Type} {ts} (r : Reads h ts σ ρ) (k : Run.View W → List Term → β) : ∃ s, (h.eval (body ts) k).get = k s ts ∧ ∀ e, sumT (σW s) e ts (ρW s) = sumT σ e ts ρ := by
  refine ⟨_, after_get .., fun e => sumT_congr _ (fun i hi => ?_) (fun k hk => ?_) fun _ _ _ _ => rfl⟩
  · rw [← r.1 i hi]; funext l; simp only [σW, Run.View.σ, inserted]; rw [lookup_graph _ (by simpa [body] using hi)]; rfl
  · rw [← r.2 k hk]; funext l; simp only [ρW, Run.View.ρ, inserted]; rw [lookup_graph _ (by simpa [body] using hk)]; rfl
theorem define_ok {ps : List Var} (hn : ps.Nodup) {ts} (r : Reads h ts σ ρ) : seen (h.eval (body ts) (defineW · ps)).get = bodyVal σ ρ ps [] ts := by
  obtain ⟨s, e, g⟩ := eval_ok r (defineW · ps)
  funext l; simp only [e, seen, defineW_eq s hn, bodyVal, cube, g]
theorem row_ok {ps : List Var} (hn : ps.Nodup) {ts q} (w : asRow ps ts = some q) (r : Reads h ts σ ρ) : seen (rowW h.view q.1 q.2) = bodyVal σ ρ ps [] ts := by
  have (e : Env) : sumT (σW h.view) e ts (ρW h.view) = sumT σ e ts ρ := sumT_congr _ r.1 r.2 fun _ _ _ _ => rfl
  funext l; simp only [seen, rowW_val _ w, defineW_eq _ hn, bodyVal, cube, this]
theorem ghost_ok {f : Fact} {shown q} (e : f.told shown = some q) (r : ∀ i ∈ distinct q.2.ids, h.σ i = σ i) :
    seen (h.eval ⟨[], distinct q.2.ids, []⟩ fun s _ => ghostW s q.2).get = q.2.val σ := by
  obtain ⟨-, a, b, -⟩ := Fact.told_is e
  rw [Held.eval, after_get]
  refine (ghostW_eq _ a b).trans (q.2.congr fun i hi => ?_)
  rw [← r i (by simpa using hi)]; funext l; simp only [σW, Run.View.σ, inserted]; rw [lookup_graph _ (by simpa using hi)]; rfl
theorem check_ok (log) {cs : List Claim} (r : ∀ c ∈ cs, Reads h c.terms σ ρ) : h.check log (bodies cs) = cs.all (·.check σ ρ) := by
  have : ∀ (f g : Claim → Bool), (∀ c ∈ cs, f c = g c) → cs.all f = cs.all g := fun f g e => by rw [Bool.eq_iff_iff]; simp +contextual [e]
  have m {α β : Type} (l : List α) (f : α → β) : (l.mapIdx fun _ a => f a) = l.map f := List.ext_getElem (by simp) (by simp)
  have all (l : List (Task Bool)) : decide (l.countP (!·.get) = 0) = l.all (·.get) := by rw [Bool.eq_iff_iff]; simp
  simp only [Held.check, all, say_eq, m, bodies, List.all_map]
  refine this _ _ fun c hc => ?_
  obtain ⟨s, e, g⟩ := eval_ok (r c hc) holdsW
  exact e.trans (by simp only [holdsW_eq, g, Claim.check])
theorem here_ok (log) {cs : List Claim} (r : ∀ c ∈ cs, Reads h c.terms σ ρ) : h.checkHere log (bodies cs) = cs.all (·.check σ ρ) := by
  simp only [Held.checkHere, say_eq, bodies, List.all_map]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun c hc => ?_
  have (e : Env) : sumT (σW ⟨fun i => (h.task i).get, h.coin⟩) e c.terms (ρW ⟨fun i => (h.task i).get, h.coin⟩) = sumT σ e c.terms ρ := sumT_congr _ (r c hc).1 (r c hc).2 fun _ _ _ _ => rfl
  simp only [comp, body, holdsW_eq, this, Claim.check]

theorem set_σ (id t) : (h.set id t).σ = update h.σ id (seen t.get) := funext fun i => by
  by_cases e : i = id <;> simp [Held.σ, Held.task, Held.set, e, Std.HashMap.getD_insert, @eq_comm _ id]
theorem tries_eq (i b r) : h.tries i r (h.rest i b) = holdsW (h.set i (.pure r)).view b.terms := by
  unfold Held.rest; split; swap; rfl
  rename_i e; rw [Held.tries]
  have v (s : Run.View W) (ts) : Word.toZ ((defineW s [] ts).val []) = sumT (σW s) (envAt [] []) ts (ρW s) := (defineW_eq s .nil ..).trans (by simp [bodyVal, clip, cube_nil, tops])
  have p := List.filter_append_perm (fun t => decide (i ∈ ids [t])) b.terms
  simp only [holdsW_eq, List.isEmpty_iff.1 e, List.dedup_nil, tops, List.map_nil, box, List.all_cons, List.all_nil, Bool.and_true, List.partition_eq_filter_filter, ← toZ_inj.eq_iff, toZ_add, v, toZ0, ← sumT_perm p, sumT_append]
  congr 3
  refine sumT_congr _ (fun j hj => ?_) (fun _ _ => rfl) fun _ _ _ _ => rfl
  refine ((congrFun (set_σ (h := h) i (.pure r)) j).trans (update_of_ne ?_ ..)).symm
  rintro rfl
  obtain ⟨t, m, g⟩ := List.mem_flatMap.1 hj
  simpa [ids, g] using (List.mem_filter.1 m).2
theorem slope_eq {i q s} (e : h.slope i q = some s) (x : W) : h.tries i (.fn fun _ => x) q = decide (x * s.1 + s.2 = 0) := by
  obtain ⟨ts, _ | a⟩ := q; cases e
  obtain ⟨us, m, rfl⟩ := Option.map_eq_some_iff.1 e
  have v (s : Run.View W) (ts) : Word.toZ ((defineW s [] ts).val []) = sumT (σW s) (envAt [] []) ts (ρW s) := (defineW_eq s .nil ..).trans (by simp [bodyVal, clip, cube_nil, tops])
  simp only [Held.tries, ← toZ_inj.eq_iff, toZ_add, toZ_mul, v, show σW (h.set i _).view = _ from set_σ i _]
  congr 3; clear e
  induction ts generalizing us with
  | nil => cases m; simp
  | cons t ts ih =>
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff] at m
    obtain ⟨u, a, us, b, ⟨⟩⟩ := m
    rw [sumT_cons, sumT_cons, ih _ b, mul_add]; congr 1
    unfold strip at a; split at a <;> cases a
    rename_i j as fs w
    rw [List.partition_eq_filter_filter, Prod.mk.injEq] at w
    obtain rfl : i = j := by have := (List.mem_filter.1 (w.1 ▸ List.mem_singleton_self _ : _ ∈ List.filter _ _)).2; exact List.mem_singleton.1 (of_decide_eq_true this)
    rw [Term.val, Term.val, mul_left_comm]
    refine congrArg _ (.trans (congrArg (sumOver t.bound · (envAt [] [])) (funext fun e => ?_)) (sumOver_mul ..))
    rw [prodF, ← ((List.filter_append_perm (i ∈ ·.1.ids) t.fs).map _).prod_eq, w.1, ← w.2, List.singleton_append, List.map_cons, List.prod_cons, Head.val_leaf, update_self]
    exact congrArg _ (congrArg _ (List.map_congr_left fun f k => Head.congr _ (fun j g => update_of_ne (by rintro rfl; simp [g] at k) ..) (fun _ _ => rfl) _))
theorem Agree.just {bs} (a : Agree (Need.all {} bs) h σ ρ) : Agree (Need.all {} bs) (h.just bs) σ ρ := by
  have (bs : List Body) : (∀ i ∈ (Need.all {} bs).ids, i ∈ bs.flatMap (·.ids)) ∧ ∀ k, (Need.all {} bs).has k → k ∈ bs.flatMap (·.names) := by
    induction bs with
    | nil => simp [Need.all, Need.has]
    | cons b bs ih => exact ⟨fun i m => List.mem_append.2 (((add_ids ..).1 m).imp_right (ih.1 i)), fun k m => List.mem_append.2 (((add_has ..).1 m).imp_right (ih.2 k))⟩
  refine ⟨fun i m => (a.1 i m).symm ▸ ?_, fun k m => (a.2 k m).symm ▸ funext fun j => ?_⟩ <;> simp only [Held.σ, Held.ρ, Held.just, Held.coin, Held.task, inserted]
  exacts [by rw [lookup_graph _ ((this bs).1 i m)]; rfl, by rw [lookup_graph _ ((this bs).2 k m)]; rfl]
theorem Agree.set {is : Std.HashSet ℕ} {ls id} (a : Agree ⟨is.erase id, ls⟩ h σ ρ) (t) : Agree ⟨is, ls⟩ (h.set id t) (update σ id (seen t.get)) ρ :=
  ⟨fun i hi => by rw [set_σ]; by_cases e : i = id <;> simp [e]; exact a.1 i (by simpa [@eq_comm _ id, e] using hi), a.2⟩
theorem Agree.skip {id} (a : Agree n h σ ρ) (no : id ∉ n.ids) (x) : Agree n h (update σ id x) ρ :=
  ⟨fun i hi => by rw [update_of_ne (by rintro rfl; exact no hi)]; exact a.1 i hi, a.2⟩
theorem erased {α β : Type} [BEq α] [Hashable α] [LawfulBEq α] (m : Std.HashMap α β) (d) {a} : ∀ {l : List α}, a ∉ l → (l.foldr (fun i m => m.erase i) m).getD a d = m.getD a d
  | [], _ => rfl
  | b :: l, e => by rw [List.mem_cons, not_or] at e; rw [List.foldr_cons, Std.HashMap.getD_erase, if_neg (by simpa using Ne.symm e.1), erased m d e.2]
theorem Agree.drop (a : Agree n h σ ρ) (is : List ℕ) (ks : List Name) : Agree n (h.drop (is.filter (!n.ids.contains ·)) (ks.filter (!n.has ·))) σ ρ :=
  ⟨fun i hi => by rw [← a.1 i hi]; simp only [Held.σ, Held.task, Held.drop]; rw [erased]; simp [hi],
   fun k hk => by rw [← a.2 k hk]; funext j; simp only [Held.ρ, Held.coin, Held.drop]; rw [erased]; simp [hk]⟩
theorem lookup_map {α β : Type} (f : α → β) (i : ℕ) (l : List (ℕ × α)) : (l.map fun q => (q.1, f q.2)).lookup i = (l.lookup i).map f := by
  induction l with
  | nil => rfl
  | cons q l ih => obtain ⟨a, b⟩ := q; simp only [List.map_cons, List.lookup_cons, ih]; cases i == a <;> rfl
variable {G : Ground p128} {mk : Maker}
def Makes (G : Ground p128) (mk : Maker) : Prop := ∀ c made, (mk c made).map (fun q => (q.1, seen q.2.get)) = made.map fun q => (q.1, q.2.2.val G.gen (c q.2.1).num)
theorem coinW_eq (x) : Word.toZ (coinW x) = coinOf p128 x := by rw [coinW, toZ_ofNat, coinOf]; congr 3
theorem Agree.draw (hm : Makes G mk) {is : Std.HashSet ℕ} {ls : Std.HashMap ℕ (List ℕ)} {now} {made : List (ℕ × ℕ × Made)} (counts c)
    (a : Agree ⟨(made.filter (is.contains ·.1)).foldr (fun q s => s.erase q.1) is, ls.erase now⟩ h σ ρ) :
    Agree ⟨is, ls⟩ (h.draw mk now counts (ls.getD now []) (made.filter (is.contains ·.1)) c) (make G (fun l => (label c counts l).num) made σ) (drawAt ρ now (coinsOf p128 fun l => (label c counts l).num)) := by
  refine ⟨fun i hi => ?_, fun k hk => funext fun j => ?_⟩
  · have e : (made.filter (is.contains ·.1)).lookup i = made.lookup i := by
      clear a; induction made with
      | nil => rfl
      | cons q l ih => obtain ⟨b, q⟩ := q; by_cases g : i = b <;> by_cases g' : b ∈ is <;> simp_all [List.filter_cons, List.lookup_cons, beq_false_of_ne]
    have := congrArg (List.lookup i) (hm (label c counts) (made.filter (is.contains ·.1)))
    rw [lookup_map fun t : Task _ => seen t.get, lookup_map fun q : ℕ × Made => q.2.val G.gen (label c counts q.1).num, e] at this
    simp only [Held.σ, Held.task, Held.draw, paced, inserted, make]
    cases g : made.lookup i <;> rw [g] at this e
    · rw [Option.map_none, Option.map_eq_none_iff] at this
      rw [this]
      refine a.1 i ?_
      generalize made.filter _ = l at e
      induction l with
      | nil => exact hi
      | cons q l ih => obtain ⟨b, q⟩ := q; by_cases g : i = b <;> simp_all [List.lookup_cons, beq_false_of_ne, @eq_comm _ b]; exact ih e
    · obtain ⟨t, h1, h2⟩ := Option.map_eq_some_iff.1 this
      rw [h1]; exact h2
  · have (l : List ℕ) (f : ℕ → Task (Array W × W)) : (l.foldr (fun l m => m.insert (now, l) (f l)) h.coins).getD k noCoin = if k.1 = now ∧ k.2 ∈ l then f k.2 else h.coins.getD k noCoin := by
      induction l with
      | nil => simp
      | cons b l ih => obtain ⟨k, k'⟩ := k; by_cases g : k = now <;> by_cases g' : k' = b <;> simp_all [Std.HashMap.getD_insert, @eq_comm _ now, @eq_comm _ b]
    simp only [Held.ρ, Held.coin, Held.draw, paced, this, drawAt]
    by_cases g : k.1 = now
    · rw [if_pos ⟨g, g ▸ of_decide_eq_true hk⟩, if_pos g, coinsOf, ← coinW_eq, soon_get]
      by_cases g' : j < counts.getD k.2 0 <;> simp [two, Drawn.coins_ok, label, g', -List.getD_eq_getElem?_getD]
    · rw [if_neg (g ·.1), if_neg g, ← a.2 k (by simpa [Need.has, Std.HashMap.getD_erase, Ne.symm g] using hk)]; rfl
theorem element_eq (a j) : Word.toZ (element a j) = (number (((L a).drop (16 * j)).take 16) : ℕ) := by
  rw [element, Word.toZ, low_val, cast_mod, number_eq, Quick.Run.ofLE_take]
  rw [Quick.Run.rd8_add, Quick.Run.rd8_toNat]; congr 1; simp; omega
theorem read_seen (shape a) : seen (.tab shape (readW (volume shape) a)) = readLeaf shape (L a) :=
  tab_seen fun _ hl => by rw [readW, pushAll_get _ (flat_lt hl), element_eq]
theorem entry_eq (id a j) : Word.toZ (entry (id < 4294967296) a j) = (number (((L a).drop (width id * j)).take (width id)) : ℕ) := by
  unfold entry width
  by_cases h : id < 4294967296 <;> simp only [h, decide_true, decide_false, if_true, if_false, Bool.false_eq_true, element_eq]
  rw [Word.toZ, low_val, cast_mod, number_eq, Quick.Run.ofLE_take, Quick.Run.rd8_toNat]; congr 1
theorem readBy_seen (id shape a) : seen (.tab shape (readBy id (volume shape) a)) = readAt (width id) shape (L a) :=
  tab_seen fun _ hl => by rw [readBy, pushAll_get _ (flat_lt hl), entry_eq]
theorem place_eq (M : Rep W) (n : ℕ) : place M n = placeOf (seen M) n := funext fun s => by
  unfold place
  split
  swap; rfl
  rename_i t n' places
  have : (fun j => decide (seen (.pick t n' places) [s, j] ≠ 0)) = fun j => decide ((s ≤ t ∧ j ≤ n') ∧ j = places.getD s 0) := by
    funext j; simp [seen, Rep.val, and_assoc, apply_ite Word.toZ, toZ0, toZ1]
  simp only [placeOf, this]
  generalize places.getD s 0 = i
  split
  · rename_i h
    rw [List.find?_range_eq_some.2 (⟨by simp [h], by simp [h], fun j hj => by simp [hj.ne]⟩ : _ ∧ i ∈ _ ∧ _)]; rfl
  · rename_i h
    rw [List.find?_range_eq_none.2 fun j hj => by simp; omega]; rfl
theorem columns_seen (M : List ℕ → Z) (id t n r) (found : List (List Bytes)) :
    seen (.tab [t, r] (columnsW (id < 4294967296) ((List.range (t + 1)).map (placeOf M n)) (placesOf M (t + 1) n) r ((found.map (·.map (·.toByteArray))).headD []))) = columnsLeaf (width id) M (t + 1) n (r + 1) (found.headD []) := by
  have (q : ℕ) (places : List ℕ) (hq : q ∈ places) (f : List Bytes) : L (((places.zip (f.map (·.toByteArray))).lookup q).getD .empty) = f.getD (places.idxOf q) [] := by
    induction places generalizing f with
    | nil => cases hq
    | cons i l ih => cases f with
      | nil => rfl
      | cons x f =>
        simp only [List.map, List.zip_cons_cons, List.lookup_cons, List.idxOf_cons, BEq.comm (a := i)]
        cases g : q == i; exacts [ih (by simp_all) f, L_toByteArray _]
  have e : (found.map (·.map (·.toByteArray))).headD [] = (found.headD []).map (·.toByteArray) := by cases found <;> rfl
  refine tab_seen fun l hl => ?_
  have h0 := flat_lt hl
  obtain ⟨a, ha, b, hb, rfl⟩ := In.two hl
  have h1 : flat [t, r] [a, b] = (r + 1) * a + b := by simp [flat, volume, mul_comm]
  have hb' := Nat.lt_succ_of_le hb
  rw [h1] at h0 ⊢
  rw [columnsW, pushAll_get _ (by simpa [volume] using h0), entry_eq]
  simp only [Nat.mul_add_div r.succ_pos, Nat.mul_add_mod, Nat.mod_eq_of_lt hb', Nat.div_eq_of_lt hb', add_zero, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le ha), Option.map_some, Option.getD_some, tab_get, e]
  rw [this _ (placesOf M (t + 1) n) (List.mem_dedup.2 (List.mem_map_of_mem (List.mem_range.2 (Nat.lt_succ_of_le ha))))]
  simp [readAt, clip, hb, flat]

def layout (works : Array ℕ) (tree : ℕ → LeafRule × Bool) : Iop.Layout := ⟨tree, fun j => works.getD j 0, fun _ => some .place, fun _ => false⟩
theorem rounds_ops {α : Type} (hm : Makes G mk) (log works tree) {keep} {out : Held → α} {out'} (ho : ∀ h σ ρ, Agree keep h σ ρ → out h = out' σ ρ) {ops : Ops} (sane : ops.sane) (i j k)
    (a : Agree (trim keep ops).2 h σ ρ) : (rounds log mk works tree out (trim keep ops).1 h i j).rounds = (ops.verifier G out' σ ρ).dress (layout works tree) i j k := by
  induction ops generalizing h σ ρ i j k <;> simp only [Ops.verifier, trim, Ops.sane, Bool.and_eq_true, decide_eq_true_eq] at a sane ⊢
  case reject => rfl
  case check => rw [rounds, Held.ended_eq, check_ok log a.all.1, ho _ _ _ a.all.2]; split <;> rfl
  all_goals
    rename_i o ih
    replace ih := fun h σ ρ => @ih h σ ρ (by first | exact sane.2 | exact sane)
    generalize trim keep o = r at a ih
  case define id ps ts =>
    split <;> rename_i c
    · rw [if_pos c] at a
      have := define_ok sane.1 a.add.1
      cases w : asRow ps ts <;> simp only [Option.elim, rounds, say_eq]
      · rw [← this]; exact ih _ _ _ _ _ _ ((a.add.2.set _).drop ..)
      · rw [← row_ok sane.1 w a.add.1]; exact ih _ _ _ _ _ _ (a.add.2.set _)
    · rw [if_neg c] at a; exact ih _ _ _ _ _ _ (a.skip (by simpa using c) _)
  case ghost id g =>
    split <;> rename_i c
    · rw [if_pos c] at a
      obtain ⟨q, sh⟩ := Option.isSome_iff_exists.1 sane.1
      obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 sh
      have := ghost_ok sh fun i hi => a.1 i ((add_ids ..).2 (.inl hi))
      simp only [rounds, say_eq, ← this]
      exact ih _ _ _ _ _ _ ((Agree.set ⟨fun i hi => a.1 i ((add_ids ..).2 (.inr hi)), a.2⟩ _).drop _ [])
    · rw [if_neg c] at a; exact ih _ _ _ _ _ _ (a.skip (by simpa using c) _)
  case routine id R =>
    split <;> rename_i c
    · rw [if_pos c] at a
      have : seen (h.eval ⟨[], R.ids, []⟩ fun s _ => Late.routineW s R).get = R.val σ := by
        rw [Held.eval, after_get]
        refine (Late.routineW_eq _ R).trans (R.congr fun i hi => ?_)
        rw [← a.1 i ((add_ids ..).2 (.inl hi))]; funext l; simp only [σW, Run.View.σ, inserted]; rw [lookup_graph _ hi]; rfl
      simp only [rounds, ← this]
      exact ih _ _ _ _ _ _ (Agree.set ⟨fun i hi => a.1 i ((add_ids ..).2 (.inr hi)), a.2⟩ _)
    · rw [if_neg c] at a; exact ih _ _ _ _ _ _ (a.skip (by simpa using c) _)
  all_goals
    obtain ⟨x, is, ls⟩ := r
    simp only [rounds, say_eq, apply_ite Q.rounds, Q.rounds, Iop.Verifier.dress]
  · simp only [ih _ _ _ _ _ k (a.draw hm _ _)]; rfl
  · congr; funext bytes
    split <;> rename_i c
    · rw [ih _ _ _ _ _ k (a.set _), readBy_seen, L_toByteArray]
    · exact ih _ _ _ _ _ k (Agree.skip (n := ⟨is, ls⟩) ⟨fun i hi => a.1 i (by simp [hi]; rintro rfl; exact c hi), a.2⟩ c _)
  · rw [ih _ _ _ _ _ k a]; rfl
  · rename_i id f M s n r
    have g : seen (h.task M).get = σ M := a.1 M (by simp)
    simp only [place_eq, g, (lasts_eq _).1, together]
    congr; funext found
    rw [← columns_seen]
    exact ih _ _ _ _ _ _ ((Agree.set ⟨fun i hi => a.1 i (by simp [hi]), a.2⟩ _).drop _ [])
theorem opsOf_sane (cfg) : ∀ ms z, (opsOf cfg ms z).sane
  | [], _ => by rw [opsOf]; split <;> rfl
  | m :: ms, z => by
    rw [opsOf]; split; · rfl
    rename_i z' e; have := opsOf_sane cfg ms z'
    cases m <;> try exact this
    · simp only [step, Option.ite_none_right_eq_some] at e; simp only [Move.ops]; split <;> simp [Ops.sane, *]
    · rename_i f; cases f <;> try exact this
      simp only [Move.ops, Fact.told]; split_ifs with c <;> simp [Ops.sane, Fact.told, *]
/-- **The rounds on words are the verifier's.** -/
theorem rounds_eq {α : Type} (hm : Makes G mk) (log works tree) {keep} {out : Held → α} {out'} (ho : ∀ h σ ρ, Agree keep h σ ρ → out h = out' σ ρ) (cfg ms z i j k)
    (a : Agree (trim keep (opsOf cfg ms z)).2 h σ ρ) :
    (rounds log mk works tree out (trim keep (opsOf cfg ms z)).1 h i j).rounds = (verifier cfg G out' ms z σ ρ).dress (layout works tree) i j k :=
  verifier_ops ms z σ ρ ▸ rounds_ops hm log works tree ho (opsOf_sane ..) i j k a
end KL.Act
