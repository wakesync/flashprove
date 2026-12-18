-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/HidesRows.lean: words as code words of their rows, and the points at which they show. -/
import KL.HidesWalk
set_option linter.unusedSectionVars false
noncomputable section
namespace KL
open Finset Function FlashProve FlashProve.Compiler VerifiableInference
open scoped ENNReal NNRat Classical

variable {p : ℕ} [Big p] {cfg : Config} {G : Ground p} {tosses : Tosses} {slots size : ℕ} {ω : Leaves (ZMod p)}
theorem offsets_cons (b : Block) (bs : List Block) : offsets (b :: bs) = (0, b) :: (offsets bs).map fun q => (b.cnt + q.1, q.2) := by
  simp only [offsets, List.mapIdx_cons, List.take_zero, List.map_nil, List.sum_nil, List.take_succ_cons, List.map_cons, List.sum_cons]
  congr 1
  exact List.ext_getElem (by simp) fun _ _ _ => by simp
theorem stacked_at {len} {σ : Leaves (ZMod p)} {b : Block} : ∀ {blocks : List Block} {lo}, (lo, b) ∈ offsets blocks → b ∈ blocks ∧ lo + b.cnt ≤ (blocks.map (·.cnt)).sum ∧
    ∀ c, ∀ r < b.cnt, stacked len σ blocks [c, lo + r] = joined b.T len b.cnt (σ b.τ) (σ b.load) [c, r]
  | [], _, h => by simp [offsets] at h
  | a :: bs, lo, h => by
    rw [offsets_cons] at h
    rcases List.mem_cons.1 h with h | h
    · cases h
      exact ⟨List.mem_cons_self, by simp, fun c r hr => by simp [stacked, hr]⟩
    · obtain ⟨⟨lo', b'⟩, hq, e⟩ := List.mem_map.1 h
      cases e
      obtain ⟨h1, h2, h3⟩ := stacked_at hq
      refine ⟨List.mem_cons_of_mem _ h1, by simp only [List.map_cons, List.sum_cons]; omega, fun c r hr => ?_⟩
      rw [← h3 c r hr, stacked, if_neg (by simp; omega)]
      simp [add_assoc]
theorem stacked_one {len cnt T τ load} (h : 0 < cnt) (σ : Leaves (ZMod p)) : stacked len σ [⟨cnt, T, τ, load⟩] = joined T len cnt (σ τ) (σ load) := by
  funext l
  rw [stacked]
  split
  · rfl
  next a =>
    refine (if_neg fun b => a ?_).symm
    obtain ⟨i, -, j, hj, rfl⟩ := In.two b
    simp; omega
theorem encoded_shift {count len R T cnt lo r : ℕ} {x w v : List ℕ → ZMod p} (hr : r < cnt) (hR : lo + cnt ≤ R)
    (h : ∀ a < count - 1 + 1, evalF (fun c => w [c, lo + r]) len (x [a]) = evalF (fun c => v [c, r]) T (x [a])) (l : List ℕ) :
    encoded count len R x w (l ++ [lo + r]) = encoded count T cnt x v (l ++ [r]) := by
  by_cases e : ∃ a ≤ count - 1, l = [a]
  · obtain ⟨a, ha, rfl⟩ := e
    rw [encoded, encoded, List.singleton_append, List.singleton_append, clip_in _ (In.pair ha (by omega)), clip_in _ (In.pair ha (by omega))]
    exact h a (by omega)
  · have out {j b} (g : In (l ++ [j]) [count - 1, b]) : False := by
      obtain ⟨a, ha, k, -, g⟩ := g.two
      exact e ⟨a, ha, (List.append_inj' (s₂ := [a]) (t₂ := [k]) g rfl).1⟩
    exact (if_neg out).trans (if_neg out).symm
theorem fixed_unique {z : State} (h : z.ids.Nodup) {i a b} (ha : (i, a) ∈ z.fixed) (hb : (i, b) ∈ z.fixed) : a = b :=
  Option.some.inj ((lookup_of_mem h ha).symm.trans (lookup_of_mem h hb))

/-- The points at which rows of f show. -/
def pointsOf (all : List (Showing p)) (f : ℕ) : List (ZMod p) := all.flatMap fun q => if q.f = f then (List.range (q.count - 1 + 1)).map fun a => q.x [a] else []
theorem points_length (pub : Leaves (ZMod p)) (view : View) (ms : List Move) (f : ℕ) {k} :
    (pointsOf (showings G pub view ms k) f).length = view.weight f * (view.answers.filter (·.2.1 = f)).length + asked ms f := by
  rw [showings, pointsOf, List.flatMap_append, List.length_append]
  congr 1
  · induction view.answers with
    | nil => rfl
    | cons q l ih =>
      rw [List.map_cons, List.flatMap_cons, List.length_append, ih, List.filter_cons]
      by_cases e : q.2.1 = f <;> simp [e, View.weight]; ring
  · unfold asked queried
    induction ms with
    | nil => rfl
    | cons m l ih =>
      cases m <;> try exact ih
      rename_i g _ _ _ _
      simp only [List.filterMap_cons, List.flatMap_cons, List.length_append, ih, List.filter_cons]
      by_cases e : g = f <;> simp [e]
/-- The answers of f skip k columns, and if k isn't 0 they fit in the T - k entries past these, while its columns and n more fit in the k. -/
def Padded (all : List (Showing p)) (f T n : ℕ) : Prop := ∃ k, (∀ q ∈ all, q.f = f → q.skip = if q.ans then k else 0) ∧
  (k = 0 ∨ (pointsOf (all.filter (!·.ans)) f).length + n ≤ k ∧ (pointsOf (all.filter (·.ans)) f).length + k ≤ T)
theorem showings_answered (pub : Leaves (ZMod p)) (view : View) (ms : List Move) (k) : (showings G pub view ms k).filter (·.ans) = showings G pub view [] k := by
  rw [showings, showings, List.filter_append, List.filter_eq_self.2 (List.forall_mem_map.2 fun _ _ => rfl), List.filter_eq_nil_iff.2 fun q hq => ?_]; · rfl
  obtain ⟨m, -, g⟩ := List.mem_filterMap.1 hq
  cases m <;> cases g; simp
theorem answered_length (pub : Leaves (ZMod p)) (view : View) (ms : List Move) (f k) :
    (pointsOf ((showings G pub view ms k).filter (·.ans)) f).length = view.weight f * (view.answers.filter (·.2.1 = f)).length := by
  rw [showings_answered, points_length]; rfl
theorem showings_asked (pub : Leaves (ZMod p)) (view : View) (ms : List Move) (k) : (showings G pub view ms k).filter (!·.ans) = showings G pub { view with answers := [] } ms k := by
  rw [showings, showings, List.filter_append, List.filter_eq_nil_iff.2 (List.forall_mem_map.2 fun _ _ => by simp), List.filter_eq_self.2 fun q hq => ?_]; · rfl
  obtain ⟨m, -, g⟩ := List.mem_filterMap.1 hq
  cases m <;> cases g; rfl
theorem asked_length (pub : Leaves (ZMod p)) (view : View) (ms : List Move) (f k) : (pointsOf ((showings G pub view ms k).filter (!·.ans)) f).length = asked ms f := by
  rw [showings_asked, points_length]; simp
theorem showings_skip {pub : Leaves (ZMod p)} {view : View} {ms k q} (hq : q ∈ showings G pub view ms k) :
    q.skip = (if q.ans then if q.f ∈ [given, copy] then k else view.skip q.f else 0) ∧ (q.ans → 0 < (view.answers.filter (·.2.1 = q.f)).length) := by
  rcases List.mem_append.1 hq with hq | hq
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hq; exact ⟨rfl, fun _ => List.length_pos_of_mem (List.mem_filter.2 ⟨hv, decide_eq_true rfl⟩)⟩
  · obtain ⟨m, -, g⟩ := List.mem_filterMap.1 hq
    cases m <;> cases g; exact ⟨rfl, nofun⟩
theorem padded_showings {pub : Leaves (ZMod p)} {view : View} {ms : List Move} {f T n k} (own : view.weight f * (view.answers.filter (·.2.1 = f)).length + asked ms f + n ≤ view.reach f T)
    (few : f ∈ [given, copy] → k = 0 ∨ view.weight f * (view.answers.filter (·.2.1 = f)).length + k ≤ T ∧ asked ms f + n ≤ k) : Padded (showings G pub view ms k) f T n := by
  by_cases none : (view.answers.filter (·.2.1 = f)).length = 0
  · refine ⟨0, fun q hq e => ?_, .inl rfl⟩
    rw [(showings_skip hq).1, if_neg fun a => (e ▸ (showings_skip hq).2 a).ne' none, ite_self]
  refine ⟨if f ∈ [given, copy] then k else view.skip f, fun q hq e => e ▸ (showings_skip hq).1, ?_⟩
  rw [answered_length, asked_length]
  split
  · exact (few ‹_›).imp_right And.symm
  · exact (View.reach_room ((Nat.add_assoc ..).symm.trans_le own)).imp_right (·.resolve_left (none ·.1))
def pointsE (all : List (Showing p)) (f : ℕ) : List E := all.flatMap fun q => if q.f = f then (List.range (q.count - 1 + 1)).map q.y else []
theorem at_most_one {view : View} {f : ℕ} (one : ∀ q ∈ view.answers, q.2.1 = f → (view.answers.filter (·.2.1 = f)).length ≤ 1) : (view.answers.filter (·.2.1 = f)).length ≤ 1 :=
  by_contra fun no => let ⟨q, m⟩ := List.exists_mem_of_length_pos (one_pos.trans (not_le.1 no)); no (one q (List.mem_filter.1 m).1 (of_decide_eq_true (List.mem_filter.1 m).2))
theorem pointsE_each (pub : Leaves (ZMod p)) {view : View} {k} (ms : List Move) {f : ℕ} (thin : width f ≠ 16) :
    ∑ v ∈ (pointsE (showings G pub view ms k) f).toFinset, Fold.cost v ≤ (pointsOf (showings G pub view ms k) f).length + (view.answers.filter (·.2.1 = f)).length := by
  rw [points_length, showings, pointsE, List.flatMap_append, List.toFinset_append, add_right_comm]
  refine (Fold.cost_union _ _).trans (add_le_add ?_ ?_)
  · induction view.answers with
    | nil => rfl
    | cons q l ih =>
      rw [List.map_cons, List.flatMap_cons, List.toFinset_append, List.filter_cons]
      refine (Fold.cost_union _ _).trans ((Nat.add_le_add_left ih _).trans ?_)
      by_cases e : q.2.1 = f <;> simp only [e, if_true, if_false, decide_true, decide_false, List.length_cons]; swap; · simp
      have := (sum_le_card_nsmul _ _ _ fun v _ => Fold.cost_le v).trans (Nat.mul_le_mul_right _ ((card_le_card (s := ((List.range (view.weight f - 1 + 1)).map fun a => Bin.ext (pub q.2.2) [min a (view.extra f)]).toFinset)
        (t := (range (view.extra f + 1)).image (Bin.ext (pub q.2.2) [·])) fun v m => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact mem_image_of_mem _ (mem_range.2 (by omega))).trans (card_image_le.trans_eq (card_range _))))
      have top := ext_top; have w : view.weight f = (extTop + 1) * view.extra f + 2 := by rw [View.weight, if_neg thin]
      rw [Nat.succ_mul, mul_comm] at this
      exact (Nat.add_le_add_right this _).trans (by rw [Nat.mul_succ]; omega)
  · unfold asked queried
    induction ms with
    | nil => rfl
    | cons m l ih =>
      cases m <;> try exact ih
      rename_i g M s i _
      simp only [List.filterMap_cons, List.flatMap_cons, List.toFinset_append, List.filter_cons]
      refine (Fold.cost_union _ _).trans ((Nat.add_le_add_left ih _).trans ?_)
      by_cases e : g = f <;> simp only [e, if_true, if_false, decide_true, decide_false, List.map_cons, List.sum_cons]; swap; · simp
      refine Nat.add_le_add_right (le_trans (le_of_eq ?_) ((Bin.cost_points (range (s.top + 1)) (placeOf (pub M) (i.top + 1))).trans_eq (card_range _))) _
      congr 1
theorem pointsE_cost (pub : Leaves (ZMod p)) {view : View} {k} (ms : List Move) {f : ℕ} (thin : width f ≠ 16) (one : ∀ q ∈ view.answers, q.2.1 = f → (view.answers.filter (·.2.1 = f)).length ≤ 1) :
    ∑ v ∈ (pointsE (showings G pub view ms k) f).toFinset, Fold.cost v ≤ (pointsOf (showings G pub view ms k) f).length + 1 := (pointsE_each pub ms thin).trans (Nat.add_le_add_left (at_most_one one) _)
theorem asked_cost (pub : Leaves (ZMod p)) (view : View) (ms : List Move) {f} (k) (thin : width f ≠ 16) : let part := (showings G pub view ms k).filter (!·.ans)
    ∑ v ∈ (pointsE part f).toFinset, Fold.cost v ≤ (pointsOf part f).length := by rw [showings_asked]; exact pointsE_each pub ms thin
theorem pointsE_part {all : List (Showing p)} {g f v} (m : v ∈ pointsE (all.filter g) f) : v ∈ pointsE all f :=
  let ⟨q, hq, m⟩ := List.mem_flatMap.1 m; List.mem_flatMap.2 ⟨q, List.mem_of_mem_filter hq, m⟩
theorem thin_own {f : ℕ} (thin : width f ≠ 16) : f ∉ [given, copy] := fun m => thin (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> rfl)
/-- What the points of a binary root cost, and a power of two over those of its answers that divides what they skip. -/
def LightRoot (all : List (Showing p)) (f : ℕ) : Prop := let cost (l : List (Showing p)) := ∑ v ∈ (pointsE l f).toFinset, Fold.cost v; let said := all.filter (·.ans); let asked := all.filter (!·.ans)
  cost all ≤ (pointsOf all f).length + 1 ∧ cost said ≤ (pointsOf said f).length + 1 ∧ cost asked ≤ (pointsOf asked f).length ∧ ∃ a, (pointsOf said f).length + 1 ≤ 2 ^ a ∧ ∀ u ∈ said, u.f = f → 2 ^ a ∣ u.skip

variable {h : Mind} {σ₀ σ : Tape p slots size → Leaves (ZMod p)} {I : List ℕ} {S : Programs} {batch : Bool}
theorem Priv.evaluated (a : Priv ω h σ₀ σ I) {id x w i s col} (e : h.made.lookup id = some (.eval x w i s col)) (t) :
    σ t id = encoded (i.top + 1) (col.top + 1) (s.top + 1) (σ t x) (σ t w) := by
  obtain ⟨-, _, _, -, -, d⟩ := a.made _ (mem_of_lookup e)
  exact d t
theorem Priv.coded (a : Priv ω h σ₀ σ I) (b : Based G h σ S batch) {f q} (e : h.look.rowsOf S batch f = some q) : Coded G h σ f q := by
  unfold Look.rowsOf at e
  split_ifs at e with h1 h2 h3 h4
  · cases e; exact h1 ▸ b.given h2
  · cases e; exact h3 ▸ b.copy h4
  obtain ⟨how, e1, e⟩ := Option.bind_eq_some_iff.1 e
  cases how <;> try cases e
  obtain ⟨how, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases how <;> try cases e
  obtain ⟨⟨rfl, -, hf, rfl, hs⟩, e'⟩ := Option.ite_none_right_eq_some.1 e
  cases e'
  obtain ⟨-, _, _, -, ok, d⟩ := a.made _ (mem_of_lookup e2)
  refine ⟨fun u hu => (of_decide_eq_true ok u hu).2, _, by rw [hs]; exact mem_of_lookup hf, fun t => ⟨d t, ?_⟩⟩
  rw [hs, a.evaluated e1, b.dom]
theorem Look.rowsOf_plain {h : Look} {f q} (e : h.rowsOf S batch f = some q) : ¬width f ≠ 16 := by
  unfold Look.rowsOf at e
  split_ifs at e with h1 h2 h3 h4
  · subst h1; decide
  · subst h3; decide
  obtain ⟨how, e1, e⟩ := Option.bind_eq_some_iff.1 e
  cases how <;> try cases e
  obtain ⟨how, e2, e⟩ := Option.bind_eq_some_iff.1 e
  cases how <;> try cases e
  exact not_not.2 (Option.ite_none_right_eq_some.1 e).1.2.1.2
theorem Priv.root (a : Priv ω h σ₀ σ I) {f q} (e : h.look.rootOf f = some q) : (0 < q.2.2.cnt ∧ q.2.2.T < q.2.1) ∧ ∃ n, (f, [n, q.2.2.cnt - 1]) ∈ h.z.fixed ∧ ∀ t,
    σ t q.1 = joined q.2.2.T q.2.1 q.2.2.cnt (σ t q.2.2.τ) (σ t q.2.2.load) ∧ ∀ i ≤ n, ∀ r < q.2.2.cnt, σ t f [i, r] = ((rowE (σ t q.1) q.2.1 r (Bin.point i)).c0.toNat : ℕ) := by
  obtain ⟨how, e1, e⟩ := Option.bind_eq_some_iff.1 e
  split at e; swap; · cases e
  obtain ⟨how, e2, e⟩ := Option.bind_eq_some_iff.1 e
  split at e; swap; · cases e
  rename_i i r c u _ _ _ _ _ b
  obtain ⟨⟨form, apart, hf, rfl, hs⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨-, _, _, -, ok, d⟩ := a.made _ (mem_of_lookup e2)
  obtain ⟨-, _, _, -, -, d'⟩ := a.made _ (mem_of_lookup e1)
  have ok := of_decide_eq_true ok b (.head _)
  refine ⟨ok, i.top, by rw [hs]; exact mem_of_lookup hf, fun t => ⟨(d t).trans (stacked_one ok.1 _), fun x hx y hy => (congrFun (d' t) _).trans ?_⟩⟩
  have inside : In [x, y] (tops [i, r]) := In.pair hx (by dsimp only at hy; omega)
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at apart
  rw [form, How.val, lowOf, clip_in _ inside, bodyVal, clip_in _ inside]
  generalize u / 8 = w
  simp [RulesKit.val_bound, view_word, envAt, Ne.symm apart.1.1, Ne.symm apart.1.2.1, apart.2.1.1, rowE, Bin.enc, show ∀ a b, Bin.view (σ t) 7 [a, b] = Bin.basis a (Bin.point b) from fun _ _ => rfl]
theorem Priv.fold (a : Priv ω h σ₀ σ I) {f q} (e : h.look.foldOf f = some q) : h.look.rootOf f = none ∧ 2 * (q.2.2.2.1 + 1) ≤ q.2.1 ∧ ∃ n top, (f, [n, 15]) ∈ h.z.fixed ∧ ∀ t,
    (∀ c x, σ t q.1 [c, x] = if c ≤ q.2.2.2.1 then σ t q.2.2.1 [c, x] else if c - (q.2.2.2.1 + 1) ≤ top then σ t q.2.2.2.2 [c - (q.2.2.2.1 + 1), x] else 0) ∧
    ∀ i ≤ n, ∀ r < 16, σ t f [i, r] = ((foldE (σ t q.1) q.2.1 (.ofB (Fold.pt i r))).c0.toNat : ℕ) := by
  obtain ⟨how, e1, e⟩ := Option.bind_eq_some_iff.1 e
  split at e; swap; · cases e
  obtain ⟨how, e2, e⟩ := Option.bind_eq_some_iff.1 e
  split at e; swap; · cases e
  obtain ⟨⟨hf, le⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨-, _, _, -, -, d⟩ := a.made _ (mem_of_lookup e2)
  obtain ⟨-, _, _, -, -, d'⟩ := a.made _ (mem_of_lookup e1)
  exact ⟨by rw [Look.rootOf, e1]; rfl, le, _, _, mem_of_lookup hf, fun t => ⟨fun c x => congrFun (d t) _, fun x hx y hy => (congrFun (d' t) _).trans (if_pos (In.pair hx (Nat.le_of_lt_succ hy)))⟩⟩
variable (h σ) in
/-- A folded tree shows its message's values. -/
def Folding (all : List (Showing p)) : Prop := ∀ f q, width f ≠ 16 → h.look.foldOf f = some q → ∀ u ∈ all, u.f = f → ∀ t, σ t u.id = u.folds q.2.1 (σ t q.1)
theorem Priv.folding (a : Priv ω h σ₀ σ I) {z₀ done view pub skip} (c : ∀ t, Pub cfg G tosses z₀ h.z done (σ t)) (hides : h.look.hides S batch view) {L : List ℕ}
    (known : ∀ t, ∀ i ∈ L ++ drawn done, σ t i = pub i) (points : ∀ q ∈ view.answers, q.2.2 ∈ L ++ drawn done) : Folding h σ (showings G pub view done skip) := fun f q wide e u hu x t => by
  obtain ⟨none, -, n, _, h4, h5⟩ := a.fold e
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    replace x : v.2.1 = f := x
    have h1 := (if_pos (x ▸ wide)).mp ((of_decide_eq_true hides).1 v hv)
    rw [x, e, none, Option.any_some] at h1
    obtain ⟨-, _, _, -, -, d⟩ := a.made _ (mem_of_lookup (of_decide_eq_true (h1.resolve_right (nomatch ·.2))))
    simp only [Showing.folds, if_true, ← known t _ (points v hv), x, if_neg (show f ∉ [given, copy] from fun m => wide (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> rfl))]
    exact d t
  · obtain ⟨m, hm, g⟩ := List.mem_filterMap.1 hu
    cases m <;> cases g
    obtain ⟨-, -, h1, h2, h3⟩ := (c t).did _ hm
    cases x
    have := fixed_unique (c t).apart h2 h4
    simp only [List.cons.injEq, and_true] at this
    simp only [Showing.folds, Bool.false_eq_true, if_false]
    rw [h3, ← known t _ (List.mem_append_right _ h1), this.2]
    refine clip_congr fun l hl => ?_
    obtain ⟨x, -, y, hy, rfl⟩ := hl.two
    exact (h5 t).2 _ (this.1 ▸ Nat.le_of_lt_succ (placeOf_lt (Nat.succ_pos _) _)) _ (by omega)
variable (h σ) in
/-- A binary root shows its rows, at few points. -/
def Rooted (all : List (Showing p)) : Prop := Folding h σ all ∧ ∀ f q, width f ≠ 16 → h.look.rootOf f = some q →
  LightRoot all f ∧ ∀ u ∈ all, u.f = f → ∀ t, σ t u.id = u.words q.2.1 q.2.2.cnt (σ t q.1)
theorem Priv.rooted (a : Priv ω h σ₀ σ I) {z₀ done view pub skip} (c : ∀ t, Pub cfg G tosses z₀ h.z done (σ t)) (hides : h.look.hides S batch view) {L : List ℕ}
    (known : ∀ t, ∀ i ∈ L ++ drawn done, σ t i = pub i) (points : ∀ q ∈ view.answers, q.2.2 ∈ L ++ drawn done) : Rooted h σ (showings G pub view done skip) := And.intro (a.folding c hides known points) fun f q wide e => by
  have key v (hv : v ∈ view.answers) (x : v.2.1 = f) := ((if_pos (x ▸ wide)).mp ((of_decide_eq_true hides).1 v hv)).resolve_left fun y => by
    obtain ⟨r, y, -⟩ := (Option.any_eq_true _ _).1 y
    cases e.symm.trans (x ▸ (a.fold y).1)
  have one v hv (x : v.2.1 = f) : (view.answers.filter (·.2.1 = f)).length ≤ 1 := x ▸ (key v hv x).1
  refine ⟨⟨pointsE_cost _ _ wide one, by rw [showings_answered]; exact pointsE_cost _ _ wide one, asked_cost _ _ _ _ wide, (view.weight f + 1).size, ?_, fun u hu x => ?_⟩, fun u hu x t => ?_⟩
  · rw [answered_length]
    exact (Nat.succ_le_succ ((Nat.mul_le_mul_left _ (at_most_one one)).trans_eq (mul_one _))).trans (Nat.lt_size_self _).le
  · rw [showings_answered, showings, List.filterMap_nil, List.append_nil] at hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    replace x : v.2.1 = f := x
    have h1 := (key v hv x).2
    rw [x, e, Option.any_some] at h1
    obtain ⟨how, -, h1⟩ := (Option.any_eq_true _ _).1 h1
    dsimp only; rw [x, if_neg (thin_own wide)]
    split at h1; rotate_right; · cases h1
    exacts [(of_decide_eq_true h1).2.2.2.2.2 ▸ Nat.dvd_zero _, (of_decide_eq_true h1).2.2.2]
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    have h1 := (key v hv x).2
    rw [show v.2.1 = f from x, e, Option.any_some] at h1
    obtain ⟨how, e1, h1⟩ := (Option.any_eq_true _ _).1 h1
    replace x : v.2.1 = f := x
    obtain ⟨-, _, _, -, -, d⟩ := a.made _ (mem_of_lookup e1)
    refine (d t).trans ?_
    split at h1; rotate_right; · cases h1
    · obtain ⟨rfl, ne, h2, h3, h4, none⟩ := of_decide_eq_true h1
      simp only [Showing.words, if_true, ← h2, ← h3, ← known t _ (points v hv), x, h4, zero_add, one_mul, if_neg (thin_own wide), none, beyond_zero]
      refine clip_congr fun l hl => ?_
      obtain ⟨r, hr, k, -, rfl⟩ := In.two hl
      simp [bodyVal, tops, clip_in _ (In.single hr), RulesKit.val_bound, view_word, view_basis, envAt, Ne.symm ne, rowE, Bin.enc, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hr)]
    · rename_i s j u c _
      obtain ⟨rfl, ne, h2, -⟩ := of_decide_eq_true h1
      simp only [List.cons.injEq, and_true, List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil] at ne h2
      obtain ⟨h2, h3, h4, h5⟩ := h2
      simp only [Showing.words, if_true, ← h2, ← h3, ← known t _ (points v hv), x, ← h4, ← h5, if_neg (thin_own wide)]
      refine clip_congr fun l hl => ?_
      obtain ⟨r, hr, k, -, rfl⟩ := In.two hl
      have low : r / (u.top + 1) < j.top + 1 := Nat.div_lt_of_lt_mul (by rw [mul_comm, ← h5]; exact Nat.lt_succ_of_le hr)
      have w : j.top ≤ view.weight f - 1 := by rw [View.weight, if_neg wide, ← h4, Nat.succ_mul]; omega
      refine congrArg (fun v : E => (((v.co k).toNat : ℕ) : ZMod p)) ((clip_in _ (In.single hr)).trans ?_)
      simp only [cube, sumT_cons, sumT_nil, Term.val, sumOver, List.dropLast, List.headD_cons, Int.cast_one, one_mul, add_zero]
      rw [min_eq_left (by omega), min_eq_left (by omega), sum_eq_single_of_mem _ (mem_range.2 low), sum_eq_single_of_mem _ (mem_range.2 (Nat.mod_lt r u.top.succ_pos))]
      · rw [rowE, Bin.enc, sum_range_add _ (view.skip f), sum_eq_zero (s := range (view.skip f)) fun c m => by simp [beyond, (mem_range.1 m).not_ge, show Bin.word 0 = 0 from rfl], zero_add]
        simp [view_word, view_basis, envAt, ne, beyond, flat, volume, tops, Nat.div_add_mod, Nat.div_add_mod']
      · intro y _ g
        simp [envAt, ne, flat, volume, tops, show r ≠ (u.top + 1) * (r / (u.top + 1)) + y from fun e => g (Nat.add_left_cancel (e.symm.trans (Nat.div_add_mod ..).symm))]
      · refine fun y _ g => sum_eq_zero fun z m => ?_
        simp [envAt, ne, flat, volume, tops, show r ≠ (u.top + 1) * y + z from fun e => g (by rw [e, Nat.mul_add_div u.top.succ_pos, Nat.div_eq_of_lt (mem_range.1 m)]; rfl)]
  · obtain ⟨m, hm, g⟩ := List.mem_filterMap.1 hu
    cases m <;> cases g
    obtain ⟨-, -, h1, h2, h3⟩ := (c t).did _ hm
    obtain ⟨pos, n, h4, h5⟩ := a.root e
    cases x
    have := fixed_unique (c t).apart h2 h4
    simp only [List.cons.injEq, and_true] at this
    simp only [Showing.words, Bool.false_eq_true, if_false]
    rw [h3, ← known t _ (List.mem_append_right _ h1), this.2]
    refine clip_congr fun l hl => ?_
    obtain ⟨x, -, y, hy, rfl⟩ := hl.two
    exact (h5 t).2 _ (this.1 ▸ Nat.le_of_lt_succ (placeOf_lt (Nat.succ_pos _) _)) _ (by omega)
/-- The answers of a proof's own word. -/
theorem Priv.answer (a : Priv ω h σ₀ σ I) {id z w len rows k n : ℕ} (e : (h.look.made id).any fun
    | .eval x u i s col => (x = z ∧ u = w ∧ i.top + 1 = n ∧ col.top + 1 = len ∧ s.top + 1 = rows) ∧ k = 0
    | .body [i, s] [] [⟨1, [c], fs⟩] => fs = pastTerm k z w i s c ∧ [c, i, s].Nodup ∧ i.top + 1 = n ∧ k + c.top + 1 = len ∧ s.top + 1 = rows
    | _ => false) (t) : σ t id = encoded n len rows (σ t z) (beyond k (σ t w)) := by
  obtain ⟨how, e1, h1⟩ := (Option.any_eq_true _ _).1 e
  split at h1; rotate_right; · cases h1
  · obtain ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩ := of_decide_eq_true h1
    rw [a.evaluated e1, beyond_zero]
  · obtain ⟨rfl, apart, rfl, rfl, rfl⟩ := of_decide_eq_true h1
    obtain ⟨-, _, _, -, -, d⟩ := a.made _ (mem_of_lookup e1)
    exact (d t).trans (pastTerm_val apart ..)
theorem Priv.showing (a : Priv ω h σ₀ σ I) (b : Based G h σ S batch) {z₀ done view pub} (c : ∀ t, Pub cfg G tosses z₀ h.z done (σ t))
    (hides : h.look.hides S batch view) (known : ∀ t, ∀ i ∈ givenZ :: drawn done, σ t i = pub i) (points : ∀ q ∈ view.answers, q.2.2 ∈ givenZ :: drawn done)
    {u} (hu : u ∈ showings G pub view done (S.skipAt batch)) {q} (e : h.look.rowsOf S batch u.f = some q) (t) :
    σ t u.id = encoded u.count q.2.1 (q.2.2.map (·.cnt)).sum u.x (beyond u.skip (σ t q.1)) := by
  rcases List.mem_append.1 hu with hu | hu
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    dsimp only at e ⊢
    rw [← known t _ (points v hv)]
    rcases (if_neg (Look.rowsOf_plain e)).mp ((of_decide_eq_true hides).1 v hv) with ⟨h1, rfl, two⟩ | ⟨h1, x, two, e1⟩ | ⟨zero, h1⟩
    · simp only [Look.rowsOf, if_true, if_neg h1] at e
      cases e
      cases batch; swap; · exact absurd rfl h1
      simpa [two, answersF_eq, Programs.skipAt] using (b.ans h1).2 t
    · simp only [x, Look.rowsOf, if_true, if_neg h1, if_neg (show copy ≠ given by decide)] at e
      cases e
      cases batch; swap; · exact absurd rfl h1
      obtain ⟨-, _, _, -, -, d⟩ := a.made _ (mem_of_lookup e1)
      simpa [x, two, answersF_eq, Programs.skipAt] using (d t).trans (S.answering_val (b.ans h1).1 ..)
    · rw [show (if v.2.1 ∈ [given, copy] then S.skipAt batch else view.skip v.2.1) = view.skip v.2.1 from ite_eq_right_iff.2 fun x => (zero x).trans (if_pos x).symm]
      exact a.answer (by rwa [e, Option.any_some] at h1) t
  · obtain ⟨m, hm, g⟩ := List.mem_filterMap.1 hu
    cases m <;> cases g
    obtain ⟨-, -, h1, h2, h3⟩ := (c t).did _ hm
    obtain ⟨-, n, h4, h5⟩ := a.coded b e
    have := fixed_unique b.apart h2 h4
    simp only [List.cons.injEq, and_true] at this
    dsimp only at h5 ⊢
    rw [beyond_zero, h3, ← known t _ (List.mem_cons_of_mem _ h1), (h5 t).2, this.2]
    refine clip_congr fun l hl => ?_
    obtain ⟨x, -, y, hy, rfl⟩ := hl.two
    exact clip_in _ (In.pair (this.1 ▸ Nat.le_of_lt_succ (placeOf_lt (Nat.succ_pos _) _)) hy)
end KL
