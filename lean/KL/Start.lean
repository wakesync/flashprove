-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Start.lean. -/
import KL.Inv
import KL.Decode
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
variable {p : ℕ} [Big p] {b : Bool}
namespace Public
/-- E is what the tree's word has beside the index's code word. The points tell the code words near E apart, and none but 0 is 0 at them. -/
def Near (pt : ℕ → ZMod p) (E z : List ℕ → ZMod p) (rows : ℕ) (C : Code) : Prop := outsideF pt E z rows C ∧ valueF pt E 0 z rows C = 0
theorem zero_row {pt : ℕ → ZMod p} (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) {C : Code} (h : C.exact) {w ans z r} (m : rowF pt w 0 ans z r C) : ∀ c < C.len, w c = 0 :=
  let ⟨_, B, few, k⟩ := CodesKit.row_iff.1 m
  exact_unique inj h (w' := 0) B few fun i hi out => (k i hi out).symm.trans (by simp [evalF])
/-- An honest tree is near, at any points. -/
theorem near_zero {pt : ℕ → ZMod p} (inj : Set.InjOn pt (Set.Iio (2 ^ 35))) {C : Code} (h : C.exact) (z rows) : Near pt 0 z rows C :=
  ⟨fun _ _ _ _ _ a b c k _ => (zero_row inj h a c k).trans (zero_row inj h b c k).symm, funext fun l => by
    unfold valueF clip; split; swap; rfl
    rename_i m; obtain ⟨a, ha, b, -, rfl⟩ := In.two m
    dsimp only; split; swap; rfl
    rename_i e; exact zero_row inj h e.choose_spec _ (by have := (CodesKit.exact_iff.1 h).1; show a < _; omega)⟩
end Public
theorem Programs.lent_cases (S : Programs) (b) : S.near b = none ∧ S.lent b = [] ∧ (b = false → S.granted = []) ∨ ∃ q, b = false ∧ S.near false = some q ∧ q.2.exact ∧
    S.lent false = [(indexZ, [1]), (indexErrors, [q.2.n - 1, q.1 - 1]), (indexNought, [q.2.len - 1, q.1 - 1])] := by
  cases b; swap; · exact .inl ⟨rfl, rfl, nofun⟩
  cases e : S.near false
  exacts [.inl ⟨rfl, by rw [Programs.lent, e]; rfl, fun _ => by rw [Programs.granted, e]; rfl⟩, .inr ⟨_, rfl, rfl, (Option.filter_eq_some_iff.1 e).2, by rw [Programs.lent, e]; rfl⟩]
theorem Programs.lent_big {S : Programs} {b i} (h : i ∈ (S.lent b).map (·.1)) : 16777216 ≤ i ∧ b = false ∧ (S.near b).isSome := by
  rcases S.lent_cases b with ⟨-, e, -⟩ | ⟨q, rfl, n, -, e⟩ <;> rw [e] at h
  · cases h
  · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h; exact ⟨by rcases h with rfl | rfl | rfl <;> decide, rfl, by rw [n]; rfl⟩
theorem Programs.lent_new {S : Programs} (yes : S.accepts) {b i} (h : i ∈ (S.lent b).map (·.1)) : i ∉ (S.part b).book.base := fun hi => by
  have k := ((of_decide_eq_true yes).2.2.2.2.2 b).1
  simp only [State.ids, Programs.start, List.map_append, List.nodup_append, List.mem_append] at k
  exact k.1.2.2 i (.inr h) i hi rfl
theorem nil_says {G : Ground p} {σ : Leaves (ZMod p)} {i a c ρ} (h : σ i = 0) : (nilFact i a c).Says G σ ρ := fun τ _ _ same _ _ =>
  ⟨List.forall_mem_singleton.2 (RulesKit.holds_zero.2 fun e _ => by rw [same _ (.head _), h]; rfl), nofun⟩
theorem Programs.granted_says {S : Programs} {G : Ground p} {σ : Leaves (ZMod p)} {ρ} (nought : (S.near false).isSome → σ indexNought = 0)
    (near : ∀ q ∈ S.near false, Public.Near G.pt (σ indexErrors) (σ indexZ) q.1 q.2) : ∀ f ∈ S.granted, f.Says G σ ρ := by
  unfold Programs.granted; cases e : S.near false; · nofun
  rw [e] at nought near; have n := nought rfl; have := near _ rfl
  exact List.forall_mem_cons.2 ⟨this.1, List.forall_mem_cons.2 ⟨n.trans (by rw [n]; exact this.2.symm), List.forall_mem_singleton.2 (nil_says n)⟩⟩
theorem Programs.granted_ids {S : Programs} : ∀ f ∈ S.granted, f.ids ⊆ (S.lent false).map (·.1) ∧ f.names = [] := by
  unfold Programs.granted Programs.lent; cases S.near false <;> simp [Fact.ids, Fact.names, Word.ids, nilFact]
theorem Programs.apart {S : Programs} (yes : S.accepts) (b : Bool) : (∀ i ∈ (S.part b).book.base, 8 ≤ i ∧ i ∉ (S.cfg b).own) ∧ (∀ q ∈ (S.part b).own, 8 ≤ q.1) ∧
    ∀ i ∈ (S.cfg b).own, 7 ≤ i := by
  have h := ((of_decide_eq_true yes).2.2.2.2.2 b).1
  simp only [State.ids, Programs.start, List.map_append, List.nodup_append, List.map_cons, List.map_nil, List.mem_append] at h
  have big {i : ℕ} (a : ∀ j ∈ [dom, given, givenAns, givenZ, givenVal, wts, copy, mask], j ≠ i) : 8 ≤ i := by
    simp only [List.forall_mem_cons, dom, given, givenAns, givenZ, givenVal, wts, copy, mask] at a; omega
  have own q (hq : q ∈ (S.part b).own) := big fun j hj => h.2.2 j (.inl (.inl hj)) _ (List.mem_map_of_mem hq)
  have mine i (hi : i ∈ (S.cfg b).own) : i = 7 ∨ i ∈ (S.part b).own.map (·.1) := by
    cases b; exacts [absurd hi List.not_mem_nil, List.mem_cons.1 hi]
  refine ⟨fun i hi => ?_, own, fun i hi => (mine i hi).elim (·.ge) fun a => ?_⟩
  · have := big fun j hj => h.1.2.2 j (.inl hj) i hi
    exact ⟨this, fun a => (mine i a).elim (by omega) fun a => h.2.2 i (.inr hi) i a rfl⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 a; exact (Nat.le_succ 7).trans (own q hq)
theorem Programs.low {S : Programs} (yes : S.accepts) (b : Bool) {i : ℕ} (h : i < 7) : i ∈ (S.start b).ids ∧ i ∉ (S.cfg b).own :=
  ⟨by simp only [State.ids, Programs.start, List.map_append, List.map_cons, List.mem_append, List.mem_cons, dom, given, givenAns, givenZ, givenVal, wts, copy]; omega,
    fun a => absurd ((Programs.apart yes b).2.2 i a) h.not_ge⟩
theorem Programs.tidy {S : Programs} (yes : S.accepts) (b : Bool) : Tidy (S.cfg b) (S.start b) := by
  have low {is : List ℕ} (h : ∀ i ∈ is, i < 7) : (S.start b).clean (S.cfg b) is := fun i hi => Programs.low yes b (h i hi)
  have base : (S.start b).clean (S.cfg b) (S.part b).book.base := fun i hi => ⟨by
    simp only [State.ids, Programs.start, List.map_append, List.mem_append]; exact .inl (.inr hi), ((Programs.apart yes b).1 i hi).2⟩
  have lent : (S.start b).clean (S.cfg b) ((S.lent b).map (·.1)) := fun i hi => ⟨by
    simp only [State.ids, Programs.start, List.map_append, List.mem_append]; exact .inl (.inl (.inr hi)), by obtain ⟨-, rfl, -⟩ := Programs.lent_big hi; exact List.not_mem_nil⟩
  refine ⟨((of_decide_eq_true yes).2.2.2.2.2 b).1, ?_, List.forall_mem_append.2 ⟨low (is := [dom, wts]) (by decide), base⟩,
    List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨low (by decide), lent⟩, base⟩, low (is := [given]) (by decide), low (is := [wts, givenVal]) (by decide), List.forall_mem_nil _, fun f hf => ?_,
    List.forall_mem_map.2 fun _ _ => by simp [Props.ids]⟩
  · cases b <;> simp [Programs.cfg, State.ids, Programs.start, Programs.part, List.subset_def]; tauto
  · have : f = .isValue givenVal (S.word b) ∨ f = .outside given givenZ S.rows (S.codeAt b) ∨ f = .tied S.word ∨ b = false ∧ f ∈ S.granted := by cases b <;> simp [Programs.start] at hf <;> tauto
    rcases this with rfl | rfl | rfl | ⟨rfl, m⟩; rotate_right
    · exact ⟨fun i hi => lent i ((Programs.granted_ids f m).1 hi), by rw [(Programs.granted_ids f m).2]; nofun⟩
    all_goals exact ⟨low (by simp [Fact.ids, Word.ids, Programs.word, givenVal, givenAns, givenZ, wts]), List.forall_mem_nil _⟩

variable {S : System p} {σ data : Leaves (ZMod p)} {ρ : Coins (ZMod p)} {now : ℕ} {z ans : List ℕ → ZMod p}
theorem System.holds_past {g : ℕ} : (S.past g).Holds σ ρ now ↔ clip S.shape (σ wts) = S.payload (σ g) := by
  have : (S.past g).Holds σ ρ now ↔ ∀ e, Ok e → σ wts [e ⟨S.code.len - S.tail - 1, 0⟩, e ⟨S.rows - 1, 1⟩] = σ g [S.tail + e ⟨S.code.len - S.tail - 1, 0⟩, e ⟨S.rows - 1, 1⟩] := by
    simp [Programs.past, holds_equal, RulesKit.all_ext]
  rw [this]
  refine ⟨fun h => clip_congr fun l hl => ?_, fun h e he => ?_⟩
  · obtain ⟨c, hc, r, hr, rfl⟩ := hl.two
    exact RulesKit.all_env2 (P := fun c r => σ wts [c, r] = σ g [S.tail + c, r]) (by simp) h c (Nat.lt_succ_of_le hc) r (Nat.lt_succ_of_le hr)
  · have a : In _ S.shape := In.pair (he ⟨S.code.len - S.tail - 1, 0⟩) (he ⟨S.rows - 1, 1⟩)
    exact (clip_in _ a).symm.trans ((congrFun h _).trans (clip_in _ a))
theorem System.seen_lent (yes : S.accepts) {i} (h : i ∈ (S.lent b).map (·.1)) : S.seen b data z ans i = if i = indexZ then S.points else 0 := by
  have := Programs.lent_big h
  rw [System.seen, if_neg (by unfold dom; omega), if_neg (by unfold givenAns; omega), if_neg (by unfold givenZ; omega), if_neg (Programs.lent_new yes h), System.beyond_eq]
  simp only [this.2.2, and_true]
/-- What the verifier holds at the start, but for the leaves of the index. -/
def System.Holding (S : System p) (b : Bool) (data : Leaves (ZMod p)) (z ans : List ℕ → ZMod p) (τ : Leaves (ZMod p)) : Prop :=
  (∀ i ∉ (S.lent b).map (·.1), τ i = S.seen b data z ans i) ∧ ∀ q ∈ S.lent b, clip q.2 (τ q.1) = τ q.1
theorem System.holding (yes : S.accepts) : S.Holding b data z ans (S.seen b data z ans) := ⟨fun _ _ => rfl, fun q m => by
  rw [System.seen_lent yes (List.mem_map_of_mem m)]; by_cases k : q.1 = indexZ; swap; · rw [if_neg k]; exact funext fun _ => ite_self _
  rw [if_pos k]
  rcases S.lent_cases b with ⟨-, e, -⟩ | ⟨_, rfl, -, -, e⟩ <;> rw [e] at m; · cases m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl; exacts [clip_clip _ _, absurd k (show indexErrors ≠ indexZ by decide), absurd k (show indexNought ≠ indexZ by decide)]⟩
/-- The start, at leaves that extend what the verifier sees. -/
theorem System.start_held (yes : S.accepts) {τ} (held : S.Holding b data z ans τ) (see : Sees (S.start b).shown σ τ) (value : σ givenVal = valueF S.pt (σ given) ans z S.rows (S.codeAt b))
    (load : σ wts = S.payload (σ givenVal)) (hz : clip [1] z = z) (ha : clip [1, S.rows - 1] ans = ans)
    (words : clip [(S.codeAt b).n - 1, S.rows - 1] (σ given) = σ given ∧ clip [(S.codeAt true).n - 1, S.rows - 1] (σ copy) = σ copy) (hm : clip S.maskShape (σ mask) = σ mask) :
    Sure S.toGround (S.cfg b) (S.start b) data σ ρ := by
  have low {i} (h : i < 8) : τ i = S.seen b data z ans i := held.1 i fun m => by have := (Programs.lent_big m).1; omega
  have h0 : σ dom = domLeaf S.toGround := (see _ (by simp [Programs.start])).symm.trans (low (by decide))
  have h2 : σ givenAns = ans := (see _ (by simp [Programs.start])).symm.trans (low (by decide))
  have h3 : σ givenZ = z := (see _ (by simp [Programs.start])).symm.trans (low (by decide))
  refine ⟨Programs.tidy yes b, ⟨h0, fun i hi => ?_⟩, ⟨List.forall_mem_singleton.2 (System.holds_past.2 (by rw [load]; exact clip_clip _ _)), List.forall_mem_nil _⟩,
    List.forall_mem_singleton.2 (value.trans (by rw [← h2, ← h3]; rfl)), ?_, S.prime, nofun⟩
  · have := ((Programs.apart yes b).1 i hi).1
    rw [← see i (List.mem_append_right _ hi), held.1 i fun m => Programs.lent_new yes m hi, System.seen, if_neg (by unfold dom; omega), if_neg (by unfold givenAns; omega), if_neg (by unfold givenZ; omega)]
    exact if_pos hi
  · refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨?_, fun q hq _ _ => ?_⟩, fun q hq a => absurd (List.mem_map_of_mem hq) a⟩, fun q hq _ a => absurd ?_ a⟩
    · simp only [List.forall_mem_cons, h0, h2, h3, hz, ha, hm, words]
      simp [value, load, domLeaf, valueF, System.payload, clip_clip, Programs.codeAt]
    · rw [← see q.1 (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq)))]; exact held.2 q hq
    · cases b
      · simp [Programs.part, (of_decide_eq_true yes).2.2.2.1] at hq
      · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hq)
theorem System.start_sure (yes : S.accepts) (see : Sees (S.start b).shown σ (S.seen b data z ans)) (value : σ givenVal = valueF S.pt (σ given) ans z S.rows (S.codeAt b))
    (load : σ wts = S.payload (σ givenVal)) (hz : clip [1] z = z) (ha : clip [1, S.rows - 1] ans = ans)
    (words : clip [(S.codeAt b).n - 1, S.rows - 1] (σ given) = σ given ∧ clip [(S.codeAt true).n - 1, S.rows - 1] (σ copy) = σ copy) (hm : clip S.maskShape (σ mask) = σ mask) :
    Sure S.toGround (S.cfg b) (S.start b) data σ ρ := System.start_held yes (System.holding yes) see value load hz ha words hm
/-- At an honest tree the granted facts hold. -/
theorem System.granted_plain (yes : S.accepts) (same : ∀ i ∈ (S.lent false).map (·.1), σ i = S.seen false data z ans i) : ((S.near false).isSome → σ indexErrors = 0) ∧ ∀ f ∈ S.granted, f.Says S.toGround σ ρ := by
  rcases S.lent_cases false with ⟨n, -, e⟩ | ⟨q, -, n, x, e⟩; · rw [e rfl, n]; exact ⟨nofun, nofun⟩
  have k i (m : i ∈ [indexErrors, indexNought]) : σ i = 0 := have u : i ∈ (S.lent false).map (·.1) := by rw [e]; exact .tail _ m
    (same i u).trans ((System.seen_lent yes u).trans (if_neg (by rintro rfl; revert m; decide)))
  exact ⟨fun _ => k _ (by decide), Programs.granted_says (fun _ => k _ (by decide)) fun q' m => by rw [k _ (by decide)]; cases n.symm.trans m; exact Public.near_zero S.distinct x _ _⟩
end KL
