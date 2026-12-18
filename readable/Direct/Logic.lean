-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The steps of the transcript on twins, and the worth of the running claim. -/
import Direct.Layer
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Finset FlashProve.Iop.Proof
variable [Setting] {α β σ : Type} {s : State} {n : ℕ} {risk : ℚ≥0}
  {Q : Unit → State → Prop} {L : LeafV → State → Prop} {C : CoinV → State → Prop} {shape : List ℕ} {narrow : Bool} {x : SecretV}
/-- States that differ only in what may be read off the last toss. -/
def State.at (s : State) (unread : Option ℕ) (opened : Bool) : State := { s with unread, opened }
@[simp] theorem State.at_at (u o u' o') : (s.at u o).at u' o' = s.at u' o' := rfl
theorem State.at_self : s.at s.unread s.opened = s := rfl
section
variable [Judge]
theorem holds_ite {g c t} [Decidable c] (h : c → Judge.holds g t) : Judge.holds g (if c then t else .fail) := by
  split; exacts [h ‹_›, Judge.fail]
theorem wp_fail {Q : β → State → Prop} : wp V.fail s Q := fun _ _ _ => Judge.fail
theorem wp_choice {Q} (h : ∀ l, Q l s) : wp V.choice s Q := fun _ _ a => Judge.any fun _ => a _ _ (h _)
theorem wp_require {b : Prop} (h : b → Q () s) : wp (V.require b) s Q := fun _ _ a => holds_ite fun c => a _ _ (h c)
theorem wp_fresh {Q} (h : ∀ n, s.count ≤ n → Q n { s with count := n + 1 }) : wp V.fresh s Q :=
  fun _ _ a => Judge.any fun _ => holds_ite fun c => a _ _ (h _ c.1)
theorem wp_toss (h : Q () (s.at none false)) : wp V.toss s Q := fun _ _ a => Judge.toss (a _ _ h)
theorem wp_newWork (h : Q () (s.at n false)) : wp (V.newWork n) s Q := fun _ _ a => Judge.toss (a _ _ h)
theorem wp_work {past} (h : ∀ u o, Q () (s.at u o)) : wp (V.work n past) s Q := fun _ _ a => by
  show Judge.holds _ (ite ..); split; exacts [a _ _ (h _ _), Judge.toss (a _ _ (h _ _))]
theorem wp_coins_of (h : ∀ u o, wp (V.strings n risk) (s.at u o) C) : wp (V.coins n risk) s C :=
  wp_bind (wp_choice fun _ => wp_bind (wp_ite (fun _ => wp_work h) fun _ => wp_newWork (h _ _)))
/-- Without luck. -/
theorem wp_strings_all (h : ∀ x, 0 < n → C { size := n, raw := x } s) : wp (V.strings n risk) s C :=
  fun _ _ a => holds_ite fun c => Judge.strings fun _ => a _ _ (h _ c.1)
theorem wp_coins_all (h : ∀ (k : CoinV) u o, k.size = n → k.Drawn → C k (s.at u o)) : wp (V.coins n risk) s C :=
  wp_coins_of fun _ _ => wp_strings_all fun _ _ => h _ _ _ rfl rfl
theorem wp_point_all {apart Q} (h : ∀ (r : List CoinV) u o, r.length = n → (∀ k ∈ r, k.size = 1 ∧ k.Drawn) → Q r (s.at u o)) :
    wp (V.point n apart risk) s Q := by
  have loop (m : V CoinV) (one : ∀ s, wp m s fun k s' => (k.size = 1 ∧ k.Drawn) ∧ ∃ u o, s' = s.at u o) u o :
      wp ((List.range n).mapM fun _ => m) (s.at u o) Q := by
    refine wp_mono (wp_mapM_each (∃ u o, · = s.at u o) (fun _ k => k.size = 1 ∧ k.Drawn) ⟨u, o, rfl⟩ ?_) ?_
    · rintro _ - _ ⟨u, o, rfl⟩; exact one _
    · rintro r _ ⟨a, u, o, rfl⟩
      refine h r u o (by simpa using a.length_eq.symm) fun k m => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact a.get (a.length_eq ▸ hi) hi
  exact wp_ite (fun _ => wp_bind (wp_work (loop _ fun _ => wp_strings_all fun _ _ => ⟨⟨rfl, rfl⟩, _, _, rfl⟩)))
    fun _ => loop _ (fun _ => wp_coins_all fun _ _ _ a b => ⟨⟨a, b⟩, _, _, rfl⟩) _ _
theorem wp_absorb (h : ∀ y : LeafV, y.shape = [] → y [] = s.known → L y s) : wp V.absorb s L := fun _ _ a => a _ _ (h _ rfl (clip_nil _))
theorem wp_noTermsLeft (h : s.terms = 0 → Q () s) : wp V.noTermsLeft s Q := fun _ _ a => holds_ite fun c => a _ _ (h c)
theorem wp_hasTerms {Q} (h : ∀ b : Bool, (b = false → s.terms (x.key, n) = 0) → Q b s) : wp (V.hasTerms x n) s Q :=
  fun _ _ a => Judge.any fun _ => holds_ite fun c => a _ _ (h _ fun e => c.resolve_left (of_decide_eq_false e))
theorem wp_define_clip {a : ArrV} (h : ∀ y : LeafV, y.shape = a.shape → y.entry = clip (tops a.shape) a → L y s) : wp (V.define a) s L :=
  wp_pure (h _ rfl rfl)
theorem wp_made {k how} (h : ∀ y : LeafV, y.shape = how.shape.map (· + 1) → y.entry = how.val Setting.ground.gen k.raw →
    y.how = some how → how.fits k.size → L y s) : wp (V.made k how) s L := fun _ _ a => holds_ite fun c => a _ _ (h _ rfl rfl rfl c.2)
theorem wp_divideBy {c Q} (h : Q (c ^ (prime - 2)) s) : wp (V.divideBy c) s Q := wp_pure h
theorem wp_eqArray_if {r Q} (h : ∀ W : ArrV, W.shape = [n] → (∀ i < n, W [i] = if n = 1 then 1 else eqAtV r i) → Q W s) : wp (eqArray.V r n) s Q :=
  wp_ite (fun e => wp_pure (h _ (by rw [e]) fun _ _ => (if_pos e).symm)) fun e =>
    wp_bind (wp_define_clip fun y a b => wp_pure (h _ a fun i m => by simp [b, m, e]))
end

theorem sound_ite {g c t} [Decidable c] (h : ¬ c → Tree.Sound g t) : Tree.Sound g (if c then .fail else t) := by split; exacts [rfl, h ‹_›]
theorem wp_send {cover} (h : ∀ y : LeafV, y.shape = shape → Narrow narrow y → L y (s.at none s.opened)) : wp (V.send shape narrow cover) s L :=
  fun _ _ a => sound_ite fun _ => by show ite .. = 0; exact if_pos fun _ x m => a _ _ (h { shape, entry := x } rfl m)
theorem wp_sendSealed {cover Q} (h : ∀ y : SealedV, y.shape = shape → Q y (s.at none s.opened)) : wp (V.sendSealed shape cover) s Q :=
  fun _ _ a => sound_ite fun _ => by show ite .. = 0; exact if_pos fun _ _ _ => a _ _ (h _ rfl)
theorem wp_commit {rows veil Q} (h : ∀ y : WordV, y.n = n → y.rows = rows → y.index = false → 0 < n ∧ n ≤ 2 ^ 35 ∧ 0 < rows → Narrow narrow y.word →
    Q y (s.at none s.opened)) : wp (V.commit n rows veil narrow) s Q :=
  fun _ _ a => holds_ite fun c => by show ite .. = 0; exact if_pos fun id f m => a _ _ (h ⟨{ id, n, rows }, f⟩ rfl rfl rfl c m)
theorem wp_queryAs {o : WordV} {M : LeafV} {t sealed Q} (hM : M.shape.headD 0 = t)
    (h : ∀ y : SealedV, M.shape = [t, o.n] → y.shape = [t, o.rows] → y.entry = V.columns o.word M t o.n o.rows → Q y (s.at s.unread true)) :
    wp (V.queryAs sealed o M) s Q := by
  subst hM; exact fun g k a => holds_ite fun c => ENNReal.iSup_eq_zero.2 fun _ => a _ _ (h _ c.1 rfl rfl)
theorem wp_query {o : WordV} {M : LeafV} {t} (hM : M.shape.headD 0 = t)
    (h : ∀ y : LeafV, M.shape = [t, o.n] → y.shape = [t, o.rows] → y.entry = V.columns o.word M t o.n o.rows → L y (s.at s.unread true)) :
    wp (V.query o M) s L := wp_map (wp_queryAs hM fun y => h { toArrV := y.toArrV })
theorem wp_hide {Q} (y) (h : Q (some (clip (tops shape) y)) s) : wp (V.hide n shape) s Q := fun _ _ a => if_pos ⟨y, a _ _ h⟩
theorem wp_foretell {key l} (h : Setting.future key = l → Q () s) : wp (V.foretell key l) s Q := fun _ _ b => by
  show ite .. = 0; split; exacts [b _ _ (h ‹_›), rfl]
theorem wp_fixedArray [Judge] {fact} (h : ∀ y : LeafV, y.shape = shape → fact y.entry → L y s) : wp (V.fixedArray shape fact) s L :=
  fun _ _ a => Judge.given fun x m => a _ _ (h { shape, entry := x } rfl m)
theorem wp_given [Judge] {u} (h : ∀ y : LeafV, y.shape = shape → y.entry = listed shape u → L y s) : wp (V.given shape u) s L := wp_fixedArray h
theorem wp_reveal {y : SealedV} (h : L { toArrV := y.toArrV } s) : wp (V.reveal y) s L :=
  fun _ _ a => sound_ite fun _ => a _ _ h
theorem wp_vouch {l} (h : Q () s) : wp (V.vouch l) s Q := fun _ _ a => a _ _ h
theorem wp_note {l} (h : Q () s) : wp (V.note l) s Q := fun _ _ a => a _ _ h
theorem wp_ghost {f} (h : Q () s) : wp (V.ghost f) s Q := fun _ _ a => a _ _ h
theorem wp_check {a : ArrV} (h : (∀ l, In l (tops a.shape) → a l = 0) → Q () s) : wp (V.check a) s Q := fun _ _ b => by
  show ite .. = 0; split; exacts [b _ _ (h ‹_›), rfl]

/-! ## Luck -/
theorem pays_strings {c} (h : ∀ x, 0 < n → n ≤ 2 ^ 60 → c x { size := n, raw := x } s) : Pays (V.strings n risk) s n risk c :=
  fun g _ _ u a => holds_ite (g := g) fun m => tsub_eq_zero_of_le ((mean_le fun _ => a _ _ _ (h _ m.1 m.2)).trans u)
theorem pays_coins {c} (h : ∀ x u o, 0 < n → n ≤ 2 ^ 60 → c x { size := n, raw := x } (s.at u o)) : Pays (V.coins n risk) s n risk c :=
  fun g k f u a => wp_bind (wp_choice fun _ => wp_ite (fun _ => wp_work fun _ _ => pays_strings (h · _ _) g k f u a)
    fun _ => wp_newWork (pays_strings (h · _ _) g k f u a)) g (fun _ => V.strings n risk k) fun _ _ => id
/-- A run among others, with luck of its own. -/
theorem draws_strings {R} (E : (ℕ → ℕ) → Prop) (luck : n ≤ 2 ^ 60 → Pr [n] (fun raw => ¬ E (raw 0)) ≤ up risk)
    (h : ∀ x, E (x 0) → R x { size := n, raw := x 0 } s) : Draws (V.strings n risk) s [n] R := fun g k f a => by
  show Tree.loss g (ite ..) ≤ _
  split; swap; · exact zero_le
  refine tsub_le_iff_right.2 (le_trans ?_ (add_le_add le_rfl (luck (‹_ ∧ _›).2)))
  rw [Pr_meanOf]
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (ENNReal.tsum_add ..).le
  refine le_trans (mul_le_mul_right ?_ _) (mul_add ..).le
  dsimp only; split
  · exact le_add_left (Tree.loss_le ..)
  · exact le_add_right (a _ _ _ (h _ (not_not.1 ‹_›)))
theorem draws_strings_all {R} (h : ∀ x, R x { size := n, raw := x 0 } s) : Draws (V.strings n risk) s [n] R :=
  draws_strings (fun _ => True) (fun _ => luck_sure) fun x _ => h x
/-- A step that only changes the state. -/
theorem draws_quiet {m : V β} {b s' R} (e : ∀ k, m k s = k b s' ∨ m k s = .fail) (h : ∀ x, R x b s') : Draws m s [] R := fun g k f a =>
  (e k).elim (fun e => (congrArg _ e).trans_le (draws_pure (M := V) h g k f a)) fun e => (congrArg _ e).trans_le zero_le
theorem draws_work {past R} (on : s.unread.any (n ≤ ·) && (past || !s.opened)) (h : ∀ x, R x () s) : Draws (V.work n past) s [] R :=
  draws_quiet (fun _ => .inl (if_pos on)) h
theorem draws_runs {runs : List (ℕ × ℚ≥0)} : Draws (runs.mapM fun q => V.strings q.1 q.2) s (runs.map (·.1)) fun x ks s' =>
    ks = (runs.map (·.1)).mapIdx (fun l n => { size := n, raw := x l }) ∧ s' = s := by
  induction runs with
  | nil => exact draws_pure fun _ => ⟨rfl, rfl⟩
  | cons q runs ih =>
    rw [List.mapM_cons]
    exact draws_cons (draws_strings_all fun x g k f a => ih g _ f fun y _ _ r => a _ _ _ ⟨by rw [r.1, List.map_cons, List.mapIdx_cons]; rfl, r.2⟩)
/-- Luck: an event that fails with at most the risk. -/
theorem wp_strings (E : (ℕ → ℕ) → Prop) (luck : n ≤ 2 ^ 60 → Pr [n] (fun raw => ¬ E (raw 0)) ≤ up risk)
    (h : ∀ x, E x → C { size := n, raw := x } s) : wp (V.strings n risk) s C := fun g k a =>
  le_antisymm ((draws_strings E luck (fun x => h (x 0)) g k (fun _ => 0) fun _ _ _ c => (a _ _ c).le).trans (mean_fixed ..).le) zero_le
theorem wp_coins (E : (ℕ → ℕ) → Prop) (luck : n ≤ 2 ^ 60 → Pr [n] (fun raw => ¬ E (raw 0)) ≤ up risk)
    (h : ∀ x u o, E x → C { size := n, raw := x } (s.at u o)) : wp (V.coins n risk) s C := wp_coins_of fun u o => wp_strings E luck (h · u o)
/-- Luck over several runs of one toss, at the first one's risk. wp_joint allows other steps between them. -/
theorem wp_runs {runs : List (ℕ × ℚ≥0)} {Q} (E : Raw → Prop) (luck : Pr (n :: runs.map (·.1)) (¬ E ·) ≤ up risk)
    (h : ∀ x, E x → Q ((n :: runs.map (·.1)).mapIdx fun l n => ({ size := n, raw := x l } : CoinV)) s) :
    wp (((n, risk) :: runs).mapM fun q => V.strings q.1 q.2) s Q := by
  rw [List.mapM_cons]
  refine wp_joint E luck (pays_strings fun x _ _ g k f a => draws_runs g _ f fun y _ _ r => a _ _ _ fun e => ?_)
  have := h _ e; rw [List.mapIdx_cons] at this; rw [r.1, r.2]; exact this
def Batched {J : Type} (n : ℕ) (c : J → F) (a : J → ℕ → F) (x : ℕ → ℕ) : Prop := let k : CoinV := { size := n, raw := x }
  (∀ j, c j + ∑ i ∈ range n, k i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0
theorem wp_batch {J : Type} (c : J → F) (a : J → ℕ → F) (h : ∀ (k : CoinV) u o, k.size = n →
    ((∀ j, c j + ∑ i ∈ range n, k i * a j i = 0) → ∀ j, c j = 0 ∧ ∀ i < n, a j i = 0) → C k (s.at u o)) :
    wp (V.coins n (degreeRisk 1)) s C := wp_coins (Batched n c a) (luck_linear c a) fun _ _ _ => h _ _ _ rfl
/-- One coin. -/
theorem wp_batch_one {J : Type} (c a : J → F) (h : ∀ (k : CoinV) u o, k.size = 1 → k.Drawn →
    ((∀ j, c j + k.val 0 * a j = 0) → ∀ j, c j = 0 ∧ a j = 0) → C k (s.at u o)) : wp (V.coins 1 (degreeRisk 1)) s C :=
  wp_coins (Batched 1 c fun j _ => a j) (luck_linear c fun j _ => a j) fun _ _ _ e => h _ _ _ rfl rfl (by simpa [CoinV.entry, Batched] using e)
/-- A form of degree 1 in each coordinate that isn't 0 doesn't vanish at a fresh point. -/
theorem wp_point_form {J : Type} {apart Q} (g : J → List F → F) (multi : ∀ j, Multilinear (g j)) (h : ∀ (r : List CoinV) u o, r.length = n →
    (∀ k ∈ r, k.size = 1 ∧ k.Drawn) → ((∀ j, g j (r.map (·.val 0)) = 0) → ∀ j z, z.length = n → g j z = 0) → Q r (s.at u o)) :
    wp (V.point n apart) s Q := by
  have loop (m : V CoinV) (one : ∀ (E : (ℕ → ℕ) → Prop) s C, Pr [1] (fun raw => ¬ E (raw 0)) ≤ up (degreeRisk 1) →
      (∀ x u o, E x → C { size := 1, raw := x } (s.at u o)) → wp m s C) u o : wp ((List.range n).mapM fun _ => m) (s.at u o) Q := by
    refine wp_mono (wp_mapM (fun l r s' => (∃ u o, s' = s.at u o) ∧ r.length = l.length ∧ (∀ k ∈ r, k.size = 1 ∧ k.Drawn) ∧
      ((∀ j t, l.length + t.length = n → g j (r.map (·.val 0) ++ t) = 0) → ∀ j z, z.length = n → g j z = 0))
      ⟨⟨u, o, rfl⟩, rfl, nofun, by simp⟩ ?_) ?_
    · rintro l i rest r _ e ⟨⟨u, o, rfl⟩, len, ok, on⟩
      choose a b ab using fun q : J × {t : List F // l.length + 1 + t.length = n} => multi q.1 (r.map (·.val 0)) q.2
      refine one (Batched 1 a fun q _ => b q) _ _ (luck_linear a (fun q _ => b q) (by norm_num)) fun x u o E =>
        ⟨⟨u, o, rfl⟩, by simp [len], List.forall_mem_append.2 ⟨ok, List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩, fun z => on fun j t m => ?_⟩
      obtain _ | ⟨y, t⟩ := t
      · have := congrArg List.length e; simp at this m; omega
      have := E (fun q => by simpa [ab, CoinV.entry] using z q.1 q.2 (by simpa using q.2.2)) (j, ⟨t, by simp at m; omega⟩)
      rw [ab (j, ⟨t, by simp at m; omega⟩), this.1, show b _ = 0 from this.2 0 one_pos, mul_zero, add_zero]
    · rintro r _ ⟨⟨u, o, rfl⟩, len, ok, on⟩
      refine h r u o (by simpa using len) ok fun z => on fun j t m => ?_
      obtain rfl : t = [] := by simpa using m
      simpa using z j
  exact wp_ite (fun _ => wp_bind (wp_work (loop _ fun E s C l a => wp_strings E (fun _ => l) (a · _ _))))
    fun _ => loop _ (fun E s C l => wp_coins E fun _ => l) _ _
/-- Constraints under eq(r, .). -/
theorem wp_point_eq {J : Type} {apart Q m} (fit : m ≤ 2 ^ n) (a : J → ℕ → F) (h : ∀ (r : List CoinV) u o, r.length = n →
    (∀ k ∈ r, k.size = 1 ∧ k.Drawn) → ((∀ j, ∑ i ∈ range m, eqAtV r i * a j i = 0) → ∀ j, ∀ i < m, a j i = 0) → Q r (s.at u o)) :
    wp (V.point n apart) s Q := wp_point_form _ (fun j => multilinear_eq m 0 (a j)) fun r u o len ok on => h r u o len ok fun z j i hi => by
  simpa [sum_corner _ fit hi] using on (by simpa [eqAtV_eqF] using z) j (cornerOf n i) (by simp)
theorem digitsV_cons {l ns} (i n) (h : InBox l ns) : digits.V ((i :: l).zip (n :: ns)) = ns.prod * i + digits.V (l.zip ns) := by
  have (a : ℕ) : (l.zip ns).foldl (fun high d => d.2 * high + d.1) a = ns.prod * a + digits.V (l.zip ns) := by
    unfold digits.V
    induction h generalizing a with
    | nil => simp
    | cons _ _ ih => rw [List.zip_cons_cons, List.foldl_cons, List.foldl_cons, ih, ih (_ * 0 + _), List.prod_cons]; ring
  exact (this _).trans (by simp)
theorem digitsV_lt {l ns} (h : InBox l ns) : digits.V (l.zip ns) < ns.prod := by
  induction h with
  | nil => exact one_pos
  | cons a h ih => rw [digitsV_cons _ _ h, List.prod_cons]; nlinarith
/-- A sum over an array, by the numbers of its indices. -/
theorem overAll_digits (ns) : ∃ u : ℕ → List ℕ, (∀ l, InBox l ns → u (digits.V (l.zip ns)) = l) ∧
    ∀ f : ℕ → Values, overAll ns (fun l => f (digits.V (l.zip ns)) l) = ∑ i ∈ range ns.prod, f i (u i) := by
  induction ns with
  | nil => exact ⟨fun _ => [], by simp, by simp [digits.V]⟩
  | cons n ns ih =>
    obtain ⟨u, a, b⟩ := ih
    have e {i j} (m : j < ns.prod) : (ns.prod * i + j) / ns.prod = i ∧ (ns.prod * i + j) % ns.prod = j := by
      rw [Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt m, Nat.mod_eq_of_lt m]; simp
    refine ⟨fun i => (i / ns.prod) :: u (i % ns.prod), ?_, fun f => ?_⟩
    · rintro _ (_ | ⟨_, h⟩); simp only [digitsV_cons _ _ h, e (digitsV_lt h), a _ h]
    · rw [List.prod_cons, sum_range_mul, overAll_cons]
      refine sum_congr rfl fun i _ => (overAll_congr fun l h => by rw [digitsV_cons _ _ h]).trans
        ((b fun j l => f (ns.prod * i + j) (i :: l)).trans (sum_congr rfl fun j m => by simp only [e (mem_range.1 m)]))
theorem wp_coinBox {J : Type} {apart Q} (c : J → F) (a : J → Values) (h : ∀ (W : ArrV) u o, W.shape = shape →
    ((∀ j, c j + overAll shape (fun l => W l * a j l) = 0) → ∀ j, c j = 0 ∧ ∀ l, InBox l shape → a j l = 0) → Q W (s.at u o)) :
    wp (coinArray.V shape apart) s Q := by
  obtain ⟨v, e, b⟩ := overAll_digits shape
  exact wp_bind (wp_batch c (fun j i => a j (v i)) fun k u o _ on => wp_pure (h _ u o rfl fun z j =>
    (on (fun j => b (fun i l => k i * a j l) ▸ z j) j).imp_right fun g l m => e l m ▸ g _ (digitsV_lt m)))
theorem wp_eqCoins_zero {J : Type} {least Q} (a : J → ℕ → F) (h : ∀ (W : ArrV) (r : List CoinV) u o, W.shape = [n] →
    (least < n → r.length = log2 n ∧ ∀ i < n, W [i] = eqAtV r i) →
    ((∀ j, ∑ i ∈ range n, W [i] * a j i = 0) → ∀ j, ∀ i < n, a j i = 0) → Q (W, r) (s.at u o)) : wp (eqCoins.V n least) s Q := by
  refine wp_ite (fun few => wp_bind (wp_coinBox 0 (fun j l => a j (l.headD 0)) fun W u o e on => wp_pure (h _ _ u o e (by omega) fun z j i m =>
    (on (by simpa using z) j).2 [i] (by simpa using m)))) fun many =>
    wp_bind (wp_point_eq (Nat.le_pow_clog one_lt_two n) a fun r u o len _ on => wp_bind (wp_eqArray_if fun W e w => wp_pure ?_))
  have w i (m : i < n) : W [i] = eqAtV r i := by
    rw [w i m]; split
    · subst n; rw [List.length_eq_zero_iff.1 len, eqAtV_nil]
    · rfl
  exact h _ _ u o e (fun _ => ⟨len, w⟩) fun z => on fun j => (sum_congr rfl fun i m => by rw [w i (mem_range.1 m)]).trans (z j)

/-! ## Meanings of secrets, by key -/
abbrev Meanings := ℕ → Values
def SecretV.at (x : SecretV) (μ : Meanings) (power : ℕ := 1) : Values := x.entry fun l => μ x.key l ^ power
/-- Sheets have even keys, which are pending until they are committed. All other secrets have odd keys. -/
def State.Fixed (s : State) (key : ℕ) : Prop := key < 2 * s.count ∧ key ∉ s.pending
/-- A later state, with meanings that keep what was fixed. -/
def Keeps (μ : Meanings) (s : State) (μ' : Meanings) (s' : State) : Prop := ∀ key, s.Fixed key → s'.Fixed key ∧ μ' key = μ key
theorem Keeps.refl {μ} : Keeps μ s μ s := fun _ h => ⟨h, rfl⟩
theorem Keeps.trans {μ μ' μ'' s' s''} (h : Keeps μ s μ' s') (g : Keeps μ' s' μ'' s'') : Keeps μ s μ'' s'' :=
  fun k a => ⟨(g k (h k a).1).1, (g k (h k a).1).2.trans (h k a).2⟩
/-- **The worth of the running claim.** -/
def State.worth (s : State) (μ : Meanings) : F := s.known + s.terms.sum fun k w => w fun l => μ k.1 l ^ k.2
/-- It reads no entry whose last index is m or more. -/
def Under (m : ℕ) (w : Values → F) : Prop := ∀ y y' : Values, (∀ i, i.getLastD 0 < m → y i = y' i) → w y = w y'
theorem Under.mono {m m' w} (h : Under m w) (le : m ≤ m') : Under m' w := fun y y' e => h y y' fun i l => e i (l.trans_le le)
/-- Terms are linear, and on fixed secrets. -/
def State.Fine (s : State) : Prop := ∀ k, IsLinearMap F (s.terms k) ∧ (s.terms k ≠ 0 → s.Fixed k.1 ∧ (k.2 = 2 → Under (s.reached k.1) (s.terms k)))
/-- s' follows s by steps that fix nothing but may name secrets, and has gained δ. -/
structure Gains (s s' : State) (δ : Meanings → F) : Prop where
  fine : s'.Fine
  keeps : ∀ key, s.Fixed key → s'.Fixed key
  pending : s'.pending = s.pending
  worth : ∀ μ, s'.worth μ = s.worth μ + δ μ
@[simp] theorem State.worth_at (u o μ) : (s.at u o).worth μ = s.worth μ := rfl
@[simp] theorem State.fine_at (u o) : (s.at u o).Fine ↔ s.Fine := .rfl
@[simp] theorem State.fixed_at (u o k) : (s.at u o).Fixed k ↔ s.Fixed k := .rfl
theorem Keeps.at {μ μ' s'} (h : Keeps μ s μ' s') (m : s.Fixed x.key) (n) : x.at μ' n = x.at μ n := by rw [SecretV.at, (h _ m).2]; rfl
theorem Gains.trans {s' s'' δ δ'} (h : Gains s s' δ) (g : Gains s' s'' δ') : Gains s s'' (δ + δ') :=
  ⟨g.fine, fun k a => g.keeps k (h.keeps k a), g.pending.trans h.pending, fun μ => by rw [g.worth, h.worth, add_assoc]; rfl⟩
theorem Gains.congr {s' δ δ'} (h : Gains s s' δ) (e : ∀ μ, δ μ = δ' μ) : Gains s s' δ' := funext e ▸ h
theorem Gains.to_at {s' δ} (h : Gains s s' δ) (u o) : Gains s (s'.at u o) δ := ⟨h.1, h.2, h.3, h.4⟩
theorem Gains.at {s' δ u o} (h : Gains (s.at u o) s' δ) : Gains s s' δ := ⟨h.1, h.2, h.3, h.4⟩
theorem Gains.toKeeps {s' δ} (h : Gains s s' δ) (μ) : Keeps μ s μ s' := fun k a => ⟨h.keeps k a, rfl⟩
/-- A secret that wasn't fixed may get any meaning. -/
theorem Keeps.update {μ μ' s' key} (h : Keeps μ s μ' s') (new : ¬ s.Fixed key) (y) : Keeps μ s (Function.update μ' key y) s' :=
  fun k a => ⟨(h k a).1, (Function.update_of_ne (by rintro rfl; exact new a) ..).trans (h k a).2⟩
theorem State.worth_of_none (h : s.terms = 0) (μ) : s.worth μ = s.known := by simp [worth, h]
variable (fine : s.Fine)
include fine
theorem State.Fine.at (u o) : (s.at u o).Fine := fine
theorem Gains.refl : Gains s s 0 := ⟨fine, fun _ => id, rfl, fun _ => (add_zero _).symm⟩
theorem State.Fine.congr {μ μ'} (h : ∀ k, s.Fixed k → μ' k = μ k) : s.worth μ' = s.worth μ :=
  congrArg (s.known + ·) (Finsupp.sum_congr fun k m => by rw [h _ ((fine k).2 (Finsupp.mem_support_iff.1 m)).1])
theorem State.Fine.worth {μ μ' s'} (h : Keeps μ s μ' s') : s.worth μ' = s.worth μ := fine.congr fun k a => (h k a).2
theorem State.Fine.more (le : s.count ≤ n) : Gains s { s with count := n } 0 :=
  have k key (a : s.Fixed key) : State.Fixed { s with count := n } key := ⟨a.1.trans_le (Nat.mul_le_mul_left 2 le), a.2⟩
  ⟨fun key => (fine key).imp_right (And.imp_left (k _) ∘ ·), k, rfl, fun _ => (add_zero _).symm⟩
variable [Judge]
theorem wp_addKnown {c} : wp (V.addKnown c) s fun _ s' => Gains s s' fun _ => c :=
  fun _ _ a => a _ _ ⟨fine, fun _ => id, rfl, fun _ => add_right_comm ..⟩
theorem wp_fixed : wp (V.fixed x) s fun _ s' => Gains s s' 0 ∧ s'.Fixed x.key := fun _ _ a => by
  show Judge.holds _ (ite ..); split
  exacts [Judge.fail, a _ _ ⟨fine.more (le_max_left ..), by dsimp only; omega, ‹_›⟩]
omit [Judge] in
theorem State.Fine.under (key) : Under (s.reached key) (s.terms (key, 2)) := by
  by_cases e : s.terms (key, 2) = 0; exacts [e ▸ fun _ _ _ => rfl, ((fine _).2 e).2 rfl]
theorem wp_reach {Q} (h : ∀ m, Under m (s.terms (x.key, 2)) → Q m s) : wp (V.reach x) s Q := fun _ _ a => a _ _ (h _ (fine.under _))
theorem wp_claim {w upTo} (linear : IsLinearMap F fun y => w (x.entry y)) (under : n = 2 → Under upTo fun y => w (x.entry y) := by nofun) :
    wp (V.claim x w n upTo) s fun _ s' => Gains s s' (fun μ => w (x.at μ n)) ∧ s'.Fixed x.key := wp_then (wp_fixed fine) fun _ t ⟨g, m⟩ _ _ a => by
  refine a _ _ ⟨⟨fun k => ?_, g.keeps, g.pending, fun μ => ?_⟩, m⟩
  · by_cases e : (x.key, n) = k
    · subst e; exact ⟨by simpa using show Lin (_ + _) from Lin.add (g.fine _).1 linear, fun _ => ⟨m, by
        rintro rfl y y' e; simp at e ⊢; rw [g.fine.under _ y y' (by simpa using fun i l => e i (.inr l))]
        exact congrArg _ (under rfl y y' (by simpa using fun i l => e i (.inl l)))⟩⟩
    · have : (t.terms + .single (x.key, n) fun y => w (x.entry y)) k = t.terms k := by simp [e]
      refine ⟨this ▸ (g.fine k).1, fun u => ⟨((g.fine k).2 (this ▸ u)).1, fun v => this ▸ (((g.fine k).2 (this ▸ u)).2 v).mono ?_⟩⟩
      dsimp only; split; swap; rfl
      rw [Function.update_apply]; split; exacts [‹_ = _› ▸ le_max_right .., le_rfl]
  · rw [← add_zero (s.worth μ), show s.worth μ + 0 = _ from (g.worth μ).symm, State.worth, State.worth,
      Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl, add_assoc]; rfl
/-- For meanings that are 0 outside the shape, or aren't read there. -/
theorem wp_weightsOn : wp (V.weightsOn x shape n) s fun W s' => W.shape = shape ∧
    Gains s s' (fun μ => -s.terms (x.key, n) fun l => μ x.key l ^ n) ∧ s'.terms = s.terms.erase (x.key, n) ∧
    ∀ y : Values, s.terms (x.key, n) (fun l => if List.Forall₂ (· < ·) l shape then y l else 0) = overAll shape fun l => W l * y l := by
  refine fun _ _ a => a _ _ ⟨rfl, ⟨fun k => ?_, fun _ => id, rfl, fun μ => ?_⟩, rfl, fun y => ?_⟩
  · by_cases e : k = (x.key, n)
    · subst e; simpa using show Lin (0 : Values → F) from Lin.zero
    · simpa [Finsupp.erase_ne e, State.Fixed] using fine k
  · rw [State.worth, State.worth, ← Finsupp.add_sum_erase' s.terms (x.key, n) _ fun _ => rfl]; ring
  · rw [← Lin.map_overAll (fine _).1]; exact congrArg _ (funext fun l => by convert (overAll_same ..).symm)
theorem wp_newSecret : wp (newSecret.V shape) s fun x s' => Gains s s' 0 ∧ x.shape = shape ∧ x.entry = id ∧ x.key % 2 = 1 ∧
    2 * s.count ≤ x.key ∧ x.key < 2 * s'.count :=
  wp_bind (wp_fresh fun n le => wp_pure ⟨fine.more (by omega), rfl, rfl, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩)
theorem wp_newPending : wp (V.newPending shape) s fun x s' => s'.Fine ∧ (∀ μ, Keeps μ s μ s' ∧ s'.worth μ = s.worth μ) ∧ x.shape = shape ∧
    x.entry = id ∧ x.key % 2 = 0 ∧ 2 * s.count ≤ x.key ∧ x.key < 2 * s'.count ∧ s'.pending = x.key :: s.pending :=
  wp_bind (wp_fresh fun n le _ _ a =>
    have k key (a : s.Fixed key) : State.Fixed { s with count := n + 1, pending := 2 * n :: s.pending } key :=
      ⟨by have := a.1; dsimp only; omega, List.not_mem_cons_of_ne_of_not_mem (by have := a.1; omega) a.2⟩
    a _ _ ⟨fun key => (fine key).imp_right (And.imp_left (k _) ∘ ·), fun _ => ⟨fun _ a => ⟨k _ a, rfl⟩, rfl⟩, rfl, rfl,
      by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, rfl⟩)
theorem wp_fix : wp (V.fix x) s fun _ s' => s'.Fine ∧ (∀ μ, Keeps μ s μ s' ∧ s'.worth μ = s.worth μ) ∧ x.key ∈ s.pending ∧
    s'.count = s.count ∧ s'.pending = s.pending.filter (· ≠ x.key) := fun _ _ a => holds_ite fun m =>
  have k key (a : s.Fixed key) : State.Fixed { s with pending := s.pending.filter (· ≠ x.key) } key := ⟨a.1, mt List.mem_of_mem_filter a.2⟩
  a _ _ ⟨fun key => (fine key).imp_right (And.imp_left (k _) ∘ ·), fun _ => ⟨fun _ a => ⟨k _ a, rfl⟩, rfl⟩, m, rfl, rfl⟩
omit fine
theorem wp_define {a : ArrV} {Q} (h : ∀ y : LeafV, y.shape = a.shape → (∀ l, List.Forall₂ (· < ·) l a.shape → y l = a l) → Q y s) :
    wp (V.define a) s Q := wp_pure (h _ rfl fun l m => if_pos (List.forall₂_map_right_iff.2 (m.imp fun _ _ => Nat.le_sub_one_of_lt)))
/-- A loop whose turns each gain something. -/
theorem wp_forGains {l : List α} {f : α → PUnit → V (ForInStep PUnit)} (δ : α → Meanings → F) (fine : s.Fine)
    (h : ∀ a ∈ l, ∀ s : State, s.Fine → wp (f a ()) s fun b s' => b = .yield () ∧ Gains s s' (δ a)) :
    wp (forIn l () f) s fun _ s' => Gains s s' fun μ => (l.map (δ · μ)).sum := by
  refine wp_forIn (fun done _ s' => Gains s s' fun μ => (done.map (δ · μ)).sum) (.refl fine) (fun done a rest _ s' e g => ?_) fun _ _ => id
  refine wp_mono (h a (by simp [e]) s' g.fine) ?_
  rintro _ s'' ⟨rfl, g'⟩; exact (g.trans g').congr (by simp)
theorem wp_mapGains {l : List α} {f : α → V β} (out : α → β) (δ : α → Meanings → F) (fine : s.Fine)
    (h : ∀ a ∈ l, ∀ s : State, s.Fine → wp (f a) s fun b s' => b = out a ∧ Gains s s' (δ a)) :
    wp (l.mapM f) s fun bs s' => bs = l.map out ∧ Gains s s' fun μ => (l.map (δ · μ)).sum := by
  refine wp_mapM (fun done bs s' => bs = done.map out ∧ Gains s s' fun μ => (done.map (δ · μ)).sum) ⟨rfl, .refl fine⟩ ?_
  rintro done a rest _ s' e ⟨rfl, g⟩
  refine wp_mono (h a (by simp [e]) s' g.fine) ?_
  rintro _ s'' ⟨rfl, g'⟩; exact ⟨by simp, (g.trans g').congr (by simp)⟩

theorem wp_constants {xs : List ℤ} (h : ∀ y : LeafV, y.shape = [xs.length] → (∀ i (m : i < xs.length), y [i] = xs[i]) → L y s) :
    wp (constants.V xs) s L := wp_define fun y e v => h y e fun i m => (v [i] (by simpa using m)).trans <| by
  simp only [onFirst_cons, onNone_nil, List.mapIdx_eq_ofFn, List.sum_ofFn]
  rw [Fintype.sum_eq_single ⟨i, by simpa using m⟩ fun j ne => by rw [if_neg fun e => ne (Fin.ext e.symm), mul_zero]]; simp
theorem Lin.view {f} (h : Lin x.entry) (g : Lin f) : Lin (Secret.view.V x shape f).entry := g.comp h
theorem Lin.part (h : Lin x.entry) : Lin (Secret.part.V x n shape).entry := h.view (by linear)

/-- Steps over binds, lifts, reads and writes of a page's state, pure steps and failures, up to the next action. -/
macro "wp_step" : tactic => `(tactic| repeat (with_reducible_and_instances first
  | exact wp_fail | refine wp_bind ?_ | refine wp_map ?_ | refine wp_pure ?_ | refine wp_lift ?_ | refine wp_get ?_ | refine wp_set ?_
  | refine wp_modifyGet ?_ | refine wp_run ?_ | refine wp_run' ?_ | refine wp_divideBy ?_
  | dsimp -zeta only [LiftSem.lift, id] | (show wp _ _ _; extract_lets +onlyGivenNames _)))
/-- The same, and zeta, defines, requires, choices and works: their facts are introduced without names. -/
macro "wp_steps" : tactic => `(tactic| repeat (with_reducible_and_instances first
  | exact wp_fail | refine wp_bind ?_ | refine wp_map ?_ | refine wp_pure ?_ | refine wp_lift ?_ | refine wp_get ?_ | refine wp_set ?_
  | refine wp_modifyGet ?_ | refine wp_run ?_ | refine wp_run' ?_ | refine wp_divideBy ?_ | dsimp only [LiftSem.lift, id]
  | refine wp_define fun _ _ _ => ?_ | refine wp_made fun _ _ _ _ _ => ?_ | refine wp_require fun _ => ?_ | refine wp_choice fun _ => ?_
  | refine wp_note ?_ | refine wp_ghost ?_ | refine wp_toss ?_ | refine wp_newWork ?_ | refine wp_work fun _ _ => ?_))
/-- One case distinction; branches that fail are closed. -/
macro "wp_split" : tactic => `(tactic| (with_reducible_and_instances first
  | refine wp_listRec (fun _ => ?_) fun _ _ _ => ?_ | refine wp_listCases (fun _ => ?_) fun _ _ _ => ?_ | refine wp_elim (fun _ => ?_) fun _ _ => ?_
  | refine wp_ite (fun _ => ?_) fun _ => ?_) <;> wp_step)
/-- wp_use h: h is a lemma on the next action. Leaves ∀ b s', post → rest. -/
macro "wp_use " h:term : tactic => `(tactic| (wp_step; refine wp_mono $h ?_))
end Readable.Direct
