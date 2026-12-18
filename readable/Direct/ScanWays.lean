-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ways of a scan keep the claims' value. -/
import Direct.ScanFrame
import Direct.Luck
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Scan
open Direct hiding bare
open List hiding keys
open TermOf Menu Hybrid Model
variable [M : Outline] [B : Bounds] [Setting] {m : View} {P A L : Axes} {t : TermV} {a x y z k W : Atom.V} {f : Tabs F → Place → F} {θ : Tabs F}
local notation "pairs" => [window] ++ keys
local notation:max "⟪" a "⟫" θ:max => Tensor.V.val θ a
/-- The sum of n is the claim. -/
def Next (t : TermV) (n : Tensor.V) : Prop := ∃ A f, All n f ∧ A.Nodup ∧ (∀ v, v ∈ n.axes ↔ v ∈ A) ∧ ∀ θ, t.val θ [] 0 = sumOn A (f θ) 0
theorem Parted.sum {s o q} (h : Parted t a s o q) (e : All a f) (p : a.axes ~ L) :
    t.val θ [] 0 = sumOn L (fun η => q.1.val θ η * q.2.val θ η * f θ η) 0 :=
  (h.val θ).trans ((sumOn_perm p).trans (sumOn_congr .zero fun η r _ => by rw [(e θ).2 η r]))
theorem On.one (h : On x A f) (k : Masked A L) : One x fun θ η => ind (Alive L η) * f θ η := ⟨le_rfl, h.all k⟩
theorem On.mem (h : On x A f) (p : bare A ~ L) (v) : v ∈ (x : Tensor.V).axes ↔ v ∈ L := (h.axes ▸ p).mem_iff
theorem Frame.still (φ : Frame m P) {u : Tensor.V} (h : ∀ v ∈ u.axes, v ∉ text ++ keys) (η) : u.val θ (η ∘ turn) = u.val θ η :=
  φ.swap.1.still (fun _ _ e => val_congr fun v i => e v (h v i)) η
theorem off {u : Tensor.V} (h : ∀ v ∈ u.axes, v ∉ A) : Off (u.val θ) A := fun _ _ e => val_congr fun v i => e v (h v i)
theorem fitted_of (g : x.Good) (e : Atom.sized.V x = A) (h : Masked A L) : Fitted L := h.fitted.1 (e ▸ g.fine.masks)
theorem Frame.absorb (φ : Frame m P) (g : x.Good) (e : Atom.sized.V x = A) (h : Masked A L) (s : L ⊆ three m := by simp) (η) :
    ind (Alive L η) * (x : Tensor.V).val θ η = (x : Tensor.V).val θ η := by rw [← h.alive, Scan.absorb g e (φ.many h s)]
theorem Frame.byPart (φ : Frame m P) : Masked (byPart m P) (three m) := by have := φ.spans; have := φ.plain; masked; exact fun v i => .inl (this v i)
variable (c : Claims t a) (g : ∀ a ∈ [x, y, z, k, W], a.Good)
include c g
theorem next_keys (h : ByPart m x y k W) (hb : In (Tensor.fix.V z [side] 0) (seat ++ states)) (o : On a (m.tokens ++ B.group :: states) fun θ =>
    sumOn (partOf.V x ++ members ++ [window] ++ keys) fun η => ⟪y⟫θ η * ⟪W⟫θ η * (⟪k⟫θ (η ∘ turn) * ⟪Tensor.fix.V z [side] 0⟫θ (η ∘ turn) * ⟪x⟫θ (η ∘ turn))) :
    Makes (byKeys.V m t x y z k W) (Next t) := by
  have φ := h.φ; have n := φ.all.1; have := φ.spans; have ax := o.mem φ.stated; simp only [forall_mem_cons] at g
  have u := fitted_of g.1 h.sized φ.byPart; have G : Masked (wordAxes m [B.group]) (two m) := by masked
  have uG := G.fitted.2 (u.sub (by simp)); have pS : Proper states := φ.proper (by apart n)
  refine (makes_parts c o.2.fair.axes).bind fun q p => (makes_knownSum p.two.2 uG (φ.groups ▸ (φ.proper (by apart n)).2.1)).bind fun s ⟨sub, hs⟩ => ?_
  have g' : ∀ a ∈ [x, y, s, k, W], a.Good := by simp [g, hs.2.good]
  refine ((means_keys g' (by simp)).partialSum g' fun _ => ⟨φ.byPart.fitted.2 u, φ.many φ.byPart⟩).bind fun w ⟨⟨_, _, s'⟩, hw⟩ =>
    (makes_over (p.one.mul hb.1).2 pS).bind fun _ e => (makes_stored e.2 uG (φ.many G)).bind fun b ⟨hb', _⟩ =>
    .pure ⟨_, _, (((hw.one φ.byPart).mul h.x'.1).mul (hb'.one G)).2, (φ.proper (A := partOf.V x ++ seat ++ members) (by apart n)).1,
      by simp only [mem_mul]; apart n (hw.mem φ.parted) h.x'.2 (hb'.mem (.of_eq φ.groups)), fun θ => ?_⟩
  rw [p.sum (o.all (L := two m) (by masked)) (o.axes ▸ φ.stated)]
  refine φ.swap.1.keys (φ.proper (by apart n)).1 (reads (by apart n p.first ax)) (φ.still (by apart n p.first ax)) (reads (φ.groups ▸ sub)) φ.reads_two
    φ.reads_three h.x'.reads hb.reads (off (by apart n h.y'.2)) (off (by apart n h.W'.2)) (off (by apart n h.k'.2)) (off (by apart n s'.2))
    (fun η r => ?_) (hs.all G θ).2
  rw [← ind_and, and_iff_left_of_imp (·.sub (by simp)), φ.absorb g.1 h.sized φ.byPart]
theorem next_windows (h : ByPart m x y k W) (e : Atom.sized.V z = wordAxes m [B.group]) (hz : In z seat) (o : On a (byPart m (partOf.V x)) fun θ =>
    sumOn (pairs) fun η => ⟪k⟫θ η * ⟪W⟫θ (η ∘ turn) * (⟪y⟫θ (η ∘ turn) * ⟪z⟫θ (η ∘ turn))) : Makes (byWindows.V m t x y z k W) (Next t) := by
  have φ := h.φ; have n := φ.all.1; have := φ.spans; have ax := o.mem φ.parted; simp only [forall_mem_cons] at g
  have u := fitted_of g.1 h.sized φ.byPart; have H : Masked (wordAxes m mixerHeads) (three m) := by masked
  have K : Masked (wordAxes m (mixerHeads ++ [window])) (three m) := by masked
  refine (makes_parts c o.2.fair.axes).bind fun q p => (makes_opens h.y'.1.2).bind fun _ b => (makes_weighing p.one.2 b.2).bind fun _ b =>
    (makes_over b (φ.proper (by apart n))).bind fun _ b => (makes_knownSum b.2 (H.fitted.2 u)
      (φ.proper (by apart n φ.heads.count_eq)).2.1).bind fun s ⟨_, hs⟩ => ?_
  have g' : ∀ a ∈ [x, s, z, k, W], a.Good := by simp [g, hs.2.good]
  have two := φ.plain.bare ▸ p.second
  refine ((means_reach g').partialSum g' fun _ => ⟨K.fitted.2 u, φ.many K⟩).bind fun w ⟨_, hw⟩ =>
    .pure ⟨_, _, ((p.two.mul (hw.one K)).mul h.k'.1).2, (φ.proper (A := seat ++ members ++ [window]) (by apart n)).1,
      by simp only [mem_mul]; apart n (hw.mem φ.windowed) h.k'.2 two ax, fun θ => ?_⟩
  rw [p.sum (o.all φ.byPart) (o.axes ▸ φ.parted)]
  refine φ.swap.1.windows (φ.proper (by apart n)).1 (off (by apart n p.first ax)) (φ.still (by apart n p.first ax)) (reads (by apart n two ax))
    φ.reads_three h.k'.reads (off (by apart n h.W'.2)) (off (by apart n hz.2)) (fun η r => ?_) (hs.all H θ).2
  obtain ⟨s, i, j, l, -, a₁, a₂, a₃, -⟩ := φ.turned u r
  rw [← φ.absorb (L := Scan.two m) g.2.2.1 e (by masked), a₁, a₂, a₃]
  by_cases s <;> by_cases j <;> by_cases l <;> simp [*]
omit c g
theorem eq_digits {n l} (r h) (lt : l < 2 ^ n) : eqAtV r (2 ^ n * h + l) = eqAtV (r.take n) l * eqAtV (r.drop n) h := by
  induction n generalizing r l with
  | zero => simp [show l = 0 by omega]
  | succ n ih =>
    cases r; · simp
    rw [take_succ_cons, drop_succ_cons, eqAtV_cons, eqAtV_cons, mul_assoc, ← ih _ (by omega), pow_succ', mul_assoc, Nat.mul_add_mod, Nat.mul_add_div two_pos]
theorem makes_mapM {α β} {l : List α} {f : α → V β} {R} (h : ∀ a ∈ l, Makes (f a) (R a)) : Makes (l.mapM f) (Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [mapM_cons]; exact (h a (.head _)).bind fun _ x => (ih fun b i => h b (.tail _ i)).bind fun _ y => .pure (.cons x y)
theorem alike_sum {ts us : List TermV} (h : ∀ t ∈ ts, t.Good) (k : ∀ t ∈ us, t.Good) (e : ts == us) : sumVal θ A ts = sumVal θ A us := by
  induction ts generalizing us with
  | nil => cases us; exacts [rfl, nomatch e]
  | cons t ts ih =>
    obtain _ | ⟨u, us⟩ := us; · cases e
    have e := Bool.and_eq_true_iff.1 e; rw [forall_mem_cons] at h k
    funext η; simp only [sumVal, alike_val h.1 k.1 e.1, ih h.2 k.2 e.2]
theorem Frame.tie (φ : Frame m P) : One digitsOfSpan.V fun _ η => if η keySpan = index spanDigits η then 1 else 0 := ⟨le_rfl, fun θ => by
  have p : Proper (keySpan :: spanDigits) := φ.proper (by have := φ.all.1; rw [every, keys] at *; apart this)
  have u : Unmasked (Atom.sized.V digitsOfSpan.V) := unmasked_masked nofun
  refine (Has.atom p rfl (fun w => ⟨p.1, w, u.fitted, rfl, le_rfl, (absurd rfl ·), fun _ _ _ => funext fun _ => by rw [bare_val u, bare_val u]; rfl,
    oneHot_index (A := [keySpan]) (v := id) p fun η _ => ?_, (absurd rfl ·), fun _ => ⟨(by decide : "map" ≠ _), funext fun l => by cases l <;> rfl⟩⟩) nofun ⟨rfl, u⟩ fun η _ => ?_).val
  exacts [if_congr (by rw [← flat_map', index_one]; exact eq_comm) rfl rfl, by simp [digitsOfSpan.V, Kind.V.val, flat_map']]⟩
theorem Frame.makes_byEdges (φ : Frame m P) (hx : Own x) (hy : Own y) (hz : Own z) : Makes (byEdges.V x y z) (All · fun θ η => ⟪x⟫θ η +
    (sumOn (edge :: spanDigits) (fun η => (if η keySpan = index spanDigits η then 1 else 0) * ⟪y⟫θ η) η + sumOn [edge] (⟪z⟫θ) η)) :=
  (makes_over (φ.tie.mul hy).2 (φ.proper (by apart φ.all.1))).bind fun _ a => (makes_over hz.2 (φ.proper (by apart φ.all.1))).bind
    fun _ b => .pure (all_three hx.2 a.2 b.2)
theorem Frame.turn_span (φ : Frame m P) : turn Model.span = keySpan := by
  have := map_lookup_zip φ.pairs.2.1 (B := text ++ keys) (by simp [add_comm]) id
  have e := map_lookup_zip φ.pairs.1.1 (B := keys ++ text) (by simp [add_comm]) id
  change map turn _ = _ at e; rw [φ.text_eq, keys, append_assoc, append_assoc, map_append] at e
  exact head_eq_of_cons_eq (append_inj e (by simp [keyChunks])).2
/-- The weights at a key, by the digits of its span. -/
theorem Frame.makes_byDigits (φ : Frame m P) {w : Tensor.V} (h : In w (seat ++ members ++ [window])) : Makes (byDigits.V w) (All · fun θ =>
    sumOn [keySpan] fun η => ⟪w⟫θ (η ∘ turn) * if η keySpan = index spanDigits η then 1 else 0) := by
  unfold byDigits.V; rw [partition_eq_filter_filter]
  have perm := filter_append_perm (meets [Model.span] ·.2) w.terms.head!.factors
  have no : ∀ f ∈ w.terms.head!.factors.filter (not ∘ (meets [Model.span] ·.2)), Model.span ∉ f.2 := fun f i => by simpa [meets] using (mem_filter.1 i).2
  change _ ++ filter (not ∘ _) _ ~ _ at perm
  generalize filter (not ∘ _) _ = others at *; generalize filter _ _ = first at *
  obtain _ | ⟨⟨s, vs⟩, _ | _⟩ := first; any_goals exact .fail
  refine Makes.require.bind fun _ e => ?_
  obtain ⟨len, ⟨d, dvd⟩, rfl, lane, kind, bare, long, coef⟩ := of_decide_eq_true e
  obtain ⟨A, _ | ⟨⟨_, fs⟩, _ | _⟩⟩ := w; any_goals cases congrArg length coef
  obtain rfl : _ = (1 : ℚ) := head_eq_of_cons_eq coef
  have F := h.1.2.fair; have G := (F.terms _ (.head _)).sub (c := 1) (by simp) perm.subset
  have n := φ.all.1; have up : spanDigits = [axis "upper_span" d, axis "high_span" 32] := by rw [spanDigits, dvd, ceilDiv]; congr; omega
  have W : TermOf.Within ⟨1, others⟩ (A.erase Model.span) := ⟨G.sub (by simp) (subset_cons_self ..), fun v i z => let ⟨f, a, b⟩ := mem_vars.1 i
    (mem_erase_of_ne fun c : v = Model.span => no f a (c ▸ b)).2 (F.free _ (.head _) f (perm.subset (.tail _ a)) v b z)⟩
  have R : One ⟨A.erase Model.span, [⟨1, others⟩]⟩ fun θ => closed ⟨1, others⟩ θ := ⟨le_rfl, fun θ => .intro
    (F.axes.of_sub (F.axes.1.erase _) erase_subset) (forall_mem_singleton.2 W) (Subset.refl _) (by simp)⟩
  obtain ⟨e, kind⟩ : ∃ e, s.kind = .known e := by revert kind; cases s.kind <;> simp
  have gs := G.atoms _ (.head _); have point := gs.fine.kind; rw [kind] at point
  replace point := point (fun c => by rw [c] at len; exact absurd len (Nat.clog_pos (by omega) (by omega)).ne) lane _ (G.vars _ (.head _)).1.symm (by change 1 < M.spans; omega)
  have split θ η (r : InRange η) : Tensor.V.val θ ⟨A, [⟨1, fs⟩]⟩ η = eqAtV s.point (η Model.span) * closed ⟨1, others⟩ θ η := by
    have := closed_append (θ := θ) (η := η) (G.sub (c := 1) (fs := [(s, [Model.span])]) (by simp) (by simp)) W.1 (by simp +contextual [mem_vars]; exact fun _ _ _ _ => rfl)
    have k v (i : v ∈ vars.V (⟨1, (s, [Model.span]) :: others⟩ : TermV)) := let ⟨f, a, b⟩ := mem_vars.1 i; F.free _ (.head _) f (perm.subset a) v b
    rw [Tensor.V.val, sumVal_eq, map_singleton, sum_singleton, ← val_perm (gs := fs) perm, singleton_append, val_closed F.axes.2.1 k]
    refine (one_mul (1 : ℚ) ▸ this).trans (congrArg (· * _) ?_)
    rw [← point _ (r _ (by change 0 < M.spans; omega))]
    simp [closed, show copies (⟨1, [(s, [Model.span])]⟩ : TermV) = [] from rfl, sumOn, body, prodVal_eq,
      bare_val (a := s) (bare ▸ fun v i => (gs.fine.axes v i).2), kind, Kind.V.val]
  have digit {v r} (b : Bare [v]) (ne : v.size ≠ 1) : Makes (eqArray.V r v.size >>= fun y => knownOn.V [v] y.entry "public" >>= fun y => pure (y : Tensor.V))
      (One · fun _ η => eqAtV r (η v)) := by
    rw [eqArray.V, if_neg ne]
    exact (makes_knownOn b).bind fun _ q => .pure ⟨le_rfl, fun θ => (q.2 θ).val.congr fun η r => if_pos (.cons (Nat.le_sub_one_of_lt (r v (q.proper.2.2 v (.head _)))) .nil)⟩
  rw [up]
  refine (digit (by simp [Bare, axis]) (by simp [axis])).bind fun _ a => (digit (by simp [Bare, axis]) (by simp [axis]; omega)).bind fun _ b =>
    .pure ((((φ.earlier R (by apart n h.2 (@mem_of_mem_erase _ _ · Model.span A))).mul a).mul b).2.congr fun θ η r => ?_)
  have lt := index_lt (A := spanDigits) r (φ.proper (by apart φ.all.1)).volume_pos
  have far : ∀ v ∈ spanDigits, v ∉ [keySpan] := by have := φ.all.1; rw [every, keys] at this; apart this
  rw [up] at lt far
  rw [sumOn_index (by simp) r (g := fun i => if i = _ then eqAtV s.point i * closed ⟨1, others⟩ θ (η ∘ turn) else 0) fun ξ i e => ?_,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (lt.trans_eq (by simp [axis, keySpan, spanAxis, dvd, mul_comm])))]
  · have := eq_digits (n := 5) s.point (η (axis "upper_span" d)) (r (axis "high_span" 32) (by decide))
    simp [index, axis] at this ⊢; rw [this]; ring
  · rw [split θ _ (φ.swap.1.range i), index_congr fun v j => e v (far v j), reads_closed (ξ ∘ turn) (η ∘ turn) fun v j => e _ fun c => ?_]
    · simp [φ.turn_span]
    · obtain ⟨f, a, b⟩ := mem_vars.1 j.1; exact no f a (φ.swap.1.twice.injective ((mem_singleton.1 c).trans φ.turn_span.symm) ▸ b)
theorem makes_seen {u : Tensor.V} (h : All u f) (hx : Own x) (p : Proper (window :: A)) : Makes (opens.V x >>= fun o => weighing.V u o >>= fun w =>
    sumOver.V w (window :: A)) (All · fun θ => sumOn ([window] ++ A) fun η => f θ η * ⟪x⟫θ η) :=
  (makes_opens hx.2).bind fun _ b => (makes_weighing h b.2).bind fun _ b => (makes_over b p).mono fun _ => And.right
include c g
theorem next_tokens (φ : Frame m []) (e : Atom.sized.V y = wordAxes m mixerHeads) (hy : In y (seat ++ members)) (hz : In z (seat ++ members))
    (hW : In W (pairs ++ (seat ++ members))) (o : On a (wordAxes m (mixerHeads ++ [window])) fun θ => sumOn keys fun η =>
      ⟪W⟫θ (η ∘ turn) * (⟪y⟫θ (η ∘ turn) * ⟪z⟫θ (η ∘ turn))) : Makes (byTokens.V m t y z W) (Next t) := by
  have n := φ.all.1; have := φ.spans; have ax := o.mem φ.windowed; simp only [forall_mem_cons] at g
  have H : Masked (wordAxes m mixerHeads) (three m) := by masked
  have u := fitted_of g.2.1 e H; have big := φ.big B.group (by simp)
  refine (makes_parts c o.2.fair.axes).bind fun q p => ?_
  have two := (φ.proper (A := window :: text) (by apart n φ.text_le)).2.1.unmasked.bare ▸ p.second
  obtain ⟨w, ew, hw, val⟩ : ∃ w, (if far then q.1 * ones.V B.group "ones" else q.1) = w ∧ In w (seat ++ members ++ [window]) ∧
      ∀ θ η, InRange η → w.val θ η = q.1.val θ η * ind (far → Alive [B.group] η) := by
    refine ⟨_, rfl, ?_⟩; split <;> rename_i f; swap; · exact ⟨⟨p.one, by apart n p.first ax⟩, by simp [f]⟩
    have z : B.group.copy = 0 := (φ.all.2.1 { B.group with masks := [] } (by simp [seat])).1
    have s : (ones.V B.group "ones").axes = [{ B.group with masks := [] }] := by dsimp only; rw [z]; rfl
    have := p.one.mul (own_atom (good_ones (v := B.group) (name := "ones") (by omega) (u _ (by simp))) φ.all.2.1 (by simp [s, seat]))
    refine ⟨⟨⟨this.1, fun _ => .self this.2.fair⟩, fun v i => (mem_mul.1 i).elim (fun i => (ax v).1 (p.first v i).1) (by simp +contextual [s, seat])⟩,
      fun θ η r => ((this.2 θ).2 η r).trans ?_⟩
    simp only [val_atom]; simp [s, ones_val, f, big, Alive]
  dsimp only; erw [ew]
  refine (makes_knownOn (φ.proper (by rw [every, seat] at *; apart n)).2.1).bind fun s hs => ?_
  have Y := (φ.earlier (hw.1.mul ⟨le_rfl, fun θ => (hs.2 θ).val⟩) (by
    simp only [mem_mul, hs.1]; have := hw.2; rw [every, seat] at *; apart n this)).2.congr (g := fun θ η => ⟪w⟫θ (η ∘ turn)) fun _ _ _ => mul_one _
  have last {s : Tensor.V} (h : All s fun θ => sumOn (pairs) fun η => ⟪w⟫θ (η ∘ turn) * ⟪W⟫θ η) : Makes (stored.V "scan/seen" s (wordAxes m mixerHeads) >>=
      fun b => pure (q.2 * ((y : Tensor.V) * z) * b)) (Next t) := by
    refine (makes_stored h (H.fitted.2 u) (φ.many H)).bind fun b ⟨hb, _⟩ => .pure ⟨_, _, ((p.two.mul (hy.1.mul hz.1)).mul (hb.one H)).2,
      (φ.proper (A := seat ++ members) (by apart n)).1, by simp only [mem_mul]; apart n (hb.mem φ.heads) hy.2 hz.2 two ax, fun θ => ?_⟩
    rw [p.sum (o.all (L := three m) (by masked)) (o.axes ▸ φ.windowed)]
    refine φ.swap.1.tokens (h := fun η => ⟪y⟫θ η * ⟪z⟫θ η) (φ.proper (by apart n)).1 (off (by apart n p.first ax)) (reads (by apart n two ax))
      (φ.still (by apart n two ax)) φ.reads_three (hy.reads.mul hz.reads) fun η r => ?_
    obtain ⟨s, i, j, l, -, a₁, -, a₂, a₃, a₄⟩ := φ.turned u r
    rw [← φ.absorb g.2.1 e H, val θ _ (φ.swap.1.range r), a₁, a₂, a₃]
    by_cases s <;> by_cases i <;> by_cases l <;> cases f : far <;> simp_all
  have short := (makes_seen Y hW.1 (φ.proper (A := window :: keys) (by apart n))).bind fun _ => last
  have beside := (Atom.V.good_iff.1 g.2.2.2.2.1).2.2
  rcases b : W.beside with _ | ⟨past, _ | ⟨ahead, _ | ⟨chunks, _ | _⟩⟩⟩; iterate 3 exact short
  swap; · exact short
  rw [b] at beside; simp only [forall_mem_cons] at beside
  refine Makes.require.bind fun _ r => ?_
  obtain ⟨no, r⟩ := of_decide_eq_true r; simp only [all_cons, Bool.and_eq_true] at r
  have own {x : Atom.V} (g : x.Good) (r : proper x.axes) : Own x := own_atom g (fun v i =>
    ⟨(of_decide_eq_true (all_eq_true.1 (of_decide_eq_true r).2 v i)).2, (g.fine.axes v i).2⟩) (Subset.refl _)
  have o₁ := own beside.1 r.1; have o₂ := own beside.2.1 r.2.1; have o₃ := own beside.2.2.1 r.2.2.1
  have n' := n; rw [every, keys] at n'
  refine (φ.makes_byEdges o₁ o₂ o₃).bind fun all E => (makes_opens hW.1.2).bind fun _ ⟨O, O'⟩ => Makes.require.bind fun _ r =>
    (makes_seen Y o₁ (φ.proper (by apart n))).bind fun _ s₁ => (φ.makes_byDigits hw).bind fun _ D =>
    (makes_seen D o₂ (φ.proper (by rw [every, keys]; apart n'))).bind fun _ s₂ => (makes_seen Y o₃ (φ.proper (by apart n))).bind fun _ s₃ =>
    last ((all_three s₁ s₂ s₃).congr fun θ η i => ?_)
  obtain ⟨same, sub⟩ := of_decide_eq_true r; subst O
  have y {A} (d : ∀ v ∈ A, v ∉ seat ++ members ++ [window] ++ keys) := fun f η => pull (f := f) (η := η)
    (φ.swap.1.off (off (u := w) (θ := θ) (A := A) (by apart n d hw.2)) (by apart n d))
  rw [sumOn_congr (f := fun η => _ * ⟪W⟫θ η) i fun ξ j _ => congrArg _ (((O' θ).2 ξ j).symm.trans ((congrFun (alike_sum O'.fair.terms E.fair.terms same) ξ).trans
    ((E θ).sumVal O'.fair.axes.2.1 (fun v a _ => sub_of sub a) j)))]
  simp only [mul_add, sumOn_add, y (A := edge :: spanDigits) (by apart n), y (A := [edge]) (by apart n),
    pull' (off (u := ahead) (A := [keySpan]) fun _ a b => no (mem_singleton.1 b ▸ a)), join, mul_assoc]
  refine congrArg _ (congrArg₂ _ ?_ ?_) <;> exact sumOn_perm (perm_iff_count.2 (by rw [keys]; apart n'))
omit c
theorem keeps_states {ts : List TermV} (c : ∀ t ∈ ts, Claims t a) (φ : Frame m []) (e : Atom.sized.V x = m.tokens ++ mixerHeads ++ headChannels)
    (hx : In x (seat ++ members ++ headChannels)) (hy : In y (seat ++ members)) (hz : ∀ n, In (Tensor.fix.V z [side] n) (seat ++ states))
    (o : On a (m.tokens ++ mixerHeads ++ headChannels) fun θ η => ⟪y⟫θ η * ⟪x⟫θ η + sumOn (pairs ++ states) (fun η => ⟪W⟫θ η *
      (⟪k⟫θ (η ∘ turn) * ⟪Tensor.fix.V z [side] 0⟫θ (η ∘ turn) * ⟪x⟫θ (η ∘ turn)) * ⟪Tensor.fix.V z [side] 1⟫θ η) η) :
    Makes (byStates.V m ts x y z k W) (Sums · (owed · ts)) := by
  have := φ.spans; have ax := o.mem φ.channels; simp only [forall_mem_cons] at g
  have X : Masked (m.tokens ++ mixerHeads ++ headChannels) (three m) := by masked
  have u := fitted_of g.1 e X; have G : Masked (m.tokens ++ B.group :: states) (two m) := by masked
  have uG := G.fitted.2 (u.sub (by simp)); have pC : Proper headChannels := φ.proper (by apart φ.all.1)
  refine (makes_mapM fun t i => makes_parts (c t i) o.2.fair.axes).bind fun qs Q => ?_
  have each q (i : q ∈ qs) : ∃ t, Parted t a (slot :: text) [] q := by
    obtain ⟨n, _, rfl⟩ := getElem_of_mem i; exact ⟨_, Q.get (Q.length_eq ▸ ‹_›) _⟩
  extract_lets halves firsts part; have bp : Bare [part] := forall_mem_singleton.2 ⟨rfl, rfl⟩
  have half w : halves w <+ headChannels := filter_sublist.trans (take_sublist ..)
  refine (makes_mapM (R := fun q p => (p.1.Fair ∧ p.2.Fair) ∧ ∀ θ η, InRange η → let which ξ : F := if ξ part = q.2 + index (halves q.1.1) ξ then 1 else 0
    p.2.val θ η = which η * q.1.2.val θ η ∧ (Alive (three m) η → p.1.val θ η = sumOn (halves q.1.1) (fun ξ => which ξ * q.1.1.val θ ξ) η)) ?_).bind fun ps S => ?_
  · rintro ⟨q, first⟩ i; obtain ⟨_, p⟩ := each q (of_mem_zip i).1; have pH := pC.of_sub (pC.1.sublist (half q.1)) (half q.1).subset
    refine (makes_knownOn (forall_mem_append.2 ⟨pH.2.1, bp⟩)).bind fun w hw => ?_
    replace hw : One w fun _ ξ => if ξ part = first + index (halves q.1) ξ then 1 else 0 :=
      ⟨le_rfl, fun θ => (hw.2 θ).val.congr fun _ _ => by simp [flat_map]⟩
    have K {H L} (K : Masked (wordAxes m H) L) (s : L ⊆ three m) (b : bare (wordAxes m H) ⊆ every []) : let A := card :: halves q.1 ++ (wordAxes m H).tail
        ∃ L ⊆ three m, Masked A L ∧ Bare (bare A) := by
      have p : card :: halves q.1 ++ (wordAxes m H).tail ~ halves q.1 ++ wordAxes m H := perm_middle.symm
      exact ⟨L, s, ⟨fun v i => (mem_append.1 (p.subset i)).elim (.inl <| pH.2.1.unmasked v ·) (K.1 v), fun _ i => p.symm.subset (mem_append_right _ (K.2 i))⟩,
        bare_bare' fun v i => (mem_append.1 (p.subset i)).elim (pH.2.1 v · |>.1) fun i => (φ.all.2.1 _ (b (mem_bare i))).1⟩
    obtain ⟨L, s, K, b⟩ : ∃ L ⊆ three m, let A := card :: halves q.1 ++ (wordAxes m (if meets (bare mixerHeads.tail ++ halves q.1) q.1.axes
        then mixerHeads else [B.group])).tail; Masked A L ∧ Bare (bare A) := by
      split; exacts [K (by masked) (Subset.refl _) (by apart φ.all.1 φ.heads.count_eq), K (L := two m) (by masked) (by simp) (by rw [φ.groups]; apart φ.all.1)]
    refine (makes_knownSum p.one.2 (K.fitted.2 (u.sub s)) b).bind fun _ ⟨_, h⟩ => (makes_over (hw.mul (h.one K)).2 pH).bind fun _ h =>
      .pure ⟨⟨h.2.fair, (hw.mul p.two).2.fair⟩, fun θ η r => ⟨((hw.mul p.two).2 θ).2 η r, fun l => ((h.2 θ).2 η r).trans (sumOn_congr r fun ξ _ e => ?_)⟩⟩
    rw [ind_pos (Alive.sub (ind_eq_one.1 ((φ.reads_three ξ η fun v i => e v (by revert v; apart φ.all.1 (half q.1).count_le)).trans (ind_pos l))) s), one_mul]
  have fair p (i : p ∈ ps) : p.1.Fair ∧ p.2.Fair := by obtain ⟨n, _, rfl⟩ := getElem_of_mem i; exact (S.get (S.length_eq ▸ ‹_›) _).1
  have O := all_sumOf (f := fun p θ => p.1.val θ) fun p i _ => .self (fair p i).1
  obtain ⟨L, s, K, b, off'⟩ : ∃ L ⊆ three m, let A := card :: part :: mixerHeads.drop far.toNat ++ headChannels; Masked A L ∧ Bare (bare A) ∧
      (Frame m [part] → ∀ v ∈ bare A, v ∉ text ++ keys) := by
    have z v i := (φ.all.2.1 v i).1; simp only [every, seat, members, mixerHeads, bare, tail_cons, map, forall_mem_append, forall_mem_cons] at z
    refine ⟨[B.group, B.member].drop far.toNat, subset_cons_of_subset _ (drop_subset ..), ?_, bare_bare' ?_, fun φ => ?_⟩ <;> cases f : far
    iterate 2 (simp only [part]; masked)
    iterate 2 (simp [mixerHeads, part, axis, z]; exact z.1.1.1.2)
    all_goals have n := φ.all.1; rw [every, seat] at n; rw [φ.text_eq, chunkAxes, f]
    · change ∀ v ∈ card :: part :: _ :: members ++ headChannels, v ∉ [] ++ _ ++ _; apart n
    · change ∀ v ∈ card :: part :: members ++ headChannels, v ∉ [_, slot] ++ _ ++ _; apart n
  have Y : Masked (byPart m [part]) (three m) := by simp only [part]; masked
  refine (makes_knownSum (all_sumOf (f := fun p θ => p.2.val θ) fun p i _ => .self (fair p i).2) (K.fitted.2 (u.sub s)) b).bind fun q ⟨_, hq⟩ =>
    (makes_over (hq.2.own.mul hx.1).2 pC).bind fun _ h => (makes_stored h.2 (Y.fitted.2 u) (φ.many Y)).bind fun x' ⟨hx', _⟩ =>
    (makes_name O (by simp)).bind fun w ⟨_, hw⟩ => ?_
  have g' : ∀ a ∈ [x', w, z, k, W], a.Good := by simp [g, hx'.2.good, hw.good]
  have P : partOf.V x' = [part] := by rw [partOf.V, hx'.axes]; rfl
  refine ((means_states g').partialSum g' fun _ => ⟨uG, φ.many G⟩).bind fun s' ⟨⟨⟨φ, _, i₁, i₂, i₃, i₄⟩, _⟩, hs⟩ => ?_
  rw [P] at *; rw [hs.1, hx'.1]; have n := φ.all.1
  refine (makes_stored (hz 1).1.2 uG (φ.many G)).bind fun c' ⟨hc, _⟩ => (makes_whole ((hs.one G).mul (hc.one G)).2 (φ.proper (A := seat ++ states) (by apart n)).1
    (by simp only [mem_mul]; apart n (hs.mem φ.stated) (hc.mem φ.stated))).bind fun _ s₁ => (makes_opens hy.1.2).bind fun _ h =>
    (makes_weighing (O.congr fun θ η r => ((hw θ).2 η r).symm) h.2).bind fun _ h => (makes_stored h (Y.fitted.2 u) (φ.many Y)).bind fun _ ⟨h, _⟩ =>
    (makes_whole (i₁.1.mul (h.one Y)).2 (φ.proper (A := [part] ++ seat ++ members) (by apart n)).1
    (by simp only [mem_mul]; apart n i₁.2 (h.mem φ.parted))).bind fun _ s₂ => .pure ⟨forall_mem_append.2 ⟨s₁.1, s₂.1⟩, fun θ => ?_⟩
  have rd q (i : q ∈ qs) : Reads (q.1.val θ) (seat ++ members ++ headChannels) ∧ Reads (q.2.val θ) (seat ++ members ++ headChannels) :=
    let ⟨_, p⟩ := each q i; ⟨reads (by apart n p.first ax), reads (by apart n p.second ax)⟩
  have hU : Reads (fun η => (qs.map fun q => q.1.val θ η * q.2.val θ η).sum) _ := fun _ _ e =>
    congrArg _ (map_congr_left fun q i => ((rd q i).1.mul (rd q i).2) _ _ e)
  refine (sumVal_append.trans (congrArg₂ _ (s₁.2 θ) (s₂.2 θ))).trans (.symm (.trans ?_ (φ.swap.1.states (φ.proper (by apart n)).1 hU
    (φ.still (hq.axes ▸ off' φ :)) φ.reads_two φ.reads_three (off (by apart n hx.2)) (hz 1).reads (off (by apart n (hz 0).2)) (off (by apart n i₂.2))
    (off (by apart n i₄.2)) (off (by apart n i₃.2)) (off (by apart n hy.2)) (fun η r => ⟨ind_mul_self, ?_⟩) (fun η r => ?_) (hx'.all Y θ).2)))
  · simp only [← sum_map_mul_right, sumOn_listSum, owed, sumVal_eq]; congr 1
    rw [← forall₂_eq_eq_eq, forall₂_map_left_iff, forall₂_map_right_iff]
    exact Q.imp fun _ _ p => p.sum (o.all X) (o.axes ▸ φ.channels)
  · obtain ⟨s, i, j, l, a₀, a₁, -, a₃, -⟩ := φ.turned u r
    rw [← φ.absorb g.1 e X, a₀, a₁, a₃]; by_cases s <;> by_cases i <;> by_cases l <;> simp [*, ← mul_assoc]
  by_cases l : Alive (three m) η; swap; · simp [l]
  have same {f : Place → F} (h : Reads f (seat ++ members ++ headChannels)) i : f (Function.update η part i) = f η :=
    h.update (fun c => (by apart n : ∀ v ∈ [part], v ∉ seat ++ members ++ headChannels) _ (.head _) c) i
  replace l i : Alive (three m) (Function.update η part i) := ind_eq_one.1 ((same (φ.reads_three.mono (by apart n)) i).trans (ind_pos l))
  refine congrArg _ ((blocks (o := fun p i => p.1.val θ (Function.update η part i)) (c := fun p i => p.2.val θ (Function.update η part i))
    (forall₂_iff_zip.2 ((forall₂_iff_zip.1 S).imp_right fun S => @fun ⟨q, first⟩ p i => ?_)) (last_scanl ..).ge).2.symm.trans
    (Finset.sum_congr rfl fun i j => ?_))
  · have r := r.update (v := part) (Finset.mem_range.1 j)
    rw [sumOn, (hw θ).2 _ r, (hq.all K θ).2 _ r]; simp only [ind_pos ((l i).sub s), one_mul]
  have pH := pC.of_sub (pC.1.sublist (half q.1)) (half q.1).subset; have rd := rd q (of_mem_zip (of_mem_zip i).1).1
  have out : part ∉ halves q.1 := (by apart n (half q.1).count_le : ∀ v ∈ [part], v ∉ halves q.1) _ (.head _)
  have at' j : index (halves q.1) (Function.update η part j) = index (halves q.1) η := index_congr fun v c => Function.update_of_ne (by rintro rfl; exact out c) ..
  have val j (c : j < part.size) := (S i).2 θ _ (r.update c)
  simp only [at', Function.update_self, same rd.2, l, true_imp_iff] at val
  refine ⟨_, index_lt r pH.volume_pos, fun j c k => (val j c).2.trans ((sumOn_congr (r.update c) fun ξ d e => ?_).trans sumOn_zero),
    fun j c k => by rw [(val j c).1, if_neg k, zero_mul], fun c => ?_⟩
  · have := index_lt d pH.volume_pos; rw [e _ out, Function.update_self, if_neg (by dsimp only at k; omega), zero_mul]
  rw [(val _ c).1, (val _ c).2, if_pos rfl, one_mul, sumOn_index pH.1 (r.update c) (g := fun i => if i = index (halves q.1) η then q.1.val θ η else 0)
    fun ξ d e => ?_, Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (index_lt r pH.volume_pos))]
  rw [e _ out, Function.update_self, boole_mul]
  refine if_ctx_congr (add_right_inj _ |>.trans eq_comm) (fun k => .trans (congrArg _ (funext fun v => ?_)) (same rd.1 (first + index (halves q.1) η))) fun _ => rfl
  by_cases i : v ∈ halves q.1; exacts [index_inj d (r.update c) pH.volume_pos (k.trans (at' _).symm) v i, e v i]
omit g
theorem claims_on {ts : List TermV} {b} (h : ∀ t ∈ ts, t.Good) (ga : a.Good) (r : claimsOn.V ts a b A) : (∀ t ∈ ts, Claims t a) ∧
    (∃ s, a.kind = .named s) ∧ a.parts == b.terms ∧ Atom.sized.V a = A ∧ within b.axes a.axes := by
  obtain ⟨cl, kind, r⟩ := of_decide_eq_true r
  refine ⟨fun t i => ⟨h t i, ?_⟩, by revert kind; cases a.kind <;> simp, r⟩
  obtain ⟨s, top⟩ := of_decide_eq_true (all_eq_true.1 cl t i); obtain ⟨_, _ | ⟨f, fs⟩⟩ := t; · cases top
  rw [secrets.V, filter_cons_of_pos (by exact top)] at s
  have e θ := alike_factor (θ := θ) ((h _ i).atoms f (.head _)) ga (Bool.and_eq_true_iff.1 s).1
  exact ⟨f.1, fs, by rw [← show _ = a.axes from (e 0).1], fun θ => (e θ).2⟩
/-- **The ways keep the value.** -/
theorem keeps_scanWays {ts : List TermV} (h : ∀ t ∈ ts, t.Good) : Makes (scanWays.V ts) (Sums · (owed · ts)) := by
  unfold scanWays.V; extract_lets +onlyGivenNames a m
  have ga : a.beside ≠ [] → a.Good := by
    obtain _ | ⟨⟨_, _ | _⟩, _⟩ := ts; exacts [(absurd rfl ·), (absurd rfl ·), fun _ => (h _ (.head _)).atoms _ (.head _)]
  clear_value a m
  rcases b : a.beside with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨k, _ | ⟨W, _ | _⟩⟩⟩⟩⟩; any_goals exact .fail
  replace ga := ga (by simp [b]); have g := b ▸ (Atom.V.good_iff.1 ga).2.2
  have enter {way Q A f P L R} {next : Unit → V (List TermV)} (M : Means m way x y z k W Q A f) (u : Q → Frame m P ∧ Masked A L ∧ L ⊆ three m ∧ bare A ⊆ every P)
      (go : Q → (∀ t ∈ ts, Claims t a) → On a A f → Makes (next ()) R) :
      Makes (meaning.V m way x y z k W >>= fun q => V.require (claimsOn.V ts a q.1 q.2) >>= next) R := M.bind fun q ⟨i, j, all⟩ => Makes.require.bind fun _ r => by
    obtain ⟨cl, kind, same, rfl, sub⟩ := j ▸ claims_on h ga r; obtain ⟨φ, K, s, s'⟩ := u i
    have F := (own_atom ga φ.all.2.1 (ga.fine.bare ▸ s')).2.fair
    exact go i cl ⟨rfl, fun θ => ⟨F, fun η r => by rw [val_atom, named_val ga (.inl kind) r, alive_many (φ.many K s),
      alike_sum (Atom.V.good_iff.1 ga).2.1 all.fair.terms same, (all θ).sumVal F.axes.2.1 (fun _ i _ => sub_of sub i) r]⟩⟩
  have one {n : V Tensor.V} (l : decide (ts.length = 1)) (cl : ∀ t ∈ ts, Claims t a) (N : Claims ts.head! a → Makes n (Next ts.head!)) :
      Makes (n >>= fun n => sumOver.V n n.axes >>= fun y => pure y.terms) (Sums · (owed · ts)) := by
    obtain ⟨t, rfl⟩ := length_eq_one_iff.1 (of_decide_eq_true l)
    exact (N (cl t (.head _))).bind fun _ ⟨_, _, a, b, c, d⟩ => (makes_whole a b c).bind fun _ s =>
      .pure ⟨s.1, fun θ => (s.2 θ).trans ((d θ).symm.trans (by simp [owed, sumVal]))⟩
  dsimp only
  by_cases w₁ : a.way = 1
  · rw [w₁]; exact enter (means_value g) (fun ⟨φ, _⟩ => ⟨φ, by have := φ.spans; masked, Subset.refl _, by apart φ.all.1 φ.channels.count_eq⟩)
      (fun ⟨φ, p, q, r, s, _⟩ c => keeps_states g c φ p q r s)
  by_cases w₄ : a.way = 4
  · rw [w₄]; exact enter (means_reach g) (fun ⟨φ, _⟩ => ⟨φ, by have := φ.spans; masked, Subset.refl _, by apart φ.all.1 φ.windowed.count_eq⟩)
      (fun ⟨φ, p, q, r, s⟩ c o => Makes.require.bind fun _ l => one l c (next_tokens · g φ p q r s o))
  by_cases w₂ : a.way = 2
  · rw [w₂]; exact enter (L := two m) (means_states g) (fun ⟨p, _⟩ => ⟨p.φ, by have := p.φ.spans; masked, by simp, by apart p.φ.all.1 p.φ.stated.count_eq⟩)
      (fun ⟨p, q⟩ c o => Makes.require.bind fun _ l => one l c (next_keys · g p q o))
  simp only [w₁, w₄, w₂, if_false]
  exact enter (means_keys g ⟨w₄, w₁, w₂⟩) (fun ⟨p, _⟩ => ⟨p.φ, p.φ.byPart, Subset.refl _, by apart p.φ.all.1 p.φ.parted.count_eq⟩)
    (fun ⟨p, q, r⟩ c o => Makes.require.bind fun _ l => one l c (next_windows · g p q r o))
end Readable.Scan
