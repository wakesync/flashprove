-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The stages of a batch, for the honest prover. -/
import Direct.HonestRunStage
import Direct.HonestBatchTables
import Direct.HonestBatchChecks
import Direct.HonestRows
import Direct.BatchHoused
import Direct.HonestTake
import Direct.TellFirm
import Direct.ReadersOutput
import Direct.HonestBatchFrame
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded Readable.Direct.strict
attribute [local irreducible] Readable.prime
namespace Readable.Direct
open KL hiding State
open Spec Model List
attribute [local instance] books
variable [Setting] {A : Aim} {Q : Seating.V} {own : String → Own} {a a₀ : Spot'} {g g₀ : Aside} {d d₁ : Descent.V} {w : All × Ledger} {L L' : Ledger}
section
variable [Outline] {x : Output.V}
variable (A Q own) in
/-- Whom the prover serves. -/
def Caters (L : Ledger) : Prop := ∀ h, L.good h → ∀ mine : Holder, A.serves h mine → Rolled Q (h.leaves 14) (mine.arrays own) ∧
  (∃ key slot name, Sits' Q (mine.arrays own) key slot name) ∧ mine 0 [] = maskOf Q own (fun s i => h.tape (false, s, i)) mine
theorem serves_seal {n o s} : Serves A (Output.seal.V Q x n) o s L 0 0 fun y o' s' L' => y.Picks ∧ y.shape = sizes (Output.told.V Q x) ∧ ∃ first,
    Taken o' s' L' y (fun l => maskCell false y.key (first + digits.V (l.zip y.shape))) ∧ NotedOutput Q x n y.key first := serves_of fun h => by
  let _ := A.judge; unfold Output.seal.V
  refine hp_bind (serves_masks.use h fun y o' s' L' went ⟨_, _, picks, shape, _, first, taken, _, p, m, key, used, _⟩ => ?_)
  obtain ⟨_, _, f⟩ := went.sure.shape
  hp_sure wp_fixed f.state.1; rintro _ s'' ⟨gains, -⟩; hp_step
  have e : (o'.pool.toList ++ o'.spare.toList).find? (·.masks.key = y.key) = some p := by
    cases u : (o'.pool.toList ++ o'.spare.toList).find? (·.masks.key = y.key); · simpa [key] using find?_eq_none.1 u p m
    rw [inj_on_of_nodup_map went.sure.pools.1 (mem_of_find?_eq_some u) m (by simpa [key] using find?_some u)]
  obtain ⟨-, after, -, light⟩ := sure_gains went.sure gains
  refine hp_mono (hp_forM (fun l q M => q = (o', s'') ∧ M = L' ∧ ∀ i ∈ l, Setting.future [n, x.first + i, 0] =
    [y.key, first + Readable.volume Q.apart * i, Readable.volume Q.apart * x.slots.size, x.groups.length]) ⟨rfl, rfl, nofun⟩ ?_) ?_
  · rintro _ _ _ _ _ - ⟨rfl, rfl, k⟩
    exact hp_lift (hp_foretell fun u => ⟨rfl, rfl, forall_mem_append.2 ⟨k, by simpa [e, used, Readable.volume, sizes] using u⟩⟩)
  rintro _ _ _ ⟨rfl, rfl, k⟩
  exact hp_pure ⟨went.trans (went_gains went.sure gains), picks, shape, first, shape ▸ taken.light after light, fun i lt => k i (mem_range.2 lt)⟩
variable (A Q own) in
def Sends (L : Ledger) (x : Output.V) (c : OwnCheck.V) : Prop := (Sendable Q x ∧ ∃ k v y, c = Output.check.V Q x own k v y) ∧
  (x.holder ∈ ["number", "reveal"] → ∀ h, L.good h → ∀ mine, A.serves h mine → Passes (own "verdict") c mine)
theorem Sends.mono {c} (le : L ≤ L') (h : Sends A Q own L x c) : Sends A Q own L' x c := ⟨h.1, fun m y p => h.2 m y (le.good y p)⟩
theorem Afoot.send (h : Afoot A a g d₁ d w) (cards : card.size = cardCount) (aim : Caters A Q own a.L) (told : Output.fits.V Q x own → Sendable Q x ∧
    ∀ h, a.L.path h → ∀ b, Rolled Q (h.leaves 14) b → x.Told Q (a.θ h) b) :
    A.Goes (Output.send.V Q x own) d w fun c d' w' => Afoot A a g d₁ d' w' ∧ w.2 ≤ w'.2 ∧ Sends A Q own w'.2 x c := by
  let _ := A.walk; let _ := A.judge; obtain ⟨_, p₀, -, h, back₀⟩ := h.anew
  unfold Output.send.V; goes; rename_i ok; obtain ⟨fits, apart⟩ := of_decide_eq_true ok; obtain ⟨G, told⟩ := told fits
  refine .lift (A.walk.mono (h.firm.pass serves_seal nofun) fun y w₁ ⟨⟨picks, shape, first, taken, noted⟩, f⟩ => ?_)
  obtain ⟨_, p₁, f, h, back₁⟩ := Afoot.anew { h with firm := f }
  refine .bind (.lift (A.walk.mono ((f True).idle (P := fun y => y.1.size = x.parts.length ∧ ∃ v, Drew x y.2 v) fun s u => hp_of (wp_draw G (θ := 0) (own := own) catches_none 0) (by
    rintro _ _ ⟨⟨_, _, rfl⟩, q, v, e, -⟩; exact ⟨rfl, (Gains.refl u).to_at .., q, v, e⟩)) fun ⟨k, vs⟩ w₂ ⟨⟨size, v, drew⟩, f⟩ => ?_))
  refine .bind (.lift (A.walk.mono (Firm.floor.quiet (makes_combined G drew) f) fun t w₃ ⟨has, f⟩ => ?_))
  obtain ⟨ι, ι'⟩ := picks
  refine (goes_tell_firm (fun _ => Firm.floor) (has 0).1 G.told cards ⟨fun _ _ => funext fun _ => by simp [ι'], fun _ _ => funext fun _ => by simp [ι']⟩
    (fun _ p => (h.supplied.past p).taking) (let ⟨_, p, _⟩ := f; taken.light p.after (p.light trivial)) shape (r := 0)
    ⟨h.fine, h.supplied.taking, f.congr fun _ _ => zero_add _⟩).then fun sent d' w' ⟨like, s, said⟩ => ?_
  have J := back₁ _ _ (h.next like.near s)
  refine .pure ⟨back₀ _ _ J, J.le, ⟨G, _, _, _, rfl⟩, fun m z good mine serves => (passes_check fits apart size).2 ?_⟩
  have old := (back₀ _ _ J).le.good z good; obtain ⟨rolled, ⟨_, _, _, sits⟩, mask⟩ := aim z old mine serves
  refine (check_eq_short G drew (θ := a.θ z) (f := fun η => z.tape (false, 2 * y.key + 2, first + index (Output.told.V Q x) η)) (fun η r => ?_) _).trans ?_
  · rw [said z good.1 η r, p₁.tables, p₀.tables, (has _).2 η r, shape, ← flat_map']; rfl
  · exact (congrArg₂ _ (told z old.1 _ rolled k v) (mask ▸ short_mask G sits m noted)).trans (add_zero _)
theorem pleased {outputs cs h} {mine : Holder} (sent : Forall₂ (Sends A Q own L) outputs cs) (aim : Caters A Q own L) (good : L.good h) (serves : A.serves h mine)
    (perm : (seats outputs).Perm ((range clientSlots).map ("number", ·) ++ (range Outline.slots).map ("reveal", ·)))
    (one : (outputs.map (·.holder)).count "reveal" = 1) : Pleased (own "verdict") cs mine := by
  let _ := A.walk; obtain ⟨-, ⟨key, slot, name, sits⟩, -⟩ := aim h good mine serves
  have kind x (m : x ∈ outputs) (G : Sendable Q x) : x.holder ∈ ["number", "reveal"] := by
    have := perm.subset (mem_flatMap.2 ⟨x, m, mem_map_of_mem (mem_range.2 (G.told.2.2 x.slots (by simp [Output.told.V])))⟩)
    simp only [mem_append, mem_map, Prod.mk.injEq] at this; rcases this with ⟨_, -, e, -⟩ | ⟨_, -, e, -⟩ <;> simp [← e]
  have hold x c (m : x ∈ outputs) (s : Sends A Q own L x c) : OwnCheck.hold.V c mine.read = (seats [x]).count (key, slot) := by
    obtain ⟨⟨G, _, _, _, rfl⟩, -⟩ := s; exact hold_check.trans (held_eq sits G (kind x m G) fun _ => rfl)
  have all : (seats outputs).count (key, slot) = 1 := by
    rw [perm.count_eq]; refine count_eq_one_of_mem (nodup_append.2 ⟨nodup_range.map fun _ _ => by simp, nodup_range.map fun _ _ => by simp, by simp⟩) ?_
    rcases sits.seat.1 with u | u <;> simp [u]
  refine ⟨fun c m => let ⟨x, u, s⟩ := forall₂_right_mem sent m; s.2 (kind x u s.1.1) h good mine serves, ?_, fun c m pos => ?_⟩
  · rw [← Nat.cast_one, ← all]; clear perm one kind all
    induction sent with
    | nil => simp [seats]
    | cons s _ ih => rw [map_cons, sum_cons, hold _ _ (.head _) s, ih fun x c m => hold x c (.tail _ m)]; simp [seats]
  obtain ⟨x, u, s⟩ := forall₂_right_mem sent m
  obtain ⟨-, -, e⟩ | ⟨rfl, -⟩ := sits.seat.1; · simp [show mine (own "verdict").number [] = 0 from e]
  have bits : x.holder = "reveal" := by obtain ⟨⟨-, _, _, _, rfl⟩, -⟩ := s; by_contra n; simp [Output.check.V, n, default] at pos
  obtain ⟨l, l', rfl⟩ := append_of_mem u
  have none {l : List Output.V} (z : "reveal" ∉ l.map (·.holder)) : (seats l).count ("reveal", slot) = 0 := count_eq_zero.2 fun n => by
    obtain ⟨y, a, b⟩ := mem_flatMap.1 n; obtain ⟨_, -, e⟩ := mem_map.1 b; exact z (mem_map.2 ⟨y, a, congrArg (·.1) e⟩)
  rw [map_append, map_cons, bits, count_append, count_cons_self] at one
  rw [show seats (l ++ x :: l') = seats l ++ (seats [x] ++ seats l') by simp [seats], count_append, count_append,
    none (count_eq_zero.1 (by omega)), none (l := l') (count_eq_zero.1 (by omega))] at all
  rw [hold x c u s, show count _ _ = 1 by omega, Nat.cast_one, one_mul]
theorem Resty.endBatch {outputs cs} (h : Resty A a₀ g₀ d w) (aim : Caters A Q own a₀.L) (sent : Forall₂ (Sends A Q own w.2) outputs cs) :
    A.Goes (endBatch.V outputs (.lift lastRiders.V)) d w fun _ => Completed A (own "verdict") a₀.o a₀.L cs := by
  let _ := A.walk; unfold endBatch.V
  refine h.ending.then fun _ _ _ h => h.then fun _ _ _ h => h.then ?_
  rintro _ _ _ ⟨le, ν, g, on, claim⟩
  exact .require fun k => let ⟨a, b⟩ := of_decide_eq_true k; ⟨fun z p x v =>
    pleased (sent.imp fun _ _ => .mono le) (fun z p => aim z (on.grown.le.good z p)) p v (isPerm_iff.1 a) b,
    fun h D μ u => (on.since h D μ u).imp_right (·.stack), ν, g, claim⟩
end
variable {b : Branch} {promised : Rules} {G : Output.V → Prop} {T : Output.V → Tabs F → Arrays → Prop} {o : Oracles.V} {weights guard : Values → Tensors}
section
variable [M : Outline] {ways} [Fact (KeepsValue ways)]
variable (Q own) in
/-- What the prover has of a stage. -/
structure Runnable (a : Spot') (base : Set ℕ) (x : Planned.V) : Prop where
  (closing : ∀ y ∈ x.closing, Closable a base y) (once : (ids x.closing).Nodup) (laid : ∀ t ∈ x.lasting ++ x.hashed, t.Housable ∧ t.id ≺ base)
  due : ∀ t ∈ x.due, t.Fair ∧ (∀ i ∈ Tensor.reads.V t, i ≺ base) ∧ ∀ h, a.L.path h → t.Zero (a.θ h)
  outputs : ∀ u ∈ x.outputs, Output.fits.V Q u own → Sendable Q u ∧ (∀ p ∈ u.parts, ∀ i ∈ Tensor.reads.V p.2.2, i ≺ base) ∧
    ∀ h, a.L.path h → ∀ b, Rolled Q (h.leaves 14) b → u.Told Q (a.θ h) b
theorem Resty.run {x last} {stays : ℕ → Bool} (h : Resty A a₀ g₀ d w) (b₀ : g₀.base ≼ a₀.s.count) (cards : M.cards = cardCount) (aim : Caters A Q own a₀.L)
    (R : Runnable Q own a₀ g₀.base x) (low : ∀ i, stays i → i ≺ g₀.base) : A.Goes (Planned.run.V Q x last stays own ways) d w
      fun cs d' w' => Resty A a₀ g₀ d' w' ∧ w.2 ≤ w'.2 ∧ Forall₂ (Sends A Q own w'.2) x.outputs cs := by
  let _ := A.walk
  have stage {d' w'} (h : Resty A a₀ g₀ d' w') := h.runStage (after := x.outputs.mapM (Output.send.V Q · own)) (opens := x.opened) (ways := ways) b₀ R.closing R.once R.due
    (fun t m => R.laid t (mem_append_right _ m)) low (G := fun cs L => Forall₂ (Sends A Q own L) x.outputs cs) (fun _ _ _ le => .imp fun _ _ => .mono le)
    fun a g d₁ d w k I => .mapM (fun l cs d w => Afoot A a g d₁ d w ∧ Forall₂ (Sends A Q own w.2) l cs) ⟨I, .nil⟩ fun _ u _ _ _ _ e ⟨I, all⟩ =>
      (I.send cards (fun z p => aim z (k.grown.le.good z p)) fun f => let ⟨G, r, t⟩ := R.outputs u (by simp [e]) f; ⟨G, fun z p b m =>
        (t z (k.grown.le.path p) b m).congr G (fun q u i v => (k.tables i ((r q u i v).trans_le b₀) z).symm) (fun _ _ => rfl) fun _ _ _ _ => rfl⟩).mono
        fun _ _ _ q => ⟨q.1, rel_append (all.imp fun _ _ => .mono q.2.1) (.cons q.2.2 .nil)⟩
  have root {d' w'} (h : Resty A a₀ g₀ d' w') := Goes.ite (c := (!x.lasting.isEmpty) = true) (fun _ => (h.hashRegions fun t m =>
    R.laid t (mem_append_left _ m)).then fun _ _ _ h => h.then fun _ _ _ p => (stage p.1).mono fun _ _ _ q => And.intro q.1 (And.intro (p.2.trans q.2.1) q.2.2)) fun _ => stage h
  exact .ite (fun _ => h.narrowRiders.then fun _ _ _ p => (root p.1).mono fun _ _ _ q => ⟨q.1, p.2.trans q.2.1, q.2.2⟩) fun _ => root h
theorem Resty.loop {α} {l : List α} {x : α → _} {last : α → _} {stays : α → ℕ → Bool} {f} (lead : ∀ p {d w P}, Resty A a₀ g₀ d w →
    (∀ v, Resty A a₀ g₀ d (v, w.2) → A.Goes (Planned.run.V Q (x p) (last p) (stays p) own ways) d (v, w.2) P) → A.Goes (f p) d w P) (h : Resty A a₀ g₀ d w) (b₀ : g₀.base ≼ a₀.s.count) (cards : M.cards = cardCount) (aim : Caters A Q own a₀.L)
    (R : ∀ p ∈ l, Runnable Q own a₀ g₀.base (x p) ∧ ∀ i, stays p i → i ≺ g₀.base) : A.Goes (l.flatMapM f) d w
      fun cs d' w' => Resty A a₀ g₀ d' w' ∧ w.2 ≤ w'.2 ∧ Forall₂ (Sends A Q own w'.2) (outputs (l.map x)) cs := by
  let _ := A.walk
  induction l generalizing d w with
  | nil => exact .pure ⟨h, le_rfl, .nil⟩
  | cons p l ih =>
    rw [flatMapM_cons]
    exact (lead p (P := fun cs d' w' => Resty A a₀ g₀ d' w' ∧ w.2 ≤ w'.2 ∧ Forall₂ (Sends A Q own w'.2) (x p).outputs cs) h fun _ h =>
      h.run b₀ cards aim (R p (.head _)).1 (R p (.head _)).2).then fun _ _ _ u => (ih u.1 fun p m => R p (.tail _ m)).then fun _ _ _ v =>
      .pure ⟨v.1, u.2.1.trans v.2.1, rel_append (u.2.2.imp fun _ _ => .mono v.2.1) v.2.2⟩
theorem staying_length {hashed l} : (staying hashed l).length = l.length := by induction l generalizing hashed <;> simp [staying, *]
theorem staying_sub {hashed l} : ∀ s ∈ staying hashed l, s ⊆ (l.flatMap (·.2.1)).map (·.id) := by
  induction l generalizing hashed with
  | nil => nofun
  | cons x l ih => exact forall_mem_cons.2 ⟨((filter_sublist.trans (sublist_append_right ..)).map _).subset,
      fun s m => List.Subset.trans (ih s m) ((sublist_append_right ..).map _).subset⟩
theorem order_reads {first hashed} {plans : List Planned.V} (h : inOrder first hashed (plans.map Planned.numbers.V)) : ∀ x ∈ plans, ∃ hashed later s,
    Ordered first hashed x later s ∧ x.closing ++ s ⊆ closings plans := by
  induction plans generalizing hashed with
  | nil => nofun
  | cons x l ih =>
    obtain ⟨s, o⟩ := ordered h
    exact forall_mem_cons.2 ⟨⟨_, _, s, o, o.within.subset⟩, fun y m => let ⟨a, b, c, u, v⟩ := ih o.next y m; ⟨a, b, c, u, List.Subset.trans v (subset_append_right ..)⟩⟩
theorem foldl_max_mem (l : List ℕ) : largest l = 0 ∨ largest l ∈ l := mem_cons.1 (max?_mem (xs := 0 :: l) rfl)
omit M in
theorem Opens.rest {i s n f least spare widest lastMasks} (O : Opens i o s L) (le : s.count ≤ n) (e : ∀ k ≠ "table", (f L.mind).get k = L.mind.get k)
    (t : L.Settled (L.think f).tables) : let a : Spot' := ⟨({ Stages.start.V spare with widest, lastMasks }, (All.start spare i o { s with count := n }).2), L.think f, 0⟩
    Resting A a ⟨{i | i < n}, 0, 0⟩ (Descent.start.V least) a ⟨{i | i < n}, 0, 0⟩ ∧ ∀ h D μ, a.L.Allows h D μ → L.Allows h D μ := by
  intro a; obtain ⟨_, _, u⟩ := O.sure.shape; have gains := u.state.1.more le
  obtain ⟨base, since, claim⟩ := Spot'.Base.think (a := ⟨a.w, L, 0⟩) (f := f) (y := 0) { base_start (spare := spare) (i := i) (ν := 0) (sure_gains O.sure gains).1
    fun _ _ _ => funext fun _ => by simp [Ledger.tables, O.blank.1] with } (fun k m => e k (by rintro rfl; simp at m)) t nofun
  have no q (m : q ∈ i.signs) : False := by simp [O.signs] at m
  have steady : a.Steady ⟨{i | i < n}, 0, 0⟩ := ⟨base, ⟨⟨⟨nofun, nofun, nofun, nofun, .nil⟩, nofun, fun _ => nofun, nofun, nofun, nofun, .nil, fun _ => .inl rfl⟩,
    fun _ _ _ _ _ => ⟨by simp [a, All.start, Binary.start.V, Binary.V.worthAt, Binary.V.worth, termsWorth, Binary.V.onBits], by simp [a, All.start, Binary.start.V, Binary.V.Bits]⟩⟩, nofun,
    ⟨{ O.fine with signs q m := (no q m).elim }, fun h D μ u => (O.holds h D μ (since h D μ u).1).2⟩, fun q m => (no q m).elim,
    fun _ => id, ⟨.nil, nofun⟩, fun _ _ _ => by simp [a, Ledger.think, e, O.blank.2], rfl⟩
  refine ⟨⟨.refl base, ⟨steady, ?_⟩, ⟨by simp [a, Stages.start.V], fun _ _ ⟨_, m, _⟩ => (nomatch m), by simp [a, Stages.start.V],
    by simp [a, Stages.start.V, Stages.V.Riding], nofun⟩, ⟨nofun, nofun, nofun, nofun, rfl⟩, rfl, fun _ _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m)⟩, fun h D μ u => (since h D μ u).1⟩
  convert claim fun h D μ u _ => (holds_gains (O.sure.fine h D μ u.1).1 gains).2 ?_ using 4
  · simp [a, All.start, Low.i, Spot'.owing, owed_empty (d := Descent.start.V least) rfl, IndexState.V.owed, O.fine.early O.signs]
  · simpa [QueryState.V.owed_empty (show QueryState.empty.V a.w.2.d from (All.empty_start (spare := spare) (i := i) (o := o) (s := s)).2.2)] using (O.holds h D μ u.1).1
variable [Booked] {r m l plans first n Z u v θ hashed} (R : Renders b promised G T r m l plans) (hears : Hears Q G T) (c : Coherent b.data)
  (cards : M.cards = cardCount) (paging : Paging) (k : Lodged r first u v θ) (order : inOrder first hashed (plans.map Planned.numbers.V)) (le : first ≤ n)
  (low : ∀ t ∈ closings plans, t.id < n) (full : ∀ h, a.L.path h → Fulfils Q Z plans h.leaves (a.θ h))
include R c paging k low
theorem Renders.housed {t : Table.V} (h : ∃ y ∈ closings plans, y.toGrid.table.base = t.base) : t.Housable ∧ t.id < n := let ⟨y, m, e⟩ := h
  have G := ((R.good c k).2.1 y m).grid
  ⟨housable_base e (G.housable fun _ => paging) G.plain.2.1, (congrArg (·.id) e).symm.trans_lt (low y m)⟩
include hears cards order le full
theorem Renders.runnable {x} (m : x ∈ plans) : Runnable Q own a {i | i < n} x := by
  obtain ⟨once, good, due, outs⟩ := R.good c k; obtain ⟨_, _, s, o, u⟩ := order_reads order _ m
  have below {j} (k : j < first ∨ j ∈ ids (x.closing ++ s)) : j < n := k.elim (le.trans_lt' ·) fun k => let ⟨y, a, e⟩ := mem_map.1 k; e.symm.trans_lt (low y (u a))
  refine ⟨fun y v => ?_, once.sublist ((sublist_flatten_of_mem (mem_map_of_mem m)).map _), fun t v => R.housed c paging k low (R.roots _ m t v), fun t v => ⟨due t (mem_flatMap.2 ⟨_, m, v⟩), fun j e => below (o.reads t (mem_append_left _ v) j e),
    fun z p η r => (((full z p).met _ m η r).2 t v)⟩, fun t v f => ⟨(hears t own (outs t (mem_flatMap.2 ⟨_, m, v⟩)) f).1, fun q e j x => below (o.reads _
      (mem_append_right _ (mem_flatMap.2 ⟨t, v, mem_map_of_mem e⟩)) j x), fun z p x => (full z p).told _ m t v own x f⟩⟩
  · have e := u (mem_append_left _ v); have G := good y e; have g := G.grid; obtain ⟨-, ⟨card, place⟩, reads⟩ := o.closing y v
    exact ⟨G, place, card ▸ cards, g.housable fun _ => paging, forall_mem_cons.2 ⟨low y e, fun j x => below ((reads j x).imp_right
      fun k => k.elim (· ▸ mem_map_of_mem (mem_append_left _ v)) fun k => ((sublist_append_right ..).map _).subset k)⟩,
      fun z p => ⟨(full z p).filled y e, fun η r => ((full z p).met _ m η r).1 y v⟩⟩
/-- From the first stage to the end. -/
theorem Renders.completes {f} (h : Resty A a ⟨{i | i < n}, 0, 0⟩ d w) (b₀ : n ≤ a.s.count) (aim : Caters A Q own a.L)
    (lead : ∀ (p : (Planned.V × List ℕ) × ℕ) {d w P}, Resty A a ⟨{i | i < n}, 0, 0⟩ d w → (∀ v, Resty A a ⟨{i | i < n}, 0, 0⟩ d (v, w.2) → A.Goes (Planned.run.V Q p.1.1
      (p.2 = plans.length) (fun i => i < first ∨ i ∈ p.1.2) own ways) d (v, w.2) P) → A.Goes (f p) d w P) :
    A.Goes (((plans.zip (staying hashed (plans.map Planned.numbers.V))).zipIdx 1).flatMapM f >>= fun cs =>
      endBatch.V (plans.flatMap (·.outputs)) (StateT.lift lastRiders.V) >>= fun _ => pure cs) d w (Completed A (own "verdict") a.o a.L) := by
  let _ := A.walk
  refine (h.loop (x := fun p : (Planned.V × List ℕ) × ℕ => p.1.1) lead (fun _ i => Nat.lt_of_lt_of_le i b₀) cards aim fun p m => ?_).then ?_
  · obtain ⟨m, i⟩ := of_mem_zip (fst_mem_of_mem_zipIdx m)
    refine ⟨R.runnable hears c cards paging k order le low full m, fun j e => (of_decide_eq_true e).elim (le.trans_lt' ·) fun e => ?_⟩
    obtain ⟨_, u, rfl⟩ := mem_map.1 (staying_sub _ i e); obtain ⟨_, u', v⟩ := mem_flatMap.1 u; obtain ⟨x, z, rfl⟩ := mem_map.1 u'
    obtain ⟨y, t, rfl⟩ := mem_map.1 v; exact low y (mem_flatMap.2 ⟨x, z, t⟩)
  rintro cs d w ⟨h, -, sent⟩
  erw [← map_map (g := Prod.fst) (f := Prod.fst), zipIdx_map_fst, map_fst_zip (by simp [staying_length])] at sent
  exact (h.endBatch aim sent).then fun _ _ _ q => .pure q
end
theorem completes_stages [M : Model] {schedule} (S : SchedulesBy b promised G T schedule) (hears : Hears Q G T) (c : Coherent b.data) (cards : M.cards = cardCount)
    (paging : Paging) (bare : ∀ y ∈ stock.flatten, Bare (y.rows ++ y.columns))
    (lodged : ∀ oracles r n θ u v, Filed stock oracles r n → Stocks oracles θ u v → Lodged r (largest oracles + 1) (weights u) (guard v) θ)
    (laid : ∀ i : ℕ, ∀ q ∈ (stock.zip (modelLayout ++ [guardLayout]))[i]?, let z := o.stack[q.2.stack]!; q.1 ≠ [] ∧ z.limbs = 1 ∧
      ∀ h (D : Decoding) μ, L.Allows h D μ → ∀ part n, stocked (h.leaves wts) (h.leaves guardWts) i [part, n] =
        stackRows z (q.2.entry cardCount (z.oracle.code.length / cardCount) part (Readable.volume q.1[part]!.columns) n))
    (filled : ∀ h, L.path h → (∃ x, Rolled Q (h.leaves 14) x) ∧
      ServesBranch { b with rules := b.rules ++ promised } (weights (h.leaves wts)) (guard (h.leaves guardWts)) (Rolled Q (h.leaves 14)))
    (aim : Caters A Q own L) : Completes A (stages.V Q schedule own) (own "verdict") o L := by
  intro least spare widest lastMasks i s O _; let _ := A.walk; let _ := A.judge
  unfold stages.V
  refine .bind (.lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_wp ((gives_plans S bare).wp ?_))))))))
  rintro ⟨oracles, plans⟩ n le ⟨r, m, l, filed, lt, R, low⟩; dsimp only at filed R low
  goes; rename_i order
  refine .lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_ghost ?_))))))
  obtain ⟨R₀, since⟩ := O.rest (A := A) (least := least) (spare := spare) (widest := widest) (lastMasks := lastMasks) le (f := Mind.withTables Q oracles plans)
    (fun _ e => Function.update_of_ne e ..) fun _ _ u => funext fun _ => by simp [Ledger.tables, Ledger.think, Mind.tabled, u.leaves]
  set a₀ : Spot' := ⟨_, L.think (Mind.withTables Q oracles plans), 0⟩
  have full h (p : L.path h) : Fulfils Q (inStock oracles) plans h.leaves (a₀.θ h) := let ⟨⟨_, x⟩, y⟩ := filled h p
    R.fulfils hears (lodged _ _ _ _ _ _ filed (stocks filed.ids.1)) (fun _ e i o u =>
      (e o (filed.ids.2.2 o (mem_of_getElem? u))).trans (stocks filed.ids.1 i o u)) y x
  have first : largest oracles + 1 ≤ n := by
    obtain e | e := foldl_max_mem oracles; swap; · exact (filed.ids.2.2 _ e).trans_le lt
    exact e ▸ (Nat.zero_le _).trans_lt ((filed.ids.2.2 _ (getElem_mem (n := 0) (by simp [filed.ids.2.1]))).trans_le lt)
  have rest : Resty A a₀ ⟨{i | i < n}, 0, 0⟩ (Descent.start.V least) (a₀.w, a₀.L) := ⟨0, _, R₀⟩
  refine .bind (.forIn (fun _ _ => Resty A a₀ ⟨{i | i < n}, 0, 0⟩) rest (fun done q _ _ _ _ e h => ?_) fun _ d w h => ?_)
  · have u : (oracles.zip (stock.zip (modelLayout.V ++ [guardLayout.V])))[done.length]? = some q := by rw [e]; simp
    rw [show modelLayout.V ++ [guardLayout.V] = (modelLayout ++ [guardLayout]).map Kept.plain by rw [map_append]; rfl, zip_map_right, getElem?_zip_eq_some,
      getElem?_map, Option.map_eq_some_iff] at u
    obtain ⟨u, k, v, e⟩ := u; obtain ⟨x, y, z⟩ := laid _ k v
    refine (h.registerRows ((filed.ids.2.2 _ (mem_of_getElem? u)).trans_le lt) (fun _ => id) ?_).then fun _ _ _ p => .pure p.1
    rw [← e]; exact supplies_kept x y.ge fun g D μ t => ⟨fun part _ j => (congrFun ((full g t.path).stocks _ _ u) _).trans (z g D μ (since g D μ t) part j),
      fun e => nomatch y.symm.trans e⟩
  exact (R.completes hears c cards paging (lodged _ _ _ _ 0 0 filed (stocks filed.ids.1)) order first low full h le_rfl aim fun _ _ _ _ h k => k _ h).mono
    fun _ _ _ => .imp_right (.imp_left fun k h D μ u => (k h D μ u).imp_left (since h D μ))
end Readable.Direct
