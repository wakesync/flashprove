-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 7: the terms on ends and sums, for both judges. -/
import Prover.Third.Run
import Third.Powers
import Third.Last
import Chain.RunNames
import Chain.Held
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Chain
open Direct
variable [Setting] {ω : World} {a : Start}
structure Start.V where
  (tiling : Tiling) (regions : List Region.V) (S : Sums.V) (limbs bases : LeafV) (terms : List (Thd.Chain.OnBits.V × Thd.OnValues.V))
structure Start.Means (ω : World) (a : Start) (b : Start.V) : Prop where
  (tiling : den ω a.tiling b.tiling) (regions : den ω a.regions b.regions) (S : den ω a.S b.S) (limbs : den ω a.limbs b.limbs)
  (bases : den ω a.bases b.bases) (terms : den ω a.terms b.terms)
instance : Sem Start Start.V := ⟨Start.Means, fun l h => ⟨h.1, Sem.mono l h.2, Sem.mono l h.3, Sem.mono l h.4, Sem.mono l h.5, Sem.mono l h.6⟩⟩
@[den] theorem Start.mk.den {a a' b b' c c' d d' e e' f f'} : den ω a a' → den ω b b' → den ω c c' → den ω d d' → den ω e e' → den ω f f' →
  den ω (Start.mk a b c d e f) (.mk a' b' c' d' e' f') := (⟨·, ·, ·, ·, ·, ·⟩)
@[den] theorem Start.tiling.den {b} (h : den ω a b) : den ω a.tiling b.tiling := h.tiling
@[den] theorem Start.regions.den {b} (h : den ω a b) : den ω a.regions b.regions := h.regions
@[den] theorem Start.S.den {b} (h : den ω a b) : den ω a.S b.S := h.S
@[den] theorem Start.limbs.den {b} (h : den ω a b) : den ω a.limbs b.limbs := h.limbs
@[den] theorem Start.bases.den {b} (h : den ω a b) : den ω a.bases b.bases := h.bases
@[den] theorem Start.terms.den {b} (h : den ω a b) : den ω a.terms b.terms := h.terms
end Chain
namespace Direct.Thd
open KL hiding Lot
open Finset Readable.Chain Thd.Chain Thd.Sumcheck
inherit_typeT Start
inheritT Start.tiling Start.terms
variable [Setting] [M : Far] {ω : World}
twinT mergePlaces mergeBits ending
/-- The weights on the cells. -/
def betas (T : Chain.Tiling) (l : List (OnBits.V × OnValues.V)) (c : Chain.Spot) : Gf :=
  along (T.lots.zip l) (fun q i => OnPages.entry.V q.2.2.1 [c.1, c.2.1, i] * q.2.2.2 [c.2.2.2]) c.2.2.1
abbrev _root_.Readable.Chain.Start.V.beta (x : Start.V) := betas x.tiling x.terms
variable {T : Chain.Tiling} {S : Chain.Sums.V} {α : Type}
theorem zip_ruled {l} (h : List.Forall₂ (Ruled S) T.lots l) : T.lots.zip l = l.map fun y => (y.1.lot, y) := by
  generalize T.lots = a at h; induction h with | nil => rfl | cons u _ ih => rw [List.zip_cons_cons, ih, ← u.2.1]; rfl
theorem onValues_eq (ok : T.Ok) {l} (h : List.Forall₂ (Ruled S) T.lots l) (W) : onValues l W = ∑ c ∈ T.cells, betas T l c * W c := by
  have e : (T.lots.zip l).map (·.1) = T.lots := List.map_fst_zip h.length_eq.le
  have := ok.rows 1 fun card unit _ i => ∑ p ∈ range page, betas T l (card, unit, i, p) * W (card, unit, i, p)
  simp only [Chain.Tiling.rows, Chain.Lot.rows, sum_range_one] at this
  simp only [Tiling.cells, sum_product, this, onValues]; rw [← e, zip_ruled h, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun y m => ?_)
  simp only [OnValues.V.worth, onPages, mul_sum, sum_comm (s := range page)]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun i u => sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm, ← mul_assoc, betas, along_eq (mem_range.1 u) (e.symm ▸ show EndToEnd 0 _ from ok) (zip_ruled h ▸ List.mem_map_of_mem m)]; rfl
omit M in
theorem eqAtV_split : ∀ {n l} r h, l < 2 ^ n → eqAtV r (2 ^ n * h + l) = eqAtV (r.take n) l * eqAtV (r.drop n) h
  | _, _, [], _, _ => by simp
  | 0, _, _, _, u => by simp_all
  | n + 1, l, k :: r, h, u => by
    simp [eqAtV_cons, pow_succ', mul_assoc, Nat.mul_add_div, eqAtV_split (n := n) (l := l / 2) r h (by omega)]
omit M in
theorem sum_spread (G : Table.V × OnValues.V → α → F) : ∀ terms left, (((spread terms).zip left).map G.uncurry).sum =
    ((terms.zip ((terms.map (·.2.length)).splitLengths left)).map fun a => (a.1.2.zipWith (G ⟨a.1.1, ·⟩) a.2).sum).sum
  | [], _ => rfl
  | (Y, own) :: terms, left => by
    simp only [List.map_cons, List.splitLengths_cons, List.zip_cons_cons, List.sum_cons, ← sum_spread G terms, spread, List.flatMap_cons]
    induction own generalizing left <;> cases left <;> simp [add_assoc, *]
omit M in
theorem worth_each {l : List α} {out : List Switched.V} {u t} {v : α → Load} (h : List.Forall₂ (fun a y => y.table = t a ∧ ∀ θ, y.worth θ u = v a θ) l out) :
    out.map (·.table) = l.map t ∧ ∀ θ, worthAll out u θ = (l.map (v · θ)).sum := by induction h <;> simp_all [worthAll]
omit M in
theorem pair_congr {t : Table.V} {θ θ' : Tabs Direct.F} (h : θ t.id = θ' t.id) : (Table.asHashed.V t).pair θ = (Table.asHashed.V t).pair θ' := by
  unfold Hashed.pair Hashed.weighed Hashed.pairBit; rw [show θ (Table.asHashed.V t).id = _ from h]; rfl
theorem pair_sums (fine : S.Fine T) {θ card row j s b} (a : row < S.table.J1 * S.table.A) (u : j < 5) (v : s < 32) :
    (Table.asHashed.V S.table).pairBit θ card (32 * (5 * row + j) + s) b = S.sieve.bitAt θ card row (32 * j + s) b := by
  have : (Table.asHashed.V S.table).slices = 5 := by rw [fine.table]; simp [Hashed.slices, Table.asHashed.V, Table.words.V, Table.rows.V, roundUp, ceilDiv]
  rw [Hashed.pairBit, Hashed.pairs, this, if_pos (by exact show _ < 32 * (S.table.J1 * S.table.A * 5) by omega), Sieve.bitAt]
  congr! 6 <;> omega
theorem spread_ends {S' θ W lots l} (h : List.Forall₂ (Ruled S) lots l) : ∀ {l' Y}, List.Forall₂ (Ruled S') lots l' → Y.length = lots.length →
    (∀ q ∈ lots.zip Y, ∀ card unit, ∀ i < q.1.pages, ∀ p, q.1.of W card unit i p =
      (Table.asHashed.V q.2).pair θ card (page * (q.1.pages * unit + i) + p)) → let terms := Y.zip ((l.map (·.2)).zipWith ([·, ·]) (l'.map (·.2)))
    (∀ q ∈ terms, q.2 ≠ [] ∧ ∃ n, ∀ y ∈ q.2, y.1.map Arr.size.V = [M.cards, units, n]) ∧
      ((spread terms).map fun q => ∑ p ∈ range page, q.2.2 [p] * byPlace q θ [p]).sum = onValues l W + onValues l' W := by
  induction h with
  | nil => rintro _ (_ | _) ⟨⟩ ⟨⟩ _; exact ⟨nofun, (add_zero _).symm⟩
  | @cons lot _ _ _ a _ ih =>
    rintro _ (_ | ⟨Y, _⟩) (_ | ⟨b, u⟩) len e; · cases len
    obtain ⟨c, d⟩ := ih u (Nat.succ.inj len) fun q m => e q (.tail _ m)
    have one {S y} (z : Ruled S lot y) : ∑ p ∈ range page, y.2.2 [p] * byPlace (Y, y.2) θ [p] = y.2.worth y.1.lot W := by
      simp only [byPlace, z.2.2.2, z.2.1, overAll, OnValues.V.worth, onPages]
      exact sum_congr rfl fun _ _ => congrArg _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun i m =>
        congrArg _ (e _ (.head _) _ _ i (mem_range.1 m) _).symm)
    refine ⟨List.forall_mem_cons.2 ⟨⟨nofun, _, by simp [a.2.2.2, b.2.2.2]; rfl⟩, c⟩, ?_⟩
    simp only [spread, onValues] at d ⊢; simp [d, one a, one b, -List.zipWith_map]; ring
variable [Walk] [Judge] {Φ : Deck} {P : Prop} {w : Walk.W} {r : Load}
omit M in
/-- A move of summands with one operand each. -/
theorem Deck.moves {β} {l : List α} {ss} (f : α → Summand.V) {y : α → Load Values} {k : _ → GV β} {Q} (e : ss = l.map f)
    (reads : ∀ a ∈ l, ∀ θ θ', (∀ i, Φ.Open i → θ i = θ' i) → y a θ = y a θ') (plain : ∀ a n, Summand.placed.V (f a) n = f a ∧ (f a).lanes = none)
    (h : Φ.I P w fun θ => r θ + (l.map fun a => (f a).value fun _ => y a θ).sum) (next : ∀ x w',
      List.Forall₂ (fun a z => ∀ i < (f a).dims.length, OnAxis x.point z i (f a).dims[i]!.first (f a).dims[i]!.size) l x.left →
      Φ.I P w' (fun θ => r θ + ((l.zip x.left).map fun q => q.2.owed (f q.1) fun _ => y q.1 θ).sum) → go (k x) w' Q) :
    go (StateT.lift (V.operands fun n _ => (l.map y).getD n 0) >>= fun _ => moveG.V ss >>= k) w Q := by
  subst e
  refine Walk.then (Φ.move (fun θ θ' u n _ => ?_) (Deck.congr h fun θ => congrArg _ ?_)) fun _ _ m => Walk.then m fun x w' ⟨moved, h⟩ => ?_
  · by_cases c : n < l.length <;> simp [c, reads _ _ _ _ u]
  · clear * -; induction l <;> simp_all [valueAll, sum_range_succ', add_comm]
  have := List.forall₂_map_left_iff.1 moved.left; simp only [plain] at this
  refine next _ _ (this.imp fun a _ q _ => axis_of (plain a 0).2 q.1.1 q.2.1) (Deck.congr h fun θ => congrArg _ ?_)
  generalize x.left = b at this ⊢; clear * - this; induction this <;> simp_all [owedAll, sum_range_succ', add_comm]
variable (cards : M.cards = cardCount)
include cards
theorem goes_mergePlaces {terms} (fit : ∀ q ∈ terms, Φ.Open q.1.id ∧ q.2 ≠ [] ∧ ∃ n, ∀ y ∈ q.2, y.1.map Arr.size.V = [M.cards, units, n])
    (h : Φ.I P w fun θ => r θ + ((spread terms).map fun q => ∑ p ∈ range page, q.2.2 [p] * byPlace q θ [p]).sum) :
    go (mergePlaces.V terms) w fun l w' => l.map (·.table) ⊆ terms.map (Table.asHashed.V ·.1) ∧ Φ.I P w' fun θ => r θ + worthAll l unitG θ := by
  refine Deck.moves (r := r) (fun q => ⟨[⟨page, 0⟩], [([0], q.2.2)], [([0], 1)], false, none, false⟩)
    (by simp [spread, List.map_flatMap, Function.comp_def]) (fun q m θ θ' u => ?_) (fun _ _ => ⟨rfl, rfl⟩)
    (Deck.congr h fun θ => by simp [Summand.V.value, overAll]) fun x w axes h => ?_
  · obtain ⟨y, z, e⟩ := List.mem_flatMap.1 m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 e
    unfold byPlace; rw [pair_congr (u _ (fit y z).1)]
  let G θ (q) (z) := Reduced.coef.V z 0 * ∑ p ∈ range page, byPlace q θ [p] * eqAtV (coinsAt x.point 0 page) p
  refine Walk.then (Deck.gives (gives_mapM fun _ _ => gives_eqArray) h) fun _ w ⟨e, h⟩ => Walk.mono (Deck.gives (gives_mapM
    (r := fun a y => y.table = Table.asHashed.V a.1.1 ∧ ∀ θ, y.worth θ unitG = (a.1.2.zipWith (G θ ⟨a.1.1, ·⟩) a.2).sum) ?_) h)
    fun _ _ ⟨e, h⟩ => ⟨(worth_each e).1 ▸ List.forall_mem_map.2 fun a m => List.mem_map_of_mem (List.of_mem_zip m).1,
      Deck.congr h fun θ => congrArg _ (((worth_each e).2 θ).trans ((sum_spread ..).symm.trans (congrArg _ (List.map_congr_left fun q m => ?_))))⟩
  swap
  · have := (List.forall₂_zip axes m 0 one_pos).eq
    simp [G, Reduced.V.owed, Summand.V.under, Summand.V.sizes, overAll, Function.uncurry]
    exact .inl (sum_congr rfl fun p u => by rw [this p (mem_range.1 u)]; rfl)
  rintro ⟨⟨Y, own⟩, left⟩ m; obtain ⟨-, ne, n, same⟩ := fit _ (List.of_mem_zip m).1
  rw [show stacked _ = [⟨128, 11⟩, ⟨64, 5⟩, ⟨32, 0⟩] by simp [stacked, page, log2]; decide +kernel] at e
  obtain _ | ⟨⟨-, a⟩, _ | ⟨⟨-, b⟩, _ | ⟨⟨-, c⟩, _ | _⟩⟩⟩ := e
  have head := same _ (List.head!_mem_self ne)
  refine (gives_switched (congrArg (· ++ _) (cards ▸ head :))).mono fun y ⟨t, _, v⟩ => ⟨t, fun θ => (v ..).trans ?_⟩
  simp only [Dim.point.V, show log2 128 = 7 ∧ log2 64 = 6 ∧ log2 32 = 5 by decide +kernel, Nat.reduceEqDiff, if_false] at a b c
  have split i j k (u : j < 64) (z : k < 32) : eqAtV (coinsAt x.point 0 page) (32 * (64 * i + j) + k) = eqAtV ((x.point.drop 11).take 7) i *
      (eqAtV ((x.point.drop 5).take 6) j * eqAtV (x.point.take 5) k) := by
    erw [coinsAt, show log2 page = 18 by decide +kernel, eqAtV_split (n := 5) _ _ z, eqAtV_split (n := 6) _ _ u]
    simp [List.take_take, List.drop_take]; ring
  rw [← List.map_uncurry_zip_eq_zipWith, List.map_congr_left (g := fun q => overAll [M.cards, units, n, 128, 64, 32] fun j => Reduced.coef.V q.2 0 *
    OnPages.entry.V q.1.1 (j.take 3) * let p := 32 * (64 * j[3]! + j[4]!) + j[5]!
      (Table.asHashed.V Y).pair θ j[0]! (page * (n * j[1]! + j[2]!) + p) * eqAtV (coinsAt x.point 0 page) p) fun q m => ?_]
  · simp only [ArrV.stored, head, show page / 2048 = 128 from rfl, List.cons_append, List.nil_append, overAll, sum_lists, List.sum_map_mul_right]
    iterate 6 refine sum_congr rfl fun _ _ => ?_
    simp only [mem_range] at *
    erw [clip_in _ (by simp [In]; omega), split _ _ _ ‹_› ‹_›, ← a _ ‹_›, ← b _ ‹_›, ← c _ ‹_›]
    rw [mul_assoc, ← List.map_uncurry_zip_eq_zipWith, mul_comm (Hashed.pair ..)]
    exact congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) (by simp [OnPages.entry.V]) (congrArg (Hashed.pair _ _ _) (by simp [digits.V, page]; ring)))
  simp only [G, Function.uncurry, byPlace, same _ (List.of_mem_zip m).1, overAll, sum_mul, mul_sum, sum_comm (s := range page)]
  rw [show range page = range (128 * 64 * 32) from rfl]; simp only [sum_range_mul]; simp [mul_assoc]
theorem goes_mergeBits {terms : List OnBits.V} (ok : T.Ok)
    (fit : ∀ x ∈ terms, Φ.Open x.sums.table.id ∧ x.sums.Fine T ∧ x.lot ∈ T.lots ∧ x.onBit.shape = [x.sums.ks, 128])
    (h : Φ.I P w fun θ => r θ + onBits terms θ) : go (mergeBits.V terms) w fun l w' =>
      l.1.map (·.table) ⊆ terms.map (Table.asHashed.V ·.sums.table) ∧ Φ.I P w' fun θ => r θ + worthAll l.1 (l.2 [·]) θ := by
  refine Deck.moves (r := r) _ rfl (fun x m θ θ' u => ?_) (fun _ _ => ⟨rfl, rfl⟩) (Deck.congr h fun θ => congrArg _ (congrArg _
    (List.map_congr_left fun x m => by simp [Summand.V.value, overAll, fit x m, stacked, OnBits.V.worth]))) fun x w axes h => ?_
  · simp only [OnBits.V.byBit, Sieve.bit, Sieve.bitAt, Sums.V.sieve, u _ (fit x m).1]
  have last q (m : q ∈ terms.zip x.left) : ∀ b < 128, Reduced.eq.V q.2 1 b = eqAtV (coinsAt x.point 0 128) b := by
    have := List.forall₂_zip axes m 1; rw [(fit _ (List.of_mem_zip m).1).2.2.2] at this; exact (this one_lt_two).eq
  refine Walk.map (Walk.mono (Deck.gives (gives_mapM (r := fun q y => y.table = Table.asHashed.V q.1.sums.table ∧
    ∀ θ, y.worth θ (x.left.head!.weights[1]! [·]) = _) fun q m => ?_) h) fun _ _ ⟨e, h⟩ => ⟨(worth_each e).1 ▸ List.forall_mem_map.2
    fun a m => List.mem_map_of_mem (List.of_mem_zip m).1, Deck.congr h fun θ => congrArg _ ((worth_each e).2 θ)⟩)
  obtain ⟨-, fine, lot, shape⟩ := fit _ (List.of_mem_zip m).1
  have head b (u : b ∈ range 128) : x.left.head!.weights[1]! [b] = Reduced.eq.V q.2 1 b := by
    rw [last q m b (mem_range.1 u)]; revert last m; generalize x.left = l; cases terms <;> cases l <;> intro last m
    exacts [(nomatch m), (nomatch m), (nomatch m), last _ (.head _) b (mem_range.1 u)]
  rw [show q.1.sums.table.J2 = 5 by rw [fine.table]]
  refine gives_eqArray.bind fun _ a => gives_eqArray.bind fun _ b => (gives_switched (congrArg (· :: _) cards)).mono fun y ⟨t, _, v⟩ => ⟨t, fun θ => (v ..).trans ?_⟩
  simp only [Reduced.V.owed, Summand.V.under, Summand.V.sizes, shape, stacked, Hashed.weighed, OnBits.V.byBit, onPages]
  simp [overAll, ArrV.stored, mul_sum, sum_mul, sum_comm (s := range 128), sum_range_mul _ 5 32, -List.getElem!_eq_getElem?_getD]
  iterate 2 rw [sum_comm (s := range q.1.sums.ks)]; refine sum_congr rfl fun _ _ => ?_
  iterate 5 refine sum_congr rfl fun _ _ => ?_
  rw [head _ ‹_›]; simp only [mem_range] at *
  erw [clip_in _ (by simp [In]; omega), a.2 _ ‹_›, b.2 _ ‹_›, eqAtV_split (n := 5) _ _ ‹_ < 32›,
    show Chain.Sums.row.V .. = q.1.sums.sieve.row .. by simp [Chain.Sums.row.V, digits.V, Sieve.row, Sums.V.sieve]; rfl,
    pair_sums fine (Sieve.row_lt ok fine.1 lot ‹_› ‹_› ‹_›) ‹_› ‹_›]
  simp [onFirst, onNone]; ring
/-- **G's steps from S' on.** -/
theorem goes_ending {x : Start.V} {Y tables} (pooled : Φ.G.Pooled) (ρ : Φ.ρ = Φ.G.ρ) (ok : x.tiling.Ok) (fine : x.S.Fine x.tiling ∧ S.Fine x.tiling)
    (ruled : List.Forall₂ (Ruled x.S) x.tiling.lots x.terms) (len : Y.length = x.tiling.lots.length) (opens : ∀ t ∈ x.S.table :: S.table :: Y, Φ.Open t.id) :
    let E θ := ∀ lot ∈ x.tiling.lots, S.sieve.Powers θ lot (fun k => 2 ^ (64 * k)) (lot.of (endsIn x.tiling Y θ))
    Φ.Given E → (Φ.I P w fun θ => r θ + onBits (x.terms.map (·.1)) θ + ∑ c ∈ x.tiling.cells, x.beta c * endsIn x.tiling Y θ c + worthAll tables unitG θ) →
    go (ending.V x S Y tables) w fun y w' => (∃ more, more.map (·.table) ⊆ (x.S.table :: S.table :: Y).map Table.asHashed.V ∧
      Ends Φ.G (tables ++ more) y (Walk.s w')) ∧ Φ.I (P ∧ E Φ.θ) w' fun θ => r θ + y.worth θ - y.phi.at [] := by
  intro E given h; simp only [List.forall_mem_cons] at opens
  have fit {S l} (a : List.Forall₂ (Ruled S) x.tiling.lots l) : ∀ y ∈ l.map (·.1), y.sums = S ∧ y.lot ∈ x.tiling.lots ∧ y.onBit.shape = [S.ks, 128] := by
    generalize x.tiling.lots = b at a; clear * - a; induction a <;> grind [Ruled]
  refine Walk.then (goes_powerRules fine.2 opens.2.1 (fun θ θ' u => funext fun c => congrArg List.sum (List.map_congr_left fun q m => ?_)) given h)
    fun l w ⟨a, h⟩ => ?_
  · simp only [pair_congr (u _ (opens.2.2 _ (List.of_mem_zip m).2))]
  have ends θ := spread_ends (θ := θ) (W := endsIn x.tiling Y θ) ruled a len fun q m _ _ _ u _ => by
    rw [Chain.Lot.of, endsIn, along_eq u ((List.map_fst_zip len.ge).symm ▸ show EndToEnd 0 _ from ok) m]
  simp only [List.unzip_eq_map]
  refine Walk.then (goes_mergePlaces (r := fun θ => r θ + worthAll tables unitG θ + onBits (x.terms.map (·.1) ++ l.map (·.1)) θ) cards
    (fun q m => ⟨opens.2.2 _ (List.of_mem_zip m).1, (ends 0).1 q m⟩) (Deck.congr h fun θ => ?_)) fun e w ⟨t, h⟩ => Walk.then (goes_mergeBits
    (r := fun θ => r θ + worthAll (tables ++ e) unitG θ) cards ok (List.forall_mem_append.2 ⟨fun y m => let z := fit ruled y m; z.1.symm ▸
      ⟨opens.1, fine.1, z.2⟩, fun y m => let z := fit a y m; z.1.symm ▸ ⟨opens.2.1, fine.2, z.2⟩⟩) (Deck.congr h fun θ => by simp [worthAll]; ring))
    fun b w ⟨t', h⟩ => Walk.mono (goes_lastOfG pooled ρ h) fun _ _ => .imp_left fun z => ⟨_, ?_, List.append_assoc .. ▸ z⟩
  · rw [(ends θ).2, onValues_eq ok ruled]; simp only [onBits, List.map_append, List.sum_append]; ring
  rw [List.map_append]
  refine List.append_subset.2 ⟨List.Subset.trans t (List.forall_mem_map.2 fun q m => List.mem_map_of_mem (.tail _ (.tail _ (List.of_mem_zip m).1))),
    List.Subset.trans t' (List.forall_mem_map.2 (List.forall_mem_append.2 ⟨fun y m => ?_, fun y m => ?_⟩))⟩
  exacts [(fit ruled y m).1 ▸ .head _, (fit a y m).1 ▸ .tail _ (.head _)]
end Readable.Direct.Thd
