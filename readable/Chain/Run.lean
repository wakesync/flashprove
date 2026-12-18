-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The run is sound. -/
import Chain.RunTwins
import Chain.Switch
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct Stand
open Model (layers)
local notation "𝔽" => Direct.F
def Parts {J : Type} (a : J → ℕ → ZMod ell) (t : ℕ → ZMod ell) : Prop := (∀ j, ∑ k ∈ range 3, a j k * t k = 0) → ∀ j, ∀ k < 3, a j k = 0
theorem luck_bases {J : Type} (a : J → ℕ → ZMod ell) : Pr [3] (fun raw => ¬Parts a (expoOf <| raw 0 ·)) ≤ up (degreeRisk 2) := by
  refine Pr_imp fun no => ?_
  simp only [not_forall] at no; obtain ⟨j, k, lt, no⟩ := no
  refine (Pr_mono fun raw h => ?_).trans ((law_fair_deg (d := 1) (P := ∑ k : Fin 3, .C (a j k) * .X k) (fun k => (0, k.1)) (fun _ _ e => Fin.ext (congrArg (·.2) e))
    (·.2) (by decide) (fun _ => fair_expo) card_unitsZ (fun e => no ?_) ?_).trans (up_mono (by decide +kernel)))
  · simpa [sum_range] using h j
  · simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_X', Finsupp.single_left_inj] using congrArg (MvPolynomial.coeff (.single ⟨k, lt⟩ 1)) e
  · exact MvPolynomial.totalDegree_finsetSum_le fun _ _ => (MvPolynomial.totalDegree_mul ..).trans (by simp)
variable [Setting] [Unclassed] {n : ℕ} {γ γ' γ'' : Ghost} {w w' w'' : All} {r r' r'' : 𝔽} {A A' : Prop}
attribute [local instance] strictWalk Thd.strictWalk
attribute [local irreducible] page Sums.join.V link.V waitingRoot.V newSums.V playRounds.V hashEnds.V switch.V repeatTrees.V
/-- A part of the run: the rider was r and is r'. -/
structure Leg (n γ w r γ' w' r') (A : Prop) : Prop where
  (grows : Ghost.Grows n γ w γ' w') (fine : γ'.Fine w') (rows : γ'.Rowed n w') (le : n ≤ w'.2.s.count) (back : γ'.Holds w' r' → γ.Holds w r ∧ A)
namespace Leg
variable (h : Leg n γ w r γ' w' r' A)
include h
theorem next (k : γ'.Grows n w' γ'' w'') (fine : γ''.Fine w'') (back : γ''.Holds w'' r'' → γ'.Holds w' r' ∧ (A → A')) : Leg n γ w r γ'' w'' r'' A' :=
  ⟨h.grows.trans k, fine, k.rowed h.rows, h.le.trans k.low.count, fun z => (h.back (back z).1).imp_right (back z).2⟩
theorem here : Leg n γ' w' r' γ' w' r' True := ⟨.refl, h.fine, h.rows, h.le, (⟨·, trivial⟩)⟩
theorem state : w'.2.s.Fine := h.fine.low.o.state.1
theorem idle {s} (g : Gains w'.2.s s 0) (a : A → A' := by exact id) : Leg n γ w r γ' (w'.withO w'.2.o s) r' A' :=
  have k := h.fine.gains g r'; h.next (k.later.grows fun _ _ => .inl) k.fine fun z => ⟨by simpa using (k.holds z).1, a⟩
theorem vault {t} {u : Load} (le : n ≤ t.id) (roots : γ'.Roots w' t) (k : (Vault.sound γ' w' (· = t.id)).I (γ'.Holds w' r' ∧ A') w'' u) :
    ∃ γ'' : Ghost, γ''.θ = γ'.θ ∧ γ'.Grows n w' γ'' w'' ∧ Leg n γ w r γ'' w'' (u γ'.θ γ'.μ) (A ∧ A') :=
  let ⟨⟨_, l, f, b, _⟩, _, rows⟩ := k
  have g := l.grows fun i y m => (rows i y m).symm.imp_right fun e => e ▸ ⟨le, l.same.2.2.1 ▸ roots.2.1⟩
  ⟨_, l.same.1, g, h.next g f fun z => ⟨(b z).1, (⟨·, (b z).2⟩)⟩⟩
theorem enter {opens} : (Vault.sound γ' w' opens).I (γ'.Holds w' r') w' fun _ _ => r' := ⟨.start h.fine id, rfl, fun _ _ => .inr⟩
variable {G : Third.V} {s : Floats.V} {d : Descent.V}
theorem inG {β} {v : Thd.GV β} {u : Thd.Load} {u' : β → Thd.Load} {P : β → Prop} {Q : β → Thd.State → Prop} (lin : G.Fine)
    (k : ∀ Φ : Thd.Deck, Φ.θ = γ'.θ ∧ Φ.ρ = G.ρ ∧ Φ.G = G ∧ (∀ i, Φ.Open i) ∧ (∀ E, Φ.Given E) →
    ∀ A w, Φ.I A w u → Thd.go v w fun b w' => Q b w'.2 ∧ Φ.I (A ∧ P b) w' (u' b)) : wp (inG.V v) (G, s, d, w') fun b p =>
    ∃ used t z, let G' := Thd.State.park t { G with used }; p = (G', s, d, w'.withO w'.2.o z) ∧ Gains w'.2.s z 0 ∧ Q b t ∧ G'.Fine ∧
      (G'.worth (G.ρ γ'.θ) + u' b γ'.θ = 0 → G.worth (G.ρ γ'.θ) + u γ'.θ = 0 ∧ P b) :=
  wp_state.2 (wp_lift (wp_lift (wp_fromP (wp_mono (Thd.wp_block h.state lin fun Φ ⟨a, b, c, d, e⟩ => k Φ ⟨a, b, c, by simp [d, e]⟩)
    fun _ _ ⟨a, ⟨_, _, e, q⟩, b⟩ => ⟨_, _, _, by rw [e], a, q, e ▸ b⟩))))
/-- A new table of sums under a root. -/
theorem sums [M : Far] {B β : Type} [AddCommGroup B] (v : ℕ → B) {T ks bits Q} {f : Sums.V → _} {pieces : Option Table.V} {k : _ → TV β}
    (cards : 0 < M.cards) (short : bits ≤ 128)
    (new : ∀ t ∈ pieces.toList, t.coded = [] ∧ n ≤ t.id ∧ t.id < w'.2.s.count ∧ γ'.base ∌ t.id) (next : ∀ (S : Sums.V) γ'' w'', S.Fine T →
      S.ks = ks ∧ S.bits = bits → n ≤ S.table.id → S.sieve.Catches v → (∀ t ∈ S.table :: pieces.toList, γ''.Roots w'' t) → γ'.Grows n w' γ'' w'' →
      Leg n γ w r γ'' w'' r' A → wp (k S) (G.with pieces.toList, s, d, w'') Q) : wp (newSums.V T ks bits) w'.2.s fun S z =>
      wp (V.ghost (f S)) z fun _ z => wp (waitingRoot.V [S.table] pieces.toList >>= fun _ => k S) (G, s, d, w'.withO w'.2.o z) Q := by
  refine wp_mono (wp_newSums v cards short h.state) fun S z ⟨g, fine, size, new', net⟩ => wp_ghost ?_
  have a := h.here.idle g
  refine wp_then (wp_waitingRoot (r := r') a.fine a.rows ?_ (List.forall_mem_cons.2 ⟨⟨fine.plain.1, h.le.trans new'.1, new'.2, h.fine.base.lacks new'.1⟩,
    fun t m => let ⟨p, q, u, y⟩ := new t m; ⟨p, q, u.trans_le a.grows.low.count, y⟩⟩)) ?_
  · cases pieces <;> simp at new ⊢; omega
  rintro _ _ ⟨_, _, rfl, k, f, roots, -, back⟩
  exact next _ _ _ fine size (h.le.trans new'.1) (net strictly) roots (a.grows.trans k) ((h.idle g).next k f (⟨back ·, id⟩))
end Leg
theorem bits_of {t} (h : γ.Roots w t) (l) : Bit (γ.θ t.id l) := h.2.2.2 ▸ under_bit ..
variable [M : Far] {G : Third.V} {s : Floats.V} {d : Descent.V} {T : Tiling} {rs : List Region.V} {x : OnCells.V} {y : Start.V} {P : Pairs}
  (f : Framed) (cards : cardCount = M.cards)
include f cards
section
variable (sane : Sane) (h : Leg n γ w r γ' w' r' A)
include sane h
theorem wp_starting (old : ∀ θ, (∀ i < n, θ i = γ'.θ i) → pairsIn rs θ = P) (tiles : T.Tiles) (cells : x.Fine w'.2.s)
    (lin : G.Fine ∧ ∀ ρ, G.worth ρ = 0) (pool : let t := G.poolTable; t.coded = [] ∧ n ≤ t.id ∧ t.id < w'.2.s.count ∧ γ'.base ∌ t.id) :
    wp (starting.V T rs x) (G, s, d, w') fun y p => ∃ γ'' w'' G', p = (G', s, d, w'') ∧ (y.tiling = T ∧ y.regions = rs) ∧ y.Fine ∧ G.Like G' ∧ G'.Fine ∧
      (∀ t ∈ [y.S.table, G.poolTable], γ''.Roots w'' t) ∧ n ≤ y.S.table.id ∧ Leg n γ w r γ'' w'' r' (A ∧
        (G'.worth (G.ρ γ''.θ) + y.onBits γ''.θ + P.states T (y.logs #[]) 0 y.beta = 0 → x.Right T P γ'.μ ∧ P.Tabled)) := by
  unfold starting.V; wp_step
  refine wp_mono (h.sums (pieces := some _) (P.wrong T x.limbs x.onRows (x.U.at γ'.μ 1 [·])) (f.cards ▸ by decide) (by decide) (by simpa using pool)
    fun S γ₁ w₁ fine size le net roots k h => ?_) fun _ _ u => by wp_step; exact wp_mono u fun _ _ u => wp_bind (wp_get u)
  have U := k.low.keeps _ cells.U.2.2.2; have is := old _ fun i m => k.old i (.inl m)
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (go_join (Φ := .sound _ _ (· = S.table.id)) (v := fun _ μ => (x.U.at μ 1 [·])) cards tiles.ok fine Vault.batches_sound rfl trivial h.enter)
    fun _ _ v => wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (Vault.claim U.1 (by simp only [cells.U.1, id]; linear_sum) v.2) fun _ w₂ v => ?_))))))))
  obtain ⟨γ₂, e, k₂, h⟩ := h.vault le (roots _ (.head _)) v
  wp_steps
  refine wp_exponents (Parts fun (j : {q : Lot × Spot // q.1 ∈ T.lots ∧ q.2.1 < M.cards ∧ q.2.2.1 < units ∧ q.2.2.2.1 < q.1.pages ∧
    q.2.2.2.2 < 160}) => P.gap T S.sieve γ₁.θ x.limbs j.1.1 j.1.2.1 j.1.2.2.1 j.1.2.2.2.1 j.1.2.2.2.2) (fun _ => luck_bases _) fun bases t _ logs luck => ?_
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_fromP (wp_newWork ?_)))))
  replace h := h.idle ((Gains.refl h.state).to_at (some G.work) false)
  refine wp_then (h.inG (u := 0) (Q := fun l _ => List.Forall₂ (Thd.Ruled S) T.lots l) lin.1 fun Φ ⟨a, _, _, b, c⟩ _ _ u => (a ▸ Thd.goes_powerRules
    (bases := some (.of bases)) (W := fun θ => (pairsIn rs θ).state T (logsBy x.limbs bases 0) 0) fine (b _) (fun _ _ e => by rw [funext fun i => e i (b _)]) (c _) u :)) ?_
  rintro l _ ⟨_, _, _, rfl, g, ruled, lin', back⟩
  refine wp_pure ⟨_, _, _, rfl, ⟨rfl, rfl⟩, ⟨tiles, fine, ruled, cells.limbs⟩, ⟨rfl, rfl⟩, lin', fun t m => k₂.roots (roots t m), le,
    h.idle g (.imp_right fun sums z => ?_)⟩
  rw [e, is, Thd.onValues_eq tiles.ok ruled] at back
  refine Pairs.starts_sound (L := logsBy x.limbs bases 0) tiles.ok (tiles.covers f) sane (bits_of (roots _ (.head _))) size cells.limbs net
    (by simpa only [SecretV.at, Vault.sound, U.2] using sums) (fun a q m _ _ _ _ _ _ _ _ => luck strictly (fun j => ?_) ⟨(q, _, _, _, _), m, ‹_›, ‹_›, ‹_›, ‹_›⟩)
    (back (by rw [Pi.zero_apply, zero_add, ← add_assoc, ← e]; exact z)).2
  exact (sum_congr rfl fun k m => by rw [← logs k (mem_range.1 m)]; rfl).trans (a _ j.2.1 _ j.2.2.1 _ j.2.2.2.1 _ j.2.2.2.2.1 _ j.2.2.2.2.2)
variable (old : ∀ θ, (∀ i < n, θ i = γ'.θ i) → ∀ q ∈ y.regions, q.bits θ = q.bits γ'.θ) (fine : y.Fine) (len : y.regions.length = layers)
include old fine len
theorem wp_sumEnds {B : Type} [AddCommGroup B] (v : ℕ → B) {t} : wp (sumEnds.V y t) (G, s, d, w') fun z p => ∃ γ'' w'', p = (G.with [], s, d, w'') ∧
    z.1.Fine y.tiling ∧ (z.1.ks = 2 ∧ z.1.bits = 120) ∧ n ≤ z.1.table.id ∧ z.1.sieve.Catches v ∧ γ''.Roots w'' z.1.table ∧ γ'.Grows n w' γ'' w'' ∧
    Leg n γ w r γ'' w'' (r' + joining z.2 y.regions.zipIdx γ'.θ) (A ∧ ∀ x ∈ y.tiling.lots, x.All fun card unit page item => ∀ k < 2,
      z.1.sieve.value γ''.θ x card unit k page item = ∑ p ∈ z.1.sieve.takes item, (pairsIn y.regions γ'.θ).linked y.tiling card unit k (x.first + page) p t) := by
  unfold sumEnds.V coinsByCard.V coinArray.V; wp_step
  refine wp_mono (h.sums (pieces := none) v (f.cards ▸ by decide) (by decide) nofun fun S γ₁ w₁ fine' size le net roots k h => ?_)
    fun _ _ u => by wp_step; exact u
  have bits := old _ fun i m => k.old i (.inl m); have ok := fine.tiles.ok
  let δ card unit k page item := along (y.tiling.lots.map (·, ())) (fun q i => S.sieve.value γ₁.θ q.1 card unit k i item) page -
    ∑ p ∈ S.sieve.takes item, (pairsIn y.regions γ'.θ).linked y.tiling card unit k page p t
  wp_step
  refine wp_batch 0 (fun (j : Fin 160 × Fin y.tiling.pages × Fin 2 × Fin units) i => δ i j.2.2.2 j.2.2.1 j.2.1 j.1) fun a _ _ _ la => ?_; wp_step
  refine wp_batch 0 (fun (j : Fin 160 × Fin y.tiling.pages × Fin 2) i => ∑ c ∈ range [cardCount].prod, a c * δ c i j.2.2 j.2.1 j.1) fun b _ _ _ lb => ?_; wp_step
  refine wp_batch 0 (fun (j : Fin 160 × Fin y.tiling.pages) i => ∑ u ∈ range units, b u * ∑ c ∈ range [cardCount].prod, a c * δ c u i j.2 j.1) fun c _ _ _ lc => ?_; wp_step
  refine wp_batch 0 (fun (j : Fin 160) i => ∑ k ∈ range 2, c k * ∑ u ∈ range units, b u * ∑ c ∈ range [cardCount].prod, a c * δ c u k i j) fun e u o _ le' => ?_
  have i := h.here.idle ((Gains.refl h.state).to_at u o); replace h := h.idle ((Gains.refl h.state).to_at u o)
  refine wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (go_join (Φ := .sound _ _ (· = S.table.id)) (v := fun θ _ => OnEnds.V.byPlace ⟨_, c, e, 0, t⟩ y.tiling (pairsIn y.regions θ))
    cards ok fine' Vault.batches_sound rfl trivial h.enter) fun _ _ v => wp_bind (wp_lift (wp_lift (wp_lift (wp_mono ((OnlyAt.under (id := ⊥)).wp
      (go_link (r := fun _ => r') (Ground.floor (lucky := False) nofun) moves_ground f fine.tiles.fine fine.tiles.length.ge
      (v.2.1.mono id (congrArg _ (ends_term ..))))) fun z w₂ ⟨p, q⟩ => ?_))))))))
  obtain ⟨γ₂, same, k₂, h⟩ := h.vault (u := fun θ _ => _) le (roots _ (.head _)) ⟨p, q.2.1.trans v.2.2.1, fun i y m => v.2.2.2 i y ((q.2.2 i y m).resolve_left id)⟩
  rw [List.map_congr_left bits, ← joining_sum len] at h
  refine wp_pure ⟨_, _, rfl, fine', size, le, net, k₂.roots (roots _ (.head _)), (k.trans i.grows).trans k₂, { h with
    back z := (h.back z).imp_right (.imp_right fun sums x m card a₁ unit a₂ page a₃ item a₄ k a₅ => ?_) }⟩
  have at' {F : _ → ℕ → 𝔽} {x i} (m : x ∈ y.tiling.lots) (lt : i < x.pages) : along (y.tiling.lots.map (·, ())) F (x.first + i) = F (x, ()) i :=
    along_eq (q := (x, ())) lt (by simpa [Function.comp_def, Tiling.Ok] using ok) (List.mem_map_of_mem m)
  simp only [Pi.zero_apply, zero_add, true_and] at la lb lc le'
  have := la (fun j => lb (fun j => lc (fun j => le' (fun j => ?_) j.1 _ j.2.2) (j.1, j.2.1) _ j.2.2.2) (j.1, j.2.1, j.2.2.1) _ j.2.2.2.2)
    (⟨_, a₄⟩, ⟨x.first + page, by have := (ok.apart.1 _ m).2; unfold Tiling.pages; omega⟩, ⟨_, a₅⟩, ⟨_, a₂⟩) card (by simpa [cards])
  · rw [same, ← sub_eq_zero.1 this, at' m a₃]
  have := sums j j.2
  simp only [Vault.sound, OnEnds.V.byPlace, pairsIn_congr bits, show ∀ i, (Coin.shaped.V a [cardCount]) [i] = a i by simp [Coin.shaped.V, digits.V],
    show S.sieve.ks = 2 from size.1] at this
  trans y.tiling.rows 2 fun card u k i => a card * b u * c k * e i * δ card u k i j
  · simp only [Tiling.rows, mul_sum, List.prod_singleton, cards, sum_comm (s := range y.tiling.pages), sum_comm (s := range 2) (t := range units),
      sum_comm (s := range 2) (t := range M.cards), sum_comm (s := range units) (t := range M.cards)]
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    ring
  simp only [δ, mul_sub, mul_sum, Tiling.rows, sum_sub_distrib, sum_comm (s := S.sieve.takes j)] at this ⊢
  rw [this, sub_eq_zero]; refine (ok.rows ..).trans (congrArg _ (List.map_congr_left fun x m => ?_))
  iterate 3 refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ a => congrArg _ (at' m (mem_range.1 a))
theorem wp_runFrom (lin : G.Fine) (pooled : G.Pooled) (roots : ∀ t ∈ [y.S.table, G.poolTable], γ'.Roots w' t) (le : n ≤ y.S.table.id) :
    let P := pairsIn y.regions γ'.θ; wp (runFrom.V y) (G, s, d, w') fun z p => ∃ γ'' w'' G', p = (G', s, d, w'') ∧ z.2.1.Fine w''.2.s ∧
    (∀ t ∈ z.1, γ''.Roots w'' t ∧ t.Plain ∧ t.hashed ∧ n ≤ t.id) ∧ Leg n γ w r γ'' w'' (r' + joining z.2.2 y.regions.zipIdx γ'.θ) (A ∧
      (z.2.1.Holds γ''.μ → P.Tame → P.Even → G.worth (G.ρ γ'.θ) + y.onBits γ'.θ + P.states y.tiling (y.logs #[]) 0 y.beta = 0)) := by
  intro P; have cov := fine.tiles.covers f; have ok := fine.tiles.ok
  unfold runFrom.V openTrees.V
  wp_use wp_playRounds sane P y.tiling (G.worth (G.ρ γ'.θ) + y.onBits γ'.θ) y.beta
  rintro ⟨e, trees⟩ _ ⟨⟨u, o, rfl⟩, tf, ys, drawn, played, good, rounds'⟩
  wp_step; refine (played.stacked.all played.words).wp fun t halved => ?_
  have a := h.here.idle ((Gains.refl h.state).to_at u o)
  refine wp_bind (wp_bind (wp_lift (wp_lift (wp_lift (wp_mono (wp_repeatTrees (r := r') a.fine a.rows a.le good) ?_)))))
  rintro own w₁ ⟨γ₁, k, f₁, -, laid, pieces, -, back⟩
  replace a := a.next k f₁ fun z => ⟨(back z).1, fun _ => (back z).2⟩
  obtain ⟨⟨many, each⟩, added⟩ := played.added cards laid
  refine wp_modifyGet (wp_then (a.inG (P := ⊤) (Q := Among _) lin fun Φ ⟨_, _, _, b, _⟩ _ _ u => Thd.goes_sumAll
    (r := fun _ => y.onBits γ'.θ + P.states y.tiling e.logs rounds y.beta) f cards.symm sane played.tabular
    (played.stacked.1.1 ▸ fine.limbs) many (fun l m => ⟨(each l m).1, fun _ _ => b _⟩) (Φ.mono u fun _ z => And.intro z trivial)) ?_)
  rintro tables _ ⟨_, _, _, rfl, g, among, lin₂, back₂⟩
  replace a := a.idle g
  refine wp_then (wp_hashEnds (r := r') a.fine a.rows a.le) ?_
  rintro Y _ ⟨γ₂, w₂, _, rfl, k₂, f₂, has, ends, back⟩
  replace a := a.next k₂ f₂ (⟨back ·, id⟩)
  have same := old _ fun i m => a.grows.old i (.inl m)
  refine wp_then (wp_sumEnds f cards sane a (fun θ e q m => (old θ (fun i u => (e i u).trans (a.grows.old i (.inl u))) q m).trans (same q m).symm) fine len
    (y.tiling.faults (endsIn y.tiling Y γ₂.θ) (P.logAt y.tiling e.logs rounds))) ?_
  rintro ⟨S, z⟩ _ ⟨γ₃, w₃, rfl, fine', size, le', net, root, k₃, a⟩
  have all : ∀ t ∈ G.poolTable :: y.S.table :: S.table :: Y, γ₃.Roots w₃ t := by
    simpa [root, a.grows.roots (roots _ (.head _)), a.grows.roots (roots _ (.tail _ (.head _)))] using fun t m => k₃.roots (ends t m)
  have under z (m : z ∈ tables) : ∃ t, γ₁.Roots w₁ t ∧ Table.asHashed.V t = z.table :=
    let ⟨t, u, v⟩ := (among z m).2; let ⟨l, p, q⟩ := List.mem_flatten.1 u; ⟨t, pieces t ((each l p).2 q), v.symm⟩
  refine wp_then (a.inG (Q := Over _ tables _) lin₂ fun Φ ⟨p, q, u, b, c⟩ _ _ v => (p ▸ u ▸ Thd.goes_ending (r := 0) cards.symm (by rwa [u]) (by rwa [u]) ok
    ⟨fine.S, fine'⟩ fine.ruled has.length_eq.symm (fun _ _ => b _) (c _) v :)) ?_
  rintro last _ ⟨_, _, _, rfl, g, ⟨more, sub, ended⟩, -, back₃⟩
  replace a := a.idle g
  refine wp_bind (wp_get (wp_bind (wp_lift (wp_lift (wp_lift (wp_mono
    (wp_switch (n := n) (r := r' + joining z y.regions.zipIdx γ'.θ) a.fine ended.few fun t m => ?_) ?_))))))
  · obtain rfl | m := List.mem_cons.1 (ended.tables m); · exact ⟨_, all _ (.head _), rfl⟩
    rw [List.map_append, List.mem_append] at m
    exact m.elim (fun m => let ⟨z, u, e⟩ := List.mem_map.1 m; e ▸ (under z u).imp fun _ => .imp_left (k₂.trans k₃).roots)
      fun m => (List.mem_map.1 (sub m)).imp fun _ => .imp_left fun m => all _ (.tail _ m)
  rintro _ _ ⟨γ₄, step, k₄, -, done⟩
  rw [joining_sum len, List.map_congr_left same, ← joining_sum len, pairsIn_congr same] at a
  refine wp_pure ⟨_, _, _, rfl, done, by simpa using ⟨⟨k₄.roots (all _ (by simp)), fine.S.plain.2.1, fine.S.plain.2.2, le⟩, k₄.roots root,
    fine'.plain.2.1, fine'.plain.2.2, le'⟩, h.next (a.grows.trans k₄) step.fine fun z => ?_⟩
  obtain ⟨z, zero⟩ := step.holds z; obtain ⟨z, repeats, sums⟩ := a.back z
  refine ⟨z, fun p => ⟨p, fun q tame even => rounds' (tame.keyed cov) ?_⟩⟩
  obtain ⟨b₃, pow⟩ := back₃ (by rw [ended.worth, zero q]; simp)
  rw [← endsIn_congr fun t m => k₃.old _ (.inr (ends t m).2.1)] at net
  have Y' := Pairs.ends_sound ok cov sane (bits_of root) size halved tame net (fun x m _ a _ b _ c _ d k u =>
    (sums x m _ a _ b _ c _ d k u).trans (sum_congr rfl fun _ _ => linked_eq f even fine.tiles.fine a b)) pow
  have pool := (roots _ (.tail _ (.head _))).2.1
  rw [sum_congr rfl fun c m => by rw [Y' c m], show Thd.onBits _ _ = _ from fine.onBits_congr (a.grows.old _ (.inr (roots _ (.head _)).2.1)),
    worthAll_congr (θ := γ₁.θ) fun z m => let ⟨t, u, v⟩ := under z m; v ▸ (k₂.trans k₃).old _ (.inr u.2.1),
    Third.V.Like.ρ (G := G) (by exact ⟨rfl, rfl⟩) (a.grows.old _ (.inr pool))] at b₃
  rw [Third.V.Like.ρ (G := G) (by exact ⟨rfl, rfl⟩) (k.old _ (.inr pool)), added _ _ _ _ repeats fun _ _ _ _ _ _ => rfl] at back₂
  rw [Pi.zero_apply, zero_add] at b₃; rw [add_assoc, add_assoc, ← add_assoc (y.onBits _)]; exact (back₂ b₃).1
end
/-- **The run.** -/
theorem wp_run (tiles : T.Tiles) (fine : γ.Fine w) (between : Between γ w) (len : rs.length = layers) (cells : x.Fine w.2.s)
    (old : ∀ θ, (∀ i, i ≺ γ.base → θ i = γ.θ i) → ∀ q ∈ rs, q.bits θ = q.bits γ.θ) {r} : let P := pairsIn rs γ.θ
    wp (run.V T rs x) (s, d, w) fun z p => ∃ γ', (p.1 = s ∧ p.2.1 = d) ∧ γ.Grows w.2.s.count w γ' p.2.2 ∧ γ'.Fine p.2.2 ∧ z.2.1.Fine p.2.2.2.s ∧
      (∀ t ∈ z.1, γ'.Roots p.2.2 t ∧ t.Plain ∧ t.hashed ∧ w.2.s.count ≤ t.id) ∧ (γ'.Holds p.2.2 (r + joining z.2.2 rs.zipIdx γ.θ) →
        z.2.1.Holds γ'.μ → P.Tame → P.Even → γ.Holds w r ∧ x.Right T P γ.μ ∧ P.Tabled) := by
  replace old θ (e : ∀ i < w.2.s.count, θ i = γ.θ i) := old θ fun i m => e i (fine.base i m)
  have h : Leg _ γ w r γ w r True := ⟨.refl, fine, between.rowed le_rfl, le_rfl, (⟨·, trivial⟩)⟩
  unfold run.V; wp_steps
  have sane : Sane := ⟨by have := f.g; omega, of_decide_eq_true ‹_›⟩
  refine wp_mono (wp_beginThird h.state) fun G _ new => wp_run' (wp_then (wp_starting f cards sane (h.idle new.gains) (fun θ e => pairsIn_congr (old θ e))
    tiles ⟨cells.U.imp_right (.imp_right (.imp_right (new.gains.keeps _))), cells.limbs⟩ new.fine
    ⟨let ⟨_, _, e, _⟩ := new.pooled; e ▸ rfl, new.id.1, new.id.2, fine.base.lacks new.id.1⟩) ?_)
  rintro y _ ⟨γ₁, _, G', rfl, ⟨rfl, rfl⟩, good, like, lin, roots, le, a⟩
  have same := old _ fun i m => a.grows.old i (.inl m)
  refine wp_mono (wp_runFrom f cards sane a (fun θ e q m => (old θ (fun i u => (e i u).trans (a.grows.old i (.inl u))) q m).trans (same q m).symm) good len lin
    (by simpa only [Third.V.Pooled, like.1, like.2] using new.pooled) (like.1 ▸ roots) le) ?_
  rintro z _ ⟨_, _, _, rfl, p, q, b⟩
  rw [joining_sum len, List.map_congr_left same, ← joining_sum len, pairsIn_congr same, like.ρ rfl] at b
  exact ⟨_, ⟨rfl, rfl⟩, b.grows, b.fine, p, q, fun z e t v => let ⟨u, ⟨_, k⟩, j⟩ := b.back z; ⟨u, k (j e t v)⟩⟩
end Readable.Chain
