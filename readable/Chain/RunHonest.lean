-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The run, for the honest prover. -/
import Chain.RunTwins
import Chain.PlayHonest
import Chain.SwitchHonest
import Third.HonestMove
import Floats.Retouch
import Floats.HonestResting
set_option linter.unusedSectionVars false
noncomputable section
attribute [-instance] Readable.Direct.decoded
namespace Readable.Chain
open KL hiding State Ghost Mind Hid
open Finset Direct
open Model (layers)
local notation "𝔽" => Direct.F
variable [Setting] [Unclassed] {n : ℕ} {A : Aim} {a b c : Spot'} {g g' g'' : Aside} {r r' : Hid → 𝔽} {G : Third.V} {s : Floats.V} {d : Descent.V}
theorem follows_went {L L' K} {o : Oracles.V} {s} (a : Thd.Follows L L' K) (h : o.Sure s L) (calm : L'.Calm) (some : ∃ h, L'.path h) :
    Went o s { L with own := L'.own } o s L' 0 0 := by
  have g := grown_of h a.le calm some a.rest.1 fun _ _ => by rw [a.get]
  have old b k i (m : L'.barred (maskCell b k i)) := (a.barred _ m).resolve_right fun ⟨_, _, e⟩ => by simp [longCell, maskCell] at e; omega
  refine went_ledger ⟨g.still h (by rw [a.get]) (by rw [a.get]) fun b k i m => .inl (old b k i m), ?_,
    frame_still (by rw [a.get]) fun _ _ _ _ _ _ => old _ _ _⟩
  exact Ledger.Grown.after { g with le := { a.le with same x y e := { a.le.same x y e with } } } (fun _ _ => by rw [a.get]) rfl
theorem _root_.Readable.Direct.Thd.Deck.goes [Thd.Walk] [Judge] (Φ : Thd.Deck) {β} {v : Thd.GV β} {w P} {Q : β → _ → Prop} {u : β → Thd.Load}
    (h : Thd.go v w fun y w => Q y w ∧ Φ.I P w (u y)) : Thd.go v w fun y w => Q y w ∧ Φ.I True w (u y) :=
  Thd.Walk.mono h fun _ _ => .imp_right (Φ.mono · fun _ _ => trivial)
attribute [local irreducible] page Sums.join.V link.V waitingRoot.V newSums.V playRounds.V hashEnds.V switch.V repeatTrees.V
/-- A state of the run, in which G's claim has the rider u. -/
structure Trek (n) (b : Spot') (g r) (G : Third.V) (u : Thd.Load) : Prop where
  (stands : b.Stands g r) (rows : b.w.1.Open (· < b.s.count)) (le : n ≤ b.s.count) (spent : b.L.SpentUnder b.s.count)
  (lin : G.Fine) (stocked : G.Stocked b.L) (pool : G.poolTable.id < b.s.count ∧ G.masks ≤ 2 ^ 18) (masks : ∀ h, G.ρ (b.θ h) = G.pairs h)
  claim : ∀ h, b.L.good h → G.worth (G.pairs h) + u (b.θ h) = 0
namespace Trek
variable {u u' : Thd.Load} (h : Trek n b g r G u)
include h
theorem next {g₁ g₂ pieces} (on : b.On g₁ c g₂) (k : b.Grows n g c g') (st : c.Stands g' r') (e : ∀ z, c.L.good z → u' (c.θ z) = u (b.θ z)) :
    Trek n c g' r' { G with pieces } u' := ⟨st, fun i y m => (k.rows i y m).elim (h.rows i y · |>.trans_le k.count) (st.1.base i ·.2),
  h.le.trans k.count, h.spent.mono on.own k.count, h.lin, ⟨h.stocked.1, on.own ▸ h.stocked.2⟩, h.pool.imp_left (·.trans_le k.count),
  fun z => (Third.V.Like.ρ ⟨rfl, rfl⟩ (on.tables _ h.pool.1 z)).trans (h.masks z), fun z p => e z p ▸ h.claim z (k.grown.le.good z p)⟩
theorem went {o s L} (w : Went b.o b.s b.L o s L 0 0) : let c := b.below o s L; b.Grows n g c g ∧ c.θ = b.θ ∧ Trek n c g r G u :=
  have ⟨on, st⟩ := h.stands.went (r' := r) w (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl
  have k := on.grows h.stands.1 h.le .refl rfl fun _ _ => .inl
  have e := congrArg (fun t h i => t i h) (w.after.registers "table" (by decide)); ⟨k, e, h.next on k st fun z _ => congrArg u (congrFun e z)⟩
theorem idle {s} (w : Gains b.s s 0) : let c := b.below b.o s b.L; b.Grows n g c g ∧ Trek n c g r G u :=
  (h.went (went_gains h.stands.1.sure w)).imp_right (·.2)
theorem enter : Borne b (fun z D μ => b.owing g z D μ + r z) (b.w, b.L) 0 := .start h.stands.1.toBase (by simpa using h.stands.2)
theorem leave {w id} {R : Direct.Rider} (k : Direct.Firm b False (fun z D μ => b.owing g z D μ + r z) [] w R) (only : b.w.But (· = id) w.1) (le : n ≤ id)
    (own : id ≺ g.base) : ∃ ν, let c : Spot' := ⟨w.1, w.2, ν⟩; b.Grows n g c g ∧ c.θ = b.θ ∧ Trek n c g (fun z => r z + R (b.θ z)) G u := by
  obtain ⟨ν, p, base, claim, -⟩ := k; obtain ⟨st, on, same, e⟩ := h.stands.1.past p base
  have k := on.grows h.stands.1 h.le same only.1 fun i y m => (only.2.2 i y m).symm.imp_right (by rintro rfl; exact ⟨le, own⟩)
  exact ⟨ν, k, p.tables, h.next on k ⟨st, by simpa only [e, add_assoc] using claim⟩ fun z _ => congrArg u (congrFun p.tables z)⟩
theorem inG {β} {v : Thd.GV β} {u' : β → Thd.Load} {Q : β → Thd.State → Prop} (k : letI := Thd.honestWalk A; letI := A.judge; ∀ Φ : Thd.Deck, Φ.ρ = G.ρ ∧ Φ.G = G ∧
    (∀ i, b.L.Leafy (b.θ · i) → Φ.Open i) ∧ (∀ E, (∀ z, b.L.good z → E (b.θ z)) → Φ.Given E) → ∀ w, Φ.I True w u →
      Thd.go v w fun y w' => Q y (Thd.Walk.s w') ∧ Φ.I True w' (u' y)) : hp A (inG.V v) (G, s, d, b.w) b.L fun y p L => ∃ used t z,
    let G' := Thd.State.park t { G with used }; let c := b.below b.o z L
    p = (G', s, d, c.w) ∧ Q y t ∧ b.Grows n g c g ∧ c.θ = b.θ ∧ Trek n c g r G' (u' y) := by
  let _ := A.judge; have sure := h.stands.1.sure
  refine hp_state.2 ?_; unfold inG.V; hp_step
  rw [← bind_pure (Thd.runG.V v G)]
  refine hp_then (Thd.hp_block (fun z _ => h.masks z) (fineP sure) h.lin sure.calm h.stocked (fun z p => h.masks z ▸ h.claim z p)
    fun Φ ⟨p, q, o, e⟩ => k Φ ⟨p, q, fun i l => o i l.plainly, e⟩) ?_
  rintro ⟨y, _⟩ z L ⟨gains, ⟨used, t, rfl, q⟩, lin, leads, claim⟩
  refine hp_some fun x path => hp_pure ⟨used, t, z, rfl, q, ?_⟩
  have w := follows_went leads.follows sure leads.calm ⟨x, path⟩
  obtain ⟨on, e, st, -⟩ := h.stands.late (n := b.w.2.d.terms) (w.trans (went_gains w.sure gains))
  refine ⟨⟨grown_of sure leads.follows.le leads.calm ⟨x, path⟩ leads.follows.rest.1 fun _ _ => by rw [leads.follows.get], fun _ _ _ p => on.since _ _ _ { p with },
    on.count, on.fixed, fun _ _ _ => by rw [e], .refl, rfl, by simp, fun _ => .refl, fun _ _ => .inl⟩, e, st, fun i y m => (h.rows i y m).trans_le on.count,
    h.le.trans on.count, fun j m => ?_, lin, leads.pool, h.pool.imp_left (·.trans_le on.count), e ▸ h.masks, fun x p => e ▸ h.masks x ▸ claim x p⟩
  refine ((leads.follows.spent j m).elim (h.spent j) fun m => ?_).trans_le (Nat.mul_le_mul_left _ on.count)
  have := h.pool; have : j < lateKey G.poolTable.id 0 + G.masks := (mem_Ico.1 m).2; unfold lateKey at this; omega
/-- A new table of sums under a root. -/
theorem sums [M : Far] {T ks bits} {pieces : List Table.V} {v : Tabs 𝔽 → _} {K : _ → _ → _ → Prop} (cards : cardCount = M.cards) (pos : 0 < M.cards) (short : bits ≤ 128)
    (leafy : b.L.Leafy (v <| b.θ ·)) (new : ∀ t ∈ pieces, t.coded = [] ∧ n ≤ t.id ∧ b.Right t) (old : ∀ θ z, (∀ i < b.s.count, θ i = b.θ z i) → u θ = u (b.θ z))
    (next : ∀ (S : Sums.V) c g', S.Fine T → S.ks = ks ∧ S.bits = bits → n ≤ S.table.id → (∀ z, c.θ z S.table.id = S.sieve.counts T (v (b.θ z))) →
      (∀ t ∈ S.table :: pieces, c.Roots g' t) → b.Grows n g c g' → Trek n c g' r (G.with pieces) u → K S (G.with pieces, s, d, c.w) c.L) :
    hp A (newSums.V T ks bits) b.s b.L fun S z L => hp A (waitingRoot.V [S.table] pieces) (G, s, d, (b.below b.o z L).w)
      (L.think (·.sieved S fun θ => S.sieve.counts T (v θ))) fun _ => K S := by
  let _ := A.judge
  refine hp_of (wp_newSums (0 : ℕ → ℤ) pos short (fineP h.stands.1.sure)) fun S z ⟨gains, fine, size, id, _⟩ => ?_
  let F (m : Mind) := m.sieved S fun θ => S.sieve.counts T (v θ)
  have e : (F b.L.mind).get "table" = Function.update (b.L.mind.get "table") S.table.id _ := Mind.get_set ..
  have is x : (b.L.think F).tables x S.table.id = S.sieve.counts T (v (b.θ x)) := congrFun ((congrFun e _).trans (Function.update_self ..)) x
  obtain ⟨on, st⟩ := h.stands.newTables (f := F) gains (fun _ m => Mind.get_set_ne (by simp_all)) (fun i m => e ▸ Function.update_of_ne (by omega) ..)
    (fun x y p => funext fun i => by
      simp only [Mind.tabs, e, Function.update_apply]; split
      exacts [congrArg _ (leafy.settled x y p), congrFun (h.stands.1.tables x y p) i]) h.rows
  refine hp_mono (hp_waitingRoot st (h.le.trans on.count) (List.forall_mem_cons.2 ⟨⟨fine.plain.1, h.le.trans id.1, fine.plain.2.1, id.2, fun x _ => ?_⟩,
    fun t m => (new t m).imp_right (.imp_right (·.on on))⟩)) ?_
  · have rows : S.table.J2 = 5 ∧ Table.rows.V S.table = 128 := by rw [fine.table]; exact ⟨rfl, show roundUp 128 4 = 128 by decide⟩
    simp only [Table.V.Clean, Table.V.Columns, Slab.entry, Slab.shape, Table.V.slab, rows, Spot'.θ, cards]; erw [is]
    refine ⟨clip_clip .., fun _ _ _ _ _ _ _ _ _ _ => ⟨fun _ _ => Sieve.fill_bit .., ?_⟩⟩
    rw [fine.table]; constructor <;> simp; omega
  rintro _ _ L ⟨_, _, rfl, on', -, k, st', -, roots⟩
  replace k := (on.grows h.stands.1 h.le .refl rfl fun _ _ => .inl).trans k
  exact next S _ _ fine size (h.le.trans id.1) (fun x => (on'.tables _ id.2 x).trans (is x)) roots k
    (h.next (on.trans on') k st' fun x _ => old _ _ ((on.trans on').tables · · x))
end Trek
variable [M : Far] {T : Tiling} {rs : List Region.V} {x : OnCells.V} {y : Start.V}
theorem sums_congr {S : Sieve} {θ w v v'} (h : S.Sums T θ w v) (e : ∀ p < page, v' p = v p) : S.Sums T θ w v' :=
  fun i m => (sum_congr rfl fun p a => e p (takes_lt a)).trans (h i m)
/-- The regions read old tables, which read only the witness, and the pairs are in order. -/
def Sees (n : ℕ) (b : Spot') (rs : List Region.V) : Prop := (∃ held : List ℕ, (∀ θ θ', (∀ i ∈ held, θ i = θ' i) → ∀ q ∈ rs, q.bits θ = q.bits θ') ∧
  ∀ i ∈ held, i < n ∧ b.L.Leafy (b.θ · i)) ∧ ∀ z, b.L.path z → let P := pairsIn rs (b.θ z); P.Tame ∧ P.Even ∧ P.Tabled
namespace Sees
variable (h : Sees n b rs)
include h
theorem bits {θ θ'} (e : ∀ i < n, b.L.Leafy (b.θ · i) → θ i = θ' i) : ∀ q ∈ rs, q.bits θ = q.bits θ' :=
  let ⟨_, p, q⟩ := h.1; p _ _ fun i m => e i (q i m).1 (q i m).2
theorem leafy : b.L.Leafy (pairsIn rs <| b.θ ·) := fun z z' p q e => pairsIn_congr (h.bits fun _ _ l => l z z' p q e)
theorem alike {z z'} (p : b.L.path z) (q : b.L.path z') (e : z.leaves = z'.leaves) : pairsIn rs (b.θ z) = pairsIn rs (b.θ z') := h.leafy z z' p q e
theorem same (k : b.Grows n g c g') (z) : pairsIn rs (c.θ z) = pairsIn rs (b.θ z) := pairsIn_congr (h.bits fun i m _ => k.old i (.inl m) z)
theorem next (k : b.Grows n g c g') : Sees n c rs := ⟨h.1.imp fun _ => .imp_right fun q i m => ⟨(q i m).1, by
  simpa only [k.old i (.inl (q i m).1)] using (q i m).2.mono k.grown.le⟩, fun z p => h.same k z ▸ h.2 z (k.grown.le.path p)⟩
end Sees
/-- A table of bits under a root that reads only the witness. -/
def Leafed (b : Spot') (g : Aside) (t : Table.V) : Prop := b.Roots g t ∧ b.L.Leafy (b.θ · t.id)
omit M in
theorem Leafed.next {t} (h : Leafed b g t) (k : b.Grows n g c g') : Leafed c g' t :=
  ⟨k.roots h.1, by simpa only [k.old _ (.inr h.1.2.2.1)] using h.2.mono k.grown.le⟩
variable (f : Framed) (cards : cardCount = M.cards)
include f cards
section
variable (sane : Sane)
include sane
theorem hp_starting (h : Trek n b g r G 0) (sees : Sees n b rs) (tiles : T.Tiles) (cells : x.Fine b.s)
    (right : ∀ z D μ, b.L.Allows z D μ → x.Right T (pairsIn rs (b.θ z)) μ) (pool : let t := G.poolTable; t.coded = [] ∧ n ≤ t.id ∧ b.Right t) :
    hp A (starting.V T rs x) (G, s, d, b.w) b.L fun y p L => ∃ c g' G', (p = (G', s, d, c.w) ∧ L = c.L) ∧ (y.tiling = T ∧ y.regions = rs) ∧ y.Fine ∧
      G.Like G' ∧ c.Roots g' G.poolTable ∧ Leafed c g' y.S.table ∧ (n ≤ y.S.table.id ∧ ∀ z l, Bit (c.θ z y.S.table.id l)) ∧ b.Grows n g c g' ∧
      Trek n c g' r G' fun θ => y.onBits θ + (pairsIn rs θ).states T (y.logs #[]) 0 y.beta := by
  let _ := A.judge; let _ := A.walk; let _ := Thd.honestWalk A
  unfold starting.V; hp_step
  refine hp_mono (h.sums (pieces := [_]) (v := fun θ => (pairsIn rs θ).us T x.limbs) cards (f.cards ▸ by decide) (by decide)
    (fun _ _ p q e => by dsimp only; rw [sees.alike p q e]) (by simpa using pool) (fun _ _ _ => rfl) fun S c g' fine size le is roots k h => ?_)
    fun _ _ _ u => by hp_step; exact u
  have bits z l : Bit (c.θ z S.table.id l) := is z ▸ Sieve.fill_bit ..
  have counts z : S.sieve.Counts T (c.θ z) ((pairsIn rs (c.θ z)).us T x.limbs) := sees.same k z ▸
    counts_fill tiles.ok fine.1 (is z) (show _ < 2 ^ S.bits by rw [size.2]; decide) fun _ _ _ _ => Pairs.u_lt sane cells.limbs
  have bare : Leafed c g' S.table := ⟨roots _ (.head _), fun _ _ p q e => by
    dsimp only; rw [is, is, sees.alike (k.grown.le.path p) (k.grown.le.path q) e]⟩
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (OnlyAt.join.wpg (go_join (Φ := .honest A c _) (P := True) (w := (_, _)) (v := fun _ μ => (x.U.at μ 1 [·])) cards tiles.ok fine
    Vault.batches_honest trivial (fun z D μ m _ => sums_congr ((counts z).sums tiles.ok (bits z)) fun p a => ?_) h.enter)) fun _ _ _ v => hp_bind (hp_lift (hp_lift (hp_lift (hp_mono ((OnlyAt.under (id := ⊥)).wpg
      (Vault.claim (Φ := .honest A c _) (w := (_, _)) trivial (by simp only [cells.U.1, id]; linear_sum) v.1.2)) fun _ w L q => ?_))))))))
  · rw [sees.same k, show S.sieve.ks = 3 from size.1]; exact right z D μ (k.grown.allows m.1) p a
  obtain ⟨ν, k₁, e, h⟩ := h.leave (w := (w, L)) (R := 0) (by simpa [Borne, Vault.honest] using q.1) ⟨q.2.1.trans v.2.1, q.2.2.1.trans v.2.2.1,
    fun i y m => v.2.2.2 i y ((q.2.2.2 i y m).resolve_left id)⟩ le bare.1.2.2.1
  hp_step; refine hp_wp (wp_exponents ⊤ (fun _ => by simp [Pr_false]) fun bases _ _ _ _ => ?_); hp_step
  obtain ⟨k₂, h⟩ := h.idle ((Gains.refl (fineP h.stands.1.sure)).to_at (some G.work) false)
  replace k₂ := k₁.trans k₂; have sees' := sees.next (k.trans k₂)
  refine hp_mono (h.inG (Q := fun l _ => List.Forall₂ (Thd.Ruled S) T.lots l) fun Φ ⟨_, _, o, given⟩ _ u => Φ.goes <| Thd.goes_powerRules fine (o _ (bare.next k₂).2) (fun _ _ e => by
    rw [pairsIn_congr (sees'.bits fun i _ l => e i (o i l))]) (given _ fun z p _ => Pairs.starts_honest (L := logsBy x.limbs bases 0) tiles.ok
      (tiles.covers f) size.1 (e ▸ counts z) (sees'.2 z p.1).2.2) u) ?_
  rintro l _ _ ⟨_, _, _, rfl, ruled, k₃, e', h⟩
  replace k₃ := k₂.trans k₃
  refine hp_pure ⟨_, _, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨tiles, fine, ruled, cells.limbs⟩, ⟨rfl, rfl⟩, k₃.roots (roots _ (by simp)), bare.next k₃,
    ⟨le, e' ▸ e ▸ bits⟩, k.trans k₃, ?_⟩
  simpa only [Pi.zero_apply, zero_add, add_zero, Thd.onValues_eq tiles.ok ruled, Pairs.states, Start.V.logs,
    Pairs.state_upto (logsBy_upto (t := 0) (r := 0) nofun)] using h
variable {u : Thd.Load} (sees : Sees n b y.regions) (fine : y.Fine) (len : y.regions.length = layers)
include sees fine len
theorem hp_sumEnds (h : Trek n b g r G u) (old : ∀ θ z, (∀ i < b.s.count, θ i = b.θ z i) → u θ = u (b.θ z)) {t : LeafV} {E : Logs} (halved : E.Halved t) :
    hp A (sumEnds.V y t) (G, s, d, b.w) b.L fun z p L => ∃ c g', (p = (G.with [], s, d, c.w) ∧ L = c.L) ∧ (z.1.Fine y.tiling ∧ z.1.ks = 2) ∧
      Leafed c g' z.1.table ∧ (n ≤ z.1.table.id ∧ ∀ x l, Bit (c.θ x z.1.table.id l)) ∧ b.Grows n g c g' ∧
      (∀ x, L.path x → z.1.sieve.Counts y.tiling (c.θ x) fun k q => (pairsIn y.regions (b.θ x)).whole y.tiling q k t) ∧
      Trek n c g' (fun x => r x + joining z.2 y.regions.zipIdx (b.θ x)) (G.with []) u := by
  let _ := A.judge; let _ := A.walk; have ok := fine.tiles.ok; have cov := fine.tiles.covers f
  unfold sumEnds.V coinsByCard.V coinArray.V; hp_step
  refine hp_mono (h.sums (pieces := []) (v := fun θ k q => (pairsIn y.regions θ).whole y.tiling q k t) cards (f.cards ▸ by decide) (by decide)
    (fun _ _ p q e => by dsimp only; rw [sees.alike p q e]) nofun old fun S c g' fine' size le is roots k h => ?_) fun _ _ _ u => by hp_step; exact u
  have bits z l : Bit (c.θ z S.table.id l) := is z ▸ Sieve.fill_bit ..
  have counts z (p : c.L.path z) := counts_fill ok fine'.1 (is z) (show _ < 2 ^ S.bits by rw [size.2]; decide) fun _ u _ m =>
    (sees.2 z (k.grown.le.path p)).1.whole_le cov m sane halved (u.trans_eq size.1)
  have bare : Leafed c g' S.table := ⟨roots _ (.head _), fun _ _ p q e => by
    dsimp only; rw [is, is, sees.alike (k.grown.le.path p) (k.grown.le.path q) e]⟩
  iterate 4 hp_step; refine hp_wp (wp_coins_all fun _ _ _ _ _ => ?_)
  rename_i e _ _ _ _ e' p q _ _
  obtain ⟨k₁, h⟩ := h.idle ((Gains.refl (fineP h.stands.1.sure)).to_at p q)
  refine hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (OnlyAt.join.wpg (go_join (Φ := .honest A (c.below c.o (c.s.at p q) c.L) _) (P := True) (w := (_, _))
    (v := fun θ _ => OnEnds.V.byPlace ⟨_, e, e', 0, t⟩ y.tiling (pairsIn y.regions θ)) cards ok fine' Vault.batches_honest trivial 
    (fun z D μ m _ => sums_congr ((counts z m.1.path).sums ok (bits z)) fun p a => ?_) h.enter)) fun _ _ _ v => hp_bind (hp_lift (hp_lift (hp_lift (hp_mono ((OnlyAt.under (id := ⊥)).wpg (go_link (w := (_, _)) (r := 0) Firm.floor moves_firm f
      fine.tiles.fine fine.tiles.length.ge (Firm.shift (y' := fun z D μ => c.owing g' z D μ + r z) v.1.2
        fun _ _ _ _ _ => by rw [ends_term]; exact (add_zero _).symm))) fun z w L q => ?_))))))))
  · obtain ⟨tame, even, -⟩ := sees.2 z (k.grown.le.path m.1.path)
    rw [show pairsIn _ _ = _ from sees.same k z, show S.sieve.ks = 2 from size.1]; unfold OnEnds.V.byPlace Tiling.fold Tiling.rows
    refine sum_congr rfl fun _ a₁ => sum_congr rfl fun _ a₂ => sum_congr rfl fun _ _ => sum_congr rfl fun _ a₃ => congrArg _ ?_
    rw [linked_eq f even fine.tiles.fine (mem_range.1 a₁) (mem_range.1 a₂)]
    exact (tame.whole_cast cov (mk_mem_product a₁ (mk_mem_product a₂ (mk_mem_product a₃ (mem_range.2 a))))).symm
  obtain ⟨ν, k₂, e, h⟩ := h.leave (w := (w, L)) q.1 ⟨q.2.1.trans v.2.1, q.2.2.1.trans v.2.2.1, fun i y m => v.2.2.2 i y ((q.2.2.2 i y m).resolve_left id)⟩
    le bare.1.2.2.1
  replace k₂ := k₁.trans k₂
  refine hp_pure ⟨_, _, ⟨rfl, rfl⟩, ⟨fine', size.1⟩, bare.next k₂, ⟨le, e ▸ bits⟩, k.trans k₂, fun x p => e ▸ counts x (k₂.grown.le.path p), ?_⟩
  simpa only [Pi.zero_apply, zero_add, joining_sum len, fun z => List.map_congr_left (sees.bits fun i m _ => (k.old i (.inl m) z).symm)] using h
theorem hp_runFrom (h : Trek n b g r G fun θ => y.onBits θ + (pairsIn y.regions θ).states y.tiling (y.logs #[]) 0 y.beta) (pooled : G.Pooled)
    (pool : b.Roots g G.poolTable) (bare : Leafed b g y.S.table) (le : n ≤ y.S.table.id ∧ ∀ z l, Bit (b.θ z y.S.table.id l)) :
    hp A (runFrom.V y) (G, s, d, b.w) b.L fun z p L => ∃ c g' G', (p = (G', s, d, c.w) ∧ L = c.L) ∧ b.Grows n g c g' ∧
      c.Stands g' (fun x => r x + joining z.2.2 y.regions.zipIdx (b.θ x)) ∧ L.SpentUnder c.s.count ∧
      (∀ t ∈ z.1, c.Roots g' t ∧ t.hashed ∧ n ≤ t.id ∧ ∀ x l, Bit (c.θ x t.id l)) ∧ z.2.1.Fine c.s ∧ ∀ x D μ, L.Allows x D μ → L.valid x → z.2.1.Holds μ := by
  let _ := A.judge; let _ := Thd.honestWalk A; have ok := fine.tiles.ok; have cov := fine.tiles.covers f
  unfold runFrom.V openTrees.V
  hp_use hp_playRounds h.stands.1.sure sees.leafy
  rintro ⟨e, trees⟩ _ (L : Ledger) ⟨went, tf, ys, drawn, played, knows⟩
  hp_step; refine hp_wp ((played.stacked.all played.words).wp fun t halved => ?_)
  obtain ⟨k, same, h⟩ := h.went went
  let U (x : Trees.V) (y : Tree.V) (z : Hid) := x.element ((L.words y.word.id).elim 0 (·.message z))
  refine hp_bind (hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (hp_repeatTrees (T := U) h.stands h.rows h.le ((show trees = _ from played.trees) ▸ List.forall_mem_map.2
    fun i m => ⟨{ (played.empty i (List.mem_range.1 m)).1 with }, List.forall_mem_map.2 fun ρ a => ?_⟩)) ?_)))))
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at a; obtain ⟨a, rfl⟩ := a
    obtain ⟨w, p, q, u, v, -, z⟩ := knows ρ a; exact ⟨w, p, q, u, v, fun _ _ _ _ _ => by simp only [U, Option.mem_def.1 p]; rfl, z⟩
  rintro own w₁ L₁ ⟨_, on, k₁, st, -, laid, pieces, repeats⟩
  obtain ⟨⟨many, each⟩, added⟩ := played.added cards laid
  replace k := k.trans k₁
  let rest : Thd.Load := fun θ => y.onBits θ + (pairsIn y.regions θ).states y.tiling e.logs rounds y.beta
  refine hp_modifyGet (hp_then ((h.next on k₁ st fun z p => ?_).inG (Q := Among _) fun Φ ⟨_, _, o, _⟩ _ u => Thd.goes_sumAll (r := rest) f cards.symm sane played.tabular
    (played.stacked.1.1 ▸ fine.limbs) many (fun l m => ⟨(each l m).1, fun t v => o _ ?_⟩) u) ?_)
  · rw [added _ (U · · z) _ _ (repeats · · |>.2 z) fun ρ a _ c _ j => let ⟨_, p, _, _, _, v, _⟩ := knows ρ a; by
      simp only [U, Option.mem_def.1 p]; exact v z _ c _ j]
    simp only [rest, entry_eq, same, sees.same k, fine.onBits_congr (k.old _ (.inr bare.1.2.2.1) z), add_assoc]
    rw [← Pairs.rounds_honest ((Pairs.tabled_iff cov).1 (sees.2 z (k.grown.le.path p.1)).2.2) _ le_rfl, Pairs.states, Pairs.states,
      Pairs.state_upto ⟨played.stacked.upto.1, played.stacked.upto.2.1, by simp⟩, Start.V.logs, Start.V.logs, Pairs.state_upto (logsBy_upto (by simp))]
  · obtain ⟨q, a, rfl⟩ := List.mem_map.1 m; obtain ⟨z, b, rfl⟩ := List.mem_map.1 v
    rw [← List.map_snd_zip laid.length_eq.ge] at a; obtain ⟨p, c, rfl⟩ := List.mem_map.1 a; exact (repeats p c).1 z b
  rintro tables _ L₂ ⟨_, _, _, rfl, among, k₂, -, h⟩
  have under z (m : z ∈ tables) : ∃ t, Spot'.Roots _ _ t ∧ Table.asHashed.V t = z.table :=
    let ⟨t, u, v⟩ := (among z m).2; let ⟨l, p, q⟩ := List.mem_flatten.1 u; ⟨t, k₂.roots (pieces t ((each l p).2 q)), v.symm⟩
  replace k := k.trans k₂; have sees₂ := sees.next k
  refine hp_then (hp_hashEnds h.stands h.le h.rows fun _ _ e => by rw [pairsIn_congr (sees.bits fun i m _ => e i (m.trans_le h.le))]) ?_
  rintro Y _ L₃ ⟨g₃, w₃, _, rfl, on, k₃, st, -, has⟩
  have ends : ∀ t ∈ Y, Leafed ⟨w₃, L₃, _⟩ g₃ t := fun t m => by
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem m; obtain ⟨-, p, q⟩ := has.get (has.length_eq ▸ lt) lt
    exact ⟨p, fun _ _ u v e => (q _).trans (sees₂.alike (k₃.grown.le.path u) (k₃.grown.le.path v) e ▸ (q _).symm)⟩
  have lies z : ∀ c ∈ y.tiling.cells, endsIn y.tiling Y (L₃.tables z) c = (pairsIn y.regions (L₂.tables z)).state y.tiling e.logs rounds c :=
    ok.cells fun x m _ a _ b _ c _ p => by
      rw [← List.map_fst_zip has.length_eq.le] at m; obtain ⟨q, j, rfl⟩ := List.mem_map.1 m; obtain ⟨u, -, v⟩ := List.forall₂_zip has j
      exact (along_eq c (by rw [List.map_fst_zip has.length_eq.le]; exact ok) j).trans (u.lies (v z) _ (cards ▸ a) _ b _ c _ p)
  have low {θ θ' : Tabs 𝔽} (p : ∀ t, Spot'.Roots _ _ t → θ' t.id = θ t.id) : y.onBits θ' = y.onBits θ ∧ Thd.worthAll tables unitG θ' = Thd.worthAll tables unitG θ :=
    ⟨fine.onBits_congr (p _ (k.roots bare.1)), worthAll_congr fun z m => (under z m).elim fun t u => u.2 ▸ p t u.1⟩
  refine hp_then (hp_sumEnds (u := fun θ => (0 : Thd.Load) θ + y.onBits θ + ∑ c ∈ y.tiling.cells, y.beta c * endsIn y.tiling Y θ c + Thd.worthAll tables unitG θ)
    f cards sane (sees₂.next k₃) fine len (h.next on k₃ st fun z _ => ?_) (fun θ z p => ?_) halved) ?_
  · rw [(low fun t u => k₃.old _ (.inr u.2.2.1) z).1, (low fun t u => k₃.old _ (.inr u.2.2.1) z).2, sum_congr rfl fun c m => by rw [lies z c m],
      Pi.zero_apply, zero_add]; rfl
  · rw [(low fun t u => p _ (k₃.roots u).2.1.2.1).1, (low fun t u => p _ (k₃.roots u).2.1.2.1).2, endsIn_congr fun t m => p _ (ends t m).1.2.1.2.1]; rfl
  rintro ⟨S, z⟩ _ _ ⟨c, g₄, ⟨rfl, rfl⟩, fine', bare', le', k₄, counts, h⟩
  have all : ∀ t ∈ y.S.table :: S.table :: Y, Leafed c g₄ t := by simpa [bare', bare.next ((k.trans k₃).trans k₄)] using fun t m => (ends t m).next k₄
  refine hp_then (h.inG (Q := Over _ tables _) fun Φ ⟨q, u, o, given⟩ _ v => Φ.goes <| u ▸ Thd.goes_ending cards.symm (by rwa [u]) (by rwa [u]) ok ⟨fine.S, fine'.1⟩ fine.ruled
    has.length_eq.symm (fun t m => o _ (all t m).2) (given _ fun x p _ => (counts x p.1).powers ok fun c m => ?_) v) ?_; swap
  · rw [endsIn_congr fun t m => k₄.old _ (.inr (ends t m).1.2.2.1) x, lies x c m, Pairs.state_end halved, sees₂.same k₃, show S.sieve.ks = 2 from fine'.2]
  rintro last _ _ ⟨_, _, _, rfl, ⟨more, sub, ended⟩, k₅, same, h⟩
  replace k₄ := (k₃.trans k₄).trans k₅
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_lift (hp_mono (hp_switch h.stands h.le ended.few (fun t m => ?_) ended.short
    fun x p => by simpa [ended.worth] using h.claim x p) ?_))))))
  · obtain rfl | m := List.mem_cons.1 (ended.tables m); · exact ⟨_, (k.trans k₄).roots pool, rfl⟩
    rw [List.map_append, List.mem_append] at m
    exact m.elim (fun m => let ⟨z, u, e⟩ := List.mem_map.1 m; e ▸ (under z u).imp fun _ => .imp_left k₄.roots)
      fun m => (List.mem_map.1 (sub m)).imp fun _ => .imp_left fun m => k₅.roots (all _ m).1
  rintro _ _ _ ⟨_, ⟨on, st⟩, k₆, -, done⟩
  have last := (k.trans k₄).trans k₆; replace k₅ := k₅.trans k₆
  refine hp_pure ⟨_, _, _, ⟨rfl, rfl⟩, last, ?_, h.spent.mono on.own on.count, by simpa using ⟨⟨last.roots bare.1, fine.S.plain.2.2, le.1,
    fun x => last.old _ (.inr bare.1.2.2.1) x ▸ le.2 x⟩, k₅.roots bare'.1, fine'.1.plain.2.2, le'.1, fun x => k₅.old _ (.inr bare'.1.2.2.1) x ▸ le'.2 x⟩, done⟩
  simpa only [joining_sum len, fun z => List.map_congr_left (sees.bits fun i m _ => (k.trans k₃).old i (.inl m) z)] using st
end
/-- **The run.** -/
theorem hp_run {held : List ℕ} (tiles : T.Tiles) (st : a.Stands g r) (idle : a.Idle g) (spent : a.L.SpentUnder a.s.count) (len : rs.length = layers)
    (old : ∀ θ θ', (∀ i ∈ held, θ i = θ' i) → ∀ q ∈ rs, q.bits θ = q.bits θ') (sheer : ∀ i ∈ held, a.Sheer i) (cells : x.Fine a.s)
    (right : ∀ z D μ, a.L.Allows z D μ → x.Right T (pairsIn rs (a.θ z)) μ)
    (pairs : ∀ z, a.L.path z → let P := pairsIn rs (a.θ z); P.Tame ∧ P.Even ∧ P.Tabled) :
    hp A (run.V T rs x) (s, d, a.w) a.L fun z p L => ∃ ν g', let b : Spot' := ⟨p.2.2, L, ν⟩
      (p.1 = s ∧ p.2.1 = d) ∧ a.Grows a.s.count g b g' ∧ b.Stands g' (fun h => r h + joining z.2.2 rs.zipIdx (a.θ h)) ∧ L.SpentUnder b.s.count ∧
      (∀ t ∈ z.1, b.Roots g' t ∧ t.hashed ∧ a.s.count ≤ t.id ∧ ∀ h l, Bit (b.θ h t.id l)) ∧
      z.2.1.Fine b.s ∧ ∀ h D μ, L.Allows h D μ → L.valid h → z.2.1.Holds μ := by
  let _ := A.judge
  have sees : Sees a.s.count a rs := ⟨⟨held, old, fun i m => ⟨(sheer i m).1, (sheer i m).2.1⟩⟩, pairs⟩
  have rows : a.w.1.Open (· < a.s.count) := fun i y m => (idle.rows i y m).elim (st.1.base i) fun ⟨Y, u, e⟩ => e ▸ (idle.syndromes Y u).1.2.1
  unfold run.V; hp_step
  have sane : Sane := ⟨by have := f.g; omega, of_decide_eq_true ‹_›⟩
  refine hp_mono (hp_beginThird st rows) fun G z L ⟨new, ⟨on, st'⟩, pool, _, masks⟩ => ?_
  have k := on.grows st.1 le_rfl .refl rfl fun _ _ => .inl
  obtain ⟨-, used, many⟩ := new.blank; have small := many ▸ new.small
  refine hp_run' (hp_then (hp_starting f cards sane ⟨st', fun i y m => (rows i y m).trans_le on.count, on.count, spent.mono on.own on.count, new.fine.1,
    ⟨?_, fun i _ _ m => ?_⟩, ⟨new.id.2, small.1⟩, masks, fun _ _ => by simp [new.fine.2]⟩ (sees.next k) tiles
    ⟨cells.U.imp_right (.imp_right (.imp_right (on.fixed _))), cells.limbs⟩ (fun h D μ p => sees.same k h ▸ right h D μ (k.grown.allows p))
    ⟨let ⟨_, _, e, _⟩ := new.pooled; e ▸ rfl, new.id.1, pool⟩) ?_)
  · show lateKey _ 0 + _ ≤ _; unfold lateKey; omega
  · have : lateKey G.poolTable.id 0 + i < _ := spent _ (on.own ▸ m); have := new.id.1; unfold lateKey at *; omega
  rintro y _ _ ⟨c, g₁, G', ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, good, like, root, bare, le, k₁, h⟩
  replace k := k.trans k₁
  refine hp_mono (hp_runFrom f cards sane (sees.next k) good len h (by simpa only [Third.V.Pooled, like.1, like.2] using new.pooled) (like.1 ▸ root) bare le) ?_
  rintro z _ _ ⟨c, _, _, ⟨rfl, rfl⟩, k₂, st, rest⟩
  exact ⟨c.ν, _, ⟨rfl, rfl⟩, k.trans k₂, by simpa only [joining_sum len, fun z => List.map_congr_left (sees.bits fun i m _ => k.old i (.inl m) z)] using st, rest⟩
end Readable.Chain
