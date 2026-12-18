-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What folded trees mean, and the steps without messages. -/
import Chain.Blocks
import Direct.BinaryClaim
import Chain.Pieces
import Prover.Folded
import KL.FoldOpen
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable
open KL hiding State Trees
open KL.RulesKit Finset Readable.Chain Direct HashCore
variable [Setting]
local notation "c" => Setting.parameters.cards
section
variable {ω : World} {i j k : Ix} {l m n : ℕ}
@[den] theorem den_xPower : den ω i n → den ω (xPower i) (Bin.x ^ n) :=
  denE_power (a := ⟨5⟩) (b := fun _ => Bin.x) ⟨⟨.inl (by decide), ω.first (.leaf 0) Setting.dom.1⟩, fun _ _ => rfl⟩
@[den] theorem den_powerAt {a b} : den ω a b → den ω (powerAt a) fun e p q => b [p, q] ^ e := fun h _ u _ _ g _ v _ _ g' _ w _ _ g'' =>
  have h := Sem.mono (u.trans (v.trans w)) h
  Reads.factor ⟨List.forall_mem_singleton.2 h.1, nofun⟩ (.cons (Sem.mono (v.trans w) g) (.cons (Sem.mono w g') (.cons g'' .nil)))
    fun z m => by simp [overE, h.2 z m]
end
twin Trees.new Trees.commit Trees.pieces Trees.open Trees.weighPowers Trees.weigh testTrees repeatTrees
namespace Chain.Trees.V
variable (x : Trees.V) (y : Tree.V)
abbrev code := x.toFoldCode
structure Sized : Prop where
  (ok : x.code.ok) (skip : x.code.skip = 352) (len : x.code.len = 384 + 2 * c * x.size) (whole : 16 ∣ x.code.len)
  few : x.code.list ^ 2 * x.code.len ^ 7 ≤ 2 ^ (127 * 7 - 200)
/-- The element i of a card, in the message u. -/
def element (u : ℕ → Bf) (card i : ℕ) : Gf := let k := 384 + 2 * (x.size * card + i); .ofWords (u k).toNat (u (k + 1)).toNat
/-- The pieces are in form. -/
def Laid (own : List (List Table.V)) : Prop := 32 * own.length = x.made.length ∧ c ∣ 16 ∧
  ∀ g ∈ own, ∃ a b d, g = [pairsTable a "piece" (176 / c), pairsTable b "piece" (16 / c), pairsTable d "piece" x.size]
/-- The pieces of a group have the message u in their pairs s. -/
def Spells (Ω : Hashes) (g : List Table.V) (s : ℕ) (u : ℕ → Bf) : Prop := ∀ q ∈ g.zip [0, 352, 384], ∀ card < c, ∀ i < q.1.A, ∀ h < 2,
  Ω (Table.asHashed.V q.1) card 0 i (2 * s + h) = .ofB (u (q.2 + 2 * (q.1.A * card + i) + h))
def Spelt (Ω : Hashes) (own : List (List Table.V)) (U : ℕ → ℕ → Bf) : Prop := ∀ z ∈ own.zipIdx, ∀ s < 32, Spells Ω z.1 s (U (32 * z.2 + s))
/-- What the messages U lack of the opened values and of the answers. -/
def leafGap (z : ValuesE × List ValuesE) (U : ℕ → ℕ → Bf) (m k : ℕ) : E := z.2.getD m 0 [k / 16, k % 16] - Fold.evK x.code.len (U m) (z.1 [k / 16, k % 16])
def pointGap (U : ℕ → ℕ → Bf) (m p : ℕ) : E :=
  (x.made.map (·.answers)).getD m 0 [p] - Fold.evK x.code.len (Fold.past 352 (U m)) ((x.made.map (·.points)).getD m 0 [p])
def Gapless (z : ValuesE × List ValuesE) (U : ℕ → ℕ → Bf) : Prop :=
  ∀ m < x.made.length, (∀ k < 16 * x.t, x.leafGap z U m k = 0) ∧ ∀ p < 7, x.pointGap U m p = 0
def Has (u : ℕ → Bf) : Prop := Fold.member x.code (Bin.leafWords y.word.word) (y.points [·]) (y.answers [·]) u
/-- **The table under a tree**: that of a member of the list that fits the answers. -/
def table : (card i : ℕ) → Gf := x.element (if h : ∃ u, x.Has y u then h.choose else 0)
structure Fine : Prop extends x.Sized where
  made : ∀ y ∈ x.made, y.word.n = x.code.n ∧ y.word.rows = 16 ∧ ∀ u u', x.Has y u → x.Has y u' → Fold.past 352 u = Fold.past 352 u'
/-- The last pieces repeat the tables T. -/
def Repeats (own : List (List Table.V)) (θ : Tabs Direct.F) (T : Tree.V → ℕ → ℕ → Gf) : Prop := ∀ m, ∀ y ∈ x.made[m]?, ∀ card < c, ∀ i < x.size,
  (Table.asHashed.V (own[m / 32]!)[2]!).pair θ card (32 * i + m % 32) = T y card i
end Chain.Trees.V
namespace Direct
variable {x : Trees.V} {s : State} {μ : Meanings} {Ω : Hashes} {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V}
theorem wp_newTrees [Judge] {n Q} (h : ∀ x : Trees.V, x.Sized → x.size = n → x.made = [] → Q x s) : wp (Trees.new.V n) s Q := by
  refine wp_bind (wp_choice fun l => ?_)
  rcases l with _ | ⟨a, _ | ⟨t, _ | ⟨D, _ | ⟨r, _ | _⟩⟩⟩⟩ <;> try exact wp_fail
  refine wp_bind (wp_pure (wp_bind (wp_require fun u => wp_pure ?_)))
  obtain ⟨-, -, a, b, d⟩ := of_decide_eq_true u
  exact h _ ⟨b, rfl, rfl, a, d⟩ rfl rfl
/-- New numbers from n on, under n'. -/
def NewTables (ts : List Table.V) (n n' : ℕ) : Prop := n ≤ n' ∧ (ts.map (·.id)).Nodup ∧ ∀ t ∈ ts, n ≤ t.id ∧ t.id < n'
theorem NewTables.append {ts us n n' n''} (h : NewTables ts n n') (g : NewTables us n' n'') : NewTables (ts ++ us) n n'' :=
  ⟨h.1.trans g.1, List.map_append ▸ h.2.1.append g.2.1 fun _ a d => by
    obtain ⟨t, a, v⟩ := List.mem_map.1 a; obtain ⟨u, d, e⟩ := List.mem_map.1 d; have := h.2.2 t a; have := g.2.2 u d; omega,
    List.forall_mem_append.2 ⟨fun t m => (h.2.2 t m).imp_right (·.trans_le g.1), fun t m => (g.2.2 t m).imp_left h.1.trans⟩⟩
variable [Judge]
theorem wp_pieces : wp (Trees.pieces.V x) s fun own s' => x.Laid own ∧ ∃ n, s' = { s with count := n } ∧ NewTables own.flatten s.count n := by
  refine wp_bind (wp_pure (wp_bind (wp_require fun u => wp_mono (wp_mapM (fun l own s' => own.length = l.length ∧ (∀ g ∈ own, ∃ a b d,
    g = [pairsTable a "piece" (176 / c), pairsTable b "piece" (16 / c), pairsTable d "piece" x.size]) ∧ ∃ n, s' = { s with count := n } ∧ NewTables own.flatten s.count n)
      ⟨rfl, nofun, _, rfl, le_rfl, .nil, nofun⟩ ?_) ?_)))
  · rintro l _ _ own _ - ⟨len, form, n, rfl, old⟩
    simp only [List.mapM_cons, List.mapM_nil]
    iterate 3 refine wp_bind (wp_piece fun _ _ _ => wp_bind ?_)
    iterate 4 refine wp_pure ?_
    refine ⟨by simp [len], List.forall_mem_append.2 ⟨form, List.forall_mem_singleton.2 ⟨_, _, _, by simp; exact ⟨rfl, rfl, rfl⟩⟩⟩, _, rfl,
      List.flatten_append ▸ old.append ?_⟩
    simp [NewTables, pairsTable] at *; omega
  · exact fun own _ ⟨len, form, new⟩ => have := of_decide_eq_true u; ⟨⟨by simp at len; omega, this.2, form⟩, new⟩
theorem wp_allPieces {all : List Trees.V} : wp (all.mapM Trees.pieces.V) s fun own s' => List.Forall₂ (·.Laid) all own ∧
    ∃ n, s' = { s with count := n } ∧ NewTables own.flatten.flatten s.count n := by
  refine wp_mapM (fun l own (s' : State) => List.Forall₂ Trees.V.Laid l own ∧ ∃ n, s' = { s with count := n } ∧ NewTables own.flatten.flatten s.count n)
    ⟨.nil, _, rfl, le_rfl, .nil, nofun⟩ ?_
  rintro _ _ _ _ _ - ⟨a, _, rfl, old⟩
  exact wp_mono wp_pieces fun _ _ ⟨d, _, e, new⟩ => ⟨List.rel_append a (.cons d .nil), _, e, by simpa using old.append new⟩
omit [Judge] in
theorem laid_piece {all : List Trees.V} {own} (h : List.Forall₂ (·.Laid) all own) : ∀ t ∈ own.flatten.flatten, ∃ a n, t = pairsTable a "piece" n := by
  induction h with
  | nil => nofun
  | cons a _ ih =>
    rw [List.flatten_cons, List.flatten_append]
    exact List.forall_mem_append.2 ⟨List.forall_mem_flatten.2 fun g m => by
      obtain ⟨_, _, _, rfl⟩ := a.2.2 g m; rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩) <;> exact ⟨_, _, rfl⟩, ih⟩
/-- The polynomial of pair s. -/
def onPiece (Ω : Hashes) (t : Table.V) (first s : ℕ) (v : E) : E := ∑ card ∈ range c, ∑ i ∈ range t.A, ∑ h ∈ range 2,
  Ω (Table.asHashed.V t) card 0 i (2 * s + h) * v ^ (first + 2 * (t.A * card + i) + h)
theorem wp_weighPowers {id name A first terms Q} : let t := pairsTable id name A; (∀ b', b.Open (Table.asHashed.V t) → b.Adds b' (fun Ω => (terms.map fun z =>
      ∑ s ∈ range 32, ∑ p ∈ range z.2.1, ∑ q ∈ range z.2.2.1, z.2.2.2 s p q * onPiece Ω t first s (z.1 [p, q])).sum) → Q () (b', q, i, o, s)) →
    wp (Trees.weighPowers.V (Table.asHashed.V t) first terms) (b, q, i, o, s) Q := by
  intro t h; delta Trees.weighPowers.V; wp_step
  have pairs (f : ℕ → ℕ → ℕ → E) : ∑ k ∈ range 64, f k (k / 2) (k % 2) = ∑ s ∈ range 32, ∑ h ∈ range 2, f (2 * s + h) s h := (sum_divMod 32 2 f).symm
  refine wp_weighBlocks (w := fun card _ a k => (terms.map fun z => ∑ p ∈ range z.2.1, ∑ q ∈ range z.2.2.1,
    z.2.2.2 (k / 2) p q * z.1 [p, q] ^ (first + 2 * (A * card + a) + k % 2)).sum) (fun y _ _ slices f r len => ?_) fun b' _ u v => h b' u (v.congr fun Ω => ?_)
  · choose eq pure_eq eq_val using eqE_pure
    simp only [pure_eq, pure_bind, List.mapM_pure, t, hashed_piece] at slices ⊢
    rw [clipE_in _ .nil, show y.slices = 1 by omega]
    refine congrArg _ ?_; clear h
    induction terms with
    | nil => simp [onNone]
    | cons z l ih =>
      simp only [List.map_cons, List.sum_cons, mul_add (_ : E), sum_add_distrib, onNone] at ih ⊢
      rw [ih]; refine congrArg (· + _) ?_
      simp only [range_one, sum_singleton, mul_sum, sum_comm (t := range z.2.2.1)]; simp only [sum_comm (t := range z.2.1)]
      refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
      simp only [clipE_in _ (.cons (mem_range.1 hp) (.cons (mem_range.1 hq) .nil)), onFirst, onNone, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [← pairs fun k s h => eq _ [k] * z.2.2.2 s p q * z.1 [p, q] ^ h]; simp only [sum_mul]; simp only [mul_sum]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
      rw [eq_val _ i (by simpa [show y.size ≤ r.length - 6 by omega] using hi), eq_val _ k (by simpa [show 6 ≤ r.length by omega] using hk)]
      simp only [mul_zero, zero_add]; ring
  clear v h
  induction terms with
  | nil => simp [onWords]
  | cons z l ih =>
    simp only [List.map_cons, List.sum_cons, ← ih, onWords, add_mul, sum_add_distrib]
    refine congrArg (· + _) ?_
    simp only [t, onPiece, hashed_piece, range_one, sum_singleton, mul_sum, show (pairsTable id name A).A = A from rfl, sum_comm (t := range A)]
    simp only [sum_comm (t := range c)]
    refine sum_congr rfl fun card _ => sum_congr rfl fun a _ => ?_
    rw [show 1 * 128 / 2 = 64 from rfl, pairs fun k s h => (∑ p ∈ range _, ∑ q ∈ range _, z.2.2.2 s p q * z.1 [p, q] ^ (_ + h)) * Ω _ _ _ _ k]
    simp only [sum_mul, sum_comm (t := range 2)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
omit [Judge] in
theorem spelt_value {g n u} (h : Trees.V.Spells Ω g n u) {z} (m : z ∈ g.zip [0, 352, 384]) (v) :
    onPiece Ω z.1 z.2 n v = ∑ k ∈ range (c * z.1.A * 2), Ef.ofB (u (z.2 + k)) * v ^ (z.2 + k) := by
  rw [sum_range_mul, sum_range_mul]
  exact sum_congr rfl fun _ a => sum_congr rfl fun _ d => sum_congr rfl fun _ e => by
    rw [h z m _ (mem_range.1 a) _ (mem_range.1 d) _ (mem_range.1 e), add_assoc]
omit [Judge] in
theorem _root_.Readable.Chain.Trees.V.Sized.parts (h : x.Sized) (u v) : let f first n := ∑ k ∈ range n, Ef.ofB (u (first + k)) * v ^ (first + k)
    Fold.evK x.code.len u v = f 0 352 + f 352 32 + f 384 (c * x.size * 2) ∧ Fold.evK x.code.len (Fold.past 352 u) v = f 352 32 + f 384 (c * x.size * 2) := by
  simp only [h.len, Fold.evK, sum_range_add, sum_range_add _ 352 32, show 2 * c * x.size = c * x.size * 2 by ring, zero_add, true_and]
  rw [sum_eq_zero fun k m => by rw [Fold.past, if_neg (mem_range.1 m).not_ge]; exact zero_mul _]
  simp only [Fold.past, Nat.le_add_right, if_true, show ∀ k, 352 ≤ 384 + k by omega, zero_add]
/-- Coins in E, with or without luck. -/
def CatchesE (lucky : Prop) : Prop := ∀ {J : Type} {name n s Q} (a : J → E) (u : J → ℕ → E), (∀ k : ℕ → E,
  (lucky → (∀ j, a j + ∑ i ∈ range n, k i * u j i = 0) → ∀ j, a j = 0 ∧ ∀ i < n, u j i = 0) → Q k s) → wp (laterCoinsE.V name n) s Q
/-- b' and known have gained val(U) if the words spell U. With luck this is caught, at U₀ and beside R. -/
def TreeGauges {α : Type} (b : Binary.V) (lucky : Prop) (ts : List Table.V) (Spelt : Hashes → α → Prop) (Gapless : α → Prop) (R : E) (U₀ : α) (known : E) (b' : Binary.V)
    (val : α → E) : Prop := ∃ δ, b.Adds b' δ ∧ (∀ t ∈ ts, b.Open (Table.asHashed.V t)) ∧ (∀ Ω U, Spelt Ω U → known + δ Ω = val U) ∧
  (∀ U, Gapless U → val U = 0) ∧ (lucky → R + val U₀ = 0 → R = 0 ∧ Gapless U₀)
/-- A loop of such steps. -/
theorem wp_weighEach {α β : Type} {lucky R ts} {U₀ : α} {l : List β} {f : β → BV E} {Spelt : β → Hashes → α → Prop} {Gapless : β → α → Prop}
    (h : ∀ z ∈ l, ∀ b R, wp (f z) (b, q, i, o, s) fun known p =>
      ∃ b' val, p = (b', q, i, o, s) ∧ TreeGauges b lucky (ts z) (Spelt z) (Gapless z) R U₀ known b' val) : wp (l.mapM f) (b, q, i, o, s) fun known p =>
    ∃ b' val, p = (b', q, i, o, s) ∧ TreeGauges b lucky (l.flatMap ts) (∀ z ∈ l, Spelt z · ·) (∀ z ∈ l, Gapless z ·) R U₀ known.sum b' val := by
  refine wp_mapM (fun l known p => ∃ b' val, p = (b', q, i, o, s) ∧ TreeGauges b lucky (l.flatMap ts) (∀ z ∈ l, Spelt z · ·) (∀ z ∈ l, Gapless z ·) R U₀ known.sum b' val)
    ⟨b, 0, rfl, 0, .refl, by simp⟩ ?_
  rintro l z _ known _ rfl ⟨b', val, rfl, δ, a₁, a₂, a₃, a₄, a₅⟩
  refine wp_mono (h z (by simp) b' (R + val U₀)) ?_
  rintro k _ ⟨b'', val', rfl, δ', d₁, d₂, d₃, d₄, d₅⟩
  rw [a₁.same] at d₂
  simp only [TreeGauges, List.flatMap_append, List.flatMap_singleton, List.forall_mem_append, List.forall_mem_singleton, List.sum_append, List.sum_singleton]
  exact ⟨_, val + val', rfl, _, a₁.trans d₁, ⟨a₂, d₂⟩, fun Ω U e => by simp only [Pi.add_apply, ← a₃ Ω U e.1, ← d₃ Ω U e.2]; ring,
    fun U e => by simp [a₄ U e.1, d₄ U e.2], fun y e => have := d₅ y (by rwa [add_assoc]); (a₅ y this.1).imp_right (⟨·, this.2⟩)⟩
theorem wp_weighTrees {lucky own R U₀} {z : ValuesE × _} (coins : CatchesE lucky) (sized : x.Sized) (laid : x.Laid own) : wp (Trees.weigh.V x own z.1 z.2) (b, q, i, o, s)
    fun known p => ∃ b' val, p = (b', q, i, o, s) ∧ TreeGauges b lucky own.flatten (Trees.V.Spelt · own) (x.Gapless z) R U₀ known b' val := by
  delta Trees.weigh.V; wp_step
  refine coins (J := Fin x.made.length) 0 (x.leafGap z U₀ ·) fun k one => ?_; wp_step
  refine coins (fun m : Fin x.made.length => ∑ j ∈ range (16 * x.t), k j * x.leafGap z U₀ m j) (x.pointGap U₀ ·) fun k' two => ?_; wp_step
  let D U m := ∑ j ∈ range (16 * x.t), k j * x.leafGap z U m j + ∑ p ∈ range 7, k' p * x.pointGap U m p
  refine wp_mono (wp_weighEach (lucky := lucky) (R := R) (U₀ := U₀) (ts := (·.1)) (Spelt := fun g Ω U => ∀ n < 32, Trees.V.Spells Ω g.1 n (U (32 * g.2 + n)))
    (Gapless := fun g U => ∀ n < 32, D U (32 * g.2 + n) = 0) ?_) ?_
  · rintro ⟨g, n⟩ m b R; wp_step
    obtain ⟨_, _, _, rfl⟩ := laid.2.2 g (List.fst_mem_of_mem_zipIdx m)
    refine coins (fun _ : Unit => R) (fun _ j => D U₀ (32 * n + j)) fun a three => ?_
    simp only [List.zip_cons_cons, List.zip_nil_left, List.forIn_cons, List.forIn_nil]; wp_step
    refine wp_weighPowers fun b₁ u₁ v₁ => ?_; wp_step
    refine wp_weighPowers fun b₂ u₂ v₂ => ?_; wp_step
    refine wp_weighPowers fun b₃ u₃ v₃ => ?_; wp_step
    rw [v₂.same] at u₃; rw [v₁.same] at u₂ u₃
    refine ⟨_, fun U => ∑ j ∈ range 32, a j * D U (32 * n + j), rfl, _, (v₁.trans v₂).trans v₃, by simpa using ⟨u₁, u₂, u₃⟩, fun Ω U e => ?_,
      fun U e => sum_eq_zero fun j h => by rw [e j (mem_range.1 h), mul_zero], fun y e => three y (fun _ => e) ()⟩
    have stacked (all : List ValuesE) {shape j l} (h : j < 32) (d : List.Forall₂ (· < ·) l shape) : clip (tops (32 :: shape)) (fun is => (((all.drop (32 * n)).take 32).mapIdx
        fun k a => (if is.head! = k then 1 else 0) * a is.tail).sum) (j :: l) = all.getD (32 * n + j) 0 l := by
      rw [clipE_in _ (.cons h d), show all.getD _ 0 = ((all.drop (32 * n)).take 32).getD j 0 by simp [h]]
      generalize List.take .. = u
      rw [List.mapIdx_eq_ofFn, List.sum_ofFn]
      by_cases lt : j < u.length; swap; · rw [sum_eq_zero fun v _ => by simp [show j ≠ v by omega]]; simp [lt]
      rw [sum_eq_single_of_mem ⟨j, lt⟩ (mem_univ _) fun v _ ne => by simp [(Fin.val_ne_of_ne ne).symm]]; simp [lt]
    simp only [Pi.add_apply, if_true, Nat.reduceEqDiff, if_false, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← sum_add_distrib (s := range 32)]
    refine sum_congr rfl fun j h => ?_
    rw [mem_range] at h
    have e₁ := spelt_value (e j h) (.head _); have e₂ := spelt_value (e j h) (.tail _ (.head _)); have e₃ := spelt_value (e j h) (.tail _ (.tail _ (.head _)))
    simp only [show ∀ a b d, (pairsTable a b d).A = d from fun _ _ _ => rfl, Nat.mul_div_cancel' laid.2.1, Nat.mul_div_cancel' (laid.2.1.trans (by decide : 16 ∣ 176)),
      Nat.reduceMul] at e₁ e₂ e₃
    simp only [D, Trees.V.leafGap, Trees.V.pointGap, (sized.parts _ _).2]
    rw [mul_comm 16, ← sum_divMod x.t 16 fun y u v => k y * (z.2.getD (32 * n + j) 0 [u, v] - Fold.evK _ _ (z.1 [u, v]))]
    simp +contextual only [(sized.parts _ _).1, ← e₁, ← e₂, ← e₃, ← mem_range, stacked, List.forall₂_cons, List.forall₂_nil_left_iff, and_self, mem_range.2 h]
    simp only [ite_mul, neg_mul, zero_mul, sum_ite_irrel, sum_const_zero, sum_ite_eq, mem_range, h, if_true,
      mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, mul_assoc, ← mul_sum]
    ring
  · rintro known _ ⟨b', val, rfl, δ, a₁, a₂, a₃, a₄, a₅⟩
    have each {P : ℕ → Prop} : (∀ g ∈ own.zipIdx, ∀ n < 32, P (32 * g.2 + n)) ↔ ∀ m < x.made.length, P m := ⟨fun h m lt => Nat.div_add_mod m 32 ▸
      h (own[m / 32]'(by have := laid.1; omega), _) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem _)) _ (by omega), fun h g m n lt => h _ (by
        have := (List.mem_zipIdx m).2.1; have := laid.1; omega)⟩
    refine ⟨_, val, rfl, δ, a₁, by simpa [List.flatMap_def] using a₂, a₃, fun U e => a₄ U ((each (P := (D U · = 0))).2 fun m lt => ?_),
      fun y e => (a₅ y e).imp_right fun e m lt => ?_⟩
    · simp +contextual [D, sum_eq_zero, e m lt]
    · have := two y fun m => (each (P := (D U₀ · = 0))).1 e m m.2
      exact ⟨(one y (fun m => (zero_add _).trans (this m).1) ⟨m, lt⟩).2, (this ⟨m, lt⟩).2⟩
/-- The end of testTrees. U has the messages by push. -/
theorem wp_weighPushes {lucky W} {U₀ : _ → _} {l : List ((Trees.V × List (List Table.V)) × ValuesE × List ValuesE)} (coins : CatchesE lucky)
    (fine : ∀ z ∈ l, z.1.1.Sized ∧ z.1.1.Laid z.1.2) (ok : b.Shaped s) : wp (l.mapM (fun z => Trees.weigh.V z.1.1 z.1.2 z.2.1 z.2.2) >>= fun k =>
      absorbE.V k.sum >>= fun _ => pure ()) (b, q, i, o, s) fun _ p => ∃ terms known, let b' := { b with terms, known }; p = (b', q, i, o, s) ∧ b'.Shaped s ∧
      (∀ z ∈ l, ∀ t ∈ z.1.2.flatten, b.Open (Table.asHashed.V t)) ∧
      (∀ μ Ω W (U : _ → _), (∀ z ∈ l, Trees.V.Spelt Ω z.1.2 (U z.1) ∧ z.1.1.Gapless z.2 (U z.1)) → b'.worth μ Ω W = b.worth μ Ω W) ∧
      (lucky → (∀ z ∈ l, Trees.V.Spelt Ω z.1.2 (U₀ z.1)) → b'.worth μ Ω W = 0 → b.worth μ Ω W = 0 ∧ ∀ z ∈ l, z.1.1.Gapless z.2 (U₀ z.1)) := by
  refine wp_then (wp_weighEach (lucky := lucky) (R := b.worth μ Ω W) (U₀ := U₀) (ts := (·.1.2.flatten)) (Spelt := fun z Ω U => Trees.V.Spelt Ω z.1.2 (U z.1))
    (Gapless := fun z U => z.1.1.Gapless z.2 (U z.1)) fun z m b R => wp_mono (wp_weighTrees (R := R) (U₀ := U₀ z.1) coins (fine z m).1 (fine z m).2) ?_) ?_
  · exact fun _ _ ⟨_, val, e, δ, a₁, a₂, a₃, a₄, a₅⟩ => ⟨_, fun U => val (U z.1), e, δ, a₁, a₂, fun Ω _ => a₃ Ω _, fun _ => a₄ _, a₅⟩
  rintro k _ ⟨b', val, rfl, δ, a₁, a₂, a₃, a₄, a₅⟩
  have worth μ Ω W (U : _ → _) (e : ∀ z ∈ l, Trees.V.Spelt Ω z.1.2 (U z.1)) :
      Binary.V.worth μ Ω W { b' with known := [k.sum + b'.known.sum] } = b.worth μ Ω W + val U := by
    rw [← a₃ Ω U e, add_left_comm, ← a₁.worth]; simp only [Binary.V.worth, Binary.V.onBits, List.sum_singleton]; ring
  have := a₁.shaped ok; rw [a₁.same] at worth this ⊢
  exact wp_bind (wp_absorbE fun _ _ _ => wp_pure ⟨_, _, rfl, { this with }, List.forall_mem_flatMap.1 a₂,
    fun _ _ _ U e => by rw [worth _ _ _ U (e · · |>.1), a₄ U (e · · |>.2), add_zero], fun y e z => a₅ y (worth _ _ _ _ e ▸ z)⟩)
omit [Judge] in
/-- The opened points. -/
theorem leaf_point {n t cell count u} (fit : (Made.cells n t cell).fits count) (top : n ≤ 2 ^ 31) {k} (h : k < 16 * t) : clip (tops [t, 16]) (onFirst fun q => onFirst fun j =>
    onNone (∑ a ∈ range n, parities ((Made.cells n t cell).val Setting.ground.gen u) [q, a] * Bin.x ^ j * Bin.basis 1 (Bin.point (2 ^ 31 + a)))) [k / 16, k % 16] =
    .ofB (Fold.pt (cellPlace n cell u (k / 16)) (k % 16)) := by
  have lt : k / 16 < t := by omega
  have := Bin.cellPlace_lt fit u lt
  rw [clipE_in _ (by simp; omega), ← fold_spot (by omega)]
  simp [onFirst, onNone, parities, cells_val _ fit lt, apply_ite ZMod.valMinAbs, least_one, this]
omit [Judge] in
theorem pair_words {id name A card n j} {θ : Tabs Direct.F} {u : ℕ → Bf} (lt : n < A ∧ j < 32)
    (h : ∀ k < 128, θ id [card, 0, n, 4 * j + k / 32, k % 32] = if (u (k / 64)).toNat.testBit (k % 64) then 1 else 0) :
    (Table.asHashed.V (pairsTable id name A)).pair θ card (32 * n + j) = .ofWords (u 0).toNat (u 1).toNat := by
  rw [hashed_piece, Gf.ofWords, Gf.ofNat_bits, Hashed.pair, Hashed.weighed, sum_range_succ, unitG, if_neg (lt_irrefl _), zero_mul, add_zero]
  refine sum_congr rfl fun k m => ?_
  rw [mem_range] at m
  simp only [Hashed.pairBit, Hashed.pairs, Hashed.slices, unitG, m, if_true, show (32 * n + j) / 32 = n by omega, show (32 * n + j) % 32 = j by omega, Nat.reduceMul,
    Nat.reduceDiv, Nat.div_one, Nat.mod_one, Nat.div_eq_of_lt lt.1, Nat.mod_eq_of_lt lt.1, zero_add]
  rw [if_pos (by omega), h k (by omega), add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (by positivity))]
  simp only [Nat.testBit_mod_two_pow]
  by_cases v : k < 64
  · simp [bitInG, v, Nat.mod_eq_of_lt v, Nat.div_eq_of_lt v]
  · simp [bitInG, v, show k / 64 = 1 by omega, show k % 64 = k - 64 by omega, show k - 64 < 63 by omega]
omit [Judge] in
theorem trees_repeated {own U T} {θ : Tabs Direct.F} (laid : x.Laid own) (spelt : Trees.V.Spelt Ω own U) 
    (bits : ∀ t ∈ own.flatten, ∀ l, InBox l [c, 1, t.A, 128, 32] → θ t.id l = Ω.bits (Table.asHashed.V t) l)
    (e : ∀ m, ∀ y ∈ x.made[m]?, ∀ card < c, ∀ i < x.size, T y card i = x.element (U m) card i) : x.Repeats own θ T := fun m y u card hc i hi => by
  have lt : m / 32 < own.length := by have := (List.getElem?_eq_some_iff.1 u).1; have := laid.1; omega
  obtain ⟨_, _, d, is⟩ := laid.2.2 _ (List.getElem_mem lt)
  have words := spelt (_, _) (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem lt)) (m % 32) (by omega) (pairsTable d "piece" x.size, 384) (by simp [is]) card hc i hi
  rw [e m y u _ hc _ hi, getElem!_pos own _ lt, is]
  refine pair_words (u := (U m <| 384 + 2 * (x.size * card + i) + ·)) ⟨hi, by omega⟩ fun k hk => ?_
  rw [show θ d _ = _ from bits (pairsTable d "piece" x.size) (List.mem_flatten_of_mem (List.getElem_mem lt) (by simp [is])) _ (by simp [InBox, pairsTable]; omega),
    Hashes.bits, clip, if_pos (by simp [hashed_piece]; omega)]
  simp only [List.getD_cons_zero, List.getD_cons_succ, show (4 * (m % 32) + k / 32) / 2 = 2 * (m % 32) + k / 64 by omega, words _ (show k / 64 < 2 by omega), bitsOfE,
    show 32 * ((4 * (m % 32) + k / 32) % 2) + k % 32 = k % 64 by omega, show k % 64 / 64 = 0 by omega, Nat.mod_mod, Nat.div_add_mod]
  rfl
end Readable.Direct
