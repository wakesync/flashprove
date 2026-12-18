-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Weights on the words of tables, block by block. -/
import Direct.FingerprintWords
import Direct.BinaryRootHonest
import Protocol.Chain.Blocks
import KL.FoldLaw
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL hiding State
open KL.RulesKit Finset Readable.Chain
twin laterCoinsE piece weighBlocks weighWords
variable [Setting] {Ω : Hashes} {b b' b'' : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {t : Hashed}
local notation "c" => Setting.parameters.cards
theorem wp_laterCoinsE {J : Type} {name n Q} (a : J → E) (u : J → ℕ → E) (h : ∀ k : ℕ → E,
    ((∀ j, a j + ∑ i ∈ range n, k i * u j i = 0) → ∀ j, a j = 0 ∧ ∀ i < n, u j i = 0) → Q k s) : wp (laterCoinsE.V name n) s Q :=
  wp_bind (wp_strings _ (fun _ => by simpa [riskE] using affine_elements Setting.ground.gen (le_refl n) a u) fun x g =>
    wp_bind (wp_made fun _ _ e _ _ => wp_pure (h _ (e ▸ g))))
theorem wp_laterCoinsE_all [Judge] {name n Q} (h : ∀ k, Q k s) : wp (laterCoinsE.V name n) s Q :=
  wp_bind (wp_strings_all fun _ _ => wp_bind (wp_made fun _ _ _ _ _ => wp_pure (h _)))
def pairsTable (id : ℕ) (name : String) (A : ℕ) : Table.V := ⟨id, name, 1, A, 1, 1, 128, [], 0, 4, true, false, none, [], false⟩
theorem wp_piece [Judge] {name n Q} (h : ∀ id, s.count ≤ id → 32 ∣ n → Q (pairsTable id name (n / 32)) { s with count := id + 1 }) :
    wp (piece.V name n) s Q := wp_bind (wp_require fun d => wp_bind (wp_fresh fun _ le => wp_pure (h _ le (of_decide_eq_true d))))
theorem hashed_piece (id name A) : Table.asHashed.V (pairsTable id name A) = ⟨id, 1, A, 1, 128, 1, 128, 128, []⟩ := by
  delta Table.asHashed.V Table.words.V Table.rows.V; simp [pairsTable, roundUp, ceilDiv]
def _root_.Readable.Binary.V.Open (b : Binary.V) (t : Hashed) : Prop := ∃ x ∈ b.roots, t ∈ x.tables
/-- **The words under a root lie in the small field.** -/
theorem _root_.Readable.Binary.V.Fine.low (h : b.Fine Ω s) (u : b.Open t) : ∀ card < c, ∀ j1 a k, Ω t card j1 a k = .ofB (Ω t card j1 a k).c0 := by
  obtain ⟨x, m, u⟩ := u; obtain ⟨_, g⟩ := h.good x m; obtain ⟨_, fits⟩ := g.layout
  intro card hc j1 a k
  suffices Ω t card j1 a k ∈ Ef.ofBHom.range by obtain ⟨_, e⟩ := this; rw [← e]; rfl
  rw [h.laid x m t u]
  have pick {p} [Decidable p] {y : E} (h : p → y ∈ Ef.ofBHom.range) : (if p then y else 0) ∈ Ef.ofBHom.range := by split; exacts [h ‹_›, zero_mem _]
  refine list_sum_mem (List.forall_mem_map.2 fun _ _ => pick fun _ => sum_mem fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ =>
    pick fun _ => list_sum_mem (List.forall_mem_map.2 fun p m => pick fun inside => ?_))
  have := fits.part_in m
  dsimp only [BinaryRoot.V.value, RootWord.value]; split; swap; · exact zero_mem _
  refine ⟨_, (Fold.near_words g.fits.top (CodesKit.johnson_iff.1 g.fits.johnson).1 (Exists.choose_spec ‹∃ w, x.word.Has _ w›).2 (fun _ _ => rfl) _ ?_ _ (Nat.mod_lt _ (by decide))).symm⟩
  exact g.len ▸ (Nat.add_lt_add_left hc _).trans_le (Nat.mul_le_mul_left c (show _ + 1 ≤ x.toRootLayout.length by omega))
/-- b' has more terms, which are worth δ. -/
def _root_.Readable.Binary.V.Adds (b b' : Binary.V) (δ : Hashes → E) : Prop := ∃ l, b' = { b with terms := l ++ b.terms } ∧
  (∀ x ∈ l, b.Open x.1 ∧ x.2.Linear x.1) ∧ ∀ Ω, termsWorth Ω l = δ Ω
end Direct
namespace Binary.V.Adds
open Direct
variable [Setting] {b b' b'' : Binary.V} {δ δ'} (h : b.Adds b' δ)
theorem refl : b.Adds b 0 := ⟨[], rfl, nofun, fun _ => rfl⟩
include h
theorem trans (g : b'.Adds b'' δ') : b.Adds b'' (δ + δ') := by
  obtain ⟨l, rfl, u, v⟩ := h; obtain ⟨l', rfl, u', v'⟩ := g
  exact ⟨l' ++ l, by simp, List.forall_mem_append.2 ⟨u', u⟩, fun Ω => by simp [← v, ← v', termsWorth, add_comm]⟩
theorem congr (e : ∀ Ω, δ Ω = δ' Ω) : b.Adds b' δ' := funext e ▸ h
theorem same : b' = { b with terms := b'.terms } := by obtain ⟨l, rfl, -⟩ := h; rfl
theorem shaped {s} (ok : b.Shaped s) : b'.Shaped s := by
  obtain ⟨l, rfl, u, -⟩ := h
  exact { ok with terms := List.forall_mem_append.2 ⟨fun x m => (u x m).imp_left fun ⟨y, a, d⟩ => (ok.roots y a).1 d, ok.terms⟩ }
theorem worth (μ Ω W) : b'.worth μ Ω W = b.worth μ Ω W + δ Ω := by
  obtain ⟨l, rfl, -, v⟩ := h; simp only [V.worth, onBits, ← v, termsWorth, List.map_append, List.sum_append]; ring
end Binary.V.Adds
namespace Direct
open KL hiding State
open KL.RulesKit Finset Readable.Chain
variable [Setting] [Judge] {b : Binary.V} {q : QueryState.V} {i : IndexState.V} {o : Oracles.V} {s : State} {t : Hashed}
local notation "c" => Setting.parameters.cards
def onWords (t : Hashed) (w : ℕ → ℕ → ℕ → ℕ → E) (Ω : Hashes) : E :=
  ∑ card ∈ range c, ∑ j1 ∈ range t.J1, ∑ a ∈ range t.A, ∑ k ∈ range (t.J2 * t.rows / 2), w card j1 a k * Ω t card j1 a k
theorem wp_weighBlocks {v w Q} (u : WeighsBlocks v t w) (h : ∀ b', 128 ∣ t.J2 * t.rows → b.Open t → b.Adds b' (onWords t w) → Q () (b', q, i, o, s)) :
    wp (weighBlocks.V t v) (b, q, i, o, s) Q := by
  delta weighBlocks.V; wp_steps
  obtain ⟨a, d, e⟩ := of_decide_eq_true ‹_›
  have e : b.Open t := by simpa [Binary.V.Open] using e
  exact h _ a e ⟨[_], rfl, List.forall_mem_singleton.2 ⟨e, .inr ⟨⟨a, d⟩, _, rfl, _, u⟩⟩, fun Ω => (add_zero _).trans (u.value rfl ⟨a, d⟩ _)⟩
theorem wp_weighInRow {w Q} (h : ∀ b', 128 ∣ t.J2 * t.rows → b.Open t →
    b.Adds b' (onWords t fun card j1 a k => w card (t.J2 * t.rows / 2 * (t.A * j1 + a) + k)) → Q () (b', q, i, o, s)) :
    wp (weighWords.V t w) (b, q, i, o, s) Q := by
  delta weighWords.V; wp_step
  refine wp_weighBlocks (fun y aligned inside slices f r len => ?_) h
  choose eq pure_eq eq_val using eqE_pure
  simp only [pure_eq, pure_bind]
  generalize e : ite (t.J1 * y.slices = 1 ∧ 6 ≤ y.size ∧ 64 ∣ t.A) 6 0 = k; generalize e' : (r.drop 6).take y.size = u
  have size : u.length = y.size := by simp [← e']; omega
  obtain ⟨⟨d, hd⟩, ⟨A, hA⟩, one⟩ : (∃ d, y.size = d + k) ∧ 2 ^ k ∣ t.A ∧ (k = 0 ∨ t.J1 = 1 ∧ y.slices = 1) := by
    subst e; split; exacts [⟨Nat.exists_eq_add_of_le' (by omega), by omega, .inr (by simp_all)⟩, by simp]
  obtain ⟨a, ha⟩ := (pow_dvd_pow 2 (show k ≤ y.size by omega)).trans aligned
  have pos := Nat.two_pow_pos k
  rw [hd] at size; rw [hd, pow_add, ha] at inside ⊢; rw [← slices]
  refine congrArg _ (sum_congr rfl fun card h0 => sum_congr rfl fun j1 h1 => sum_congr rfl fun m h2 => sum_congr rfl fun run h3 => ?_)
  rw [sum_range_mul, Nat.mul_div_cancel _ pos, Nat.mul_div_cancel_left _ pos]
  refine sum_congr rfl fun i h4 => ?_
  rw [mem_range] at *
  have lt : a + 2 ^ d * run + i < A := Nat.lt_of_mul_lt_mul_left (a := 2 ^ k) (by nlinarith [Nat.mul_le_mul_left (2 ^ k) (show 2 ^ d * run + i + 1 ≤ 2 ^ d * y.many by nlinarith)])
  rw [clipE_in _ (.cons h0 (.cons ?_ .nil)), eq_val _ _ (by simpa [size])]
  · simp only [onFirst, onNone, mul_sum]
    refine sum_congr rfl fun l h5 => sum_congr rfl fun word h6 => ?_
    rw [mem_range] at h5 h6
    rw [weight_split _ _ h5, eq_val _ _ (by simpa [size]), eq_val _ _ (by rwa [List.length_take_of_le (by omega)]), show 128 * y.slices / 2 = 64 * y.slices by omega,
      show 64 * y.slices * _ + _ = 64 * (2 ^ k * (y.slices * (t.A * j1 + a + 2 ^ d * run + i) + m) + l) + word from ?_]; · ring
    obtain rfl | ⟨u, v⟩ := one
    · rw [show l = 0 by omega]; ring
    · rw [v, show j1 = 0 by omega, show m = 0 by omega]; ring
  obtain rfl | ⟨u, v⟩ := one
  · rw [pow_zero, one_mul] at hA; rw [pow_zero, Nat.div_one, hA]
    nlinarith [Nat.mul_le_mul_left y.slices (show A * j1 + a + 2 ^ d * run + i + 1 ≤ t.J1 * A by nlinarith)]
  · rw [u, v, show j1 = 0 by omega, show m = 0 by omega, hA]; simpa
end Readable.Direct
