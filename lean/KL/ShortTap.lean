-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ShortTap.lean: where taps read the pool, and a strand's terms as functions of the pool. -/
import KL.Short
import KL.ShortLaw
set_option linter.unusedSectionVars false
namespace KL
open Finset Function
variable {made : List (ℕ × ℕ × Made)} {e e' : Env} {counts : List ℕ}
def Tap.at (made : List (ℕ × ℕ × Made)) (t : Tap) (e : Env) : ℕ × ℕ := (t.label made, t.aff.val e)
theorem val_strided (c : ℕ) (s : Slide) (ss) : Aff.val e ⟨c, strided (s :: ss)⟩ = c + (s.1 * (e s.2.1 + s.2.2.elim 0 e) + Aff.val e ⟨0, strided ss⟩) := by
  obtain ⟨n, v, _ | j⟩ := s <;> simp [Aff.val, strided, mul_add, add_assoc]
theorem descends_eq (he : Ok e) (he' : Ok e') : ∀ {ss c}, descends ss → Aff.val e ⟨c, strided ss⟩ = Aff.val e' ⟨c, strided ss⟩ →
    ∀ x ∈ ss, e x.2.1 + x.2.2.elim 0 e = e' x.2.1 + x.2.2.elim 0 e'
  | [], _, _, _ => nofun
  | s :: ss, c, h, q => by
    rw [descends, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [val_strided, val_strided, add_right_inj, digit_eq ((Aff.val_le he _).trans_lt h.1) ((Aff.val_le he' _).trans_lt h.1)] at q
    exact List.forall_mem_cons.2 ⟨q.1, descends_eq he he' h.2 q.2⟩
theorem Tap.mem_vars {t : Tap} {v} : v ∈ t.aff.vars ↔ ∃ x ∈ t.slides, v = x.2.1 ∨ x.2.2 = some v := by
  simp only [Aff.vars, aff, strided, List.map_flatMap, List.mem_flatMap]
  exact exists_congr fun ⟨n, u, o⟩ => and_congr_right' (by cases o <;> simp [eq_comm])
theorem Tap.at_eq {t : Tap} (h : t.fits made) (he : Ok e) (he' : Ok e') (q : t.at made e = t.at made e') : ∀ x ∈ t.slides, e x.2.1 + x.2.2.elim 0 e = e' x.2.1 + x.2.2.elim 0 e' :=
  descends_eq he he' (of_decide_eq_true h).1 (congrArg Prod.snd q)
theorem Tap.at_congr (t : Tap) (h : ∀ v ∈ t.aff.vars, e v = e' v) : t.at made e = t.at made e' := Prod.ext rfl (Aff.congr _ h)
theorem Tap.at_ne {a b : Tap} (h : a.apart made b) (he : Ok e) (he' : Ok e') : a.at made e ≠ b.at made e' := fun q => by
  obtain ⟨q, q'⟩ := Prod.ext_iff.1 q
  have := a.aff.val_le he; have := b.aff.val_le he'
  have : a.off ≤ _ := a.aff.c_le e
  have : b.off ≤ _ := b.aff.c_le e'
  have := of_decide_eq_true h
  simp only [Tap.at] at q q'
  omega
theorem Tap.lookup {t : Tap} (h : t.fits made) : ∃ n, made.lookup t.pool = some (t.label made, .bits [n]) ∧ t.aff.most ≤ n := by
  obtain ⟨⟨l, m⟩, a, b⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true h).2
  split at b
  · next n q => exact ⟨n, by rw [label, a]; exact congrArg (fun m => some (l, m)) q, of_decide_eq_true b⟩
  · cases b
theorem Tap.at_in {t : Tap} (h : t.fits made) (fit : ∀ i q, made.lookup i = some q → q.2.fits (counts.getD q.1 0)) (he : Ok e) : inToss counts (t.at made e) := by
  obtain ⟨n, a, b⟩ := lookup h
  have := of_decide_eq_true (fit _ _ a)
  have := t.aff.val_le he
  simp only [volume, List.map, List.prod_cons, List.prod_nil, inToss, Tap.at] at *
  omega
theorem Tap.top_eq (he : Ok e) (he' : Ok e') {v : Var} (h : v.top = 0) : e v = e' v := by have := he v; have := he' v; omega
section
variable {F : Type} [Field F] {X X' : BitPool}
def bitF (X : BitPool) (a : ℕ × ℕ) : F := if X a then 1 else 0
/-- The entry times the bits of the first levels. -/
def Strand.prod (made : List (ℕ × ℕ × Made)) (s : Strand) (y : List ℕ → F) (X : BitPool) : ℕ → Env → F
  | 0, e => y ((s.axes.map radix).map (Aff.val e))
  | t + 1, e => bitF X ((s.tier t).tap.at made e) * prod made s y X t e
theorem Strand.prod_congr (s : Strand) (y : List ℕ → F) : ∀ t, (∀ u < t, X ((s.tier u).tap.at made e) = X' ((s.tier u).tap.at made e)) → s.prod made y X t e = s.prod made y X' t e
  | 0, _ => rfl
  | t + 1, h => by rw [prod, prod, bitF, bitF, h t t.lt_succ_self, prod_congr s y t fun u hu => h u (by omega)]
theorem Strand.entry_congr (s : Strand) (y : List ℕ → F) (h : ∀ v ∈ s.axes.flatten, e v = e' v) : s.prod made y X 0 e = s.prod made y X' 0 e' :=
  congrArg y (List.map_congr_left fun a ha => a.congr fun v hv => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha
    exact h v (List.mem_flatten.2 ⟨g, hg, by simpa using hv⟩))
def betweenF (lo hi : ℤ) (v : F) : Prop := ∃ n : ℤ, lo ≤ n ∧ n ≤ hi ∧ v = n
theorem betweenF.sub {lo hi lo' hi' : ℤ} {x y : F} : betweenF lo hi x → betweenF lo' hi' y → betweenF (lo - hi') (hi - lo') (x - y)
  | ⟨a, _, _, ha⟩, ⟨b, _, _, hb⟩ => ⟨a - b, by omega, by omega, by rw [ha, hb, Int.cast_sub]⟩
end
variable {p : ℕ} [Big p] (gen : ℕ → (ℕ → ℕ) → List ℕ → ZMod p) {σ : Leaves (ZMod p)} {raw : Raw}
theorem Tap.val {t : Tap} (h : t.fits made) (hσ : ∀ i q, made.lookup i = some q → σ i = q.2.val gen (raw q.1)) (he : Ok e) : σ t.pool [t.aff.val e] = bitF (tossBits raw) (t.at made e) := by
  obtain ⟨n, a, b⟩ := lookup h
  rw [hσ _ _ a, bits_val gen (.cons ((t.aff.val_le he).trans b) .nil)]
  simp [flat, bitF, tossBits, Tap.at]
theorem Strand.val (s : Strand) (hσ : ∀ i q, made.lookup i = some q → σ i = q.2.val gen (raw q.1)) (he : Ok e) :
    ∀ t, (∀ u < t, (s.tier u).tap.fits made) → prodF σ 0 (s.factors t) e = s.prod made (σ s.y) (tossBits raw) t e
  | 0, _ => by simp [factors, prod]
  | t + 1, h => by rw [factors, prodF_cons, prod, val s hσ he t fun u hu => h u (by omega), ← Tap.val gen (h t t.lt_succ_self) hσ he]; rfl
/-- The variables ks take the values l. -/
def putAt (e : Env) (ks : List Var) (l : List ℕ) : Env := fun v => if v ∈ ks then envAt ks l v else e v
theorem putAt_off {ks l v} (h : v ∉ ks) : putAt e ks l v = e v := if_neg h
theorem putAt_ok {ks : List Var} {l} (hn : ks.Nodup) (he : Ok e) (hl : l ∈ (box (tops ks)).toFinset) : Ok (putAt e ks l) ∧ ks.map (putAt e ks l) = l := by
  obtain ⟨u, hu, rfl, -⟩ := In.exists_env hn (mem_box.1 (List.mem_toFinset.1 hl)) he
  refine ⟨fun v => ?_, List.map_congr_left fun v h => (if_pos h).trans (envAt_map u h)⟩
  unfold putAt
  split
  · next h => rw [envAt_map u h]; exact hu v
  · exact he v
theorem card_box (shape : List ℕ) : #(box shape).toFinset = volume shape := by rw [List.toFinset_card_of_nodup (box_nodup _), box_length]
end KL
