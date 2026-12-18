-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tables over the dyadic numbers as tables of a stage. -/
import Dyadic.Leads
import Dyadic.CopiesLink
import Dyadic.Clean
noncomputable section
namespace Readable.Direct.Dy
open List Bfloat
variable [Setting] [Bfloat] {all : List Site.V} {ys : List Ruled.V} {y : Ruled.V} {θ θ' : Tabs F} {first n : ℕ}
    (card : y.toGrid.card.size = cardCount)
theorem Ruled.V.Good.decoded (G : y.Good) (h : y.hashed) (c : Ruled.decodes.V y) : y.toGrid.table.Plain := by
  refine (of_decide_eq_true c).elim (G.plain <| isEmpty_iff.1 ·) fun c => ⟨G.grid.plain.1, fun _ => ?_, G.grid.align,
      by simp [G.grid.plain.2]⟩
  obtain ⟨K, m, c⟩ := any_eq_true.1 c; obtain ⟨w, a, r, e⟩ := of_decide_eq_true c
  obtain ⟨P, rfl⟩ : ∃ P : KL.Far.Setting, P.code = K := by
    obtain rfl | m := mem_cons.1 m; exacts [⟨{ g := 0 }, rfl⟩, ⟨{ g := 0, total := true }, (mem_singleton.1 m).symm⟩]
  simp only [form?_formAt, ← w, all_eq_true, contains_iff_mem, beq_iff_eq] at r e ⊢
  exact ⟨h, a, G.grid.plain.2, e ▸ decodes_code r⟩
/-- How the copy k of y, on the axes of t, repeats its source. -/
def Leading (q : Queries.V) (k : Copy.V) (y : Ruled.V) (t : Grid.V) (far : Axes) (σ : List ℕ → List ℕ) : Prop :=
  ∀ θ, Tame θ → k.pieces.Clean (tabsP θ) → (∀ η, InRange η → Narrow t y θ η) ∧ ∀ θ', (k.Is q (tabsP θ) (tabsP θ') → ∀ η,
      Led t far σ η →
    ∀ j < y.toGrid.table.width, t.at θ η j = y.toGrid.at θ' η j ∨ ¬Tame θ') ∧ ∀ Ω, y.toGrid.table.Refers Ω (tabsP θ') →
    (∀ η, Led t far σ η → ∀ j < y.toGrid.table.width, t.at θ η j = y.toGrid.at θ' η j) → k.Is q (tabsP θ) (tabsP θ')
include card
theorem Links.leads {q link d t k stage} (L : Links q link d t y.toGrid) (ok : q.Ok) (O : Copy.V.Of k q.toFolded.tables q.g stage)
    (its : k.source = some y.toGrid.table) (one : k.queried = [d]) (whole : t.table = k.whole) (G : y.Good) :
    t.card = y.toGrid.card ∧ ∃ far σ, Leads link t y.toGrid far σ ∧ Leading q k y t far σ := by
  obtain ⟨far, σ, a, b⟩ := L.lead_to (Nat.pos_of_dvd_of_pos ok.g (by decide)) O its one whole G.grid
  refine ⟨L.same.1, far, σ, a, fun θ T c => ⟨(b θ T).1.1 ((O.clean_iff its).1 c).1,
      fun θ' => ⟨fun is η l j lt => or_iff_not_imp_right.2 fun T' =>
    ((T _ _ rfl).inj (not_not.1 T' _ _ rfl)).1 (((b θ T).2 θ').1 (repeats_of_is O ok its is) η l j lt), fun Ω r e =>
    O.is_of_clean ok its (fun u m => ?_) c (((b θ T).2 θ').2 fun η l j lt => congrArg _ (e η l j lt))⟩⟩⟩
  cases its.symm.trans m; rw [Table.V.Refers, if_neg (by simp [(O.own _ its).2.1])] at r
  exact fun card hc j1 h1 a ha j2 h2 row hr lane hl le => (r.2 j1 h1 j2 h2 a ha card hc lane hl row hr).2 le
end Readable.Direct.Dy
