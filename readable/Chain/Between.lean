-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps between the stages of a chain, for soundness. -/
import Chain.Grows
import Floats.Wide
noncomputable section
namespace Readable.Direct
open Stand List
attribute [local instance] strictWalk
variable [Setting] [Unclassed] {lo K : ℕ → Prop} {γ γ' : Ghost} {s : Floats.V} {d : Descent.V} {w w' : All}
namespace AtRest
variable (h : AtRest lo K γ s d w)
include h
/-- Numbers of the base that aren't pages' may count as the function's. -/
theorem widen {lo' K' : ℕ → Prop} (new : ∀ i, lo' i → i ≺ γ.base ∧ ∀ x ∈ s.rooted, x.table.id ≠ i) (hard : ∀ i, K' i → lo' i) (old : ∀ i, K i → K' i) :
    AtRest lo' K' γ s d w := { h with
  paged := { h.paged with made x m := (h.paged.made x m).imp_right (.imp_left fun _ u => (new _ u).2 x m rfl) }
  low i u := (new i u).1, hard, weights n u := old n (h.weights n u), reads t a f b i e := old i (h.reads t a f b i e)
  rows i a y b := (h.rows i a y b).imp_left (old i) }
theorem later {d'} (l : γ.Later w γ' w') (fine : γ'.Fine w') (n : d.Near d') (terms : d'.Fine) (alone : d'.shared = [])
    (reads : ∀ t ∈ d'.waiting ++ d'.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, K i) (rows : ∀ i y, w'.1.Has i y → K i ∨ ∃ y, w.1.Has i y) :
    AtRest lo K γ' s d' w' := have e := (near_same n).1; { h with
  fine, terms, alone, reads, between := h.between.later h.fine l fun i y m => (rows i y m).imp (h.low i <| h.hard i ·) id
  paged := h.paged.later l.low l.same.1 l.same.2.2.1, low := l.same.2.2.1 ▸ h.low, served n q m := l.same.1 ▸ (h.served n q (e ▸ m)).past l.low.past
  weights := e ▸ h.weights, rows i b y m := (rows i y m).elim .inl (·.elim (h.rows i (l.same.2.2.1 ▸ b)))
  carried y m := (h.carried y m).imp_right fun a => (l.low.keeps _ a).1 }
theorem hashTables {tables r} : wp (StateT.lift (hashTables.V tables false)) w fun _ w' => ∃ γ', γ.Step w r γ' w' r ∧ w'.1 = w.1 ∧
    AtRest lo K γ' s d w' ∧ ∀ t ∈ tables, Table.asHashed.V t ∈ w'.2.b.hashed :=
  wp_mono (wp_hashTables h.fine) fun _ _ ⟨γ', k, e, _, new⟩ =>
    ⟨γ', k, e, h.later k.later k.fine .refl h.terms h.alone h.reads fun _ _ m => .inr ⟨_, e ▸ m⟩, new⟩
/-- Off K, the function's tables may mean anything. -/
theorem retable {θ} (e : ∀ i, K i ∨ ¬lo i → θ i = γ.θ i) : AtRest lo K { γ with θ } s d w ∧ d.owed θ = d.owed γ.θ := by
  have off i (n : ¬i ≺ γ.base) := e i (.inr fun u => n (h.low i u))
  have page x m := e _ (.inr (h.paged.made x m).2.1)
  refine ⟨{ h with
    fine := { h.fine with rows := fun i y m => ?_, onU := ?_ }
    between := { h.between with syndromes := fun Y m => ?_ }
    paged := { h.paged with rooted x m := (h.paged.rooted x m).imp_right (page x m).trans
                            tested x m := (page x (mem_append_left _ m) ▸ h.paged.tested x m : x.Tested (θ _)) }
    served n q m := (e n (.inl (h.weights n (Option.isSome_of_mem m))) ▸ h.served n q m : Serves' (θ n) ..) },
    owed_reads h.terms fun t a f b i u => e i (.inl (h.reads t a f b i u))⟩
  · have : θ i = γ.θ i := (em _).elim (fun b => (h.rows i b y m).elim (e i <| .inl ·) fun ⟨x, u, v⟩ => v ▸ page x u) (off i)
    obtain ⟨a, b, u⟩ := h.fine.rows i y m; refine ⟨a, ⟨b.z, b.means.trans ?_⟩, u⟩
    simp only [RowValues.V.read, Slab.read, Slab.entry, Table.V.slab, a, this]
  · have := h.fine.onU; revert this; cases w.1.onU; exacts [id, .imp fun _ => .imp fun _ u => { u with }]
  · obtain ⟨a, b, u, v, x, y⟩ := h.between.syndromes Y m
    exact ⟨a, b, u, v, x, (if_pos b).mpr ((off _ u).trans ((if_pos b).mp y))⟩
theorem grows {n} (g : γ.Grows n w γ' w') (fine : γ'.Fine w') (le : w.2.s.count ≤ n) : let new i := n ≤ i ∧ i ≺ γ'.base
    AtRest (fun i => lo i ∨ new i) (fun i => K i ∨ new i) γ' s d w' ∧ d.owed γ'.θ = d.owed γ.θ := by
  intro new
  have old i (u : i ≺ γ.base) : ¬new i := fun v => ((u.trans_le h.fine.base).trans_le le).not_ge v.1
  have hard i (k : K i) := g.old i (.inr (h.low i (h.hard i k)))
  have page x m := g.old _ (.inr (h.paged.made x m).2.2)
  exact ⟨{ h with
    fine, between := g.between h.between h.fine le
    paged := ⟨h.paged.newest, fun x m => let ⟨a, b, u⟩ := h.paged.made x m; ⟨a, (·.elim b (old _ u)), g.base.1 u⟩, fun x m =>
      let ⟨a, b⟩ := h.paged.rooted x m; let ⟨u, v⟩ := g.low.past.hashed _ a; ⟨u, by rw [page x m, b, under_congr v]⟩,
      fun x m => page x (mem_append_left _ m) ▸ h.paged.tested x m⟩
    low i u := u.elim (g.base.1 <| h.low i ·) And.right, hard i := .imp_left (h.hard i)
    served n q m := hard n (h.weights n (Option.isSome_of_mem m)) ▸ (h.served n q m).past g.low.past
    weights n u := .inl (h.weights n u), reads t a f b i u := .inl (h.reads t a f b i u)
    rows i b y m := (g.rows i y m).elim (fun m => (g.base.2 b).elim (fun u => (h.rows i u y m).imp_left .inl) (.inl <| .inr ⟨·, b⟩)) (.inl <| .inr ·)
    carried y m := (h.carried y m).imp_right fun a => (g.low.keeps _ a).1 }, owed_reads h.terms fun t a f b i u => hard i (h.reads t a f b i u)⟩
/-- Steps of the descent, whose new terms and row values read K. -/
theorem descended {A r d' R} (n : d.Near d') (k : @StandsOn _ strictWalk (Ground γ w A) d' w' R) (alone : d'.shared = []) (e : R γ.θ = r)
    (reads : ∀ t ∈ d'.waiting ++ d'.large, ∀ f ∈ t.factors, ∀ i ∈ f.1.reads, K i) (rows : ∀ i y, w'.1.Has i y → K i ∨ ∃ y, w.1.Has i y) :
    ∃ γ', γ.Later w γ' w' ∧ AtRest lo K γ' s d' w' ∧ (γ'.Holds w' (d'.owed γ'.θ + r) → A) :=
  let ⟨γ', l, f, a, _⟩ := k.2.2; ⟨γ', l, h.later l f n k.1 alone reads rows, fun u => a (by beta_reduce; rwa [e, add_comm, ← l.same.1])⟩
theorem stands {A : Prop} {R : Rider} (a : γ.Holds w (d.owed γ.θ + R γ.θ) → A) : @StandsOn _ strictWalk (Ground γ w A) d w R :=
  ⟨h.terms, ⟨fun n q m => (h.served n q m).takes, fun n q m => (h.served n q m).tiles⟩,
    by rw [Descent.V.readings, h.alone]; exact .start h.fine fun u => a (by rwa [add_comm])⟩
end AtRest
end Readable.Direct
