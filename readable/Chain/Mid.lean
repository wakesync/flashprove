-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A planned stage of long requests, for soundness. -/
import Chain.Account
import Chain.Between
import Floats.Mid
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List Bfloat Stand
variable [Setting] [Unclassed] [Bfloat]
/-- In the base, and no page. -/
def Spare (γ : Ghost) (s : Floats.V) (i : ℕ) : Prop := i ≺ γ.base ∧ ∀ x ∈ s.rooted, x.table.id ≠ i
theorem spare {lo K γ s d w i} (h : AtRest lo K γ s d w) (k : lo i) : Spare γ s i := ⟨h.low i k, fun x m e => (h.paged.made x m).2.1 (e ▸ k)⟩
/-- The stage runs x, completed as z. Beside, it hashes the newest tables, closes shut, keeps kept, and has extra constraints. -/
structure Dues (x z : Plan.V) (D : Readable.Due.V) (newest shut kept : List Table.V) (extra : List Tensor.V) (H : List Hashed) : Prop where
  (closing : ∀ t, t ∈ D.closing ↔ t ∈ z.closing.map (·.toGrid.table) ++ shut) (laid : D.laid ++ D.held ⊆ z.ahead ++ z.behind ++ newest)
  roots : ∀ t ∈ x.ahead ++ x.behind ++ newest, t ∈ D.laid ++ D.held ∨ Table.asHashed.V t ∈ H
  (rules : D.rules = x.due.map (·.toP)) (exact : ∀ a, a ∈ D.exact ↔ a ∈ z.exact ++ extra)
  (stays : ∀ i, D.stays i ↔ i ∈ x.stays ++ kept.map (·.id)) (apart : ∀ t ∈ kept, ∀ u ∈ shut, u.id ≠ t.id)
namespace Account
variable (X : Account) (A : Hashes → Prop) (rooted loose : List ℕ) (E : List Table.V) (m : ℕ) (v : Direct.F) (γ : Ghost) (s : Floats.V)
  (d : Descent.V) (w : All)
def Late (t : Table.V) : Prop := t.Plain ∧ t.hashed ∧ t.coded = [] ∧ X.lo ≤ t.id
/-- **Between stages.** The chain's own tables E are under roots. A claim that is worth v more than its terms gives A. -/
structure Held : Prop where
  rest : AtRest (Spare γ s) (fun i => Spare γ s i ∧ i < m ∧ (i < X.lo → i ∈ rooted ∨ (d.commitments i).isSome)) γ s d w
  (low : ∀ i < X.lo, Spare γ s i) (weights : ∀ i, (d.commitments i).isSome → i ∈ X.weights) (mark : X.lo ≤ m ∧ m ≤ w.2.s.count)
  refs : ∀ Ω, Alike w Ω γ.Ω → ∀ i ∈ X.weights ++ rooted ++ loose, γ.θ i = X.ref Ω i
  roots : ∀ y ∈ X.ys, y.id ∈ rooted → Table.asHashed.V y.toGrid.table ∈ w.2.b.hashed
  late : ∀ t ∈ E, X.Late t ∧ γ.Roots w t ∧ Spare γ s t.id ∧ t.id < m
  carried : ∀ z ∈ s.carried, X.Blind z.x ∧ z.x.reads ⊆ rooted ++ loose
  holds : γ.Holds w (d.owed γ.θ + v) → X.One → s.Owes (up X.named γ.θ) γ.μ → ∀ Ω, Alike w Ω γ.Ω → A Ω
/-- The constraint holds of the references and these tables. -/
def Zero (N : List Table.V) (Ω : Hashes) (a : Tensor.V) : Prop := ∀ Θ, (∀ t ∈ N, Θ t.id = (.lift <| t.under Ω ·)) →
  (∀ i < X.lo, Θ i = X.exact Ω i) → ∀ η, InRange η → a.val Θ η = 0
def Extra (N : List Table.V) (a : Tensor.V) : Prop := a.Good ∧ Tensor.reads.V a ⊆ N.map (·.id) ++ (rooted ++ loose) ∧
  ∀ Θ Θ', Akin X.all Θ Θ' → ∀ η, InRange η → a.val Θ η = a.val Θ' η
def wider (fresh : List Table.V) (Ω : Hashes) : Tabs Direct.F := fun i =>
  if i < X.lo then X.ref Ω i else (fresh.find? (·.id = i)).elim (γ.θ i) (·.under Ω)
variable {X A rooted loose E m v γ s d w} (R : X.Ready) {x z : Plan.V} {S : Sites.V} {r : Relation.V} {own : List ℕ}
include R
theorem Ready.source {k y u} (h : X.Origin k y ∧ ∀ Ω, Alike w Ω γ.Ω → γ.ref y.id = X.ref Ω y.id) : (X.given u own).Source γ w k y :=
  ⟨h.1, fun Ω a => (h.2 Ω a).trans ((R.off (R.table h.1.1)).2.trans (R.off (R.table h.1.1)).2.symm)⟩
/-- **A stage**: what it needs, and what follows. -/
theorem Held.stage (h : X.Held A rooted loose E m v γ s d w) (T : X.Staged own rooted loose x) (roots : X.Rooting x) {n n' numbers D N shut kept extra}
    (C : Completed x.bare S r n n' z numbers) (is : Dues x z D N shut kept extra w.2.b.hashed) (among : shut ++ kept ⊆ E ++ N)
    (aux : ∀ t ∈ r.tables ++ numbers, t.Good ∧ t.hashed ∧ t.toGrid.table.coded = [] ∧ t.toGrid.card = Model.card ∧ t.rules = [] ∧ t.wholes = [])
    (newest : ∀ t ∈ N, X.Late t) {fresh} (e : fresh = (r.tables ++ numbers).map (·.toGrid.table) ++ N) (apart : (fresh.map (·.id)).Nodup)
    (new : ∀ t ∈ fresh, m ≤ t.id ∧ Spare γ s t.id) (more : ∀ a ∈ extra, X.Extra rooted loose N a)
    (known : ∀ a ∈ D.named, (a ∈ X.named ∨ Linking w a) ∧ (a.carried → a.reads ⊆ x.stays ++ x.loose)) (last : D.copies ⊆ w.1.copies.map (·.pieces.id))
    (right : ∀ k ∈ w.1.copies, k.source.isSome → ∀ u, (X.given u []).Copies γ w (Doubled S r) k) : let ref := X.wider γ fresh
    (Refs (fun i => Spare γ s i ∧ i < m ∧ (i < X.lo → i ∈ rooted ∨ (d.commitments i).isSome)) γ w D.closing D.laid ref ∧
      Due.V.Fine { D with held := [] } (Spare γ s) d w ∧ weightsOf D.named ⊆ weightsOf X.named ∧ ∀ Ω i, D.stays i → ∀ l, Direct.Bit (ref Ω i l)) ∧
    ∀ [Behind] duty extras y p γ' Ω₁ v' (P G : Prop), Rested (Spare γ s) γ s d w D (ref Ω₁) Ω₁ duty extras y p γ' → let Θ := up X.named γ'.θ
      (γ'.Holds p.2.2 (p.2.1.owed γ'.θ + v') → Limbed X.named γ'.θ → p.1.Owes Θ γ'.μ → P → Back γ (d.owed γ.θ + v) w D.closing (ref Ω₁) γ'.θ ∧
        (∀ a ∈ D.rules, a.Zero γ'.θ) ∧ (∀ a ∈ D.exact, ∀ η, InRange η → a.val Θ η = 0) ∧ G ∧ s.Owes Θ γ.μ) →
      X.Held (fun Ω => P → A Ω ∧ (G ∧ ∀ i ∈ X.integers ++ x.roots rooted, γ'.θ i = X.ref Ω i) ∧ X.Shown Ω x ∧ ∀ a ∈ extra, X.Zero N Ω a)
        x.stays x.loose kept p.2.2.2.s.count v' γ' p.1 p.2.1 p.2.2 ∧ (∀ Ω, Alike p.2.2 Ω γ'.Ω → ∀ i ∈ own, γ'.θ i = X.ref Ω i) ∧
      ∀ k ∈ y.1, ∀ u ∈ z.closing, some u.id = k.source.map (·.id) → X.Origin k u ∧ ∀ Ω, Alike p.2.2 Ω γ'.Ω → γ'.ref u.id = X.ref Ω u.id := by
  intro ref; have Q := R.ready 0 own; have U := T.staged; have P₀ := R.plated
  have high t (k : t ∈ fresh) : X.lo ≤ t.id := h.mark.1.trans (new t k).1
  have due := Q.due U C (fun t k => high _ (e ▸ mem_append_left _ (mem_map_of_mem k))) (fun a k => (known a k).1) last
    fun i k => mem_append_left _ (h.weights i k)
  obtain ⟨others, exact, perm, rfl⟩ := C.same
  have sub t (k : t ∈ others) : t.toGrid.table ∈ fresh := e ▸ mem_append_left _ (mem_map_of_mem (perm.subset k))
  replace aux t (k : t ∈ others) := aux t (perm.subset k)
  have at₁ Ω t (k : t ∈ fresh) : ref Ω t.id = t.under Ω := by
    refine (if_neg (high t k).not_gt).trans ?_
    cases c : fresh.find? _; · simpa using find?_eq_none.1 c t k
    rw [inj_on_of_nodup_map apart k (mem_of_find?_eq_some c) (of_decide_eq_true (find?_some c :)).symm]; rfl
  have at₀ Ω i (a : X.lo ≤ i) (b : i < m) : ref Ω i = γ.θ i := (if_neg a.not_gt).trans (by
    rw [find?_eq_none.2 fun t k => by have := (new t k).1; simp; omega]; rfl)
  have late t (k : t ∈ shut ++ kept) : X.Late t ∧ Spare γ s t.id ∧ (∀ u ∈ others, u.id ≠ t.id) ∧ (∀ Ω l, Direct.Bit (ref Ω t.id l)) ∧
      ∀ Ω, Alike w Ω γ.Ω → ref Ω t.id = t.under Ω := by
    obtain k | k := mem_append.1 (among k)
    · obtain ⟨a, b, c, f⟩ := h.late t k; have g Ω := (at₀ Ω _ a.2.2.2 f).trans b.2.2.2
      exact ⟨a, c, fun u j => (f.trans_le (new _ (sub u j)).1).ne', fun Ω l => g Ω ▸ under_bit .., fun Ω j => (g Ω).trans (under_congr (j _ b.2.2.1)).symm⟩
    have j : t ∈ fresh := e ▸ mem_append_right _ k
    refine ⟨newest t k, (new t j).2, fun u i => ?_, fun Ω l => at₁ Ω t j ▸ under_bit .., fun Ω _ => at₁ Ω t j⟩
    rw [e, map_append] at apart
    exact (nodup_append.1 apart).2.2 _ (mem_map_of_mem (mem_map_of_mem (perm.subset i))) _ (mem_map_of_mem k)
  have part := @x.part
  have lt {y} (k : y ∈ x.closing) : y.id < X.lo := Q.low.2.1 y (U.closes k)
  have cases {p : Table.V → Prop} (a : ∀ y ∈ x.closing, p y.toGrid.table) (b : ∀ y ∈ others, p y.toGrid.table) (c : ∀ t ∈ shut, p t) :
    ∀ t ∈ D.closing, p t := fun t k => (mem_append.1 ((is.closing t).1 k)).elim
      (fun k => let ⟨y, j, e⟩ := mem_map.1 k; e ▸ (mem_append.1 j).elim (a y) (b y)) (c t)
  have stay i (k : i ∈ x.bare.left (X.weights ++ own)) : i < X.lo ∧ ∀ t ∈ D.closing, t.id ≠ i :=
    have u := Q.stay U (fun t j => high _ (sub t j)) i k; ⟨u.1, fun t j => (mem_append.1 ((is.closing t).1 j)).elim (u.2 t)
      fun j => (u.1.trans_le (late t (mem_append_left _ j)).1.2.2.2).ne'⟩
  have keep t (k : t ∈ kept) : ∀ u ∈ D.closing, u.id ≠ t.id := have j := late t (mem_append_right _ k)
    cases (fun y i => ((lt i).trans_le j.1.2.2.2).ne) j.2.2.1 (is.apart t k)
  refine ⟨⟨⟨cases (fun y k => ⟨(U.closing y k).2.2.2.2.elim (And.elim (P₀.tables y (U.closes k)).1.decoded) (P₀.plain (U.closes k) <| .inr ·),
      (h.low _ (lt k)).1, fun j => ?_⟩) (fun y k => ⟨(aux y k).1.plain (aux y k).2.2.1, (new _ (sub y k)).2.1, fun _ => (aux y k).2.1⟩)
      fun t k => have j := late t (mem_append_left _ k); ⟨j.1.1, j.2.1.1, fun _ => j.1.2.1⟩, fun t k => ?_,
      fun Ω a => ⟨cases (fun y k => ?_) (fun y k => (if_pos (aux y k).2.1).mpr (at₁ Ω _ (sub y k)))
        fun t k => have j := late t (mem_append_left _ k); (if_pos j.1.2.1).mpr (j.2.2.2.2 Ω a), fun i k => ?_⟩⟩,
    ⟨rfl, is.rules ▸ forall_mem_map.2 fun a k => (T.due a k).1.toP.sound, last, fun _ _ _ a b c f => { due.1.inputs _ _ _ a b c f with
      rules u k := (mem_append.1 ((is.exact u).1 k)).elim (C.good u) (more u · |>.1) }, fun i k => ?_⟩, due.2, fun Ω i k l => ?_⟩, ?_⟩
  · exact by_contra fun n => P₀.bound U (mem_append.2 ((j.2.2 (lt k)).symm.imp (mem_append_left _ <| h.weights _ ·) (mem_append_right _)))
      (P₀.free U (mem_append_left _ ((if_neg n).mp (part k))))
  · have j t (k : t ∈ r.tables ++ numbers) := ((aux t (perm.symm.subset k)).1.plain (aux t (perm.symm.subset k)).2.2.1).paged
    replace k := is.laid (mem_append_left _ k); revert t
    simp only [Bill.Rooting, forall_mem_append, forall_mem_map] at j roots ⊢
    exact ⟨⟨fun t k => (roots.1 t k).1, ⟨j.1, fun t k => (roots.2 t k).1⟩, j.2⟩, fun t k => (newest t k).1.paged⟩
  · have e : ref Ω y.toGrid.table.id = _ := if_pos (lt k)
    simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, e, Account.ref] using (R.ready _ []).refers (Ω := Ω) (U.closes k) (U.closing y k).1
  · by_cases c : i < X.lo; swap; · exact at₀ Ω i (not_lt.1 c) k.2.1
    exact (if_pos c).trans (h.refs Ω a i (mem_append_left _ (mem_append.2 ((k.2.2 c).symm.imp_left (h.weights i))))).symm
  · by_cases c : i ∈ kept.map (·.id); · obtain ⟨t, j, rfl⟩ := mem_map.1 c; exact ⟨(late t (mem_append_right _ j)).2.1, keep t j⟩
    exact (stay i (mem_append_left _ (mem_append.2 (k.symm.imp (mem_append_left _ <| h.weights i ·)
      fun k => (mem_append.1 ((is.stays i).1 k)).resolve_right c)))).imp_left (h.low i)
  · obtain k | k := mem_append.1 ((is.stays i).1 k); swap; · obtain ⟨t, j, rfl⟩ := mem_map.1 k; exact (late t (mem_append_right _ j)).2.2.2.1 Ω l
    obtain ⟨y, j, rfl⟩ := mem_map.1 (U.stays k); rw [mem_filter] at j
    rw [show ref Ω y.id = _ from if_pos (Q.low.2.1 y j.1), R.ref_at j.1 j.2]; exact under_bit ..
  rintro _ _ _ y ⟨s', d', w'⟩ γ' Ω₁ v' P G ⟨com, rest, ⟨past, root, refs⟩, -, copies, sources, carried, -, -⟩ Θ back
  dsimp only at *
  have old : Alike w Ω₁ γ.Ω := fun u k => (root u (mem_append_left _ k)).2.symm.trans (past.hashed u k).2
  have laid t (k : t ∈ _) := mem_append.2 ((is.roots t k).symm.imp_right mem_map_of_mem)
  have held y (j : y ∈ X.ys) (k : y.id ∈ x.roots rooted) := root (Table.asHashed.V y.toGrid.table) <| by
    refine (mem_append.1 k).elim (fun k => ?_) fun k => mem_append_left _ (h.roots y j k)
    obtain ⟨t, a, e⟩ := mem_map.1 k; obtain ⟨-, u, c, f⟩ := roots t a
    rw [inj_on_of_nodup_map P₀.nodup j c (e.symm.trans (congrArg (·.id) f).symm), f]; exact laid t (mem_append_left _ a)
  have fixed Ω (a : Alike w' Ω γ'.Ω) := R.fixed T fun y j k => (a _ (held y j k).1).trans (held y j k).2
  have stays i k : γ'.θ i = X.ref Ω₁ i := ((refs i (h.low i (stay i k).1)).2 (stay i k).2).trans (if_pos (stay i k).1)
  have now Ω a i k := (stays i k).trans (fixed Ω a i (mem_append_right _ k)).symm
  have under i (k : Spare γ s i) := (rest.low i k).trans_le rest.fine.base
  refine ⟨⟨rest.widen (fun _ => id) (fun _ => And.left) fun i k => ⟨spare rest (rest.hard i k), under i (rest.hard i k), fun c => com ▸ k.imp_left fun k =>
      (mem_append.1 ((is.stays i).1 k)).resolve_right fun k => let ⟨t, j, e⟩ := mem_map.1 k; c.not_ge (e ▸ (late t (mem_append_right _ j)).1.2.2.2)⟩,
    fun i c => spare rest (h.low i c), com ▸ h.weights, ⟨h.mark.1.trans (h.mark.2.trans past.choose_spec.1.count), le_rfl⟩,
    fun Ω a i k => now Ω a i ((((sublist_append_left ..).append_right _).append_right _).subset k), fun y j k => (held y j (U.roots.symm.subset (mem_append_right _ k))).1,
    fun t k => ?_, fun u j => ?_, fun holds one owes Ω a p => ?_⟩, fun Ω a i k => now Ω a i (by simp [Plan.V.left, k]), fun k j u n e => ?_⟩
  · obtain ⟨a, b, -, -, c⟩ := late t (mem_append_right _ k)
    have u := root _ ((mem_append.1 (among (mem_append_right _ k))).elim (fun j => mem_append_left _ (h.late t j).2.1.2.2.1) (laid t <| mem_append_right _ ·))
    exact ⟨a, ⟨a.2.2.1, rest.low _ b, u.1, ((refs _ b).2 (keep t k)).trans ((c _ old).trans (under_congr u.2).symm)⟩, spare rest b, under _ b⟩
  · obtain ⟨k | k, off⟩ := carried u j; swap; · exact ⟨(Q.blind (known _ k).1).2, (known _ k).2 (rest.carried u j).1.carried⟩
    refine (h.carried u k).imp_right fun sub i c => ?_
    have no {p} (k : i ∈ ids (x.closing.filter p)) : False := let ⟨y, k, e⟩ := mem_map.1 k
      off _ ((is.closing _).2 (mem_append_left _ (mem_map_of_mem (mem_append_left _ (mem_of_mem_filter k))))) (e ▸ c : y.id ∈ _)
    exact mem_append.2 ((mem_append.1 (sub c)).imp (fun k => (mem_append.1 (U.roots.subset (mem_append_right _ k))).resolve_left no)
      fun k => (mem_append.1 (U.loose k)).resolve_left no)
  · have Q := R.ready (X.imp (X.toBill.exact Ω₁)) own
    obtain ⟨⟨clean, hashed, back⟩, zero, exacts, g, owes⟩ := back holds (fun u k => by
      rw [(stays _ (mem_append_left _ (mem_append_left _ (Q.weights u k).1))).trans (Q.ref_low (Q.weights u k).2)]; exact (Q.one one).1 u k) owes p
    have both i (c : Spare γ s i) (n : ∀ t ∈ D.closing, t.id = i → t.hashed) : γ'.θ i = ref Ω₁ i :=
      by_contra fun ne => ne ((refs i c).2 fun t k e => ne (e ▸ hashed t k (n t k e)))
    have same i (c : i < X.lo) (n : i ∉ x.prescribed) : γ'.θ i = X.ref Ω₁ i := (both i (h.low i c) (cases (fun y k e => by_contra
      fun u => n (e ▸ (if_neg u).mp (part k))) (fun y k _ => (aux y k).2.1) fun t k _ => (late t (mem_append_left _ k)).1.2.1)).trans (if_pos c)
    have down t (k : t ∈ _) (le : X.first ≤ t.id) := down_up (Q.off le) (clean t k).2
    have shut y (k : y ∈ x.closing ++ others) := mem_append_left (w.1.copies.map (·.pieces)) ((is.closing _).2 (mem_append_left _ (mem_map_of_mem k)))
    have at' y (k : y ∈ x.closing ++ others) (G : y.Good) (p) (c : y.toGrid.card = Model.card) (le : X.first ≤ y.id) :=
      at_of_clean (c ▸ Q.cards) G p tame_up (clean_congr (clean _ (shut y k)).1 (down _ (shut y k) le))
    have whole i (k : i ∈ X.integers ++ x.roots rooted) : γ'.θ i = X.ref Ω₁ i := same i (R.under T (R.within T (.inl k))) fun c =>
      P₀.bound U (mem_append.2 ((mem_append.1 k).imp_left (U.whole ·))) (P₀.free U (mem_append_left _ c))
    obtain ⟨e₁, e₂⟩ := C.sound _ tame_up fun a k => exacts a ((is.exact a).2 (mem_append_left _ k))
    rw [forall_mem_append] at e₁ e₂
    have dues u (k : u ∈ x.due) η (i : InRange η) : Vanishes (u.val Θ η) := by
      rw [Vanishes, ← tensorVal_toP _ (T.due u k).1, ← zero _ (is.rules ▸ mem_map_of_mem k) η i]
      refine (T.due u k).1.toP.val_reads fun j c => (R.dueIn T k (toP_tensorReads ▸ c)).elim (fun c => ?_) fun c => ?_
      · rw [whole j c]; refine .trans ?_ (Q.down U c); rw [← Q.up_ref]; unfold tabsP Θ; rw [up_congr (whole j c)]; rfl
      obtain ⟨y, o, rfl⟩ := mem_map.1 c; replace c := mem_of_mem_filter o
      exact down _ (shut y (mem_append_left _ c)) (P₀.tables y (U.closes c)).2.1
    obtain ⟨akin, shown⟩ := R.shown T one same ⟨fun y k => let ⟨c, p, q, _⟩ := U.closing y k; let u := P₀.tables y (U.closes k)
      at' y (mem_append_left _ k) u.1 ⟨p, q⟩ c u.2.1, dues, e₁.1, e₂.2⟩
    have was j (c : j ∈ rooted ++ loose) : j < X.lo ∧ ∀ Ω, Alike w Ω γ.Ω → (X.under Ω₁ own).beside Ω₁ Θ j = X.exact Ω j := by
      have l := R.under T (R.was T c); have c := append_assoc .. ▸ mem_append_right X.weights c
      exact ⟨l, fun Ω a => by rw [Q.beside_eq, if_pos l, ← R.up_ref, up_congr ((h.refs _ a j c).symm.trans (h.refs _ old j c)), R.up_ref]; rfl⟩
    have a' : Alike w Ω γ.Ω := fun u k => (a u (past.hashed u k).1).trans (past.hashed u k).2
    refine ⟨h.holds (back fun k j c => ?_) one (fun u k => (owes u k).imp_right (right_congr (h.rest.carried u k).1 fun η i => ?_)) Ω a',
      ⟨g, fun i k => (whole i k).trans (fixed Ω a i (R.within T (.inl k))).symm⟩, shown Ω (fixed Ω a), fun u k Θ' b c η i => ?_⟩
    · obtain ⟨-, of, -, rider, -⟩ := h.rest.between.copies k j; obtain ⟨_, -, e, -⟩ := of.pieces
      have n := mem_append_right D.closing (mem_map_of_mem (f := (·.pieces)) j)
      have u := down _ n (e ▸ Q.low.1.trans (not_lt.1 fun c => rider (h.low _ c).1))
      refine is_congr (right k j c _ _ old _ tame_up (Q.grids one fun i c => up_congr ((same i (c.trans_le Q.low.1) fun k => ?_).trans (Q.ref_low c))) akin
        (clean_congr (clean _ n).1 u) fun η i => ⟨fun t k => ?_, fun y k c => e₂.1 y ?_ η i, fun c k v n => e₁.2 v (mem_flatMap.2 ⟨c, k, n⟩) η i⟩)
        (e ▸ u).symm fun _ _ => rfl
      · obtain ⟨y, o, rfl⟩ := mem_map.1 k; exact c.not_ge (P₀.tables y (U.closes (mem_of_mem_filter o))).2.1
      · replace k := perm.symm.subset (mem_append_left _ k); obtain ⟨G, -, -, c, p⟩ := aux t k
        exact at' t (mem_append_right _ k) G p c (Q.low.1.trans (high _ (sub t k))) η i
      · obtain ⟨t, c, e⟩ := mem_map.1 c; exact mem_flatMap.2 ⟨t, c, mem_on.2 ⟨k, e.symm⟩⟩
    · rw [(h.carried u k).1 _ _ akin η i]
      refine congrFun ((h.rest.carried u k).1.good.fine.reads _ _ fun j c => ?_) _
      replace c := (h.carried u k).2 c
      rw [(was j c).2 _ old, ← R.up_ref, up_congr (h.refs _ old j (append_assoc .. ▸ mem_append_right _ c))]
    · obtain ⟨G, reads, blind⟩ := more u k
      rw [← exacts u ((is.exact u).2 (mem_append_right _ k)) η i, blind _ _ akin η i]
      refine G.val_reads fun j q => (mem_append.1 (reads q)).elim (fun q => ?_) fun q => (c j (was j q).1).trans ((was j q).2 Ω a').symm
      obtain ⟨t, o, rfl⟩ := mem_map.1 q; have f : t ∈ fresh := e ▸ mem_append_right _ o; have l := root _ (laid t (mem_append_right _ o))
      have := (both _ (new t f).2 (cases (fun y k e => absurd (e.symm.trans_lt (lt k)) (high t f).not_gt) (fun y k _ => (aux y k).2.1)
        fun t k _ => (late t (mem_append_left _ k)).1.2.1)).trans (at₁ _ t f)
      rw [Q.beside_eq, if_neg (high t f).not_gt, b t o, under_congr ((a _ l.1).trans l.2), ← this]
      exact (up_bits (Q.off (Q.low.1.trans (high t f))) fun l => this ▸ under_bit ..).symm
  · rw [copies, mem_filter] at j; obtain ⟨t, its⟩ := Option.isSome_iff_exists.1 j.2
    have free := ((rest.between.copies k j.1).2.1.own _ its).2.1
    obtain ⟨y, c, rfl⟩ := cases (p := fun t => t.hashed = false → ∃ y ∈ x.closing, y.toGrid.table = t) (fun y c _ => ⟨y, c, rfl⟩)
      (fun y c => by simp [(aux y c).2.1]) (fun t c => by simp [(late t (mem_append_left _ c)).1.2.1]) t (sources k (copies ▸ mem_filter.2 j) t its) free
    replace e : u.id = y.id := by simpa [its] using e
    obtain rfl := inj_on_of_nodup_map P₀.nodup (U.closes ((mem_append.1 n).resolve_right fun n => (e ▸ lt c).not_ge (high _ (sub u n)))) (U.closes c) e
    refine ⟨⟨U.closes c, free, (U.closing u c).1, its⟩, fun Ω a => ((refs _ (h.low _ (lt c))).1.trans (if_pos (lt c))).trans (fixed Ω a _ ?_).symm⟩
    exact R.within T (.inr ((if_neg (by simp [free])).mp (part c)))
end Account
end Readable.Direct.Dy
