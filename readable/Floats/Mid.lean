-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A planned stage and a copy, for soundness. -/
import Floats.Taken
import Floats.ExactStage
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Dy
open List Bfloat Stand
attribute [local instance] strictWalk
variable [Setting] [Bfloat]
abbrev Alike (w : All) (Ω Ω' : Hashes) : Prop := ∀ h ∈ w.2.b.hashed, Ω.bits h = Ω'.bits h
/-- The constraints of the last copies hold. -/
def Doubled (S : Sites.V) (r : Relation.V) (Θ : Tabs Dya) : Prop := ∀ η, InRange η → (∀ z ∈ r.tables, z.At Θ false η) ∧
  (∀ y ∈ S.all, y.id ∈ ids r.tables → y.At Θ false η) ∧ ∀ c ∈ S.copies, ∀ a ∈ c.exact, a.val Θ η = 0
theorem right_congr {y : Carried.V} {Θ Θ' v} (f : y.Fine) (e : ∀ η, InRange η → y.x.val Θ (y.x.axes.map η) = y.x.val Θ'
    (y.x.axes.map η))
    (h : y.Right Θ v) : y.Right Θ' v := fun card lt => (h card lt).trans <|
  sumOn_congr (InRange.zero.update (f.card.2 ▸ lt)) fun η r _ => by rw [e η r]
theorem is_congr {k : Copy.V} {q θ θ' ρ ρ'} (h : k.Is q θ ρ) (e : θ' k.whole.id = θ k.whole.id) (u : ∀ d ∈ k.queried,
    ρ' d.table.toTable.id = ρ d.table.toTable.id) :
    k.Is q θ' ρ' := fun d m => by simpa only [Copy.V.source', Slab.entry, Table.V.slab, Placed.V.slab, e, u d m] using h d m
theorem clean_congr {t : Table.V} {θ θ'} (h : t.Clean θ) (e : θ' t.id = θ t.id) : t.Clean θ' := by
  simpa only [Table.V.Clean, Table.V.Columns, Slab.entry, Table.V.slab, e] using h
namespace Bill
variable (X : Bill) (A : Hashes → Prop) (rooted loose : List ℕ) (γ : Ghost) (s : Floats.V) (d : Descent.V) (w : All)
/-- The copy is right if P holds. -/
def Copies (P : Tabs Dya → Prop) (k : Copy.V) : Prop := ∀ Ω, Alike w Ω γ.Ω → ∀ Θ, Tame Θ → Grids X.first X.all Θ →
  Akin X.all Θ (X.beside Ω Θ) → k.pieces.Clean (tabsP Θ) → P Θ → k.Is w.last (tabsP Θ) γ.ref
/-- **Between stages**, open tables are their references, and a true claim gives A. -/
structure Held : Prop where
  (rest : AtRest (· < X.lo) (fun i => i ∈ rooted ∨ (d.commitments i).isSome) γ s d w) (weights : ∀ i, (d.commitments i).isSome →
      i ∈ X.weights)
  refs : ∀ Ω, Alike w Ω γ.Ω → ∀ i ∈ X.weights ++ rooted ++ loose, γ.θ i = X.ref Ω i
  roots : ∀ y ∈ X.ys, y.id ∈ rooted → Table.asHashed.V y.toGrid.table ∈ w.2.b.hashed
  carried : ∀ z ∈ s.carried, X.Blind z.x ∧ z.x.reads ⊆ rooted ++ loose
  holds : γ.Holds w (d.owed γ.θ) → X.One → s.Owes (up X.named γ.θ) γ.μ → ∀ Ω, Alike w Ω γ.Ω → A Ω
/-- The source of a new copy. -/
def Source (k : Copy.V) (y : Ruled.V) : Prop := X.Origin k y ∧ ∀ Ω, Alike w Ω γ.Ω → γ.ref y.id = X.ref Ω y.id
variable {X A rooted loose γ s d w} (R : X.Ready) {x z : Plan.V} {S : Sites.V} {r : Relation.V}
include R
theorem Ready.copies {k y c u more far σ} (B : Direct.Between γ w) (m : k ∈ w.1.copies) (y₀ : X.Source γ w k y)
    (C : Copied X.first X.all y far σ c u more)
    (e : Leading w.last k y c.toGrid far σ)
    (sub : u ∈ r.tables ∧ more ⊆ S.all ∧ c ∈ S.copies) : X.Copies γ w (Doubled S r) k := fun Ω a Θ t G akin clean P => by
  obtain ⟨⟨m', free, card, its⟩, ref⟩ := y₀; obtain ⟨narrow, is⟩ := e Θ t clean
  refine is_congr ((is _).2 Ω (R.plated.refers (card ▸ R.cards) m' free Ω) fun η l => C.forced R.plated m' free t G akin l
      (narrow η l.1) ((P η l.1).1 u sub.1)
    (fun v n => (P η l.1).2.1 v (sub.2.1 n) (C.its v n ▸ mem_map_of_mem sub.1)) ((P η l.1).2.2 c sub.2.2)) rfl fun q n => ?_
  have : q.table.toTable = y.toGrid.table := mem_singleton.1 (((B.copies k m).2.1.own _ its).1 ▸ mem_map_of_mem n)
  rw [this]; refine (ref Ω a).trans ((if_pos (mem_map_of_mem (mem_filter.2 ⟨m', by simp [free]⟩))).trans (funext fun l => ?_))
  exact congrArg (Dya.into Direct.F <| · l) (R.beside_eq.trans (if_pos (R.low.2.1 y m'))).symm
/-- **A stage.** -/
theorem Held.stage [Unclassed] (h : X.Held A rooted loose γ s d w) (far : Distant) (T : X.Staged rooted loose x)
    (roots : X.Rooting x) {n n' numbers named copies after}
    (C : Completed x S r n n' z numbers) (apart : (ids (r.tables ++ numbers)).Nodup)
    (aux : ∀ t ∈ r.tables ++ numbers, (t.Good ∧ t.hashed ∧ t.toGrid.table.coded = [] ∧ t.toGrid.card = Model.card ∧ t.rules = [] ∧
        t.wholes = []) ∧
      X.lo ≤ t.id ∧ t.id ≺ γ.base)
    (known : ∀ a ∈ named, (a ∈ X.named ∨ Linking w a) ∧ (a.carried → a.reads ⊆ x.stays ++ x.loose))
        (last : copies ⊆ w.1.copies.map (·.pieces.id))
    (right : ∀ k ∈ w.1.copies, k.source.isSome → X.Copies γ w (Doubled S r) k) (G : _ → Tabs Direct.F → Prop)
    (reads : ∀ b θ θ', (∀ i ∈ X.integers ++ x.roots rooted, θ i = θ' i) → G b θ → G b θ')
    (during : ∀ γ w₁ d₁ A d w, Inside γ w₁ d₁ A d w → Goes after d w fun b => Inside γ w₁ d₁ (A ∧ G b γ.θ)) :
    wp (exactPlain.V (z.toDue named copies) after () []) (s, d, w) fun y p => ∃ γ' : Ghost, w.2.Past γ.μ γ.Ω γ'.μ γ'.Ω p.2.2.2 ∧
      X.Held (fun Ω => A Ω ∧ G y.2.1.1 (X.ref Ω) ∧ x.Met (X.exact Ω) false) x.stays x.loose γ' p.1 p.2.1 p.2.2 ∧
      y.1 = p.2.2.1.copies.filter (·.source.isSome) ∧ ∀ k ∈ y.1, ∀ u ∈ z.closing, some u.id = k.source.map (·.id) →
          X.Source γ' p.2.2 k u := by
  have due := R.due T C (fun t m => (aux t m).2.1) (fun a m => (known a m).1) last h.weights
  obtain ⟨more, exact, perm, rfl⟩ := C.same
  replace aux t (m : t ∈ more) := aux t (perm.subset m)
  let ref Ω : Tabs Direct.F := fun i => if i < X.lo then X.ref Ω i else (more.find? (·.id = i)).elim 0 (·.toGrid.table.under Ω)
  have part {y} := x.part (y := y)
  have lt {y} (m : y ∈ x.closing) : y.id < X.lo := R.low.2.1 y (T.closes m)
  have stay := R.stay T fun t m => (aux t m).2.1
  refine wp_mono (h.rest.stage far (ref := ref) (named := X.named) ⟨?_, ?_, fun Ω a => ⟨?_, fun i k => ?_⟩⟩ due.1 due.2
      (fun Ω i k l => ?_) G during) ?_
  · refine forall_mem_map.2 (forall_mem_append.2 ⟨fun y m => ⟨(T.closing y m).2.2.2.2.elim (And.elim (R.plated.tables y
        (T.closes m)).1.decoded) (R.plated.plain (T.closes m) <| .inr ·), h.rest.low _ (lt m), fun k => ?_⟩,
      fun y m => ⟨(aux y m).1.1.plain (aux y m).1.2.2.1, (aux y m).2.2, fun _ => (aux y m).1.2.1⟩⟩)
    by_contra n; have := part m; rw [if_neg n] at this
    exact k.elim (fun k => (R.hard T (by simp [Plan.V.roots, k])).2 this) fun k => (T.low _ (h.weights _ k)).not_ge (R.plated.tables y (T.closes m)).2.1
  · have k t (m : t ∈ r.tables ++ numbers) := ((aux t (perm.symm.subset m)).1.1.plain (aux t (perm.symm.subset m)).1.2.2.1).paged
    simp only [Plan.V.toDue, Rooting, forall_mem_append, forall_mem_map] at k roots ⊢
    exact ⟨fun t m => (roots.1 t m).1, ⟨k.1, fun t m => (roots.2 t m).1⟩, k.2⟩
  · refine forall_mem_map.2 (forall_mem_append.2 ⟨fun y m => ?_, fun y m => (if_pos (aux y m).1.2.1).mpr ((if_neg
        (aux y m).2.1.not_gt).trans ?_)⟩)
    · have e : ref Ω y.toGrid.table.id = _ := if_pos (lt m)
      simpa only [Table.V.Refers, Table.V.Columns, Slab.entry, Table.V.slab, e] using R.refers (Ω := Ω) (T.closes m)
          (T.closing y m).1
    cases e : more.find? _; · simpa using find?_eq_none.1 e y m
    rw [inj_on_of_nodup_map ((perm.map _).nodup_iff.2 apart) m (mem_of_find?_eq_some e) (of_decide_eq_true
        (find?_some e :)).symm]; rfl
  · exact (if_pos (h.rest.hard i k)).trans (h.refs Ω a i (mem_append_left _ (mem_append.2 (k.symm.imp_left (h.weights i))))).symm
  · replace k := of_decide_eq_true k
    obtain ⟨y, m, rfl⟩ := mem_map.1 (T.stays k); rw [mem_filter] at m
    rw [show ref Ω y.id = _ from if_pos (R.low.2.1 y m.1), R.ref_at m.1 m.2]; exact under_bit ..
  rintro ⟨ks, ⟨b, _⟩, _⟩ ⟨s', d', w'⟩ ⟨γ', Ω₁, com, rest, ⟨past, laid, refs⟩, is, sources, carried, back⟩
  dsimp only at *
  have old : Alike w Ω₁ γ.Ω := fun u m => (laid u (mem_append_left _ m)).2.symm.trans (past.hashed u m).2
  have held y (m : y ∈ X.ys) (k : y.id ∈ x.roots rooted) := laid (Table.asHashed.V y.toGrid.table) <| by
    refine (mem_append.1 k).elim (fun k => ?_) fun k => mem_append_left _ (h.roots y m k)
    obtain ⟨t, a, e⟩ := mem_map.1 k; obtain ⟨-, u, c, f⟩ := roots t a
    rw [inj_on_of_nodup_map R.plated.nodup m c (e.symm.trans (congrArg (·.id) f).symm), f]
    exact mem_append_right _ (mem_map_of_mem (mem_append.2 ((mem_append.1 a).imp_right fun a => mem_append_left _
        (mem_append_right _ a))))
  have fixed Ω (a : Alike w' Ω γ'.Ω) := R.fixed T fun y m k => (a _ (held y m k).1).trans (held y m k).2
  have stays i (k : i ∈ x.left X.weights) : γ'.θ i = X.ref Ω₁ i := ((refs i (stay i k).1).2 (stay i k).2).trans (if_pos
      (stay i k).1)
  refine ⟨γ', past, ⟨by simpa only [com, Plan.V.toDue, decide_eq_true_eq] using rest, com ▸ h.weights,
    fun Ω a i k => (stays i k).trans (fixed Ω a i (mem_append_right _ k)).symm, fun y m k => (held y m (T.roots.symm.subset
        (mem_append_right _ k))).1,
    fun v m => ?_, fun holds one owes Ω a => ?_⟩, is, fun k m u n e => ?_⟩
  · obtain ⟨k | k, off⟩ := carried v m; swap; · exact ⟨(R.blind (known _ k).1).2, (known _ k).2 (rest.carried v m).1.carried⟩
    refine (h.carried v k).imp_right fun sub i c => ?_
    have no {p} (m : i ∈ ids (x.closing.filter p)) : False := let ⟨y, m, e⟩ := mem_map.1 m
      off _ (mem_map_of_mem (mem_append_left _ (mem_of_mem_filter m))) (by rwa [← e] at c)
    exact (T.old (sub c)).resolve_left fun u => (mem_append.1 u).elim no no
  · have weights i (m : i ∈ X.weights) : γ'.θ i = X.θ i := (stays i (by simp [Plan.V.left, m])).trans (R.ref_low (T.low i m))
    obtain ⟨⟨clean, hashed, back⟩, zero, exacts, g, owes⟩ := back holds (fun v m => weights _ (R.weights v m).1 ▸
        (R.one one).1 v m) owes
    have same i (c : i < X.lo) (n : i ∉ x.prescribed) : γ'.θ i = X.ref Ω₁ i := by
      refine Eq.trans ?_ (if_pos c : ref Ω₁ i = _)
      by_contra ne; refine ne ((refs i c).2 fun t m e => ne (e ▸ hashed t m ?_))
      obtain ⟨y, k, rfl⟩ := mem_map.1 m
      refine (mem_append.1 k).elim (fun m => by_contra fun u => n (e ▸ (if_neg u).mp (part m))) fun m => (aux y m).1.2.1
    have down t (m : t ∈ _) (le : X.first ≤ t.id) := down_up (R.off le) (clean t m).2
    have at' y (m : y ∈ x.closing ++ more) (G : y.Good) (p) (c : y.toGrid.card = Model.card) (le : X.first ≤ y.id) :=
      have m := mem_append_left _ (mem_map_of_mem m); at_of_clean (c ▸ R.cards) G p tame_up (clean_congr (clean _ m).1
          (down _ m le))
    have whole i (m : i ∈ X.integers ++ x.roots rooted) : i ∈ x.here X.weights ∧ γ'.θ i = X.ref Ω₁ i :=
      let ⟨a, b⟩ := R.hard T m; ⟨a, same i (R.here T i a) b⟩
    obtain ⟨e₁, e₂⟩ := C.sound _ tame_up exacts
    rw [forall_mem_append] at e₁ e₂
    have due v (m : v ∈ x.due) η (i : InRange η) : Vanishes (v.val (up X.named γ'.θ) η) := by
      rw [Vanishes, ← tensorVal_toP _ (T.good v (by simp [m])), ← zero _ (mem_map_of_mem m) η i]
      refine (T.good v (by simp [m])).toP.val_reads fun j k => ?_
      replace k := T.due v (by simp [m]) (toP_tensorReads ▸ k)
      rw [(whole j k).2, ← R.down T k, ← R.up_ref]; unfold tabsP; rw [up_congr (whole j k).2]
    obtain ⟨akin, met⟩ := R.sound T one same ⟨fun y m => let ⟨c, p, q, _⟩ := T.closing y m; let u := R.plated.tables y (T.closes m)
      at' y (mem_append_left _ m) u.1 ⟨p, q⟩ c u.2.1, due, e₁.1, e₂.2⟩
    refine ⟨h.holds (back fun k m c => ?_) one (fun v m => (owes v m).imp_right (right_congr (h.rest.carried v m).1 fun η i =>
        ?_)) Ω
      fun u m => (a u (past.hashed u m).1).trans (past.hashed u m).2, reads _ _ _ (fun i m => (whole i m).2.trans (fixed Ω a i
          (whole i m).1).symm) g,
      R.plated.met T (Tame.reference tame_up) (Tame.reference tame_up) (fun i m =>
          show X.exact _ i = X.exact Ω i by rw [← R.up_ref, ← R.up_ref, up_congr (fixed Ω a i m)]) met⟩
    · obtain ⟨-, of, -, rider, -⟩ := h.rest.between.copies k m; obtain ⟨_, -, e, -⟩ := of.pieces
      have n := mem_append_right ((x.closing ++ more).map (·.toGrid.table)) (mem_map_of_mem (f := (·.pieces)) m)
      have u := down _ n (e ▸ R.low.1.trans (not_lt.1 fun c => rider (h.rest.low _ c)))
      refine is_congr (right k m c _ old _ tame_up (R.grids one fun i c => up_congr ((same i (c.trans_le R.low.1) fun m =>
          ?_).trans (R.ref_low c))) akin
        (clean_congr (clean _ n).1 u) fun η i => ⟨fun t m => ?_, fun y m c => e₂.1 y ?_ η i, fun c m v n => e₁.2 v
            (mem_flatMap.2 ⟨c, m, n⟩) η i⟩)
        (e ▸ u).symm fun _ _ => rfl
      · obtain ⟨y, v, rfl⟩ := mem_map.1 m; exact c.not_ge (R.plated.tables y (T.closes (mem_of_mem_filter v))).2.1
      · replace m := perm.symm.subset (mem_append_left _ m); obtain ⟨⟨G, -, -, c, p⟩, le, -⟩ := aux t m
        exact at' t (mem_append_right _ m) G p c (R.low.1.trans le) η i
      · obtain ⟨t, c, e⟩ := mem_map.1 c; exact mem_flatMap.2 ⟨t, c, mem_on.2 ⟨m, e.symm⟩⟩
    · rw [(h.carried v m).1 _ _ akin η i]
      refine congrFun ((h.rest.carried v m).1.good.fine.reads _ _ fun j c => ?_) _
      replace c := (h.carried v m).2 c
      rw [R.beside_eq, if_pos (R.here T j (mem_append.2 ((T.old c).imp_right fun u =>
          by simp [Plan.V.left, mem_append.1 u]))), ← R.up_ref,
        up_congr (h.refs _ old j (append_assoc .. ▸ mem_append_right _ c))]
  · rw [is, mem_filter] at m; obtain ⟨t, its⟩ := Option.isSome_iff_exists.1 m.2
    have free := ((rest.between.copies k m.1).2.1.own _ its).2.1
    obtain ⟨y, c, rfl⟩ := mem_map.1 (sources k (is ▸ mem_filter.2 m) t its)
    replace c := (mem_append.1 c).resolve_right fun c => by simp [(aux y c).1.2.1] at free
    replace e : u.id = y.id := by simpa [its] using e
    obtain rfl := inj_on_of_nodup_map R.plated.nodup (T.closes ((mem_append.1 n).resolve_right fun n => (e ▸ lt c).not_ge
        (aux u n).2.1)) (T.closes c) e
    refine ⟨⟨T.closes c, free, (T.closing u c).1, its⟩, fun Ω a => ((refs _ (lt c)).1.trans (if_pos (lt c))).trans
        (fixed Ω a _ ?_).symm⟩
    exact mem_append_left _ (mem_append_right _ ((if_neg (by simp [free])).mp (part c)))
end Bill
end Readable.Direct.Dy
