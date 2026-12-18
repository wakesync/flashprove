-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps of the lower layers as steps of S. -/
import Direct.Stages
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {β : Type} {γ γ' γ'' : Ghost} {w w' w'' : All} {μ' : Meanings} {d' : QueryState.V} {o' : Oracles.V} {s' : State}
  {r r' r'' : F} {x : Stage.V} {P P' : Prop}
local notation "OV" => StateT Oracles.V V
abbrev liftO (m : OV β) : StateT Stages.V (StateT Binary.V (StateT QueryState.V (StateT IndexState.V OV))) β := .lift (.lift (.lift (.lift m)))
def All.withO (w : All) (o : Oracles.V) (s : State) : All := (w.1, w.2.b, w.2.d, w.2.i, o, s)
theorem wp_fromD {m : StateT QueryState.V (StateT IndexState.V OV) β} {Q} (h : wp m w.2.2 fun b p => Q b (w.1, w.2.b, p)) :
    wp (StateT.lift (StateT.lift m)) w Q := wp_lift (wp_lift h)
theorem wp_fromO {m : OV β} {Q} (h : wp m (w.2.o, w.2.s) fun b p => Q b (w.withO p.1 p.2)) : wp (liftO m) w Q := wp_fromD (wp_lift (wp_lift h))
theorem wp_fromP {m : V β} {Q} (h : wp m w.2.s fun b s => Q b (w.withO w.2.o s)) : wp (liftO (.lift m)) w Q := wp_fromO (wp_lift h)
section
variable {u v t : Low} {μ μ'' : Meanings} {Ω Ω' Ω'' : Hashes}
theorem Low.Later.refl : u.Later μ Ω μ Ω u := ⟨.refl, le_rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ m => ⟨_, m⟩, fun _ => id, fun _ m => ⟨m, rfl⟩⟩
theorem Low.Later.trans (a : u.Later μ Ω μ' Ω' v) (b : v.Later μ' Ω' μ'' Ω'' t) : u.Later μ Ω μ'' Ω'' t :=
  ⟨a.keeps.trans b.keeps, a.count.trans b.count, b.stack.trans a.stack, fun h => (b.tie (a.tie h ▸ h)).trans (a.tie h),
    fun h => (b.signs (a.signs h ▸ h)).trans (a.signs h), fun k q m => let ⟨l, x⟩ := a.queries k q m; b.queries k { q with onCopies := l } x, fun _ m => b.links (a.links m),
    fun h m => have x := a.hashed h m; (b.hashed h x.1).imp_right (·.trans x.2)⟩
theorem Low.Later.past (a : u.Later μ Ω μ' Ω' v) : u.Past μ Ω μ' Ω' v := ⟨_, a, fun _ _ => rfl⟩
theorem Low.Past.refl : u.Past μ Ω μ Ω u := Later.refl.past
theorem Low.Past.keeps (a : u.Past μ Ω μ' Ω' v) {k} (m : u.s.Fixed k) : v.s.Fixed k ∧ (Even k → μ' k = μ k) :=
  let ⟨_, a, e⟩ := a; (a.keeps k m).imp_right fun x y => (e k y).trans x
theorem Low.Past.trans : u.Past μ Ω μ' Ω' v → v.Past μ' Ω' μ'' Ω'' t → u.Past μ Ω μ'' Ω'' t
  | ⟨ν, a, e⟩, p@⟨_, b, _⟩ => ⟨fun k => if Even k then μ'' k else ν k, a.trans { b with keeps := fun k m => ⟨(p.keeps m).1, by
      dsimp only; split; exacts [((p.keeps m).2 ‹_›).trans (e k ‹_›), rfl]⟩ }, fun _ x => (if_pos x).symm⟩
theorem Low.Later.signs_eq (a : u.Later μ Ω μ' Ω' v) (h : u.Fine μ Ω) (some : u.i.signs.isSome) : v.signs μ' = u.signs μ := by
  obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 some
  simp only [Low.signs, a.signs some, e, Option.elim, a.keeps.at ((index_stable h.i a.keeps a.stack).2.2.2 y e)]
theorem Low.Later.refers (a : u.Later μ Ω μ' Ω' v) {t : Table.V} {θ} (h : t.Refers Ω θ) (m : t.hashed → Table.asHashed.V t ∈ u.b.hashed) :
    t.Refers Ω' θ := by
  unfold Table.V.Refers at h ⊢; split at h <;> rename_i e
  · rwa [if_pos e, under_congr (Hashes.bits_congr (a.hashed _ (m e)).2)]
  · rwa [if_neg e]
/-- A step of O, which may also defer terms. -/
theorem Low.Fine.below (h : u.Fine μ Ω) (l : u.o.Later μ u.s μ'' o' s') (k : Keeps μ u.s μ' s') (f : o'.Fine μ' s') (ok : d'.Ok)
    (q : d'.queries = u.d.queries) (links : d'.links = u.d.links) : let v : Low := (u.b, d', u.i, o', s'); let y := Iowed u.i μ + u.d.owed μ
    u.Later μ Ω μ' Ω v ∧ v.Fine μ' Ω ∧ ∀ r r' P, (o'.Holds μ' s' (r' + y + (d'.waiting - u.d.waiting)) → u.o.Holds μ u.s (r + y) ∧ P) →
      v.Holds μ' Ω r' → u.Holds μ Ω r ∧ P := by
  have n := count_le h.o fun key m => (k key m).1
  obtain ⟨i₁, i₂, i₃, -⟩ := index_stable h.i k l.stack
  obtain ⟨b₁, b₂⟩ := binary_stable h.b k n
  obtain ⟨d₁, d₂⟩ := QueryState.V.stable h.d fun key _ => k key
  exact ⟨⟨k, n, l.stack, l.tie, fun _ => rfl, fun _ _ m => ⟨_, q ▸ m⟩, fun _ m => links ▸ m, fun _ m => ⟨m, rfl⟩⟩, ⟨f, i₁, ⟨ok, q ▸ d₁.2⟩, b₁⟩,
    fun _ _ _ e ⟨a, b, d⟩ => (e (by convert a using 1; rw [← i₂, ← d₂]; simp only [QueryState.V.owed, Low.d, q]; ring)).imp_left (⟨·, i₃.1 b, b₂.1 d⟩)⟩
end
theorem _root_.Readable.Stages.V.Housing.more {S : Stages.V} {b n m} (h : S.Housing b n) (le : n ≤ m) : S.Housing b m :=
  { h with each R a := (h.each R a).imp_right (.imp_right fun k i u => (k i u).trans_le le) }
theorem _root_.Readable.Stage.V.Lodged.more {n m} (h : x.Lodged n) (le : n ≤ m) : x.Lodged m :=
  { h with each R a := (h.each R a).imp_right (.imp_right fun k i u => (k i u).trans_le le) }
namespace Ghost
theorem Later.refl : γ.Later w γ w := ⟨.refl, ⟨rfl, rfl, rfl, .rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
theorem Later.trans (a : γ.Later w γ' w') (b : γ'.Later w' γ'' w'') : γ.Later w γ'' w'' :=
  ⟨a.low.trans b.low, by simp only [b.same, a.same, and_self], by simp only [b.regions, a.regions, and_self], by simp only [b.riders, a.riders, and_self]⟩
theorem Step.refl (h : γ.Fine w) : γ.Step w r γ w r := ⟨.refl, h, (⟨·, trivial⟩)⟩
theorem Step.trans (h : γ.Step w r γ' w' r' P) (g : γ'.Step w' r' γ'' w'' r'' P') : γ.Step w r γ'' w'' r'' (P ∧ P') :=
  ⟨h.later.trans g.later, g.fine, fun k => have := h.holds (g.holds k).1; ⟨this.1, this.2, (g.holds k).2⟩⟩
/-- The rider that O sees. -/
def rider (γ : Ghost) (w : All) (r : F) : F := r + γ.onU + (Iowed w.2.i γ.μ + w.2.d.owed γ.μ)
theorem Later.last (g : γ.Later w γ' w') : ∃ l, w'.last = { w.last with onCopies := l } := by
  have n := g.riders.2.2.2
  by_cases h : w.2.d.queries.size - 1 < w.2.d.queries.size
  · obtain ⟨l, e⟩ := g.low.queries _ _ (Array.getElem?_eq_getElem h)
    exact ⟨l, by simp only [All.last, n, getElem!_def, e, Array.getElem?_eq_getElem h]⟩
  · exact ⟨_, by rw [All.last, All.last, getElem!_neg w'.2.d.queries _ (n ▸ h), getElem!_neg w.2.d.queries _ h]⟩
variable (h : γ.Fine w)
include h
theorem Fine.onLow {Ω' v} (later : w.2.Later γ.μ γ.Ω μ' Ω' v) (size : v.d.queries.size = w.2.d.queries.size) (fine : v.Fine μ' Ω') :
    γ.Later w { γ with μ := μ', Ω := Ω' } (w.1, v) ∧ Fine { γ with μ := μ', Ω := Ω' } (w.1, v) := by
  have k := later.keeps
  refine ⟨⟨later, ⟨rfl, rfl, rfl, .rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, size⟩, fine, h.base.trans later.count, h.plain.more later.count, fun id x m => ?_, ?_⟩
  · obtain ⟨a, ⟨⟨z, odd, fixed, shape⟩, means⟩, b⟩ := h.rows id x m
    exact ⟨a, ⟨⟨z, odd, (k _ fixed).1, shape⟩, (k _ fixed).2.trans means⟩, b⟩
  have := h.onU; revert this; show _ → w.1.onU.elim _ _; cases w.1.onU; · exact id
  refine Exists.imp fun L => Exists.imp fun H u => { u with
    u := ⟨u.u.1, (k _ u.u.2.1).1, u.u.2.2⟩, stage := ⟨size ▸ u.stage.1, fun q m => ?_⟩
    matrix := u.matrix.imp_left fun a => later.signs a ▸ a, worth := ?_ }
  · have e := Array.getElem?_eq_getElem (size ▸ (Array.getElem?_eq_some_iff.1 m).1)
    obtain ⟨_, x⟩ := later.queries _ _ e
    exact (congrArg (·.toFolded) (Option.some.inj (x.symm.trans m))).symm.trans (u.stage.2 _ e)
  · simpa only [later.signs_eq h.low u.matrix.1, k.at u.u.2.1] using u.worth
/-- A step of the layers under S. -/
theorem Fine.stepLow {Ω' v} (later : w.2.Later γ.μ γ.Ω μ' Ω' v) (size : v.d.queries.size = w.2.d.queries.size)
    (fine : v.Fine μ' Ω') (holds : v.Holds μ' Ω' (r' + γ.onU) → w.2.Holds γ.μ γ.Ω (r + γ.onU) ∧ P) :
    γ.Step w r { γ with μ := μ', Ω := Ω' } (w.1, v) r' P :=
  ⟨(h.onLow later size fine).1, (h.onLow later size fine).2, fun k => (holds k.1).imp_left (⟨·, k.2⟩)⟩
/-- A step of O, with new meanings also for new odd keys. -/
theorem Fine.stepO {μ μ' o s a b} (later : w.2.o.Later γ.μ w.2.s μ o s) (keeps : Keeps γ.μ w.2.s μ' s) (fine : o.Fine μ' s)
    (holds : o.Holds μ' s (γ.rider w r + b) → w.2.o.Holds γ.μ w.2.s (γ.rider w r + a) ∧ P) :
    γ.Step w (r + a) { γ with μ := μ' } (w.withO o s) (r + b) P :=
  let ⟨x, y, z⟩ := h.low.below later keeps fine h.low.d.1 rfl rfl
  h.stepLow x rfl y (z _ _ _ fun k => (holds (by convert k using 1; rw [rider]; ring)).imp_left fun k => by convert k using 1; rw [rider]; ring)
/-- A step of P. -/
theorem Fine.stepP {μ' s δ a b} (gains : Gains w.2.s s δ) (keeps : Keeps γ.μ w.2.s μ' s) (even : ∀ k, Even k → μ' k = γ.μ k)
    (holds : let y := w.2.o.worth γ.μ + γ.rider w r; s.worth μ' + (y + b) = 0 → w.2.s.worth γ.μ + (y + a) = 0 ∧ P) :
    γ.Step w (r + a) { γ with μ := μ' } (w.withO w.2.o s) (r + b) P :=
  let ⟨x, y, z⟩ := stable h.low.o gains.fine gains.pending (count_le h.low.o gains.keeps) fun k e _ => even k e
  h.stepO (fine_gains h.low.o gains).2 keeps x fun e =>
    (holds (by linear_combination e.1 - y)).imp_left fun u => ⟨by linear_combination u, z.1 e.2⟩
theorem Fine.gains {δ} (g : Gains w.2.s s' δ) (r) : γ.Step w (r + δ γ.μ) γ (w.withO w.2.o s') r := by
  simpa using h.stepP (r := r) (a := δ γ.μ) (b := 0) (P := True) g (g.toKeeps _) (fun _ _ => rfl) fun e => ⟨by linear_combination e - g.worth γ.μ, trivial⟩
/-- A lemma on O, in S. -/
theorem Fine.spec {m : OV β} {taken left facts gained} (a : Spec m γ.μ w.2.o w.2.s taken left facts gained) (r) :
    wp (liftO m) w fun b w' => ∃ μ' o' s', w' = w.withO o' s' ∧ facts b μ' o' s' ∧
      γ.Step w (r + taken) { γ with μ := μ' } w' (r + left b μ') (gained b μ') :=
  wp_fromO (a.use (γ.rider w r) h.low.o fun _ _ _ _ l f d e => ⟨_, _, _, rfl, d, h.stepO l l.keeps f e⟩)
end Ghost

theorem Between.later (h : Between γ w) (fine : γ.Fine w) (g : γ.Later w γ' w') (rows : ∀ id y, w'.1.Has id y → id ≺ γ.base ∨ ∃ y, w.1.Has id y) :
    Between γ' w' := by
  obtain ⟨l, last⟩ := g.last
  obtain ⟨low, ⟨θ, ref, base, debt⟩, regions, before, copies, syndromes, size⟩ := g
  have n := low.count
  refine ⟨fun Y m => ?_, fun id y m => ?_, fun y m => ?_, by simpa only [Stages.V.Riding, regions, copies, syndromes] using h.lodged, h.pays.imp fun L k => ?_⟩
  · obtain ⟨a, b, d, e, f, k⟩ := h.syndromes Y (syndromes ▸ m)
    exact ⟨a, b, base ▸ d, e.trans_le n, (low.hashed _ f).1, θ ▸ low.refers k fun _ => f⟩
  · rw [base, syndromes]; exact (rows id y m).elim .inl fun ⟨y, m⟩ => h.rows id y m
  · obtain ⟨a, b, d, e, f, k, u⟩ := h.copies y (copies ▸ m)
    rw [size, before, last, base, ref]
    exact ⟨a, b, d, e, f.trans_le n, k, fun d m => let ⟨a, b, e⟩ := u d m; ⟨a, low.refers b e, fun t => (low.hashed _ (e t)).1⟩⟩
  · rw [copies, before, last, ref, debt]
    refine k.imp_right fun pay all => pay fun y m => ?_
    have pos := (h.copies y m).1
    have : w.last ∈ w.2.d.queries := by rw [All.last, getElem!_pos _ _ (by omega)]; exact Array.getElem_mem _
    have e : w.last.u γ'.μ = w.last.u γ.μ := by simp only [Queries.V.u, low.keeps.at (fine.low.d.2 _ this).2]
    exact e ▸ all y m
theorem Within.later (h : Within x γ w) (fine : γ.Fine w) (low : w.2.Later γ.μ γ.Ω γ'.μ γ'.Ω w'.2) (same : γ'.θ = γ.θ ∧ γ'.ref = γ.ref ∧ γ'.base = γ.base) :
    Within x γ' w' ∧ x.decoded γ' w' = x.decoded γ w ∧ (x.Near γ' w' ↔ x.Near γ w) := by
  obtain ⟨θ, ref, base⟩ := same
  obtain ⟨a, b, d, e, f, k⟩ := h.Y
  have checks : x.checks γ' w' = x.checks γ w := by simp only [Stage.V.checks, low.signs_eq fine.low h.matrix.1]
  have sums : x.sums γ' = x.sums γ := by
    funext card row lane; unfold Stage.V.sums; revert k; rw [θ]; cases x.plain; · exact fun _ => rfl
    exact fun k => by simp only [Option.elim, (low.keeps _ k.2.2.2).2]
  have decoded : x.decoded γ' w' = x.decoded γ w := by simp only [Stage.V.decoded, checks, sums, ref]
  refine ⟨⟨h.laid, h.matrix.imp_left fun a => low.signs a ▸ a, fun t m => ?_, ⟨a, b, d, base ▸ e, f.trans_le low.count, ?_⟩,
    by rw [θ, ref, decoded, ← h.switched], ref ▸ h.lodged.imp_left (·.more low.count), h.last⟩, decoded, by simp only [Stage.V.Near, checks, sums, ref]⟩
  · obtain ⟨a, b, d, e⟩ := h.tables t m
    exact ⟨a, ref ▸ low.refers b e, d, fun t => (low.hashed _ (e t)).1⟩
  · revert k; cases x.plain
    · exact fun k => ⟨(low.hashed _ k.1).1, θ ▸ low.refers k.2 fun _ => k.1⟩
    · exact fun k => ⟨k.1, k.2.1, k.2.2.1, (low.keeps _ k.2.2.2).1⟩
theorem Begun.later (h : Begun x γ w) (fine : γ.Fine w) (g : γ.Later w γ' w') : Begun x γ' w' := by
  obtain ⟨a, decoded, -⟩ := h.toWithin.later fine g.low ⟨g.same.1, g.same.2.1, g.same.2.2.1⟩
  refine ⟨a, decoded ▸ h.chain, ?_, h.printed⟩
  rw [g.same.1, g.same.2.2.2]; exact h.print.imp fun _ => .imp_right (·.later g.low.hashed)
theorem Rooted.later {y} (h : Rooted x y γ w) (fine : γ.Fine w) (g : γ.Later w γ' w') (closed : w'.1.onU = none) : Rooted x y γ' w' := by
  obtain ⟨a, decoded, near⟩ := h.toWithin.later fine g.low ⟨g.same.1, g.same.2.1, g.same.2.2.1⟩
  have box {G : SecretV} {v} (m : w.2.s.Fixed G.key) (b : Boxed γ.μ G v) : Boxed γ'.μ G v := by
    simpa only [Boxed, (g.low.keeps _ m).2, g.low.keeps.at m] using b
  refine ⟨a, closed, h.chain, ?_, ?_, ?_⟩ <;> rw [decoded]
  · exact h.grams.imp fun _ _ => .imp fun _ _ ⟨m, s, b⟩ => ⟨(g.low.keeps _ m).1, s, box m b⟩
  · exact h.chained.imp fun _ _ ⟨m, s, b⟩ => ⟨(g.low.keeps _ m).1, s, box m b⟩
  · rw [near, g.same.2.2.2]; exact h.pays
end Readable.Direct
