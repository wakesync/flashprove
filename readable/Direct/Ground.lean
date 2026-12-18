-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The pages under the descent, judged for soundness. -/
import Direct.StageReduce
import Direct.FloorMove
import Direct.CopiesDefer
import Direct.Twins.Delegation
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct
open KL Finset Stand
variable [Setting] {β : Type} {γ γ' γ'' γ₀ : Ghost} {w w' w'' w₀ : All} {A A' : Prop} {r r' : Rider} {K : Readings}
    {μ' : Meanings}
  {d' : QueryState.V} {o' : Oracles.V} {s' : State}
@[reducible] def strictWalk : Walk :=
  ⟨All, wp, wp_mono, wp_pure, wp_bind, wp_lift (wp_lift (wp_lift (wp_lift (wp_lift wp_fail))))⟩
def HasRead (K : Readings) (γ : Ghost) (w : All) : Prop := ∀ q ∈ K, w.2.s.Fixed q.1.key ∧ q.1.entry = id ∧ γ.μ q.1.key = q.2 γ.θ
theorem HasRead.later (h : HasRead K γ w) (l : γ.Later w γ' w') : HasRead K γ' w' := fun q m =>
  let ⟨a, b, d⟩ := h q m; ⟨(l.low.keeps _ a).1, b, by rw [(l.low.keeps _ a).2, d, l.same.1]⟩
/-- **The invariant**: since (γ₀, w₀) all is in order, and the claim with the rider r gives A. -/
def Ground (γ₀ : Ghost) (w₀ : All) (A : Prop) (K : Readings) (w : All) (r : Rider) : Prop :=
  ∃ γ, γ₀.Later w₀ γ w ∧ γ.Fine w ∧ (γ.Holds w (r γ₀.θ) → A) ∧ HasRead K γ w
namespace Ground
theorem start (h : γ.Fine w) (a : γ.Holds w (r γ.θ) → A) : Ground γ w A [] w r := ⟨γ, .refl, h, a, nofun⟩
theorem mono (h : Ground γ₀ w₀ A K w r) (a : A → A') (e : r' γ₀.θ = r γ₀.θ) : Ground γ₀ w₀ A' K w r' :=
  h.imp fun _ q => ⟨q.1, q.2.1, fun x => a (q.2.2.1 (e ▸ x)), q.2.2.2⟩
theorem next {G x} (h : γ₀.Later w₀ γ w ∧ γ.Fine w ∧ (γ.Holds w x → A) ∧ HasRead K γ w) (k : γ.Step w x γ' w' (r' γ₀.θ) G)
    (a : A → G → A' := by exact fun x _ => x) : Ground γ₀ w₀ A' K w' r' :=
  ⟨γ', h.1.trans k.later, k.fine, fun x => a (h.2.2.1 (k.holds x).1) (k.holds x).2, h.2.2.2.later k.later⟩
/-- Any step of S. -/
theorem step (h : Ground γ₀ w₀ A K w r) {m : SV β} {r' : β → Rider} {Q : β → All → Prop} {G : β → Prop}
    (a : ∀ γ, γ₀.Later w₀ γ w → γ.Fine w →
    wp m w fun b w' => Q b w' ∧ ∃ γ', γ.Step w (r γ₀.θ) γ' w' (r' b γ₀.θ) (G b)) :
    wp m w fun b w' => Q b w' ∧ Ground γ₀ w₀ (A ∧ G b) K w' (r' b) :=
  let ⟨γ, h⟩ := h; wp_mono (a γ h.1 h.2.1) fun _ _ ⟨q, _, k⟩ => ⟨q, next h k And.intro⟩
/-- A lemma on O that holds in all later states. -/
theorem spec {m : OV β} {taken : Rider} {left : β → Rider} {Q G : β → Prop} (h : Ground γ₀ w₀ A K w fun θ => r θ + taken θ)
    (a : ∀ γ, γ₀.Later w₀ γ w → γ.Fine w → Spec m γ.μ w.2.o w.2.s (taken γ₀.θ) (fun b _ => left b γ₀.θ)
        (fun b _ _ _ => Q b) fun b _ => G b) :
    wp (fromO m) w fun b w' => Q b ∧ Ground γ₀ w₀ (A ∧ G b) K w' fun θ => r θ + left b θ :=
  h.step fun γ l f => wp_mono (f.spec (a γ l f) _) fun _ _ ⟨_, _, _, _, q, k⟩ => ⟨q, _, k⟩
theorem pass {m : OV β} {taken : Rider} (h : Ground γ₀ w₀ A K w fun θ => r θ + taken θ)
    (a : ∀ γ, γ₀.Later w₀ γ w → γ.Fine w → ∃ facts, Spec m γ.μ w.2.o w.2.s (taken γ₀.θ) 0 facts) :
    wp (fromO m) w fun _ w' => Ground γ₀ w₀ A K w' r :=
  wp_mono (h.spec (left := 0) (Q := fun _ => True) fun γ l f => let ⟨_, a⟩ := a γ l f; a.mono fun _ _ _ _ _ _ _ => trivial)
    fun _ _ q => q.2.mono And.left (add_zero _).symm
/-- A step of P has gained δ. -/
theorem gains (h : Ground γ₀ w₀ A K w r) {δ} (g : Gains w.2.s s' δ)
    (e : ∀ γ, γ₀.Later w₀ γ w → HasRead K γ w → r γ₀.θ = r' γ₀.θ + δ γ.μ) : Ground γ₀ w₀ A K (w.withO w.2.o s') r' :=
  let ⟨γ, h⟩ := h; next h (e γ h.1 h.2.2.2 ▸ h.2.1.gains g _)
theorem state (h : Ground γ₀ w₀ A K w r) : w.2.s.Fine := let ⟨_, _, f, _⟩ := h; f.low.o.state.1
theorem still (h : Ground γ₀ w₀ A K w r) (g : Gains w.2.s s' 0) : Ground γ₀ w₀ A K (w.withO w.2.o s') r :=
  h.gains g fun _ _ _ => (add_zero _).symm
theorem quiet {m : V β} {Q} (a : Makes m Q) (h : Ground γ₀ w₀ A K w r) : wp (fromP m) w fun b w' => Q b ∧ Ground γ₀ w₀ A K w' r :=
  wp_fromP fun _ k g => le_antisymm ((a _ _ k rfl).loss fun _ ⟨_, _, le, q, e⟩ => e ▸ (g _ _ ⟨q,
      h.still (h.state.more le)⟩).le) zero_le
theorem claim {z m f} (mem : (z, m) ∈ K) (lin : IsLinearMap F f) (h : Ground γ₀ w₀ A K w fun θ => r θ + f (m θ)) :
    wp (fromP (V.claim z f 1)) w fun _ w' => Ground γ₀ w₀ A K w' r := by
  have e : z.entry = id := let ⟨_, h⟩ := h; (h.2.2.2 _ mem).2.1
  refine wp_fromP (wp_mono (wp_claim h.state (by rwa [e])) fun _ _ g => h.gains g.1 fun γ l u => ?_)
  simp only [SecretV.at, e, show γ.μ z.key = _ from (u _ mem).2.2, pow_one, id, l.same]
theorem defer {x : TermV} (good : x.Good) (h : Ground γ₀ w₀ A K w fun θ => r θ + x.val θ [] 0) :
    wp (fromD (deferTerm.V x)) w fun _ w' => Ground γ₀ w₀ A K w' r := by
  obtain ⟨γ, h⟩ := h; have f := h.2.1.low
  refine wp_fromD (wp_mono (wp_deferTerm good f.d.1 f.o.state.1) ?_)
  rintro _ _ ⟨_, _, _, rfl, ok, q, links, g, all⟩
  obtain ⟨x, y, z⟩ := f.below (fine_gains f.o g).2 (g.toKeeps _) (fine_gains f.o g).1 ok q links
  refine next h (h.2.1.stepLow x (congrArg _ q) y (z _ _ True fun x => ⟨?_, trivial⟩))
  convert (holds_gains f.o g).1 x using 1; linear_combination -all γ₀.θ
attribute [local instance] strictWalk
theorem floor {lucky : Prop} (free : lucky → A) : Floor (Ground γ₀ w₀ A) lucky := by
  refine ⟨quiet, fun h => ?_, fun ⟨_, l, f, a, u⟩ => ?_, claim, fun h => h.imp fun _ q => ⟨q.1, q.2.1, q.2.2.1, nofun⟩, defer,
    fun h => wp_fromP (wp_foretell fun e => ⟨h, fun _ => e⟩),
    fun h => wp_fromP fun _ _ a => a _ _ (h.still ((Gains.refl h.state).to_at ..)), fun a h => ?_,
        fun {_ _ _ _ _ y} keys a _ h => wp_fromP (wp_ghost ?_)⟩
  · exact wp_fromP (wp_mono (wp_addKnown h.state) fun _ _ g => h.gains g fun _ _ _ => rfl)
  · exact wp_mono (wp_rowValues f) fun _ _ ⟨_, k, z₁, _, z₂, _, _, z₃⟩ => ⟨_, l.trans (k 0).later, (k 0).fine,
      fun x => a ((k _).holds x).1, List.forall_mem_cons.2 ⟨⟨z₃, z₁, (k 0).later.same.1 ▸ z₂⟩, u.later (k 0).later⟩⟩
  · exact wp_fromP (wp_eqCoins_zero a fun _ _ _ _ _ _ luck => ⟨h.still ((Gains.refl h.state).to_at ..), fun _ => luck⟩)
  by_cases luck : lucky
  · obtain ⟨γ, l, f, -, e⟩ := h
    refine wp_fromO (wp_mono (wp_floorMove keys a f.low.o) fun _ _ ⟨_, u, v, _, D, x, y⟩ => ?_)
    have k := f.low.below u u.keeps v f.low.d.1 rfl rfl; have k := f.onLow k.1 rfl k.2.1
    exact ⟨D, x, fun _ => y, _, l.trans k.1, k.2, fun _ => free luck, e.later k.1⟩
  · obtain ⟨γ, h⟩ := h
    exact wp_mono (h.2.1.spec (spec_floorMove (y := y) (θ := γ₀.θ)) _) fun _ _ ⟨_, _, _, _, ⟨_, D, x⟩, k⟩ => ⟨D, x,
        (absurd · luck), next h k⟩
/-- The coin keeps a false claim false, and makes it false if R isn't 0. -/
theorem joins {R : Rider} (a : A → R γ₀.θ = 0 → A') : Joins (Ground γ₀ w₀ A) (Ground γ₀ w₀ A') R := fun w r _ ⟨γ, h⟩ =>
  wp_fromP (wp_batch_one (fun _ : Unit => w.2.s.worth γ.μ + (w.2.o.worth γ.μ + γ.rider w (r γ₀.θ) + 0)) (fun _ => R γ₀.θ)
    fun k u v one _ luck => have g := (Gains.refl h.2.1.low.o.state.1).to_at u v
      next h (by simpa only [add_zero] using h.2.1.stepP g (g.toKeeps _) (fun _ _ => rfl) fun x => luck (fun _ => by
        rw [CoinV.entry, if_pos one, State.worth_at] at x; linear_combination x) ()) a)
theorem rings {wholes ys y} (h : Tested wholes ys y) (a : A → (∀ a ∈ wholes, ∀ η, InRange η →
    Small (2 ^ a.1.reach) (a.1.val γ₀.θ (a.1.axes.map η))) → A') :
    Rings (Ground γ₀ w₀ A) (Ground γ₀ w₀ A') ys y := fun _ _ _ g =>
  wp_fromP (wp_ghost (wp_mono ((g.mono id (add_zero _)).spec (taken := 0)
      (left := ringTerm ys y) fun _ _ _ => spec_floorRing h) fun _ _ q =>
    ⟨q.1, q.2.mono (fun x => a x.1 x.2) rfl⟩))
end Ground
/-- From this state on, take claims rows of the tensors T, and close changes no claim. -/
structure Serving (T : Values) (take : ℕ → ArrV → ArrV → Option ArrV → OV Unit) (close : OV Unit) (μ : Meanings) (Ω : Hashes) (u : Low) (tree : Option Readable.Tree := none) : Prop where
  take : ∀ μ' Ω' v, u.Past μ Ω μ' Ω' v → ∀ part (a b : ArrV) n m {l}, a.shape = [cardCount, n] → b.shape = [m] → Spec (take part a b l) μ' v.o v.s
    (∑ card ∈ range cardCount, ∑ i ∈ range n, ∑ j ∈ range m, a [card, i] * b [j] * limbed l T part (m * (n * card + i) + j)) 0 fun _ _ _ _ => True
  close : ∀ μ' Ω' v, u.Past μ Ω μ' Ω' v → Spec close μ' v.o v.s 0 0 fun _ _ _ _ => True
  /-- The same if they lie in tiles. -/
  tile : ∀ t ∈ tree, ∀ μ' Ω' v, u.Past μ Ω μ' Ω' v → ∀ θ n x, θ n = T → ClaimOn n x →
    ∃ facts, Spec (Tree.claim.V t x) μ' v.o v.s (x.val θ [] 0) 0 facts
namespace Serving
variable {T take close tree}
theorem past {μ Ω Ω' u v} (h : Serving T take close μ Ω u tree) (l : u.Past μ Ω μ' Ω' v) : Serving T take close μ' Ω' v tree :=
  ⟨fun _ _ _ k => h.take _ _ _ (l.trans k), fun _ _ _ k => h.close _ _ _ (l.trans k), fun t m _ _ _ k => h.tile t m _ _ _ (l.trans k)⟩
theorem takes {number} (h : Serving (γ₀.θ number) take close γ₀.μ γ₀.Ω w₀.2 tree) :
    @Takes _ strictWalk (Ground γ₀ w₀ A) number take :=
  fun _ _ _ _ _ _ _ _ _ a b g => g.pass fun _ l _ => ⟨_, h.take _ _ _ l.low.past _ _ _ _ _ a b⟩
theorem tiles {n} (h : Serving (γ₀.θ n) take close γ₀.μ γ₀.Ω w₀.2 tree) :
    ∀ t ∈ tree, @TakesTiled _ strictWalk (Ground γ₀ w₀ A) n (Tree.claim.V t) :=
  fun t m _ _ _ _ a g => g.pass fun _ l _ => h.tile t m _ _ _ l.low.past _ _ _ rfl a
theorem closes (h : Serving T take close γ₀.μ γ₀.Ω w₀.2 tree) (g : Ground γ₀ w₀ A K w r) :
    wp (fromO close) w fun _ w' => Ground γ₀ w₀ A K w' r :=
  (g.mono id (add_zero _)).pass (taken := 0) fun _ l _ => ⟨_, h.close _ _ _ l.low.past⟩
end Serving

/-! ## Start and end -/
variable {μ : Meanings} {Ω : Hashes} {i : IndexState.V} {o : Oracles.V} {s : State} {spare least base : ℕ} {θ : Tabs F} {x : F}
    {d : Descent.V}
def All.start (spare : ℕ) (i : IndexState.V) (o : Oracles.V) (s : State) : All :=
    (Stages.start.V spare, Binary.start.V, QueryState.start.V, i, o, s)
def All.Empty (w : All) : Prop := Stages.empty.V w.1 ∧ Binary.empty.V w.2.b ∧ QueryState.empty.V w.2.d
theorem wp_toDelegation [Judge] {m : FV β} {Q} (h : wp (m (Descent.start.V least)) (All.start spare i o s) fun y w =>
    Descent.empty.V y.2 → w.Empty → Q y.1 w.2.2.2) : wp (toDelegation.V m least spare) (i, o, s) Q := by
  unfold toDelegation.V runToEnd.V
  iterate 3 refine wp_bind (wp_run ?_)
  refine wp_then h fun y ⟨_, _, _, _, _, _⟩ k => ?_
  repeat first | refine wp_bind ?_ | refine wp_pure ?_ | refine wp_lift ?_ | refine wp_require fun _ => ?_
  exact k ‹_› ⟨‹_›, ‹_›, ‹_›⟩
/-- The claim of I. -/
def Indexing (μ : Meanings) (i : IndexState.V) (o : Oracles.V) (s : State) (r : F) : Prop :=
    o.Holds μ s (r + Iowed i μ) ∧ IDebts i μ
theorem Low.holds_empty {u : Low} (b : Binary.empty.V u.b) (q : QueryState.empty.V u.d) :
    u.Holds μ Ω x ↔ Indexing μ u.i u.o u.s x := by
  simp [Low.Holds, Indexing, binary_empty b, QueryState.V.owed_empty q]
theorem Ghost.Fine.holds_empty (h : γ.Fine w) (e : w.Empty) : γ.Holds w x ↔ Indexing γ.μ w.2.i w.2.o w.2.s x ∧ γ.debt := by
  have u := h.onU
  rw [show w.1.onU = none by have := e.1; simp_all [Stages.empty.V], Stages.V.owed, show w.1.addressed = [] by have := e.1; simp_all [Stages.empty.V]] at u
  rw [Ghost.Holds, show γ.onU = 0 from u, add_zero, Low.holds_empty e.2.1 e.2.2]
def Ghost.first (μ : Meanings) (Ω : Hashes) (θ : Tabs F) (base : ℕ) : Ghost := ⟨μ, Ω, θ, θ, {i | i < base}, 0, True⟩
theorem All.empty_start : (All.start spare i o s).Empty := ⟨rfl, rfl, by simp [All.start, QueryState.start.V, QueryState.empty.V]⟩
theorem queries_start : QueryState.start.V.Fine s := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp [QueryState.start.V]
theorem Ghost.fine_first (h : o.Fine μ s) (g : IFine i μ o s) (le : base ≤ s.count) : (first μ Ω θ base).Fine (.start spare i o s) :=
  ⟨⟨h, g, queries_start, binary_start⟩, fun _ i => i.trans_le le, .nil, nofun, rfl⟩
theorem owed_empty (h : Descent.empty.V d) : d.owed θ = 0 := by simp_all [Descent.empty.V, Descent.V.owed, owed, sumVal]
theorem stands_start [Walk] {I : Order} {w} (h : I [] w r) : StandsOn I (Descent.start.V least) w r :=
  ⟨⟨nofun, nofun, nofun, nofun, rfl⟩, ⟨nofun, nofun⟩, by simpa only [owed_empty (d := Descent.start.V least) rfl, add_zero]⟩
/-- At the end, the claim of I gives A. -/
theorem Ground.exit (h : @StandsOn _ strictWalk (Ground γ₀ w₀ A) d w 0) (debt : γ₀.debt) (e : Descent.empty.V d) (e' : w.Empty) :
    ∃ γ, γ₀.Later w₀ γ w ∧ γ.Fine w ∧ (Indexing γ.μ w.2.i w.2.o w.2.s 0 → A) :=
  h.2.2.imp fun _ ⟨l, f, a, _⟩ => ⟨l, f, fun k => a ((f.holds_empty e').2 ⟨by simpa [owed_empty e] using k, l.same.2.2.2.2 debt⟩)⟩
end Readable.Direct
