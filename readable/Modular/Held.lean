-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The states under a late descent, and the steps without messages or luck. -/
import Modular.Late
import Modular.OnTables
import Modular.CopiesDefer
import Modular.LinksFromDy
import Modular.LateDraws
import Modular.FloorMove
set_option linter.unusedSectionVars false
noncomputable section
namespace Readable.Direct.Mod
open Finset
variable [Setting]
local notation "c" => Setting.parameters.cards
abbrev All := Assoc ℕ (List RowValues.V) × Unit × QueryState.V × Unit × Oracles.V × State
abbrev All.d (w : All) := w.2.2.1
abbrev All.o (w : All) := w.2.2.2.2.1
abbrev All.s (w : All) := w.2.2.2.2.2
abbrev All.below (w : All) (o : Oracles.V) (s : State) : All := (w.1, (), w.d, (), o, s)
/-- What stays: the masks, and the state at the start. -/
structure Frame where
  (masks : Table.V) (pool : SecretV) (s : State)
  (laid : Masking masks) (shape : pool.shape = [c * masks.J1 * 4]) (pending : ∀ k ∈ s.pending, k < 2 * s.count)
      (new : 2 * s.count ≤ pool.key)
variable (X : Frame)
/-- ν θ is what the secrets mean if the tables are θ. -/
structure Base (ν : Tabs F → Meanings) (G : List F) (K : Readings) (w : All) : Prop where
  (fine : w.s.Fine) (gains : w.s.gains.map (· []) = G) (o : w.o.Fine) (d : w.d.Ok G.length)
  pending : w.s.pending = X.s.pending
  means : ∀ q ∈ (X.pool, masksOn X.masks) :: K, q.1.entry = id ∧ w.s.Fixed q.1.key ∧ ∀ θ, ν θ q.1.key = q.2 θ
/-- C holds of the claim's worth. -/
def Held (C : Rider → Prop) (G : List F) (K : Readings) (w : All) (r : Rider) : Prop :=
  ∃ ν, Base X ν G K w ∧ C fun θ => w.s.worth (ν θ) + (w.d.waiting w.s.since + r θ)
variable {X} {C : Rider → Prop} {G : List F} {K : Readings} {w : All} {r r' : Rider} {ν} {s' : State} {β : Type}
theorem Base.count (h : Base X ν G K w) : X.s.count ≤ w.s.count := by
  have : X.pool.key < _ := (h.means _ (.head _)).2.1.1; have := X.new; omega
theorem Base.step (h : Base X ν G K w) {δ} (g : Gains w.s s' δ) : Base X ν G K (w.below w.o s') :=
  { h with fine := g.fine, gains := g.gains ▸ h.gains, pending := (congrArg (·.1) g.pending).trans h.pending
           means q m := (h.means q m).imp_right (.imp_left (g.keeps _)) }
theorem Base.since (h : Base X ν G K w) (n) : w.s.since n = G[n]?.getD 1 := by
  rw [← h.gains, State.since, List.getElem?_map]; cases w.s.gains[n]? <;> rfl
/-- After sum-checks. -/
theorem Base.scaled (h : Base X ν G K w) {δ o' d'} (l : List F) (g : Gains (l.foldl State.scale w.s) s' δ) (still : w.o.Still o')
    (ok : d'.Ok (G.length + l.length)) : Base X ν (l.foldl gained G) K (w.1, (), d', (), o', s') := by
  have key (s : State) : let t := l.foldl State.scale s; t.gains.map (· []) = l.foldl gained (s.gains.map (· [])) ∧
      t.gains.length = s.gains.length + l.length ∧ t.pending = s.pending ∧ t.count = s.count := by
    clear g ok; induction l generalizing s with
    | nil => simp
    | cons x l ih => simpa [State.scale, gained, Function.comp_def, add_assoc, add_comm 1] using ih (s.scale x)
  obtain ⟨a, b, e, f⟩ := key w.s; rw [h.gains, ← g.gains] at a
  refine { h with fine := g.fine, gains := a, o := still.fine h.o, d := ?_, pending :=
      ((congrArg (·.1) g.pending).trans e).trans h.pending
                  means q m := (h.means q m).imp_right (.imp_left fun u => g.keeps _ ⟨f ▸ u.1, e ▸ u.2⟩) }
  rwa [← a, List.length_map, g.gains, b, ← List.length_map (· []), h.gains]
theorem Base.ok (h : Base X ν G K w) : w.d.Ok w.s.gains.length := by simpa [← h.gains] using h.d
/-- After one, in which all other terms have gained x. -/
theorem Base.moved (h : Base X ν G K w) {ss n x out o'} (a : Sumcheck.After ss n w.o w.s x out o' s') :
    Base X ν (gained G x) K (w.below o' s') ∧ w.d.waiting s'.since = x * w.d.waiting w.s.since :=
  let ⟨_, g⟩ := a.gains; ⟨h.scaled [x] g a.still (h.d.later (Nat.le_succ _)), g.since ▸ h.ok.scale x⟩
/-- What is left once the public terms are taken. -/
def Done (X : Frame) (C : Rider → Prop) (w : All) (r : Rider) : Prop :=
  (X.s.count ≤ w.s.count ∧ w.s.pending = X.s.pending) ∧ (w.s.Empty → w.d.deferred.isEmpty → C r)
variable [Judge]
theorem wp_fromP {m : V β} {Q} (h : wp m w.s fun b s => Q b (w.below w.o s)) : wp (fromP m) w Q :=
    wp_lift (wp_lift (wp_lift (wp_lift (wp_lift h))))
theorem wp_eqCoins_all {n least Q} {s : State} (h : ∀ z u o, Q z (s.at u o)) : wp (eqCoins.V n least) s Q :=
  wp_ite (fun _ => wp_bind (wp_bind (wp_coins_all fun _ _ _ _ _ => wp_pure (wp_pure (h ..))))) fun _ =>
    wp_bind (wp_point_all fun _ _ _ _ _ => wp_bind (wp_eqArray_if fun _ _ _ => wp_pure (h ..)))
/-- The form of these steps. -/
abbrev Quietly (m : SV β) (w : All) (Q : β → All → Prop) : Prop := wp m w fun b w' => w'.o = w.o ∧ Q b w'
namespace Held
omit [Judge] in
theorem congr (h : Held X C G K w r) (e : ∀ θ, r' θ = r θ) : Held X C G K w r' := funext e ▸ h
theorem gains (h : Held X C G K w r) {m : V β} {Q : β → Prop} {r' : β → Rider} (step : ∀ ν, Base X ν G K w →
    wp m w.s fun b s => Q b ∧ ∃ δ, Gains w.s s δ ∧ ∀ θ, r θ = r' b θ + δ (ν θ)) : Quietly (fromP m) w fun b w' => Q b ∧
        Held X C G K w' (r' b) :=
  let ⟨ν, b, k⟩ := h; wp_fromP (wp_mono (step ν b) fun _ _ ⟨q, _, g, e⟩ => ⟨rfl, q, ν, b.step g, by
    convert k using 2; rw [g.worth, g.since, e]; ring⟩)
theorem idle (h : Held X C G K w r) {m : V β} {Q : β → Prop} (step : w.s.Fine → wp m w.s fun b s => Gains w.s s 0 ∧ Q b) :
    Quietly (fromP m) w fun b w' => Q b ∧ Held X C G K w' r :=
  h.gains fun _ b => wp_mono (step b.fine) fun _ _ q => ⟨q.2, _, q.1, fun _ => (add_zero _).symm⟩
theorem quiet (h : Held X C G K w r) {m : V β} {Q} (g : Makes m Q) : Quietly (fromP m) w fun b w' => Q b ∧ Held X C G K w' r :=
    h.idle g.sure
theorem known {x} (h : Held X C G K w fun θ => r θ + x) : Quietly (fromP (V.addKnown x)) w fun _ w' => Held X C G K w' r :=
  wp_mono (h.gains (Q := ⊤) fun _ b => wp_mono (wp_addKnown b.fine) fun _ _ g => ⟨trivial, _, g, fun _ => rfl⟩) fun _ _ =>
      .imp_right And.right
theorem rows {t p q} (h : Held X C G K w r) :
    Quietly (rowValues.V t p q) w fun z w' => Held X C G ((z, t.slab.read c (p · * q ·)) :: K) w' r := by
  obtain ⟨ν, b, k⟩ := h; obtain ⟨S, ⟨⟩, d, ⟨⟩, o, s⟩ := w
  unfold Quietly rowValues.V Table.newRowValues.V keep.V; wp_useM wp_newSecret b.fine
  rintro z s' ⟨g, -, whole, -, new, lt⟩; wp_stepM
  have b' := b.step g; have := b.count
  have keep θ y {k} (m : s.Fixed k) : Function.update (ν θ) z.key y k = ν θ k := Function.update_of_ne (m.1.trans_le new).ne ..
  refine ⟨rfl, fun θ => Function.update (ν θ) z.key (t.slab.read c (p · * q ·) θ),
    { b' with means y m := ?_ }, ?_⟩
  · by_cases e : y = (z, t.slab.read c (p · * q ·))
    · exact e ▸ ⟨whole, ⟨lt, fun m => (X.pending _ (b'.pending ▸ m)).not_ge (le_trans (by gcongr) new)⟩, fun _ =>
          Function.update_self ..⟩
    have old := b.means y (by simpa [e] using m)
    exact ⟨old.1, g.keeps _ old.2.1, fun θ => (keep θ _ old.2.1).trans (old.2.2 θ)⟩
  · convert k using 3; exacts [(g.worth _).trans ((add_zero _).trans (b.fine.congr fun _ => keep _ _)), by rw [← g.since]]
theorem claim {z m f} (mem : (z, m) ∈ K) (lin : IsLinearMap F f) (h : Held X C G K w fun θ => r θ + f (m θ)) :
    Quietly (fromP (V.claim z f 1)) w fun _ w' => Held X C G K w' r :=
  wp_mono (h.gains (Q := ⊤) fun _ b => have k := b.means (z, m) (by simp [mem])
    wp_mono (wp_claim b.fine (by rwa [k.1])) fun _ _ g => ⟨trivial, _, g.1, fun θ =>
        by simp [SecretV.at, show z.entry = id from k.1, k.2.2]⟩) fun _ _ => .imp_right And.right
omit [Judge] in
theorem less {K'} (h : Held X C G K w r) (sub : K' ⊆ K) : Held X C G K' w r :=
  h.imp fun _ => .imp_left fun b => { b with means q m := b.means q (List.cons_subset_cons _ sub m) }
theorem defer {x : TermV} (good : x.Good) (h : Held X C G K w fun θ => r θ + x.val θ [] 0) :
    Quietly (fromD (deferTerm.V x)) w fun _ w' => Held X C G K w' r := by
  obtain ⟨ν, b, k⟩ := h
  refine wp_lift (wp_lift (wp_mono (wp_deferTerm good b.ok b.fine) ?_))
  rintro _ _ ⟨d', s', rfl, ok, -, -, g, e⟩
  refine ⟨rfl, ν, { b.step g with d := by simpa [← b.gains] using ok }, ?_⟩
  convert k using 2 with θ; rw [g.worth, g.since, e θ]; simp only [Pi.zero_apply]; ring
theorem ages (h : Held X C G K w r) : Quietly (fromP V.lateFactors) w fun x w' => (∃ l, x = some l ∧ l.map (· []) = G) ∧
    Held X C G K w' r :=
  h.idle fun f => wp_lateFactors ⟨.refl f, _, rfl, h.choose_spec.1.gains⟩
theorem since {n} (h : Held X C G K w r) : Quietly (fromP (V.since n)) w fun x w' => x = G[n]?.getD 1 ∧ Held X C G K w' r :=
  h.idle fun f => wp_since ⟨.refl f, h.choose_spec.1.since n⟩
theorem work {n} (h : Held X C G K w r) : Quietly (fromP (V.newWork n)) w fun _ w' => Held X C G K w' r :=
  wp_mono (h.idle (Q := ⊤) fun f => wp_newWork ⟨(Gains.refl f).to_at .., trivial⟩) fun _ _ => .imp_right And.right
theorem gather (h : Held X C G K w r) : Quietly (fromP V.gatherAges) w fun _ w' => Held X C G K w' r :=
  wp_mono (h.idle (Q := ⊤) fun f => wp_mono (wp_gatherAges f) fun _ _ g => ⟨g, trivial⟩) fun _ _ => .imp_right And.right
theorem taken (h : Held X C G K w r) : Quietly (fromP V.takeKnown) w fun y w' => Done X C w' fun θ => r θ + y [] :=
  let ⟨ν, b, k⟩ := h; wp_fromP (wp_mono (wp_takeKnown b.fine) fun _ _ ⟨_, z, g⟩ => ⟨rfl, ⟨(b.step g).count, (b.step g).pending⟩, fun e e' => by
    convert k using 2 with θ; have := g.worth (ν θ); rw [e.worth, z] at this
    rw [QueryState.V.waiting, show w.d.deferred = #[] from Array.isEmpty_iff.1 e']; simp only [List.map_nil, List.sum_nil]; linear_combination this⟩)
theorem pays (h : Held X C G K w r) {m : V β} {Q : β → Prop} {v : β → Rider} (step : ∀ ν, Base X ν G K w → wp m w.s fun b s =>
    Q b ∧ Pays ν w.s s (v b)) :
    Quietly (fromP m) w fun b w' => Q b ∧ Held X C G K w' fun θ => r θ + v b θ :=
  h.gains fun ν b => wp_mono (step ν b) fun _ _ => .imp_right (.imp fun _ => .imp_right fun e θ => by simp [e])
theorem tables {d : Descent.V} (g : d.Fine)
    (h : Held X C G d.readings w r) : Quietly (claimsOnTables.V X.masks X.pool d.shared.reverse) w
    fun T w' => OnTables T ∧ Held X C G d.readings w' fun θ => r θ + onTables T θ := by
  obtain ⟨b, e, res, shape, val⟩ := onPlaces_eq 1 1 (2 ^ ·)
  refine wp_bind (wp_fromP (wp_pure (wp_bind (wp_mono (h.pays (Q := (·.shape = X.pool.shape)) (v := fun W θ =>
      ∑ i ∈ range (c * X.masks.J1 * 4), W.residue [i] * masksOn X.masks θ [i])
    fun ν a => ?_) fun W w₁ ⟨o₁, _, h⟩ => wp_bind (wp_fromP (wp_pure (wp_bind (wp_mono h.rows fun z w₂ ⟨o₂, h⟩ => wp_bind (wp_mono
      (claim (r := r) (.head _) (by linearM) (h.congr fun θ =>
          congrArg _ (by simpa [digits.V] using masks_read X.laid (W.residue [·]) θ))) fun _ w₃ ⟨o₃, h⟩ =>
    wp_bind (wp_mono (h.pays fun ν a => wp_claimsOn a.fine g fun q m => (a.means q (by simp [m])).2.2) fun T w₄ ⟨o₄, t, h⟩ =>
        wp_bind (wp_fromP
      (e ▸ wp_pure (wp_bind (wp_mono (h.pays fun ν a => wp_onValues a.fine ⟨res, X.laid.1 ▸ shape⟩ fun θ =>
          ((a.means _ (.tail _ (.head _))).2.2 θ).trans
        (read_congr (by rw [X.laid.1]; exact val) θ)) fun y w₅ ⟨o₅, u, h⟩ => wp_pure ⟨by rw [o₅, o₄, o₃, o₂, o₁],
      List.forall_mem_append.2 ⟨t, List.forall_mem_singleton.2 (List.forall_mem_singleton.2 u)⟩,
          by simpa [onTables, add_assoc] using h.less (List.subset_cons_self ..)⟩))))))))))))))
  have k := (a.means _ (.head _)).2.2
  simpa [k, X.shape] using wp_weighs (ν := ν) (z := X.pool) (shape := X.pool.shape) a.fine fun θ l out =>
      (congrFun (k θ) l).trans (if_neg (X.shape ▸ out))
end Held
theorem wpg_aloof {m d x pool s g Q} (e : s' = s) (h : wpg (m d) (({}, (), x, (), ⟨some pool, none⟩,
    s) : All) g fun p (w : All) g' =>
    Descent.empty.V p.2 → w.d.deferred.isEmpty → Q (p.1, w.d.terms) w.s g') : wpg (aloofPlain.V m d x pool) s' g Q := e ▸
  hp_bind (hp_run' (hp_run' (hp_run (m := m d {} ()) (hp_run (m := m d {}) (hp_run (m := m d) (hp_mono h fun _ _ _ e =>
    hp_bind (hp_wp (wp_require fun u => hp_pure (e (of_decide_eq_true u).1 (of_decide_eq_true u).2)))))))))
/-- Into the late claim's own states, and back. -/
theorem wpg_steps {masks rules named returned q next queries terms lead s g Q returns held} (h : LateInputs masks rules named returned queries)
    (pending : ∀ k ∈ s.pending, k < 2 * s.count) (go : ∀ (X : Frame) (d : Descent.V) (w : All), X.masks = masks → X.s = .start s →
      d.Fine ∧ Descent.empty.V d ∧ d.gains = [] ∧ d.shared = [] ∧ d.vectors = #[] ∧
          d.reads = some (rules.flatMap Dy.Tensor.reads.V ++ named.flatMap (·.reads) ++ held) →
      X.pool.entry = id ∧ w.o = ⟨some ⟨next.sheet, X.pool, 0⟩, none⟩ → (∀ C, C 0 → Held X C [] [] w 0) →
      wpg (V.think (entering masks (.start q next named returned returns held))) w.s g fun _ s' g' => s' = w.s ∧
        wpg (descendLate.V masks X.pool rules (.start q next named returned returns held) lead d) w g' fun p w' g'' =>
          Descent.empty.V p.2 → w'.d.deferred.isEmpty → Q (p.1, w'.d.terms) w'.s g'') :
    wpg (lateSteps.V masks rules (.start q next named returned returns held) lead queries terms) (.start s) g Q := by
  unfold lateSteps.V
  refine hp_bind (hp_pure (hp_bind (hp_of (wp_newSecret (State.fine_start s)) fun z t ⟨a, shape, whole, _, new, lt⟩ =>
      hp_bind ?_)))
  have p : t.pending = s.pending := congrArg (·.1) a.pending
  refine hp_mono (go ⟨masks, z, _, h.masks, shape, pending, new⟩ _ ({}, (), _, (), _, t) rfl rfl ?_ ⟨whole, rfl⟩ fun C k => ?_)
    fun _ _ _ e => wpg_aloof e.1 e.2
  · exact ⟨⟨nofun, nofun, nofun, nofun, keeps_pure⟩, rfl, rfl, rfl, rfl, by simp [Dy.toM_tensorReads, LateClaim.V.start]⟩
  refine ⟨fun θ _ => masksOn masks θ, ⟨a.fine, congrArg _ a.gains, List.forall_mem_singleton.2 (whole ▸ Lin.id), ⟨h.ok, fun _ m => (Array.not_mem_empty _ m).elim,
      fun b m => ?_⟩,
    p, List.forall_mem_singleton.2 ⟨whole, ⟨lt, fun m => (pending _ (p ▸ m)).not_ge new⟩, fun _ => rfl⟩⟩, ?_⟩
  · obtain ⟨u, link⟩ := List.mem_filter.1 m; obtain ⟨b, v, rfl⟩ := List.mem_map.1 u
    obtain ⟨d, t, u, lt, l⟩ := h.links b v (by revert link; rw [Dy.toM_kind]; cases b.kind <;> exact id)
    exact ⟨d, _, _, lt, l.toM⟩
  · convert k using 2; simp [a.worth, State.worth_start, QueryState.V.waiting]
theorem sound_toM {masks rules named returned queries} (h : LateInputs masks rules named returned queries) : ∀ a ∈ rules.map (·.toM), a.Sound :=
  List.forall_mem_map.2 fun a m => have G :=
      (h.rules a m).toM; ⟨G.axes.1, fun v m => ⟨G.axes.2.2 v m, (G.axes.2.1 v m).2⟩, G.terms⟩
end Readable.Direct.Mod
