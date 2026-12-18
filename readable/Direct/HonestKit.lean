-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Steps that keep the honest invariant of open oracles. -/
import Direct.HonestOracles
import Direct.SheetFrame
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL Finset Function
namespace Mind
variable {m : Mind} {v : Hid → Values} {key k : ℕ} {places : List ℕ → Prop} {l : List ℕ} {name name' : String}
instance : Inhabited Hid := ⟨0, 0, by simp⟩
theorem get_set_ne {n} (ne : name' ≠ name) : (m.set name n v).get name' = m.get name' := update_of_ne ne ..
theorem get_set {n} : (m.set name n v).get name = update (m.get name) n v := update_self ..
theorem next_say : (m.say v).next = v := (congrFun get_set 0).trans (update_self ..)
theorem get_write (a : name ≠ "secret") (b : name ≠ "written") : (m.write v key places).get name = m.get name := (get_set_ne b).trans (get_set_ne a)
theorem written_write : (m.write v key places).written k l ↔ m.written k l ∨ k = key ∧ places l := by
  rw [written, write, get_set, get_set_ne (by decide)]
  by_cases e : k = key
  · subst e; simp [or_comm, or_iff_not_imp_left]
  · simp [e, written]
theorem secret_write (h) : (m.write v key places).secret k h l = if k = key ∧ places l ∧ ¬m.written key l then v h l else m.secret k h l := by
  rw [secret, write, get_set_ne (by decide), get_set]
  by_cases e : k = key
  · subst e; simp
  · simp [e, secret]
theorem wrote_write (a : m.written k l) : (m.write v key places).written k l ∧ ∀ h, (m.write v key places).secret k h l = m.secret k h l :=
  ⟨written_write.2 (.inl a), fun h => (secret_write h).trans (if_neg fun e => e.2.2 (e.1 ▸ a))⟩
end Mind
variable [Setting] {A : Aim} {o o' o'' : Oracles.V} {s s' s'' : State} {L L' L'' : Ledger} {x : SecretV} {v : Hid → Values} {y : SheetState.V}
local notation "c" => cardCount
theorem maskCell_inj {b k i b' k' i'} (e : maskCell b k i = maskCell b' k' i') : b = b' ∧ k = k' ∧ i = i' := by
  simp only [maskCell, Prod.mk.injEq] at e; exact ⟨e.1, by omega, e.2.2⟩
theorem _root_.Readable.Oracles.V.Sure.shape (h : o.Sure s L) : ∃ (_ : Decoding) (μ : Meanings), o.Fine μ s := let ⟨_, p⟩ := h.some; ⟨_, _, (h.fine _ _ _ (L.allows p)).1⟩
theorem after_refl : o.After s L o s L ∧ o.Frame L o s L ∧ o.Light s L o s L :=
  ⟨⟨le_rfl, fun _ _ _ a => ⟨a, later_refl⟩, fun _ _ => rfl, rfl, fun _ _ a => ⟨a, fun _ => rfl⟩, fun _ _ => rfl, le_rfl, fun _ => id, fun _ y m => ⟨y, m, rfl, le_rfl⟩,
      fun _ _ m e => by cases e.symm.trans m⟩,
    fun _ _ m _ m' => by cases m.symm.trans m'; exact ⟨fun _ _ _ _ => id, rfl, fun _ _ _ => id⟩, fun _ => id⟩
theorem after_trans (a : o.After s L o' s' L') (b : o'.After s' L' o'' s'' L'') : o.After s L o'' s'' L'' :=
  ⟨a.le.trans b.le, fun h D μ x => let ⟨u, w⟩ := b.allows h D μ x; (a.allows h D μ u).imp_right (later_trans · w),
    fun n m => (b.registers n m).trans (a.registers n m), b.own.trans a.own,
    fun k l m => let ⟨u, w⟩ := a.wrote k l m; ⟨(b.wrote k l u).1, fun h => ((b.wrote k l u).2 h).trans (w h)⟩,
    fun i m => (b.rows i (m.imp_left fun m => let ⟨w, e⟩ := Option.isSome_iff_exists.1 m; Option.isSome_of_mem (a.le.words i w e))).trans (a.rows i m), a.count.trans b.count,
    fun k m => b.fixed k (a.fixed k m), fun i y m => let ⟨y', m', u⟩ := a.sheets i y m; let ⟨y'', m'', w⟩ := b.sheets i y' m'
      ⟨y'', m'', w.1.trans u.1, u.2.trans w.2⟩, fun i y'' m e => by
      cases m' : o'.sheets[i]? with
      | none => have := b.new i _ m m'; have := a.count; omega
      | some y' => obtain ⟨_, u, w, -⟩ := b.sheets i y' m'; cases u.symm.trans m; exact w ▸ a.new i y' m' e⟩
theorem frame_trans (a : o.After s L o' s' L') (b : o'.After s' L' o'' s'' L'') (f : o.Frame L o' s' L') (g : o'.Frame L' o'' s'' L'') :
    o.Frame L o'' s'' L'' := fun i y m y'' m'' => by
  obtain ⟨y', m', e, le⟩ := a.sheets i y m
  obtain ⟨f1, f2, f3⟩ := f i y m y' m'; obtain ⟨g1, g2, g3⟩ := g i y' m' y'' m''
  rw [e] at g1 g3
  exact ⟨fun n lo hi u w => g1 n lo hi (u.trans le) (f1 (mt (b.fixed _) n) lo hi u w), by omega, fun u b j w => f3 u b j (g3 (by omega) b j w)⟩
theorem light_trans (a : o.Light s L o' s' L') (b : o'.Light s' L' o'' s'' L'') : o.Light s L o'' s'' L'' := fun x m => a x (b x m)
theorem Ledger.Has.after (h : L.Has x v) (a : o.After s L o' s' L') : L'.Has x v := fun g D μ u => h g D μ (a.allows g D μ u).1
theorem Ledger.Has.of (a : L.Has x v) {h} (p : L.path h) {i} (m : InBox i x.shape) : L.mind.of x h i = v h i := a _ _ _ (L.allows p) i m
theorem Ledger.Has.settled (a : L.Has x v) (b : L.Settled v) {i} (m : InBox i x.shape) : L.Settled (L.mind.of x · i) := fun h h' e => by
  simp only [a.of e.left m, a.of e.right m, b h h' e]
theorem source_pool {p} (m : p ∈ o.pools) : p.sheet.number ∈ o.sources := List.mem_append_left _ (List.mem_map_of_mem m)
theorem source_lasting {k} (m : k ∈ o.lasting) : k.sheet ∈ o.sources := List.mem_append_right _ (List.mem_map_of_mem m)

/-- The ledger has grown, and kept what was written. -/
structure Ledger.Grown (L L' : Ledger) : Prop where
  (le : L ≤ L') (calm : L'.Calm) (some : ∃ h, L'.path h)
  wrote : ∀ key l, L.mind.written key l → L'.mind.written key l ∧ ∀ h, L'.mind.secret key h l = L.mind.secret key h l
  old : ∀ id, (L.words id).isSome ∨ id = indexWord → L'.mind.rows id = L.mind.rows id
  rows : ∀ id, ∀ w ∈ L'.words id, L'.mind.rows id = w.value ∧ w.id = id
  blank : ∀ key l, ¬L'.mind.written key l → ∀ h, L'.mind.secret key h l = 0
namespace Ledger.Grown
variable (g : L.Grown L')
include g
theorem known {id} (a : (L.words id).isSome ∨ id = indexWord) : (L'.words id).isSome ∨ id = indexWord :=
  a.imp_left fun a => let ⟨w, e⟩ := Option.isSome_iff_exists.1 a; Option.isSome_of_mem (g.le.words id w e)
theorem allows {h D μ} (a : L'.Allows h D μ) : L.Allows h D μ := ⟨g.le.path a.path, fun k l m => (a.secret k l (g.wrote k l m).1).trans ((g.wrote k l m).2 h),
  fun x m => (a.rows x (g.known m)).trans (congrFun (g.old _ m) h), a.good, a.plain⟩
theorem trans (g' : L'.Grown L'') : L.Grown L'' := ⟨g.le.trans g'.le, g'.calm, g'.some,
  fun k l m => let ⟨u, w⟩ := g.wrote k l m; ⟨(g'.wrote k l u).1, fun h => ((g'.wrote k l u).2 h).trans (w h)⟩,
  fun i m => (g'.old i (g.known m)).trans (g.old i m), g'.rows, g'.blank⟩
theorem knows {z u} (a : L.Knows z u) : L'.Knows z u ∧ L'.mind.rows z.word.id = L.mind.rows z.word.id := by
  unfold Ledger.Knows at *; split <;> rename_i e
  · rw [if_pos e] at a; rw [g.old _ (.inr rfl)]; exact ⟨fun h p => (a h (g.le.path p)).imp_left fun u h' p' => u h' (g.le.path p'), g.old _ (.inr e)⟩
  · rw [if_neg e] at a; obtain ⟨w, m, a⟩ := a; exact ⟨⟨w, g.le.words _ w m, a⟩, g.old _ (.inl (Option.isSome_of_mem m))⟩
theorem keeps {z} (a : L.Known z) : L'.Known z := ⟨a.1, (g.knows a.2.1).1, (g.knows a.2.1).2 ▸ a.2.2.mono g.le⟩
theorem whole {k} (a : ∀ l, L.mind.written k l) : L'.mind.secret k = L.mind.secret k := funext₂ fun h l => (g.wrote k l (a l)).2 h
/-- A sheet that stays fixed or pending. -/
theorem sheet (a : y.Sure s L) (same : s'.Fixed y.all.key ↔ s.Fixed y.all.key) (pending : ¬s.Fixed y.all.key →
    L'.SettledBut y.keys (L'.mind.secret y.all.key) ∧ ∀ l, L'.mind.written y.all.key l → InBox l [c, y.size]) : y.Sure s' L' := by
  refine ⟨a.key, (em _).elim (fun f => g.whole (a.fixed f).1 ▸ a.settled.mono g.le fun _ => id) (pending · |>.1),
    fun n => have n := mt same.2 n; ⟨(a.pending n).1, (pending n).2⟩, fun f => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := a.fixed (same.1 f)
  refine ⟨fun l => (g.wrote _ l (a1 l)).1, a2, (g.knows a3).1, fun w m => ?_⟩
  obtain ⟨w', m', -⟩ := (if_neg a2).mp a3
  cases (g.le.words _ _ m').symm.trans m
  refine (a4 w m').imp_right fun a => ?_
  split at a <;> rename_i e
  · rw [if_pos e, g.whole a1]; exact ⟨g.le.sealed _ _ a.1, a.2⟩
  · rw [if_neg e]; exact a.mono g.le fun _ => id
/-- All but sheets. -/
theorem sure (h : o.Sure s L) (sheets) (fine : ∀ h (D : Decoding) μ, L'.Allows h D μ → Oracles.V.Fine μ { o with sheets } s' ∧ Oracles.V.Ready μ { o with sheets } s')
    (written : ∀ key l, L'.mind.written key l → Even key ∧ key < 2 * s'.count) (fixed : ∀ k, s.Fixed k → s'.Fixed k)
    (barred : ∀ b key i, L'.barred (maskCell b key i) → L.barred (maskCell b key i) ∨ Even key ∧ s'.Fixed key ∧ ¬o.Unused s (maskCell b key i))
    (each : ∀ i : ℕ, ∀ y ∈ sheets[i]?, o.bounds i ≤ y.held ∧ y.Sure s' L') (size : o.sheets.size ≤ sheets.size)
    (dealt : ∀ i ∈ o.sources, ∀ y ∈ o.sheets[i]?, ∃ y' ∈ sheets[i]?, y.dealt ⊆ y'.dealt) : Oracles.V.Sure { o with sheets } s' L' :=
  ⟨g.calm, g.some, fine, g.rows, g.blank, written, fun b k i m => (barred b k i m).elim (fun m => (h.barred b k i m).imp_right (fixed k)) fun m => ⟨m.1, m.2.1⟩, each,
    ⟨h.pools.1, fun p m => let ⟨⟨y, a, q, b, d⟩, e, f, j, k, n⟩ := h.pools.2 p m; let ⟨y', a', sub⟩ := dealt _ (source_pool m) y a
      ⟨⟨y', a', q, sub b, d⟩, e, f, fun l => (g.wrote _ l (j l)).1, g.whole j ▸ k, fun i u => (n i u).imp_left fun n w =>
        (barred _ _ _ w).elim n fun w => w.2.2 ⟨_, i, rfl, .inr (.inl ⟨p, m, rfl, u⟩)⟩⟩⟩,
    ⟨fun z m => g.keeps (h.opening.1 z m), fun z m n => g.keeps (h.opening.2 z m n)⟩, fun w m l => (g.wrote _ l (h.words w m l)).1,
    fun z m => let ⟨a, b, v, d, e⟩ := h.bounded z m; ⟨a.trans_le size, b, v, d.mono g.le, fun _ _ _ u => e _ _ _ (g.allows u)⟩,
    fun k m => let ⟨⟨y, a, q, b, d⟩, e, j, n⟩ := h.lasting k m; let ⟨y', a', sub⟩ := dealt _ (source_lasting m) y a
      ⟨⟨y', a', q, sub b, d⟩, fixed _ e, fun l => (g.wrote _ l (j l)).1, fun i u => ⟨(n i u).1, g.whole j ▸ (n i u).2.1, fun w =>
        (barred _ _ _ w).elim (n i u).2.2 fun w => w.2.2 ⟨_, i, rfl, .inr (.inr ⟨k, m, u⟩)⟩⟩⟩⟩
theorem after (registers : ∀ name ∉ ["next", "operand", "secret", "written", "rows"], L'.mind.get name = L.mind.get name) (own : L'.own = L.own) :
    o.After s L o s L' := { (after_refl (L := L)).1 with le := g.le, allows := fun _ _ _ a => ⟨g.allows a, later_refl⟩, registers, own, wrote := g.wrote, rows := g.old }
/-- Nothing was written. -/
theorem still (h : o.Sure s L) (secret : L'.mind.get "secret" = L.mind.get "secret") (written : L'.mind.get "written" = L.mind.get "written")
    (barred : ∀ b key i, L'.barred (maskCell b key i) → L.barred (maskCell b key i) ∨ Even key ∧ s.Fixed key ∧ ¬o.Unused s (maskCell b key i)) : o.Sure s L' :=
  have w k l : L'.mind.written k l ↔ L.mind.written k l := by rw [Mind.written, written]; rfl
  g.sure h _ (fun _ _ _ a => h.fine _ _ _ (g.allows a)) (fun k l m => h.written k l ((w k l).1 m)) (fun _ => id) barred (fun i y m => (h.sheets i y m).imp_right fun a =>
    g.sheet a .rfl fun n => ⟨by rw [Mind.secret, secret]; exact a.settled.mono g.le fun _ => id, fun l u => (a.pending n).2 l ((w _ l).1 u)⟩) le_rfl fun _ _ y m => ⟨y, m, fun _ => id⟩
end Ledger.Grown
theorem _root_.Readable.Oracles.V.After.grown (a : o.After s L o' s' L') (h : o'.Sure s' L') : L.Grown L' := ⟨a.le, h.calm, h.some, a.wrote, a.rows, h.rows, h.blank⟩
theorem grown_of (h : o.Sure s L) (le : L ≤ L') (calm : L'.Calm) (some : ∃ h, L'.path h) (words : L'.words = L.words)
    (same : ∀ name ∈ ["secret", "written", "rows"], L'.mind.get name = L.mind.get name) : L.Grown L' :=
  have r : L'.mind.rows = L.mind.rows := same "rows" (by simp)
  ⟨le, calm, some, fun k l m => by rw [Mind.written, Mind.secret, same _ (by simp), same _ (by simp)]; exact ⟨m, fun _ => rfl⟩, fun _ _ => r ▸ rfl, r ▸ words ▸ h.rows,
    fun k l => by rw [Mind.written, Mind.secret, same _ (by simp), same _ (by simp)]; exact h.blank k l⟩
theorem grown_refl (h : o.Sure s L) : L.Grown L := grown_of h le_rfl h.calm h.some rfl fun _ _ => rfl
/-- The ledger alone has changed, and nothing was written. -/
theorem frame_still (written : L'.mind.get "written" = L.mind.get "written") (barred : ∀ i : ℕ, ∀ y ∈ o.sheets[i]?, o.bounds i < y.held →
    ∀ b j, L'.barred (maskCell b y.all.key j) → L.barred (maskCell b y.all.key j)) : o.Frame L o s L' := fun i y m _ m' => by
  cases m.symm.trans m'; exact ⟨fun _ _ _ _ u => by simpa only [Mind.Blank, Mind.written, written] using u, rfl, barred i y m⟩
theorem sure_think {f} (h : o.Sure s L) (same : ∀ name ∈ ["secret", "written", "rows"], (f L.mind).get name = L.mind.get name) :
    o.Sure s (L.think f) ∧ L.Grown (L.think f) ∧ o.Frame L o s (L.think f) ∧ o.Light s L o s (L.think f) :=
  have g := grown_of h (Ledger.le_think f) (h.calm.think f) h.some rfl same
  ⟨g.still h (same _ (by simp)) (same _ (by simp)) fun _ _ _ => .inl, g, frame_still (same _ (by simp)) fun _ _ _ _ _ _ => id, fun _ => id⟩
theorem sure_keeps {f} (h : o.Sure s L) (keeps : L.mind.Keeps (f L.mind)) :
    o.Sure s (L.think f) ∧ o.After s L o s (L.think f) ∧ o.Frame L o s (L.think f) ∧ o.Light s L o s (L.think f) :=
  (sure_think h fun n m => keeps n (by rintro rfl; simp at m) (by rintro rfl; simp at m)).imp_right (.imp_left
    (·.after (fun n m => keeps n (by rintro rfl; simp at m) (by rintro rfl; simp at m)) rfl))
theorem sure_spent {cells} (h : o.Sure s L) (g : L.Spent L' cells) (some : ∃ h, L'.path h) (keeps : L.mind.Keeps L'.mind) (words : L'.words = L.words)
    (own : L'.own = L.own) (taken : ∀ b key i, cells (maskCell b key i) → Even key ∧ s.Fixed key ∧ ¬o.Unused s (maskCell b key i)) :
    o.Sure s L' ∧ o.After s L o s L' :=
  have u := grown_of h g.le g.calm some words fun n m => keeps n (by rintro rfl; simp at m) (by rintro rfl; simp at m)
  ⟨u.still h (keeps _ (by decide) (by decide)) (keeps _ (by decide) (by decide)) fun b k i m => (g.barred _ m).imp_right (taken b k i),
    u.after (fun n m => keeps n (by rintro rfl; simp at m) (by rintro rfl; simp at m)) own⟩
theorem sure_said {m y} (h : o.Sure s L) (some : ∃ h, (L.said m y).path h) :
    o.Sure s (L.said m y) ∧ o.After s L o s (L.said m y) ∧ o.Frame L o s (L.said m y) ∧ o.Light s L o s (L.said m y) :=
  have := sure_spent (cells := ⊥) h ⟨Ledger.le_said m y, h.calm.said m y, fun _ => .inl⟩ some (fun _ _ _ => rfl) rfl rfl nofun
  ⟨this.1, this.2, frame_still rfl fun _ _ _ _ _ _ => id, fun _ => id⟩
theorem grown_keep {w : Rows} (g : L.Grown L) (new : L.new w.id) (load : L.SettledBut (fun _ => True) w.load) : L.Grown (L.keep w) :=
  have r : (L.keep w).mind.rows = update L.mind.rows w.id w.value := Mind.get_set
  ⟨Ledger.le_keep new, g.calm.keep new load, g.some, fun k l m => ⟨m, fun _ => rfl⟩, fun i m => by
    rw [r, update_of_ne]; rintro rfl; exact m.elim (by simp [new.2.2.1]) fun e => absurd (e ▸ new.1) (by decide), fun i u m => by
    rw [r]; by_cases e : i = w.id
    · subst e; cases (update_self ..).symm.trans m; exact ⟨update_self .., rfl⟩
    · rw [update_of_ne e]; exact g.rows i u ((update_of_ne e ..).symm.trans m), g.blank⟩
theorem sure_keep {w : Rows} (h : o.Sure s L) (new : L.new w.id) (load : L.SettledBut (fun _ => True) w.load) :
    o.Sure s (L.keep w) ∧ o.After s L o s (L.keep w) ∧ o.Frame L o s (L.keep w) ∧ o.Light s L o s (L.keep w) :=
  have g := grown_keep (grown_refl h) new load
  ⟨g.still h rfl rfl fun _ _ _ => .inl, g.after (fun _ m => Mind.get_set_ne (by rintro rfl; simp at m)) rfl, frame_still rfl fun _ _ _ _ _ _ => id, fun _ => id⟩
theorem ready_on [Decoding] {μ} (f : o.Fine μ s) (r : o.Ready μ s) (back : ∀ k < 2 * s.count, s'.Fixed k → s.Fixed k) : o.Ready μ s' :=
  { r with answered := ⟨fun y m a => r.answered.1 y m (back _ (f.sheets.1 y m).all.2.2.2 a), r.answered.2⟩ }
/-- The state of P has moved on, and no sheet was committed. -/
theorem sure_state (h : o.Sure s L) (fine : ∀ [Decoding] μ, o.Fine μ s → o.Fine μ s') (fixed : ∀ k, s.Fixed k → s'.Fixed k)
    (back : ∀ k < 2 * s.count, s'.Fixed k → s.Fixed k) : o.Sure s' L ∧ o.After s L o s' L ∧ o.Frame L o s' L ∧ o.Light s L o s' L := by
  obtain ⟨D, μ, f⟩ := h.shape
  have count := count_le f fixed
  refine ⟨(grown_refl h).sure h _ (fun _ _ _ a => let ⟨u, w⟩ := h.fine _ _ _ a; ⟨fine _ u, ready_on u w back⟩)
    (fun k l m => (h.written k l m).imp_right (by omega)) fixed (fun _ _ _ => .inl) (fun i y m => (h.sheets i y m).imp_right fun a => (grown_refl h).sheet a
      ⟨back _ (f.sheets.1 y (Array.mem_of_getElem? m)).all.2.2.2, fixed _⟩ fun n => ⟨a.settled, (a.pending n).2⟩) le_rfl fun _ _ y m => ⟨y, m, fun _ => id⟩,
    { (after_refl (o := o) (s := s) (L := L)).1 with allows := fun _ _ _ a => ⟨a, later_of fun k m => ⟨fixed k m, rfl⟩⟩, count, fixed }, (after_refl (s := s')).2.1,
    fun _ => .imp_right fun ⟨k, i, e, u⟩ => ⟨k, i, e, u.imp_left (by omega)⟩⟩
theorem sure_gains {δ} (h : o.Sure s L) (g : Gains s s' δ) : o.Sure s' L ∧ o.After s L o s' L ∧ o.Frame L o s' L ∧ o.Light s L o s' L :=
  sure_state h (fun _ f => (fine_gains f g).1) g.keeps fun _ a m => ⟨a, g.pending ▸ m.2⟩
theorem grown_write {key places} (g : L.Grown L) : L.Grown (L.think (·.write v key places)) :=
  have r : (L.mind.write v key places).rows = L.mind.rows := Mind.get_write (by decide) (by decide)
  ⟨Ledger.le_think _, g.calm.think _, g.some, fun _ _ => Mind.wrote_write, fun _ _ => congrFun r _, fun i w m => (congrFun r i).symm ▸ g.rows i w m,
    fun k l n h => (Mind.secret_write h).trans ((if_neg fun e => n (Mind.written_write.2 (.inr ⟨e.1, e.2.1⟩))).trans (g.blank k l (fun u => n (Mind.written_write.2 (.inl u))) h))⟩
theorem key_apart [Decoding] {μ} (f : o.Fine μ s) {i j : ℕ} {y' k} (m : y ∈ o.sheets[i]?) (m' : y' ∈ o.sheets[j]?) (a : y.keys k) (b : y'.keys k) : i = j := by
  by_contra ne
  obtain ⟨lt, rfl⟩ := Array.getElem?_eq_some_iff.1 m; obtain ⟨lt', rfl⟩ := Array.getElem?_eq_some_iff.1 m'
  have := List.pairwise_iff_getElem.1 (List.nodup_flatMap.1 f.apart).2
  exact (Nat.lt_or_gt_of_ne ne).elim (fun u => this i j lt lt' u a b) fun u => this j i lt' lt u b a
/-- One sheet changes, with what is written under its key; openings may move on. -/
theorem sure_modify {n f} (h : o.Sure s L) (g : L.Grown L') (m : y ∈ o.sheets[n]?) (sheets : o'.sheets = o.sheets.modify n f)
    (same : o'.pools ⊆ o.pools ∧ (o'.pools.map (·.masks.key)).Nodup ∧ o'.openWords = o.openWords ∧ o'.tie = o.tie ∧ ∀ i ≠ n, o'.bounds i = o.bounds i)
    (opening : (∀ x ∈ o'.promised ++ o'.valued ++ o'.folded, x ∈ o.promised ++ o.valued ++ o.folded) ∧ ∀ z' ∈ o'.stack, ∃ z ∈ o.stack, z'.oracle = z.oracle)
    (bounded : ∀ z ∈ o'.bounded, z ∈ o.bounded ∨ z.sheet.number = n ∧ z.numbers.shape.head? = some c ∧ ∃ v, L'.Settled v ∧ L'.Has z.numbers v)
    (fine : ∀ h (D : Decoding) μ, L'.Allows h D μ → o'.Fine μ s' ∧ o'.Ready μ s' ∧ o.Later μ s μ o' s')
    (barred : L'.barred = L.barred) (touch : ∀ k ≠ y.all.key, k < 2 * s.count ∨ ¬(f y).keys k → L'.mind.secret k = L.mind.secret k ∧ L'.mind.written k = L.mind.written k)
    (new : o'.bounds n ≤ (f y).held ∧ (f y).Sure s' L' ∧ (f y).all = y.all ∧ y.size ≤ (f y).size) (dealt : ∀ i ∈ o'.sources, i = n → y.dealt ⊆ (f y).dealt)
    (back : ∀ k < 2 * s.count, ¬y.keys k → s'.Fixed k → s.Fixed k)
    (registers : ∀ name ∉ ["next", "operand", "secret", "written", "rows"], L'.mind.get name = L.mind.get name) (own : L'.own = L.own)
    (lasting : o'.lasting = o.lasting := by rfl) :
    o'.Sure s' L' ∧ o.After s L o' s' L' ∧ o.Light s L o' s' L' ∧ ((f y).held + o.bounds n = y.held + o'.bounds n →
      (¬s'.Fixed y.all.key → ∀ card, ∀ i < y.size, L'.mind.written y.all.key [card, i] → L.mind.written y.all.key [card, i]) → o.Frame L o' s' L') := by
  obtain ⟨D, μ, u⟩ := h.shape; obtain ⟨t, p⟩ := g.some
  have fixed k a := ((fine _ _ _ (L'.allows p)).2.2.keeps k a).1
  have count := count_le u fixed
  have cases {i z'} (a : z' ∈ o'.sheets[i]?) : i = n ∧ z' = f y ∨ i ≠ n ∧ z' ∈ o.sheets[i]? ∧ ¬y.keys z'.all.key := by
    rw [sheets, Array.getElem?_modify] at a; split at a
    · subst i; rw [show o.sheets[n]? = _ from m] at a; cases a; exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨Ne.symm ‹_›, a, fun b => ‹¬_› (key_apart u m a b (.head _))⟩
  have onto {i z} (a : z ∈ o.sheets[i]?) : (if n = i then f z else z) ∈ o'.sheets[i]? := by
    rw [sheets, Array.getElem?_modify, show o.sheets[i]? = _ from a]; split <;> rfl
  have lasts : o'.Lasts = o.Lasts := by unfold Oracles.V.Lasts; rw [lasting]
  have ne {k} (a : ¬y.keys k) : k ≠ y.all.key := fun e => a (e ▸ .head _)
  refine ⟨⟨g.calm, g.some, fun _ _ _ a => (fine _ _ _ a).imp_right (·.1), g.rows, g.blank, fun k l a => ?_, fun b k i a => (h.barred b k i (barred ▸ a)).imp_right (fixed k),
    fun i z a => ?_, ⟨same.2.1, fun q a => ?_⟩, ⟨fun z a => g.keeps (h.opening.1 z ?_), fun z' a b => let ⟨z, d, e⟩ := opening.2 z' a; e ▸ g.keeps (h.opening.2 z d (e ▸ b))⟩,
    same.2.2.1 ▸ same.2.2.2.1 ▸ fun w a l => (g.wrote _ l (h.words w a l)).1, fun z a => ?_, fun q a => ?_⟩,
    ⟨g.le, fun _ _ _ a => ⟨g.allows a, (fine _ _ _ a).2.2⟩, registers, own, g.wrote, g.old, count, fixed, fun i z a => ⟨_, onto a, ?_⟩, fun i z a e => ?_⟩,
    fun _ => .imp (barred ▸ id) fun ⟨k, i, e, a⟩ => ⟨k, i, e, a.imp (by omega) (.imp (fun ⟨q, a, b⟩ => ⟨q, same.1 a, b⟩) (lasts ▸ id))⟩, fun held blank i z a z' a' => ?_⟩
  · by_cases e : k = y.all.key
    · exact e ▸ (u.sheets.1 y (Array.mem_of_getElem? m)).all.2.2.imp_right (by omega)
    · refine (em ((f y).keys k)).elim (fun b => ?_) fun b => (h.written k l ((touch k e (.inr b)).2 ▸ a)).imp_right (by omega)
      let _ := L'.decoding t; exact keys_named ((fine _ _ _ (L'.allows p)).1.sheets.1 _ (Array.mem_of_getElem? (if_pos rfl ▸ onto m))) k b
  · obtain ⟨rfl, rfl⟩ | ⟨b, a, d⟩ := cases a; · exact ⟨new.1, new.2.1⟩
    obtain ⟨e, j⟩ := h.sheets i z a
    exact ⟨same.2.2.2.2 i b ▸ e, g.sheet j ⟨back _ (u.sheets.1 z (Array.mem_of_getElem? a)).all.2.2.2 d, fixed _⟩ fun k =>
      ⟨(touch _ (ne d) (.inl (u.sheets.1 z (Array.mem_of_getElem? a)).all.2.2.2)).1 ▸ j.settled.mono g.le fun _ => id, (touch _ (ne d) (.inl (u.sheets.1 z (Array.mem_of_getElem? a)).all.2.2.2)).2 ▸ (j.pending k).2⟩⟩
  · obtain ⟨⟨z, b, r, d, e⟩, j1, j2, j3, j4, j5⟩ := h.pools.2 q (same.1 a)
    refine ⟨⟨_, onto b, r, ?_, e⟩, j1, j2, fun l => (g.wrote _ l (j3 l)).1, g.whole j3 ▸ j4, barred ▸ lasts ▸ j5⟩
    split; exacts [by subst n; cases m.symm.trans b; exact dealt _ (source_pool a) rfl d, d]
  · exact List.mem_append.2 ((List.mem_append.1 a).imp (same.2.2.1 ▸ id) fun a => let ⟨x, b, e⟩ := List.mem_map.1 a; e ▸ List.mem_map_of_mem (opening.1 x b))
  · rw [sheets, Array.size_modify]
    exact (bounded z a).elim (fun a => let ⟨a, b, v, d, e⟩ := h.bounded z a; ⟨a, b, v, d.mono g.le, fun _ _ _ u => e _ _ _ (g.allows u)⟩)
      fun a => ⟨a.1 ▸ (Array.getElem?_eq_some_iff.1 m).1, a.2⟩
  · obtain ⟨⟨z, b, r, d, e⟩, j1, j2, j3⟩ := h.lasting q (lasting ▸ a)
    refine ⟨⟨_, onto b, r, ?_, e⟩, fixed _ j1, fun l => (g.wrote _ l (j2 l)).1, by rw [barred, lasting, g.whole j2]; exact j3⟩
    split; exacts [by subst n; cases m.symm.trans b; exact dealt _ (source_lasting a) rfl d, d]
  · split; exacts [(by subst n; cases m.symm.trans a; exact new.2.2), ⟨rfl, le_rfl⟩]
  · obtain ⟨rfl, -⟩ | ⟨-, b, -⟩ := cases a; exacts [(nomatch e.symm.trans m), (nomatch e.symm.trans b)]
  · obtain ⟨rfl, rfl⟩ | ⟨b, a', d⟩ := cases a'
    · cases m.symm.trans a; exact ⟨fun k lo hi e j card i r t w => j card i r t (blank k card i (by omega) w), held, fun _ _ _ => barred ▸ id⟩
    · cases a.symm.trans a'; exact ⟨fun _ _ _ _ => by rw [Mind.Blank, Mind.Blank, (touch _ (ne d) (.inl (u.sheets.1 z (Array.mem_of_getElem? a)).all.2.2.2)).2]; exact id, by rw [same.2.2.2.2 i b], fun _ _ _ => barred ▸ id⟩
/-- Entries are written under a named key; in a pending sheet, inside its room. -/
theorem sure_write {key places} (h : o.Sure s L) (named : Even key ∧ key < 2 * s.count) (sheet : ∀ y ∈ o.sheets, y.all.key = key → ¬s.Fixed key →
    ∀ l, places l → InBox l [c, y.size] ∧ L.SettledBut y.keys (v · l)) : let L' := L.think (·.write v key places); o.Sure s L' ∧ o.After s L o s L' := by
  have g := grown_write (v := v) (key := key) (places := places) (grown_refl h)
  refine ⟨g.sure h _ (fun _ _ _ a => h.fine _ _ _ (g.allows a)) (fun k l m => (Mind.written_write.1 m).elim (h.written k l) (·.1 ▸ named)) (fun _ => id)
    (fun _ _ _ => .inl) (fun i y m => (h.sheets i y m).imp_right fun a => g.sheet a .rfl fun n => ⟨fun u w e k => funext fun l => ?_, fun l u => ?_⟩)
    le_rfl fun _ _ y m => ⟨y, m, fun _ => id⟩, g.after (fun _ m => Mind.get_write (by rintro rfl; simp at m) (by rintro rfl; simp at m)) rfl⟩
  · refine (Mind.secret_write u).trans (.trans ?_ (Mind.secret_write w).symm); split <;> rename_i b
    · exact (sheet y (Array.mem_of_getElem? m) b.1 (b.1 ▸ n) l b.2.1).2 u w (g.le.same u w e) k
    · exact congrFun (a.settled u w (g.le.same u w e) k) l
  · exact (Mind.written_write.1 u).elim ((a.pending n).2 l) fun b => (sheet y (Array.mem_of_getElem? m) b.1 (b.1 ▸ n) l b.2).1
theorem SecretV.Area.reads {lo hi} (a : x.Area lo hi) : ∃ ι : List ℕ → ℕ × ℕ, (∀ i, InBox i x.shape → ((ι i).1 < c ∧ lo ≤ (ι i).2 ∧ (ι i).2 < hi ∧
    ∀ y, x.entry y i = y [(ι i).1, (ι i).2]) ∧ Classical.epsilon (x.reads · [(ι i).1, (ι i).2]) = i) ∧
    ∀ i l, x.reads i l ↔ InBox i x.shape ∧ l = [(ι i).1, (ι i).2] := by
  obtain ⟨ι, inj, a⟩ := a
  have r i l : x.reads i l ↔ InBox i x.shape ∧ l = [(ι i).1, (ι i).2] := and_congr_right fun m => by simp [(a i m).2.2.2, V.sameAll]
  refine ⟨ι, fun i m => ⟨a i m, ?_⟩, r⟩
  obtain ⟨u, e⟩ := (r _ _).1 (Classical.epsilon_spec (p := (x.reads · [(ι i).1, (ι i).2])) ⟨i, (r _ _).2 ⟨m, rfl⟩⟩)
  exact inj u m (by simp only [List.cons.injEq, and_true] at e; exact Prod.ext e.1.symm e.2.symm)
/-- v may read masks under the sheet's keys; the sheet is then held until they are used. -/
theorem sure_fill {lo hi} {i : ℕ} (h : o.Sure s L) (m : y ∈ o.sheets[i]?) (key : x.key = y.all.key) (area : x.Area lo hi)
    (inside : hi ≤ y.size) (blank : L.mind.Blank x.key lo hi) (settled : ∀ l, InBox l x.shape → L.SettledBut y.keys (v · l)) : let L' := L.think (·.fill x v)
    o.Sure s L' ∧ o.After s L o s L' ∧ L'.Has x v ∧ ∀ k a b, k ≠ x.key ∨ b ≤ lo ∨ hi ≤ a → L.mind.Blank k a b → L'.mind.Blank k a b := by
  obtain ⟨D, μ, f⟩ := h.shape; obtain ⟨ι, a, r⟩ := area.reads
  have fy := (f.sheets.1 y (Array.mem_of_getElem? m)).all
  refine and_assoc.1 ⟨sure_write h (key ▸ fy.2.2) fun y' m' e _ l ⟨j, u⟩ => ?_, fun g D μ u j b => ?_, fun k p q apart old card j u w z => ?_⟩
  · obtain ⟨i', m'⟩ := Array.getElem?_of_mem m'
    cases key_apart f m m' (.head _) (key ▸ e ▸ .head _); cases m.symm.trans m'
    obtain ⟨b, rfl⟩ := (r _ _).1 u; obtain ⟨⟨a1, -, a3, -⟩, a5⟩ := a j b
    exact ⟨.cons a1 (.cons (by omega) .nil), a5.symm ▸ settled j b⟩
  · obtain ⟨⟨-, a2, a3, a4⟩, a5⟩ := a j b
    have : ∃ i, x.reads i [(ι j).1, (ι j).2] := ⟨j, (r _ _).2 ⟨b, rfl⟩⟩
    rw [SecretV.at, a4, pow_one, u.secret _ _ (Mind.written_write.2 (.inr ⟨rfl, this⟩))]
    exact (Mind.secret_write g).trans ((if_pos ⟨rfl, this, blank _ _ a2 a3⟩).trans (congrArg _ a5))
  · obtain z | ⟨rfl, j', z⟩ := Mind.written_write.1 z; · exact old _ _ u w z
    obtain ⟨b, e⟩ := (r _ _).1 z; have := (a j' b).1; cases e; omega
/-- Masks that were taken. Light steps keep this, and masks that are taken later have other cells. -/
structure Taken (o : Oracles.V) (s : State) (L : Ledger) (x : SecretV) (cells : List ℕ → Cell) : Prop where
  (masks : L.Masks x cells) (written : ∀ l, L.mind.written x.key l) (even : Even x.key) (fixed : s.Fixed x.key)
  cells : ∀ l, In l (tops x.shape) → ¬o.Unused s (cells l) ∧ ∃ i, cells l = maskCell false x.key i
  apart : ∀ y ∈ o.sheets, y.all.key ≠ x.key
theorem Taken.allows {cells h D μ} (a : Taken o s L x cells) (u : L.Allows h D μ) : μ x.key = L.mind.secret x.key h := funext fun l => u.secret _ l (a.written l)
theorem Taken.has {cells} (a : Taken o s L x cells) : L.Has x fun h l => h.tape (cells l) := fun h _ _ u l m => by
  rw [SecretV.at, a.allows u]; exact a.masks.2 h l m.in
theorem Taken.light {cells} (a : Taken o s L x cells) (b : o.After s L o' s' L') (g : o.Light s L o' s' L') : Taken o' s' L' x cells :=
  have free l m (u) := (g (cells l) u).elim (a.masks.1.2 l m).1 (a.cells l m).1
  ⟨⟨⟨a.masks.1.1, fun l m => ⟨fun u => free l m (.inl u), (a.masks.1.2 l m).2⟩⟩, fun h l m => .trans (congrArg (x.entry · l)
      (funext fun i => congrArg (· ^ 1) ((b.wrote _ i (a.written i)).2 h))) (a.masks.2 h l m)⟩, fun l => (b.wrote _ l (a.written l)).1, a.even, b.fixed _ a.fixed,
    fun l m => ⟨fun u => free l m (.inr u), (a.cells l m).2⟩, fun y' m => by
      obtain ⟨i, m⟩ := Array.getElem?_of_mem m
      cases e : o.sheets[i]? with
      | none => have := b.new i _ m e; have := a.fixed.1; omega
      | some y => obtain ⟨_, u, w, -⟩ := b.sheets i y e; cases u.symm.trans m; exact w ▸ a.apart y (Array.mem_of_getElem? e)⟩
/-- A gadget has spent masks that were taken. -/
theorem sure_taken {C} (h : o.Sure s L) (g : L.Spent L' C) (some : ∃ h, L'.path h) (keeps : L.mind.Keeps L'.mind) (words : L'.words = L.words)
    (own : L'.own = L.own) (taken : ∀ z, C z → ∃ x cells, Taken o s L x cells ∧ ∃ l, In l (tops x.shape) ∧ cells l = z) :
    o.Sure s L' ∧ o.After s L o s L' ∧ o.Frame L o s L' := by
  have key b k i (m : C (maskCell b k i)) : (Even k ∧ s.Fixed k ∧ ¬o.Unused s (maskCell b k i)) ∧ ∀ y ∈ o.sheets, y.all.key ≠ k := by
    obtain ⟨x, cells, a, l, u, e⟩ := taken _ m; obtain ⟨n, j, w⟩ := a.cells l u
    obtain ⟨-, rfl, -⟩ := maskCell_inj (e.symm.trans w); exact ⟨⟨a.even, a.fixed, e ▸ n⟩, a.apart⟩
  exact and_assoc.1 ⟨sure_spent h g some keeps words own fun b k i m => (key b k i m).1, frame_still (keeps _ (by decide) (by decide))
    fun i y m _ b j u => (g.barred _ u).resolve_right fun u => (key _ _ _ u).2 y (Array.mem_of_getElem? m) rfl⟩
/-- The masks of a committed sheet are given up. -/
theorem sure_bar {i : ℕ} (h : o.Sure s L) (m : y ∈ o.sheets[i]?) (fixed : s.Fixed y.all.key) (free : ∀ j ∈ o.sources, j ≠ i) :
    let L' := L.bar (Ledger.under y.keys); o.Sure s L' ∧ o.After s L o s L' ∧ (y.held ≤ o.bounds i → o.Frame L o s L') ∧
      L'.Settled (L.mind.secret y.all.key) ∧ (!y.last → L'.Known y.oracle) := by
  obtain ⟨D, μ, f⟩ := h.shape; have fy := f.sheets.1 y (Array.mem_of_getElem? m); have a := (h.sheets i y m).2
  refine and_assoc.1 ⟨sure_spent h ⟨Ledger.le_bar _, h.calm.bar _, fun _ => id⟩ h.some (fun _ _ _ => rfl) rfl rfl ?_,
    fun le => frame_still rfl fun j y' m' lt b n u => u.resolve_right ?_, h.calm.settle a.settled, fun last => ?_⟩
  · rintro b k n ⟨_, _, _, u, e⟩; obtain ⟨-, rfl, -⟩ := maskCell_inj e
    have : Even k ∧ s.Fixed k := (List.mem_cons.1 u).elim (· ▸ ⟨fy.all.2.2.1, fixed⟩) fun u => by
      obtain ⟨q, z, rfl⟩ := List.mem_map.1 u; obtain ⟨-, -, -, b, -, _, -, -, d⟩ := fy.dealt q z; exact ⟨b, (d fixed).1⟩
    refine ⟨this.1, this.2, fun ⟨_, _, e, w⟩ => ?_⟩
    obtain ⟨-, rfl, -⟩ := maskCell_inj e
    obtain w | ⟨p, w, rfl, -⟩ | ⟨p, w, rfl, -⟩ := w; · exact this.2.1.not_ge w
    · obtain ⟨y', m', q, z, e⟩ := (h.pools.2 p w).1
      exact free _ (source_pool w) (key_apart f m' m (.tail _ (List.mem_map.2 ⟨q, z, by rw [e]⟩)) u)
    · obtain ⟨y', m', q⟩ := (h.lasting p w).1
      exact free _ (source_lasting w) (key_apart f m' m (.tail _ (List.mem_map.2 q)) u)
  · rintro ⟨_, _, _, u, e⟩; obtain ⟨-, rfl, -⟩ := maskCell_inj e
    cases key_apart f m m' u (.head _); cases m.symm.trans m'; omega
  · obtain ⟨-, a2, a3, a4⟩ := a.fixed fixed
    have last : ¬y.last := by simpa using last
    rw [if_neg last] at a3; refine ⟨(fy.committed fixed).2.1, a3, ?_⟩
    obtain ⟨w, u, -, e, -⟩ := (if_neg a2).mp a3
    erw [(h.rows _ w u).1]
    exact .rows (id := y.oracle.word.id) u (h.calm.settle ((if_neg last).mp (a4 w u).2)) (e ▸ Nat.pos_of_ne_zero (fy.committed fixed).2.1)
end Readable.Direct
