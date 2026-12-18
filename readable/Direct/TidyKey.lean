-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The programs of a key are in form. -/
import Direct.TidyPlays
import Direct.Blind
import Direct.Finished
import Direct.Ran
import Direct.Twins.Link
import Direct.KeyOpen
import Protocol.Listed
noncomputable section
namespace Readable.Direct
open KL List
def shownWords (p : Parameters) : List ℕ := if p.share = 0 then [] else [wordsNumber]
def _root_.Readable.Start.for (B : Start) (p : Parameters) : Start := { B with shown := shownWords p ++ B.shown }
theorem for_plain {B : Start} {p} (h : p.share = 0) : B.for p = B := by simp [Start.for, shownWords, h]
theorem setting_begun {p : Parameters} (shown words) (plain : ∀ i ∈ 0 :: shown, ¬isAdvised i := by decide) : ∃ S : Setting, S.parameters = p ∧ (∀ i, i ∈ S.shown ↔ i ∈ shownWords p ++ 0 :: shown) ∧ ∀ q, q ∈ S.words ↔ q ∈ (words : List _) :=
  have big : 2 ^ 35 < prime := by decide
  let G : Ground prime := ⟨(↑), fun _ a _ b => (CharP.natCast_injOn_Iio _ prime (lt_trans a big) (lt_trans b big) ·), 0, ⊤⟩
  ⟨⟨G, p, fun _ => domLeaf G, {i | i ∈ shownWords p ++ 0 :: shown}, {q | q ∈ words}, forall_mem_append.2 ⟨by unfold shownWords; split <;> decide, plain⟩, by simp +contextual [shownWords], ⟨mem_append_right _ (.head _), rfl⟩, 0, default, default, id, 0⟩, rfl, fun _ => .rfl, fun _ => .rfl⟩
/-- **A one-time text has a twin**, on the stack of this frame. -/
def OnceTwinned (x : Text) (f : Frame) : Prop := let p := x.parameters; (p.advice = false ∧ p.salted ∧ p.owns = 0) ∧ ∃ m, x.run = m >>= Tie.finish ∧
  ∀ [Setting], Starts f 1 → (p.delegates → indexZ ∈ Setting.shown) → ∃ v, den .bare m v
/-- **So has a batch's.** -/
def BatchTwinned (x : Text) (f g : Frame) : Prop := let p := x.parameters; ∃ m, x.run = m >>= finishBatch ∧
  (∀ s own t, m s = .ok own t → t.owns = p.owns → own.map (·.number) = range' 1 p.owns ∧ p.owns < 2 ^ 20) ∧
  ∀ [Setting], Starts f 1 → Starts g 8 → (p.delegates → indexZ ∈ Setting.shown) → ∃ v, den .bare m v
theorem readers_own {proof s own t} (run : checkedByReaders proof s = .ok own t) : own.map (·.number) = range' 1 t.owns ∧ t.owns < 2 ^ 20 := by
  ran [checkedByReaders, parameters] at run
  obtain ⟨_, _, -, _, _, -, a, b, rfl, rfl⟩ := run; exact ⟨a, b⟩
theorem link_twinned (f) : OnceTwinned (linkText f) f := ⟨⟨rfl, rfl, rfl⟩, _, rfl, fun h _ => ⟨_, den_app (den_app proveLink.den (den_stack h)) (by twin)⟩⟩
theorem twin_twinned (f n) : BatchTwinned (twinText f n) f.copy { f with n } :=
  ⟨proveTwin (f.copy.stack 1 1) ({ f with n }.stack 8 1) f.oracles >>= fun _ => pure ([[1], [], [], [1], [1], [1], [1], [1, 1], []].mapIdx fun i => Own.mk (i + 1)), by rw [bind_assoc]; rfl,
    fun _ _ _ run _ => by obtain ⟨_, _, -, ⟨⟩⟩ := ok_bind.1 run; exact ⟨rfl, show 9 < _ by decide⟩,
    fun a b _ => ⟨_, MonadSem.bind (den_app (den_app (den_app proveTwin.den (den_stack a)) (den_stack b)) (show den _ f.oracles _ by twin)) fun _ _ _ _ _ => MonadSem.pure (den_refl ..)⟩⟩
def _root_.Readable.Program.Kept (P : Program) : Prop := P.Counted ∧ P.Laid
variable {x y : Text} {f g : Frame} {P : Program} {choices choices' : Choices}
def points (z : Bool) : List ℕ := if z then [indexZ] else []
abbrev onceStart (f : Frame) (z : Bool) : Start := ⟨[0, 2, 3] ++ points z, [(1, f.n, f.cards * f.rows.sum)], []⟩
abbrev batchStart (f g : Frame) (z : Bool) (P : Program) : Start := ⟨[0, 2, 3, 9, 10] ++ points z, [(1, f.n, f.cards * f.rows.sum), (8, g.n, g.cards * g.rows.sum)], P.brought⟩
theorem OnceTwinned.finished (h : OnceTwinned x f) (e : x.expand choices = .ok P) (z : Bool) (k : x.parameters.delegates → z) :
    Finished x.parameters ((onceStart f z).for x.parameters) P [.tied P.result.1, .leaf P.result.2] := by
  obtain ⟨p, _⟩ := x; obtain ⟨a, m, rfl, h⟩ := h
  obtain ⟨_, rfl, sh, wd⟩ := setting_begun (p := p) ([2, 3] ++ points z) [(1, f.n, f.cards * f.rows.sum)] (by cases z <;> decide)
  obtain ⟨v, h⟩ := h (by simp [Starts, sh, wd]) fun u => by simp [sh, points, k u]
  obtain ⟨c, s, Q, run, last, rfl⟩ := expand_ok e
  have := Direct.finished (B := (onceStart f z).for _) (marks := [.tied c.points.id, .leaf c.answers.id]) ⟨⟨(sh · |>.1), by simp only [Start.for, shownWords]; split <;> cases z <;> decide⟩, (wd · |>.1), fun u => absurd a.2.2 u.ne'⟩ h run last (expand_clean e run)
    (fun ω b d => forall_mem_cons.2 ⟨d.2.1.2, forall_mem_singleton.2 d.2.2.1.2.1.2.1⟩)
    (Script.Clean.plain (c := { s.script with marks := _ }) a.1).2
  exact { this with tidy := this.tidy.imp_left ({ · with }) }
theorem points_eq {α} (o : Option α) : (o.toList.map fun _ => indexZ) = points o.isSome := by cases o <;> rfl
theorem committed_of {C : Committed} {p} (u : Finished p (onceStart f p.delegates) C.commit [.tied C.commit.result.1, .leaf C.commit.result.2]) (a : p.salted ∧ p.share = 0)
    (b : OnceTwinned y f) (bare : y.parameters.delegates = false) (none : y.parameters.share = 0) (e' : y.expand choices' = .ok C.link)
    (sizes : C.symbols = f.n ∧ C.rows + C.spare = f.cards * f.rows.sum) : C.Tidy ∧ C.commit.Kept ∧ C.link.Kept ∧ C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.index.isSome = p.delegates := by
  have v := for_plain none ▸ b.finished e' p.delegates (by simp [bare])
  have each {p B P} (s : p.salted = true) (n : p.share = 0) (h : Finished p B P [.tied P.result.1, .leaf P.result.2]) : P.Tidy B ∧ Tied P.steps P.tosses P.result.1 ∧ P.result.2 ∈ P.visible B ∧ P.drawn = [] ∧ P.Ruled (· = 0) :=
    ⟨h.tidy.1, (h.seen _).2 (by simp), (h.seen _).1 (by simp), eq_nil_iff_forall_not_mem.2 fun q m => by simpa [s] using h.drawn q m, (h.plain n).imp_left fun k _ _ _ _ m => (k _ _ _ _ m).2 s⟩
  refine ⟨⟨?_, ⟨eq_nil_iff_forall_not_mem.2 fun q m => by simpa [Parameters.lists, bare] using v.data q m, by simpa [bare] using v.index⟩, fun q m => ?_⟩, ⟨u.plays_counted, u.laid⟩, ⟨v.plays_counted, v.laid⟩, u.kinds a.1, v.kinds b.1.2.1, u.index⟩
  · rw [Committed.start, points_eq, u.index, sizes.1, sizes.2]; exact forall_mem_cons.2 ⟨each a.1 a.2 u, forall_mem_singleton.2 (each b.1.2.1 none v)⟩
  · have := u.data q m; revert this; cases q.2.2 <;> simp +contextual [Parameters.lists, a.1]
theorem committed_tidy {C : Committed} (a : OnceTwinned x f) (b : OnceTwinned y f) (bare : y.parameters.delegates = false) (e : x.expand choices = .ok C.commit) (e' : y.expand choices' = .ok C.link)
    (sizes : C.symbols = f.n ∧ C.rows + C.spare = f.cards * f.rows.sum) (none : x.parameters.share = 0 ∧ y.parameters.share = 0 := by exact ⟨rfl, rfl⟩) :
    C.Tidy ∧ C.commit.Kept ∧ C.link.Kept ∧ C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.index.isSome = x.parameters.delegates :=
  committed_of (for_plain none.1 ▸ a.finished e _ id :) ⟨a.1.2.1, none.1⟩ b bare none.2 e' sizes
theorem tidy_listing {B} (h : P.Tidy B ∧ ∀ i ∈ P.written, i < 2 ^ 23 ∨ 2 ^ 25 ≤ i) : Program.Tidy B { P with drawn := listedMade ++ P.drawn } := by
  have k : (listedMade.map (·.1)).Nodup ∧ ∀ i ∈ listedMade.map (·.1), 2 ^ 23 ≤ i ∧ i < 2 ^ 24 := by decide +kernel
  generalize listedMade = l at k ⊢
  have f : P.found B ⊆ Program.found B { P with drawn := l ++ P.drawn } := fun i => by simp only [Program.found, Program.base, map_append, mem_append]; tauto
  have w : Program.written { P with drawn := l ++ P.drawn } = l.map (·.1) ++ P.written := by simp [Program.written, Program.definitions]
  exact { h.1 with
    walk := h.1.walk.mono f (Subset.refl _) fun _ => Subset.refl _
    new := w ▸ ⟨nodup_append.2 ⟨k.1, h.1.new.1, fun a u b v => by have := k.2 a u; have := h.2 b v; omega⟩, forall_mem_append.2 ⟨fun a u => .inl (by have := k.2 a u; omega), h.1.new.2⟩⟩
    checks c m := (h.1.checks c m).imp_right (.imp_left fun a i u => mem_append.2 ((mem_append.1 (a u)).imp_left (seenBy_mono f (fun _ => Subset.refl _) ·)))
    index q m := (h.1.index q m).imp_right (.imp_right (.imp_right (.imp fun _ => .imp_right (.imp_right (.imp_right (.mono (by simp) (Subset.refl _) fun _ => Subset.refl _)))))) }
def OwnsAll (p : Parameters) (P : Program) : Prop := P.own.map (·.id) = (range' 1 p.owns).map (2 ^ 24 + 16 + ·) ∧ p.owns < 2 ^ 20
theorem BatchTwinned.finished (h : BatchTwinned x f g) (e : x.expand choices = .ok P) :
    Finished x.parameters ((batchStart f g x.parameters.delegates P).for x.parameters) P [] ∧ OwnsAll x.parameters P := by
  obtain ⟨p, _⟩ := x; obtain ⟨m, rfl, own, h⟩ := h; dsimp only at *
  let B := batchStart f g p.delegates P
  obtain ⟨_, rfl, sh, wd⟩ := setting_begun (p := p) B.shown.tail B.oracles (by simp only [B]; cases p.delegates <;> decide)
  obtain ⟨v, h⟩ := h (by simp [Starts, sh, wd, B]) (by simp [Starts, sh, wd, B]) fun u => by simp [sh, points, B, u]
  obtain ⟨c, s, Q, run, last, is⟩ := expand_ok e
  obtain ⟨_, _, _, -, means⟩ := means_last h run
  obtain ⟨own, few⟩ := own _ _ _ run (congrArg (·.owns) means.parameters)
  have ids : P.own.map (·.id) = (range' 1 Setting.parameters.owns).map (2 ^ 24 + 16 + ·) := by
    rw [is, map_map, ← map_congr_left (f := ownNumber) fun n u => by rw [mem_range'_1] at u; rw [ownNumber, if_neg (by omega), Nat.mod_eq_of_lt (u.2.trans_le (by omega))]]
    rw [← own, map_map]; rfl
  have u := Direct.finished (B := B.for _) (marks := []) ⟨⟨(sh · |>.1), by simp only [B, Start.for, shownWords]; split <;> cases Setting.parameters.delegates <;> decide⟩, (wd · |>.1), fun _ i ⟨n, le, is⟩ => by
    simp only [B, Start.for, Program.brought, ids, is, ownNumber]; split
    exacts [.head _, .tail _ (mem_map.2 ⟨n, mem_range'_1.2 (by omega), by rw [Nat.mod_eq_of_lt (le.trans_lt few)]⟩)]⟩ h run last (expand_clean e run) nofun
  exact ⟨show Finished _ (B.for _) P [] from is ▸ { u with tidy := u.tidy.imp_left ({ · with }) }, ids, few⟩
theorem key_of {K : Key} {p} (a : K.weights.Tidy) (b : K.safeguard.Tidy) (u : Finished p (batchStart f g p.delegates K.batch) K.batch []) (own : OwnsAll p K.batch) (none : p.share = 0)
    (sizes : ∀ q ∈ [(K.weights, f), (K.safeguard, g)], q.1.copySymbols = q.2.n ∧ q.1.rows + q.1.spare = q.2.cards * q.2.rows.sum) :
    K.Tidy ∧ K.listing.Tidy ∧ K.batch.index.isSome = p.delegates ∧ K.batch.Kept ∧
    K.batch.own.map (·.id) = (range' 1 p.owns).map (2 ^ 24 + 16 + ·) ∧ (p.delegates = false → K.batch.data = [] ∧ K.batch.drawn = []) := by
  obtain ⟨ids, few⟩ := own
  have start : K.start = batchStart f g p.delegates K.batch := by simp only [Key.start, points_eq, u.index, forall_mem_cons] at sizes ⊢; simp only [sizes]
  have ruled := (u.plain none).imp_left fun k i n r x m => (k i n r x m).1
  have mine : (K.batch.own.map (·.id)).Nodup ∧ ∀ x ∈ K.batch.own, 2 ^ 24 + 16 ≤ x.id ∧ x.id < 2 ^ 24 + 2 ^ 21 := ⟨ids ▸ Nodup.map (add_right_injective _) nodup_range', fun x m => by
    obtain ⟨n, m, e⟩ := mem_map.1 (ids ▸ mem_map_of_mem (f := Leaf.id) m); rw [mem_range'_1] at m; omega⟩
  exact ⟨⟨a, b, ⟨start ▸ u.tidy.1, ruled⟩, (u.drawn · · |>.2), mine⟩,
    ⟨a, b, ⟨start ▸ tidy_listing u.tidy, ruled⟩, forall_mem_append.2 ⟨by decide +kernel, (u.drawn · · |>.2)⟩, mine⟩, u.index, ⟨u.plays_counted, u.laid⟩, ids,
    fun e => ⟨eq_nil_iff_forall_not_mem.2 fun q m => by simpa [Parameters.lists, e] using u.data q m, eq_nil_iff_forall_not_mem.2 fun q m => nomatch e.symm.trans (u.drawn q m).1.2⟩⟩
theorem key_tidy {K : Key} (a : K.weights.Tidy) (b : K.safeguard.Tidy) (h : BatchTwinned x f g) (e : x.expand choices = .ok K.batch)
    (sizes : ∀ q ∈ [(K.weights, f), (K.safeguard, g)], q.1.copySymbols = q.2.n ∧ q.1.rows + q.1.spare = q.2.cards * q.2.rows.sum) (none : x.parameters.share = 0 := by rfl) :
    K.Tidy ∧ K.listing.Tidy ∧ K.batch.index.isSome = x.parameters.delegates ∧ K.batch.Kept ∧
    K.batch.own.map (·.id) = (range' 1 x.parameters.owns).map (2 ^ 24 + 16 + ·) ∧ (x.parameters.delegates = false → K.batch.data = [] ∧ K.batch.drawn = []) :=
  key_of a b (for_plain none ▸ (h.finished e).1 :) (h.finished e).2 none sizes
def _root_.Readable.Inputs.Twinned (x : Inputs) : Prop := ∀ T, x.texts = .ok T → OnceTwinned T.modelProof T.modelFrame ∧ OnceTwinned T.guardProof T.guardFrame ∧
  BatchTwinned T.batch T.modelFrame.copy T.guardFrame.copy ∧ ∀ y ∈ [T.batch, T.modelProof, T.guardProof], y.parameters.delegates ∧ y.parameters.share = 0
/-- **The key's programs are in form**, if its texts have twins. -/
theorem _root_.Readable.Inputs.Twinned.tidy {x : Inputs} {passes K} (h : x.Twinned) (e : key x passes = .ok K) : K.Tidy ∧ K.listing.Tidy ∧ K.batch.index.isSome ∧
    (∀ P ∈ [K.batch, K.weights.commit, K.weights.link, K.safeguard.commit, K.safeguard.link], P.Kept) ∧
    ∀ C ∈ [K.weights, K.safeguard], C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.index.isSome := by
  obtain ⟨T, o⟩ := key_opened e; obtain ⟨a, b, c, d⟩ := h T o.texts
  have once {y f c c'} {C : Committed} (a : OnceTwinned y f) (e : y.Gives c passes C.commit ∧ (linkText f).Gives c' passes C.link) (s : C.symbols = f.n ∧ C.rows + C.spare = f.cards * f.rows.sum)
      (n : y.parameters.share = 0) :
      C.Tidy ∧ C.commit.Kept ∧ C.link.Kept ∧ C.commit.kinds = [] ∧ C.link.kinds = [] ∧ C.commit.index.isSome = y.parameters.delegates := by
    obtain ⟨⟨e, -⟩ | e, ⟨e', -⟩ | e'⟩ := e <;> exact (committed_tidy (f := f) (by exact a) (by exact link_twinned f) (by rfl) e e' s (by exact ⟨n, rfl⟩) :)
  have w := once a o.weights (by rw [o.is]; exact ⟨rfl, rfl⟩) (by simp [d]); have g := once b o.safeguard (by rw [o.is]; exact ⟨rfl, rfl⟩) (by simp [d])
  obtain ⟨e, -⟩ | e := o.batch <;> have k := key_tidy w.1 g.1 (by exact c) e (by rw [o.is]; simp [Frame.copy, Frame.committed]) (by exact (d _ (.head _)).2) <;> simp [w, g, k, d, Text.direct]
/-- **So are those of a same-weights proof.** -/
theorem twin_tidy {K : Key} {n c₀ c₁ c₂} (h : K.weights.Tidy) (e : K.weights = f.committed K.weights.commit K.weights.link) : let root := linkText { f with n }; let C := K.safeguard
    C = { K.weights with symbols := n, copySymbols := n, commit := C.commit, link := C.link } → (twinText f n).expand c₀ = .ok K.batch → root.expand c₁ = .ok C.commit → root.expand c₂ = .ok C.link →
    K.Tidy ∧ (∀ P ∈ [K.batch, C.commit, C.link], P.Kept ∧ P.data = [] ∧ P.drawn = [] ∧ P.index = none) ∧ K.batch.own.map (·.id) = (range' 1 9).map ownNumber ∧ K.batch.told = ownNumber 9 := by
  intro root C is e₀ e₁ e₂
  have s : C.symbols = n ∧ C.rows + C.spare = f.cards * f.rows.sum := by rw [is, e]; exact ⟨rfl, rfl⟩
  have g := committed_tidy (link_twinned _) (link_twinned _) rfl e₁ e₂ s
  have g' := committed_tidy (C := { C with link := C.commit }) (link_twinned _) (link_twinned _) rfl e₁ e₁ s
  have k := key_tidy h g.1 (twin_twinned ..) e₀ (forall_mem_cons.2 ⟨by rw [e]; exact ⟨rfl, rfl⟩, forall_mem_singleton.2 ⟨congrArg (·.copySymbols) is, s.2⟩⟩)
  have none := Option.isNone_iff_eq_none.1 (Option.isSome_eq_false_iff.1 k.2.2.1)
  refine ⟨k.1, by simp [g, k.2.2.2.1, k.2.2.2.2.2 rfl, none, g.1.link, show C.commit.data = [] ∧ C.commit.index = .none from g'.1.link, g.1.each], k.2.2.2.2.1, ?_⟩
  obtain ⟨_, p, -⟩ := setting_begun (p := (twinText f n).parameters) [] []
  obtain ⟨_, _, _, -, -, is⟩ := expand_ok (by rw [p]; exact e₀); rw [is]; rfl
end Readable.Direct
