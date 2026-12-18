-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Step 7 of a stage, for the honest prover. -/
import Direct.HonestStageLast
import Direct.HonestQueries
import Direct.HonestOpening
import Direct.StageQuery
import Direct.StageRootC
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
attribute [-instance] Readable.Direct.decoded
namespace Readable.Direct
open KL hiding State
open Finset
variable [Setting]
local notation "c" => cardCount
section
variable {y : Copy.V} {q : Queries.V} {stage : ℕ} {θ ρ : Tabs F} (of : y.Of q.toFolded.tables q.g stage)
include of
theorem pieces_plain : y.pieces.Plain := by
  obtain ⟨k, -, pieces, -⟩ := of.pieces
  rw [pieces]
  refine ⟨of.whole.2.2.1, (absurd of.whole.2.2.2.1 ·), of.pos.2.2.2.2, ?_, fun e => absurd (of.whole.2.1.symm.trans e) nofun⟩
  cases e : y.source
  · exact (of.hashed e).2.2.1.trans_le zero_le
  · exact (of.own _ e).2.2.2.2.2.1.trans_le (Nat.sub_le ..)
theorem pieces_shape : y.pieces.id = y.whole.id ∧ y.pieces.slab.shape c = y.whole.slab.shape c := by
  obtain ⟨k, -, pieces, rows, -⟩ := of.pieces
  simp only [Slab.shape, Table.V.slab, ← rows, of.whole.1, one_mul]
  generalize Table.rows.V y.pieces = n; rw [pieces]; exact ⟨rfl, rfl⟩
theorem source_queried {t} (m : t ∈ y.source) : (∃ d ∈ y.queried, d.table.toTable = t) ∧ ∀ d ∈ y.queried, d.table.toTable = t :=
  have all d (k : d ∈ y.queried) : d.table.toTable = t := List.mem_singleton.1 ((of.own t m).1 ▸ List.mem_map_of_mem k)
  ⟨⟨_, Of.head of, all _ (Of.head of)⟩, all⟩
variable (clean : ∀ d ∈ y.queried, d.table.toTable.Plain ∧ d.table.toTable.Clean ρ)
include clean
theorem padding_of_clean : Padding y ρ := fun t m card hc j1 h1 a ha j2 h2 row hr lane hl le => by
  obtain ⟨d, k, rfl⟩ := (source_queried of m).1
  exact ((clean d k).2 j1 h1 j2 h2 a ha card hc lane hl).2.1 row hr le
/-- A copy of clean tables is clean. -/
theorem copy_clean (ok : q.Ok) (is : y.Is q θ ρ) : y.pieces.Clean θ := by
  cases e : y.source with
  | none =>
    by_cases n : y.forms = []
    · exact of.clean_of_bits ok e n is fun d m j1 h1 j2 h2 a ha card hc lane hl => ((clean d m).2 j1 h1 j2 h2 a ha card hc lane hl).1
    refine (of.clean_whole n).2 fun j1 h1 j2 h2 a ha card hc lane hl => ?_
    obtain rfl : j2 = 0 := Nat.lt_one_iff.1 (of.whole.1 ▸ h2)
    refine of.every (P := fun j1 a => let x := (y.whole.slab.entry θ card j1 a 0 · lane); (∀ row < Table.rows.V y.whole, Bit (x row)) ∧
      Obeys y.whole.rules y.whole.slots y.whole.width y.whole.zeros (Table.rows.V y.whole) x) (fun d m j1 h1 j2 h2 i hi => ?_) h1 ha
    obtain ⟨like, kind⟩ := of.coded d m; obtain ⟨-, q₁, q₂, q₃, q₄⟩ := kind n
    have k := (clean d m).2 j1 h1 j2 h2 (q.picked d.table (card / q.layout.half) j1 j2 i) (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1 card hc lane hl
    have u r hr := is d m j1 h1 j2 h2 i hi card hc r hr lane hl
    simp +contextual only [Copy.V.source', Copy.V.row, e, Option.filter_none, Option.elim, q₄, if_true] at u
    rw [((clean d m).1.coded (like ▸ n)).2.2.1, q₁, q₂, q₃, q₄] at k; rw [(of.hashed e).2.2.1]
    exact ⟨fun r hr => (congrArg Bit (u r hr)).mpr (k.1 r hr), k.2.congr (le_roundUp of.pos.2.2.2.2) zero_le u⟩
  | some t =>
    obtain ⟨same, blank⟩ := (of.is_iff ok e (padding_of_clean of clean)).1 is
    obtain ⟨-, plain, slots, -⟩ := of.own t e
    refine (of.clean_iff e).2 ⟨fun j1 h1 _ a ha card hc lane hl slot hs => ?_, blank⟩
    refine of.every (P := fun j1 a => let x k := y.whole.slab.entry θ card j1 a 0 (y.whole.width * slot + k) lane
      (∀ k < t.width, Bit (x k)) ∧ ∀ rule ∈ t.rules, ruleAt rule t.width x = 0) (fun d m j1 h1 j2 h2 i hi => ?_) h1 ha
    obtain rfl := (source_queried of e).2 d m
    obtain ⟨p, k⟩ := clean d m
    obtain ⟨bits, obeys⟩ := k j1 h1 j2 h2 (q.picked d.table (card / (c / q.sides)) j1 j2 i)
      (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1 card hc lane hl
    have u := same d m j1 h1 j2 h2 i hi card hc lane hl slot (slots ▸ hs)
    refine ⟨fun k lt => (congrArg Bit (u k lt)).mpr (bits _ (row_lt (le_roundUp p.align) (slots ▸ hs) lt)), fun rule v => (ruleAt_congr rule u).trans ?_⟩
    have := obeys.rules slot (slots ▸ hs) rule v
    rwa [p.zeros.2 plain] at this
end
variable {A : Aim} {a : Spot'} {g : Aside} {r : Hid → F} {x : Stage.V} {f : Folded.V} {q : Queries.V}
namespace Spot'
/-- The queries of the stage whose u is open. -/
theorem Stands.pushed (st : a.Stands g r) {n} (new : Offsets a.w.2.d a.s a.w.1.before n q) (stage : ∀ y ∈ a.w.1.onU, y.stage = a.w.2.d.queries.size) :
    a.Till g ⟨(a.w.1, a.w.2.b, a.w.2.d.with q, a.w.2.i, a.o, a.s), a.L, a.ν⟩ g r := by
  refine ⟨{ On.refl (g := g) st.1.toBase with queries k p m := ⟨p.onCopies, ?_⟩ }, { st.1 with d := new.2.1, onU := ?_ },
    fun h D μ m v => (new.2.2 μ).symm ▸ st.2 h D μ m v⟩
  · exact (Array.getElem?_push_lt (Array.getElem?_eq_some_iff.1 m).1).trans (congrArg _ (Array.getElem?_eq_some_iff.1 m).2)
  have := st.1.onU; revert this stage; show _ → _ → a.w.1.onU.elim _ _; cases a.w.1.onU; · exact fun _ => id
  refine fun e => Exists.imp fun _ => Exists.imp fun _ u => { u with stage := ?_ }
  rw [e _ rfl]
  exact ⟨(Nat.le_succ _).trans (Array.size_push _).ge, (Array.size_push _).le, fun p m => by cases Array.getElem?_push_size.symm.trans m; exact new.1.1⟩
/-- Behind the queries, the copies are right. -/
theorem Stands.queried (h : a.Rolled g x f) (st : a.Stands g r) {all s last} (k : AfterQueries a.w.2.d a.s f x.A.g last q all s) :
    let a' : Spot' := ⟨({ a.w.1 with copies := all, syndromes := [x.Y], regionCopies := [] }, a.w.2.b, a.w.2.d.with q, a.w.2.i, a.o, s), a.L.think (Mind.copies q all), a.ν⟩
    a.Till g a' g r ∧ a'.Idle g := by
  intro a'
  obtain ⟨n, u, b, rfl, le, offsets, new, -⟩ := k
  obtain ⟨before, tables, lies, -, -, -, z, onU, stage⟩ := h.fold
  obtain ⟨_, _, fine⟩ := st.1.sure.shape
  have t₁ := st.pushed (before ▸ offsets) fun _ m => Option.mem_unique m onU ▸ stage
  have get id : (Mind.copies q all a.L.mind).get "table" id = fun h => (all.find? (·.whole.id = id)).elim (a.θ h id) (·.copied q (a.θ h)) :=
    by simp only [Mind.copies, Function.update_self]; rfl
  have t₂ := t₁.2.newTables (f := Mind.copies q all) ((fine.state.1.at u b).more le).at (fun _ m => Function.update_of_ne (by rintro rfl; simp at m) ..)
    (fun id lt => by rw [get, List.find?_eq_none.2 fun y m => by simpa using (lt.trans_le (new.each y m).2.1).ne']; rfl)
    (fun h h' e => funext fun id => by simp only [Mind.tabs, get, st.1.tables h h' e])
    fun id y m => (h.rows id y m).elim (·.trans_le st.1.base) (·.1 ▸ h.Y.1.2.1)
  have t : a.Till g a' g r := t₁.trans (t₂.trans (t₂.2.books (t₂.2.1.plain.imp_left (·.cleared)) (fun _ _ => id) ⟨rfl, rfl⟩))
  obtain ⟨within, X⟩ := h.toWithin.on t.1 rfl
  refine ⟨t, List.forall_mem_singleton.2 ⟨within.Y.1, h.Y.2.2.1, h.hashed⟩, fun id y m => (h.rows id y m).imp_right fun e => ⟨_, .head _, e.1.symm⟩, fun y m => ?_,
    ⟨nofun, nofun⟩, nofun⟩
  have size : a'.w.2.d.queries.size = a.w.2.d.queries.size + 1 := Array.size_push _
  have last : a'.w.last = q := by simp [All.last, a']
  obtain ⟨⟨rfl, g', -⟩, fine', -⟩ := offsets
  have ok : q.Ok := fine'.1.1 q (by simp)
  obtain ⟨of, low, high, -⟩ := new.each y m
  rw [← g'] at of
  have sources d (m : d ∈ y.queried) := tables ▸ (Of.mem of m).1
  have own v : a'.θ v y.whole.id = y.copied q (a.θ v) := by
    obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨y, m, decide_eq_true rfl⟩ : (all.find? (·.whole.id = y.whole.id)).isSome)
    obtain rfl := List.inj_on_of_nodup_map (List.pairwise_map.2 (new.apart.imp ne_of_lt)) (List.mem_of_find?_eq_some e) m (by simpa using List.find?_some e)
    exact (congrFun (get _) v).trans (by rw [e]; rfl)
  have is v : y.Is q (a'.θ v) (a'.θ v) := fun d m j1 h1 j2 h2 i hi card hc row hr lane hl =>
    (copied_is of (own v) d m j1 h1 j2 h2 i hi card hc row hr lane hl).trans (by
      simp only [Copy.V.source', Slab.entry, show a'.θ v d.table.slab.id = a.θ v d.table.slab.id from t.1.tables _ (h.tables _ (sources d m)).2.1 v])
  have clean v (p : a.L.path v) d m := (within.tables _ (sources d m)).imp_right fun e => (e.2 v p).2
  refine ⟨size ▸ Nat.succ_pos _, last ▸ before.symm, by rw [last, size]; exact before ▸ of, ⟨pieces_plain of, (pieces_shape of).1 ▸ high, fun v p =>
    ⟨by rw [(pieces_shape of).1, (pieces_shape of).2, own]; exact clip_clip .., copy_clean of (clean v p) ok (is v)⟩⟩, st.1.base.lacks low,
    fun d m => within.tables _ (sources d m), last ▸ is, fun v D μ p => ?_⟩
  rw [last, show a'.w.1.before = _ from before]
  refine fun d m side hs j1 h1 j2 h2 i hi => (fold_is of lies ok.g (is v) (padding_of_clean of (clean v p.path)) d m side hs j1 h1 j2 h2 i hi).trans ?_
  have lt : q.picked d.table side j1 j2 i < d.table.slab.A := (pickIn_lt (Nat.pos_of_dvd_of_pos ok.g (by decide)) hi _).1
  have := h.u v D μ (t.1.grown.allows p) side (hs.trans_eq lies.sides.symm) _ (lies.ok.has_lt ⟨List.mem_map_of_mem (sources d m), h1, h2, lt⟩)
  rw [← X] at this
  refine this.symm.trans ?_
  simp only [Queries.V.u, Layout.row, ok.lies.cards, lies.cards]
theorem Stands.opens (st : a.Stands g r) {m facts Q} (step : Serves A m a.o a.s a.L 0 0 facts) (next : ∀ (b : Unit) o s L, a.Till g (a.below o s L) g r →
    Q b (a.below o s L).w L) : hp A (liftO m) a.w a.L Q := letI := A.judge
  hp_lift (hp_lift (hp_lift (hp_lift (step.use st.1.sure fun b o s L w _ => next b o s L (st.went w (fun _ _ _ => rfl) fun _ _ _ _ _ _ => rfl)))))
end Spot'
theorem hp_stageQuery (st : a.Stands g r) (h : a.Rolled g x f) : Treads A (Stage.query.V x f) a g (fun _ => r) fun copies a' g' => a'.Idle g' ∧
    a'.w.1.before = f ∧ a'.w.2.d.queries.size = a.w.2.d.queries.size + 1 ∧ (x.plain = none → ∃ ls, copies = ls.flatten ∧
      List.Forall₂ (x.Hands a'.w.1.regionCopies) (a'.w.1.copies.filter (·.source.isSome)) ls) ∧
    (x.plain.isSome → a'.w.1.copies = []) ∧ a'.w.1.rowValues = a.w.1.rowValues := by
  let _ := A.judge
  obtain ⟨before, tables, lies, lies', -, -, z, onU, -⟩ := h.fold
  refine hp_bind (st.opens serves_openColumns fun _ o s L t₁ => ?_)
  obtain ⟨within, X⟩ := h.toWithin.on t₁.1 rfl
  have h₁ : (a.below o s L).Rolled g x f := ⟨within, h.fold, h.rows, fun v D μ p => X ▸ h.u v D μ (t₁.1.grown.allows p)⟩
  obtain ⟨_, _, veils⟩ : ∃ L' H, (a.below o s L).Veils g z f L' H := by have := t₁.2.1.onU; rwa [show (a.below o s L).w.1 = a.w.1 from rfl, onU, before] at this
  refine hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_mono (hp_queryColumns t₁.2.1.d lies ⟨Nat.even_iff.1 veils.u.1, veils.u.2.1⟩) ?_)))))
  rintro all _ _ ⟨q, s', rfl, after, rfl⟩
  obtain ⟨t₂, idle⟩ := Spot'.Stands.queried h₁ t₁.2 after
  obtain ⟨_, _, _, -, -, -, new, -⟩ := after
  refine hp_bind (hp_modifyGet ?_)
  generalize e : Spot'.mk _ _ _ = b at t₂ idle
  have B : b.w.1 = { a.w.1 with copies := all, syndromes := [x.Y], regionCopies := [] } ∧ b.w.2.d.queries.size = a.w.2.d.queries.size + 1 := e ▸ ⟨rfl, Array.size_push _⟩
  refine (congrArg (fun z : Spot' => hp A _ z.w z.L _) e).mpr ?_
  clear e
  extract_lets rest
  have fin {b : Spot'} {g'} (t : (a.below o s L).Till g b g' r) (idle : b.Idle g') (same : b.w.1.regionCopies = [] ∧ b.w.1.regions = a.w.1.regions)
      (sub : all.filter (·.source.isSome) ⊆ b.w.1.copies) {Q} (k : ∀ w L ls Rs, a.Till g ⟨w, L, b.ν⟩ g' r → Spot'.Idle ⟨w, L, b.ν⟩ g' →
      w.1 = { b.w.1 with regionCopies := Rs } → w.2.d = b.w.2.d → List.Forall₂ (x.Hands Rs) (all.filter (·.source.isSome)) ls → Q ls.flatten w L) :
      hp A (rest ()) b.w b.L Q := by
    refine hp_bind (t.2.opens serves_openFolded fun _ o s L u => ?_)
    replace idle := idle.on u.1 .refl fun _ y m => .inr ⟨y, m⟩
    replace t := t.trans u
    have each y (m : y ∈ all.filter (·.source.isSome)) := new.each y (List.mem_of_mem_filter m)
    have low (y : Copy.V) m : y.pieces.id < s.count := (idle.copies y m).right.2.1
    refine hp_bind (hp_of (wp_handOn (base := g'.base) h.lodged.1 same.1 (t.2.1.plain.1.older t₁.2.1.plain.1 same.1 same.2) ⟨t.1.base ▸ t₁.2.1.base, t.1.count⟩
      (fun y m => ⟨tables ▸ (each y m).1, (List.mem_filter.1 m).2, (each y m).2.1, let ⟨_, _, e, _⟩ := (each y m).1.pieces; (e ▸ low y (sub m) :)⟩)
      (List.pairwise_map.2 ((new.apart.filter _).imp ne_of_lt))) ?_)
    rintro out _ ⟨Rs, n, H, rfl⟩
    have riding := H.riding h.lodged.1 (fun y m => ⟨sub m, (each y m).1⟩)
      (List.forall_mem_append.2 ⟨List.forall_mem_map.2 low, fun Y m => (idle.syndromes Y m).1.2.1⟩)
    have get : (Mind.members Rs L.mind).get "table" = fun id z => housed Rs (L.tables z) id := by simp only [Mind.members, Function.update_self]; rfl
    have v := t.2.newTables (f := Mind.members Rs) ((fineP t.2.1.sure).more H.count) (fun _ m => Function.update_of_ne (by rintro rfl; simp at m) ..)
      (fun id lt => (congrFun get id).trans (funext fun _ => housed_off fun R m i => lt.not_ge ((H.each R m).1 _ i)))
      (fun z z' e => funext fun id => (congrFun₂ get id z).trans ((congrArg (housed Rs · id) (t.2.1.tables z z' e)).trans (congrFun₂ get id z').symm))
      fun id y m => (idle.rows id y m).elim (·.trans_le t.2.1.base) fun ⟨Y, u, e⟩ => e ▸ (idle.syndromes Y u).1.2.1
    replace idle := idle.on v.1 .refl fun _ y m => .inr ⟨y, m⟩
    replace t := t₁.trans (t.trans v)
    have named R (m : R ∈ Rs) := (H.housing.each R (List.mem_append_left _ m)).imp_right And.right
    obtain ⟨ls, rfl, hands⟩ := H.hands
    refine hp_bind (hp_get (hp_bind (hp_lift (hp_lift (hp_lift (hp_lift (hp_lift (hp_ghost (hp_pure (k _ _ _ Rs (t.trans (t.2.books ⟨H.housing, t.2.1.plain.2⟩
      (fun _ _ => id) ⟨rfl, rfl⟩)) { idle with copies y m := { idle.copies y m with }, lodged := ⟨riding, fun R' m z p => ?_⟩, named } rfl rfl hands))))))))))
    have viewed : R'.Viewed ((L.think (Mind.members Rs)).tables z) :=
      (congrArg _ (funext fun id => congrFun₂ get id z)).mpr (housed_viewed (List.flatMap_append ▸ H.housing.apart).of_append_left m)
    obtain ⟨-, y, u, R, w, ks, C, rfl⟩ := H.each R' m
    obtain ⟨Z, e, lt⟩ := h.lodged.1.each R w; obtain ⟨d, j, e⟩ := List.mem_map.1 e
    obtain ⟨clean, -⟩ := (h.lodged.2 R w).on t.1 Z (List.forall_mem_cons.2 ⟨(e ▸ h.tables d j).2.1, lt⟩) z p
    have K := idle.copies y (sub u); have O := K.last ▸ K.of
    exact ⟨Copies.clean Z C O (named _ m).1 (t.2.1.d.1.1 _ (get_mem (by have := K.some; omega))) clean.1 viewed (K.is z) clean.2
      ((Copies.sizes Z C O).2.2 ▸ (K.right.2.2 z p).1), viewed⟩
  refine hp_ite (fun plain => ?_) fun no => fin t₂ idle (B.1 ▸ ⟨rfl, rfl⟩) (B.1 ▸ List.filter_subset_self _) fun w L ls _ t i e d hands =>
    ⟨_, _, t.1, t.2, i, by rw [e, B.1, before], d ▸ B.2, fun _ => ⟨ls, rfl, by rwa [e, B.1]⟩, (absurd · no), by rw [e, B.1]⟩
  refine hp_then (hp_forM (fun _ w L => ∃ ν g', b.Till g ⟨w, L, ν⟩ g' r ∧ w.1 = b.w.1 ∧ w.2.d.queries.size = b.w.2.d.queries.size)
    ⟨_, _, t₂.2.till, rfl, rfl⟩ ?_) ?_
  · rintro _ y _ w L rfl ⟨ν, g', t, e, size⟩
    have k := (idle.copies y (by simp [B.1])).on t.1 (congrArg _ e) size
    obtain rfl : w.1.before = f := by rw [e, B.1, before]
    have none : y.source = none := Option.eq_none_iff_forall_not_mem.2 fun s m => by
      obtain ⟨p, u, rfl⟩ := List.mem_map.1 (k.of.source_mem m)
      cases (k.of.own _ m).2.1.symm.trans (h.last plain p (tables ▸ u))
    have step : hp A _ _ _ _ := hp_lastCopy t.2 k none lies (h.laid.2.2.2.2 plain) lies'.onCard
      ((new.each y (by simp)).2.2.2 plain none).2
    refine hp_mono step ?_
    rintro _ _ _ ⟨ν, g', u, v, e', same⟩
    exact ⟨ν, g', t.trans ⟨u, v⟩, e'.trans e, same.2.2.2.2.1.trans size⟩
  rintro _ w L ⟨ν, g', t, e, size⟩
  have v := (t₂.trans t).trans (t.2.books (S := { w.1 with copies := [], syndromes := [] }) t.2.1.plain (fun _ _ => id) ⟨rfl, rfl⟩)
  have idle : Spot'.Idle ⟨({ w.1 with copies := [], syndromes := [] }, w.2), L, ν⟩ g' := ⟨List.forall_mem_nil _, fun id y m => .inl
    (v.1.base ▸ (h.rows id y (by rwa [e, B.1] at m)).resolve_right fun n => by simp [n.2] at plain), List.forall_mem_nil _,
    by rw [e, B.1]; exact ⟨nofun, nofun⟩, by rw [e, B.1]; nofun⟩
  refine hp_bind (hp_modifyGet (fin v idle (by rw [e, B.1]; exact ⟨rfl, rfl⟩) (none_own (tables ▸ h.last plain) fun y m => (new.each y m).1)
    fun w' L _ _ t i e' d _ => ⟨_, _, t.1, t.2, i, ?_, ?_, fun n => by simp [n] at plain, fun _ => by rw [e'], ?_⟩))
  exacts [by rw [e', e, B.1, before], by rw [d]; exact size.trans B.2, by rw [e', e, B.1]]
end Readable.Direct
