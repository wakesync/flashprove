-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RoomsShare.lean: programs with matrices, kinds and certificates of their own share the one-time side, if they agree on what it reads. -/
import KL.IndexTwo
import KL.CommitKey
import KL.StringAt
set_option linter.unusedSectionVars false
namespace KL
open Function FlashProve FlashProve.Compiler VerifiableInference
variable {p : ℕ} [Big p]
/-- Both lists have the same certificates for the kinds of matrices that these moves draw. -/
def Certifies (certs certs' : List Cert) (ms : List Move) : Prop := ∀ {work counts made watch}, .draw work counts made watch ∈ ms → ∀ q ∈ made, ∀ kind a b, q.2.2 = .matrix kind a b →
  certs.filter (·.kind = kind) = certs'.filter (·.kind = kind)
theorem watch_certs {cfg : Config} {certs z counts made} (h : ∀ q ∈ made, ∀ kind a b, q.2.2 = .matrix kind a b → cfg.certs.filter (·.kind = kind) = certs.filter (·.kind = kind)) (f) :
    watchErr cfg z counts made f = watchErr { cfg with certs } z counts made f := by
  have key {K q} (e : made.lookup K = some q) (s) (P : Cert → Prop) [DecidablePred P] : cfg.certs.find? (fun c => q.2 = .matrix c.kind s c.bound ∧ P c) = certs.find? fun c => q.2 = .matrix c.kind s c.bound ∧ P c := by
    by_cases m : ∃ kind a b, q.2 = .matrix kind a b
    · obtain ⟨kind, a, b, m⟩ := m
      have cut (l : List Cert) : l.find? (fun c => q.2 = .matrix c.kind s c.bound ∧ P c) = (l.filter (·.kind = kind)).find? fun c => q.2 = .matrix c.kind s c.bound ∧ P c := by
        rw [List.find?_filter]; congr; funext c; simp only [m, Made.matrix.injEq, decide_eq_decide, decide_eq_true_eq]; exact ⟨fun y => ⟨y.1.1.symm, y⟩, And.right⟩
      rw [cut, cut certs, h _ (mem_of_lookup e) _ _ _ m]
    · exact (List.find?_eq_none.2 fun c _ y => m ⟨_, _, _, (of_decide_eq_true y).1⟩).trans (List.find?_eq_none.2 fun c _ y => m ⟨_, _, _, (of_decide_eq_true y).1⟩).symm
  cases f <;> try rfl
  all_goals
    simp only [watchErr]; generalize e : made.lookup _ = o; cases o; · rfl
    exact congrArg (Option.map _) (key e _ _)
theorem tosses_certs {cfg : Config} {certs} : ∀ {ms z}, Certifies cfg.certs certs ms → run cfg ms z = run { cfg with certs } ms z ∧ tosses cfg ms z = tosses { cfg with certs } ms z
  | [], _, _ => ⟨rfl, rfl⟩
  | m :: ms, z, k => by
    have e : step cfg z m = step { cfg with certs } z m := by
      cases m <;> try rfl
      simp only [step, watch_certs (k (.head _))]
    have ih y := tosses_certs (ms := ms) (z := y) fun u => k (.tail _ u)
    refine ⟨by simp only [run, List.foldlM_cons, e] at ih ⊢; simp only [(ih _).1], ?_⟩
    simp only [tosses, ← e]; cases step cfg z m; · rfl
    simp only [(ih _).2]; cases m <;> try rfl
    simp only [drawErr, watch_certs (k (.head _))]; rfl
/-- **R reads the one-time side as S does**: the same leaves from the string, the same matrices from coins, the same certificates for them. -/
structure Guarded.Shares (R S : Guarded p) : Prop where
  feeds : ∀ string, ∀ i ∈ S.guard.once.book.base, R.feed string S.guardData i = S.feed string S.guardData i
  draws : ∀ g l s, let ms := ((S.toPair.side g).tie l s).moves; Draws R.toGround S.toGround ms ∧ Certifies R.certs S.certs ms
namespace Guarded
variable {S : Guarded p} {B : Shift p} (k : (S.swap B).Shares S) (yes : S.passes)
include k
theorem Shares.tosses (g l s) : ((S.swap B).toPair.side g).tossesOf false ((S.toPair.side g).tie l s).moves = (S.toPair.side g).tossesOf false ((S.toPair.side g).tie l s).moves ∧
    run (((S.swap B).toPair.side g).cfg false) ((S.toPair.side g).tie l s).moves ((S.toPair.side g).start false) = run ((S.toPair.side g).cfg false) ((S.toPair.side g).tie l s).moves ((S.toPair.side g).start false) := by
  have := tosses_certs (cfg := ((S.swap B).toPair.side g).cfg false) (certs := S.certs) (z := (S.toPair.side g).start false) (ms := ((S.toPair.side g).tie l s).moves) (by have := k.draws g l s; cases g <;> exact fun {_ _ _ _} a => this.2 a)
  cases g <;> exact this.symm
include yes
theorem Shares.carries (string rows) : (S.swap B).Carries ((S.swap B).feed string S.guardData) rows ↔ S.Carries (S.feed string S.guardData) rows :=
  forall₂_congr fun c m => c.holds_congr fun i a => by
    by_cases e : i = wts; · simp [e]
    rw [update_of_ne e, update_of_ne e]
    exact k.feeds _ _ ((of_decide_eq_true (of_decide_eq_true yes).2.2.2.1.2).2.2.2.2.2.1.2 (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, m, a⟩, decide_eq_true e⟩))
theorem Shares.shaped (string) : ((S.swap B).at string).Shaped = (S.at string).Shaped := funext fun rows => propext (and_congr_right fun _ => k.carries yes string rows)
theorem Shares.holds {string data word found} (h : S.Holds string data word found) : (S.swap B).Holds string data word found :=
  let ⟨s, a, rows, b, c⟩ := h; ⟨s, a, ⟨rows.1, rows.2.1, (congrFun (k.shaped yes string) _).mpr rows.2.2⟩, b, c⟩
theorem Shares.schemes : ((S.swap B).model.scheme, (S.swap B).model.schemeLayout) = (S.model.scheme, S.model.schemeLayout) ∧ ((S.swap B).indexScheme, (S.swap B).guardLayout) = (S.indexScheme, S.guardLayout) := by
  have ran g : ∀ l s, ∃ y, run (((S.swap B).toPair.side g).cfg false) ((S.toPair.side g).tie l s).moves ((S.toPair.side g).start false) = some y := fun l s => (k.tosses g l s).2 ▸ by
    cases g; exacts [System.runs (sides yes).1 l s, System.runs (sides yes).2 l s]
  have a := System.SameOnce.ofRuns (A := (S.swap B).model) (B := S.model) ⟨rfl, rfl, rfl, rfl, fun l s => (k.draws false l s).1⟩ (ran false) (System.runs (sides yes).1)
  have b := System.SameOnce.ofRuns (A := (S.swap B).safe) (B := S.safe) ⟨rfl, rfl, rfl, rfl, fun l s => (k.draws true l s).1⟩ (ran true) (System.runs (sides yes).2)
  have c (s l x) : ((S.swap B).at s).safe.proofOnce (S.safe.tie l x) = (S.at s).safe.proofOnce (S.safe.tie l x) :=
    (System.SameOnce.ofRuns (A := ((S.swap B).at s).safe) (B := { (S.at s).safe with onceData := (S.swap B).feed s S.guardData, Format := ((S.swap B).at s).Shaped }) ⟨rfl, rfl, rfl, rfl, fun l s => (k.draws true l s).1⟩ (ran true) (System.runs (sides yes).2 :)).1 l x |>.trans
      (System.proofOnce_data (A := (S.at s).safe) (System.runs (sides yes).2 :) (k.feeds s) l x)
  refine ⟨Prod.ext ?_ a.2, Prod.ext ?_ (congrArg (fun x : Iop.SchemeLayout ℕ => { x with label := "safeguard", linkLabel := "link2", sampleLabel := "sample2" }) b.2)⟩
  · exact congrArg₂ (fun a b => ({ S.model.scheme with offline := a, link := b } : Iop.Scheme ℕ _)) (funext₂ fun _ x => a.1 false x) (funext₂ fun _ x => a.1 true x)
  · exact congrArg₂ (fun a b => ({ S.indexScheme with offline := a, link := b } : Iop.Scheme ℕ _)) (funext₂ fun s x => c s false x) (funext₂ fun s x => c s true x)
omit k yes in
/-- The kernel's checks read the safeguard's data where its program lists them. -/
theorem Firm.moved {R : Guarded p} (f : R.Firm) {D F} (e : F = R.Shaped) (d : ∀ i ∈ R.guard.once.book.base, D i = R.guardData i) : Firm { R with guardData := D, Shaped := F } := by
  subst e; exact ⟨f.1, ⟨f.2.1, fun σ k => f.2.2.1 σ fun i m => (k i m).trans (d i m), nofun⟩, ⟨f.3.1⟩, f.4⟩
end Guarded
theorem string_rare {pieces : List Bytes} {n} (ok : pieces.length = n ∧ pieces.Nodup ∧ ∀ piece ∈ pieces, piece.length ≤ 62) {E : List Bytes → Prop} {F : Hash → Prop} (k : ∀ h, F h → E ((drawString pieces).evaluate h)) :
    chance (List.range n) (¬ E ·) ≤ uniformRandomOracle {h | ¬ F h} := by
  rw [← Iop.Proof.chance_distinct (n := n) ok.2.1 ok.1, ← lintegral_string ok.2.2]
  refine le_trans (MeasureTheory.lintegral_mono fun h => ?_) (MeasureTheory.lintegral_indicator_one_le _)
  have : (drawString pieces).evaluate h = stringAt (HashCore.Game.short (HashCore.Game.fn h)) pieces := by
    rw [drawString, evaluate_mapM]
    refine List.map_congr_left fun piece m => ?_
    have := ok.2.2 piece m
    have := HashCore.Game.length_hInput 11 piece
    rw [evaluate_hash, HashCore.Game.short_eq (by rw [tagged_eq]; omega)]
    rfl
  by_cases f : F h
  · have := this ▸ k h f; simp [this]
  · rw [Set.indicator_of_mem (show h ∈ {h | ¬ F h} from f)]; split <;> simp

/-! ## In the texts -/
namespace Klv.Papers
open Bridge _root_.KL.Run
variable (T : Papers)
/-- What the second commitment and the string are to all programs: names, the leaves that the one-time programs read, claims and their rows. -/
def common : Index := { labels := T.index.labels, made := T.index.made.filter (·.1 ∈ T.guard.part.book.base), carried := T.index.carried, spare := T.index.spare }
/-- The kinds of matrices that the one-time programs draw or read, with their tables and certificates. -/
def onceDrawn : List ℕ := (drawnKinds [] ([KL.Move.draw 0 [] T.common.made []] :: (Bridge.movesOf T.model ++ Bridge.movesOf T.guard))).flatMap fun q => [q.1, q.1 % 2 ^ 24]
def onceKinds : Kinds := T.kinds.filter (·.1 ∈ T.onceDrawn)
def onceCerts : List Cert := T.certs.filter (·.kind ∈ T.onceDrawn)
variable {T} {U : Papers} (a : T.model = U.model ∧ T.guard = U.guard ∧ T.common = U.common) (b : T.onceKinds = U.onceKinds ∧ T.onceCerts = U.onceCerts)
theorem lookup_filter {α} {P : ℕ → Prop} [DecidablePred P] {i} (h : P i) : ∀ l : List (ℕ × α), (l.filter (P ·.1)).lookup i = l.lookup i
  | [] => rfl
  | (j, x) :: l => by
    by_cases e : i = j; · subst e; simp [h]
    have := lookup_filter h l
    by_cases k : P j <;> simp [List.lookup_cons, k, this, beq_false_of_ne e]
include a b
theorem drawn_alike {ms} (m : ms ∈ [KL.Move.draw 0 [] U.common.made []] :: (Bridge.movesOf U.model ++ Bridge.movesOf U.guard)) {work counts made watch} (d : KL.Move.draw work counts made watch ∈ ms) (q) (k : q ∈ made) :
    q.2.2.val (T.kinds.gen p) = q.2.2.val (U.kinds.gen p) ∧ ∀ kind s c, q.2.2 = .matrix kind s c → T.certs.filter (·.kind = kind) = U.certs.filter (·.kind = kind) := by
  have e : T.onceDrawn = U.onceDrawn := by simp only [onceDrawn, a]
  have mem {kind s c} (x : q.2.2 = .matrix kind s c) : kind ∈ U.onceDrawn ∧ kind % 2 ^ 24 ∈ U.onceDrawn := by
    have : (kind, none, none) ∈ drawnKinds [] ([KL.Move.draw 0 [] U.common.made []] :: (Bridge.movesOf U.model ++ Bridge.movesOf U.guard)) :=
      List.mem_map.2 ⟨kind, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨ms, m, List.mem_flatMap.2 ⟨_, d, List.mem_filterMap.2 ⟨q, k, by obtain ⟨_, _, _⟩ := q; cases x; rfl⟩⟩⟩), rfl⟩
    exact ⟨List.mem_flatMap.2 ⟨_, this, .head _⟩, List.mem_flatMap.2 ⟨_, this, .tail _ (.head _)⟩⟩
  have look {i} (h : i ∈ U.onceDrawn) : T.kinds.lookup i = U.kinds.lookup i := (lookup_filter (P := (· ∈ T.onceDrawn)) (e ▸ h) _).symm.trans ((congrArg (List.lookup i) b.1).trans (lookup_filter (P := (· ∈ U.onceDrawn)) h _))
  refine ⟨funext fun _ => val_congr fun kind s c x => gen_congr (look (mem x).1) (look (mem x).2), fun kind s c x => ?_⟩
  have cut (l : List Cert) : l.filter (·.kind = kind) = (l.filter (·.kind ∈ U.onceDrawn)).filter (·.kind = kind) := by
    rw [List.filter_filter]; exact List.filter_congr fun y _ => by by_cases z : y.kind = kind <;> simp [z, (mem x).1]
  rw [cut, cut U.certs]; have := b.2; rw [onceCerts, e] at this; exact congrArg _ this
theorem once_kinds : drawnKinds T.kinds (Bridge.movesOf U.model) = drawnKinds U.kinds (Bridge.movesOf U.model) ∧ drawnKinds T.kinds (Bridge.movesOf U.guard) = drawnKinds U.kinds (Bridge.movesOf U.guard) := by
  have e : T.onceDrawn = U.onceDrawn := by simp only [onceDrawn, a]
  have look {i} (h : i ∈ U.onceDrawn) : T.kinds.lookup i = U.kinds.lookup i := (lookup_filter (P := (· ∈ T.onceDrawn)) (e ▸ h) _).symm.trans ((congrArg (List.lookup i) b.1).trans (lookup_filter (P := (· ∈ U.onceDrawn)) h _))
  have one {l} (sub : l ⊆ Bridge.movesOf U.model ++ Bridge.movesOf U.guard) : drawnKinds T.kinds l = drawnKinds U.kinds l := List.map_congr_left fun k m => by
    obtain ⟨ms, x, y⟩ := List.mem_flatMap.1 (List.mem_eraseDups.1 m)
    have : (k, none, none) ∈ drawnKinds [] ([KL.Move.draw 0 [] U.common.made []] :: (Bridge.movesOf U.model ++ Bridge.movesOf U.guard)) := List.mem_map.2 ⟨k, List.mem_eraseDups.2 (List.mem_flatMap.2 ⟨ms, .tail _ (sub x), y⟩), rfl⟩
    rw [look (List.mem_flatMap.2 ⟨_, this, .head _⟩), look (List.mem_flatMap.2 ⟨_, this, .tail _ (.head _)⟩)]
  exact ⟨one (List.subset_append_left ..), one (List.subset_append_right ..)⟩
/-- **Such texts read the one-time side alike.** -/
theorem shares {R S : Guarded p} (r : R.index = T.index ∧ R.certs = T.certs ∧ R.gen = T.kinds.gen _) (s : S.index = U.index ∧ S.certs = U.certs ∧ S.gen = U.kinds.gen _)
    (base : S.guard.once.book.base = U.guard.part.book.base) (ties : ∀ g l y, (S.toPair.side g).tie l y = ((bif g then U.guard else U.model).tries l).at y) : R.Shares S := by
  refine ⟨fun x i m => ?_, fun g l y => ?_⟩
  · have e : T.index.made.lookup i = U.index.made.lookup i := (lookup_filter (P := (· ∈ T.guard.part.book.base)) (a.2.1 ▸ base ▸ m) _).symm.trans
      ((congrArg (·.made.lookup i) a.2.2).trans (lookup_filter (P := (· ∈ U.guard.part.book.base)) (base ▸ m) _))
    simp only [Guarded.feed, make, r.1, s.1, e, r.2.2, s.2.2, Index.counts, show T.index.labels = U.index.labels from congrArg (·.labels) a.2.2]
    cases f : U.index.made.lookup i; · rfl
    exact congrFun (drawn_alike a b (.head _) (.head _) _ (List.mem_filter.2 ⟨mem_of_lookup f, decide_eq_true (base ▸ m)⟩)).1 _
  · have m : ((S.toPair.side g).tie l y).moves ∈ Bridge.movesOf U.model ++ Bridge.movesOf U.guard := by
      rw [ties]; cases g
      exacts [List.mem_append_left _ (tries_mem U.model l y), List.mem_append_right _ (tries_mem U.guard l y)]
    refine ⟨fun d q k => ?_, fun d q k => ?_⟩
    · rw [r.2.2, s.2.2]; exact (drawn_alike a b (.tail _ m) d q k).1
    · rw [r.2.1, s.2.1]; exact (drawn_alike (p := p) a b (.tail _ m) d q k).2
end Klv.Papers
end KL
