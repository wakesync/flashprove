-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- **Adequacy of the honest side**: a run of the text and an honest tree give the prover of the finished program. -/
import Direct.HonestPathPlays
import Direct.HonestRenders
import KL.PathsFormed
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace Readable.Direct
open KL Function
variable (P : Play) (last c : Script) (result : List ℕ) (f : KL.Name → KL.Name) (inputs : List Var × List KL.Term) (first : List (ℕ × Covered))
  (right : Leaves F → Leaves F → Prop) (valid : Leaves F → Hid → Prop) (serves : Leaves F → Hid → Leaves F → Prop)

/-- The start alone. -/
def Play.cut (τ : Leaves F) : Leaves F := fun i => if i ∈ P.start then τ i else 0
def Play.keptAt (i : ℕ) : Option Rows := P.kept.find? (·.id = i)
def Play.mix (τ mine : Leaves F) : Leaves F := fun i => if i ∈ P.own then mine i else τ i
structure PathApart : Prop where
  own : ∀ i ∈ P.own, i ∉ P.shows P.moves
  positions : ∀ id o M s i r, .query id o M s i r ∈ P.moves → M ∉ P.own
  shared : ∀ k ∈ P.shared, ∀ i ∈ ids k.terms, i ∉ P.own
  kept : ∀ w ∈ P.kept, w.id < 2 ^ 25 ∧ tops w.shape = [1, w.rows - 1]
  first : ∀ q ∈ first, (∀ shape, .send q.1 shape ∉ P.moves) ∧ ∃ w ∈ P.kept, ∃ z ∈ P.start, q.1 ∈ P.start ∧ q.2 = .answers w.id z
  late : ∀ q ∈ last.delegated, ∀ i ∈ (last.ahead q.1).filterMap Step.told, i ∉ last.revealed
  empty : c.steps = #[] ∧ c.tosses = #[] ∧ c.checks = #[] ∧ c.revealed = [] ∧ c.record.vouched = []
section
variable [Setting] (A : Aim) (L : Ledger) (t : Tree) (τ : Leaves F)
def Scene.point (x : Scene) : Point := ⟨x.τ, x.ρ ∘ f, fun k => x.raw k.1 (f k).2, 0, update Setting.start indexWord (x.τ indexWord)⟩
/-- At the start τ: the setting, the run and the honest tree. -/
structure PathStaged : Prop where
  start : ∀ i, i ∈ Setting.shown ∨ last.indexSteps ≠ #[] ∧ i = indexZ → i ∈ P.start ∧ τ i = Setting.start i
  errors : ∀ length rows body, last.indexSteps.back? = some (.define indexRows [⟨length - 1, 0⟩, ⟨rows - 1, 1⟩] body) →
    indexErrors ∈ P.start ∧ ∀ l, In l [last.positions - 1, rows - 1] → τ indexErrors l = Setting.start indexErrors l
  data : ∀ q ∈ last.data, q.1 ∈ P.start ∧ τ q.1 = listed q.2.1 q.2.2
  drawn : ∀ q ∈ last.drawn, q.1 ∈ P.start ∧ τ q.1 = q.2.2.val Setting.ground.gen (Setting.string q.2.1)
  kinds : Generates last.kinds ∧ last.Sized
  law : ∀ q ∈ last.delegated, Setting.parameters.direct ∨ ∀ τ ρ, (∀ q ∈ last.data, τ q.1 = listed q.2.1 q.2.2) →
    (∀ id vs body, .define id vs body ∈ last.steps.toList.take q.1 ++ [.define q.2.inputs.head! inputs.1 inputs.2] → τ id = bodyVal τ ρ vs [] body) →
    q.2.Holds (q.2.inputs.map τ) (τ q.2.outputs)
  own : ∀ i ∈ P.own, Brought i
  foreseen : Foreseen A last
  plays : Plays last result c .bare t
  honest : t.Honest A L
  fresh : L.words = P.keptAt ∧ (L.masked = (fun _ => none) ∧ L.late = fun _ => none) ∧ L.sealed = fun _ => none
  path : ∀ h, right τ h.leaves → (∀ w ∈ P.kept, ∀ id z, (id, .answers w.id z) ∈ first → clip [1, w.rows - 1] (τ id) = w.answers h (τ z)) → L.path h
  passes : ∀ σ h, P.cut σ = τ → valid σ h → L.valid h ∧ (∃ mine, serves σ h mine) ∧ ∀ mine, serves σ h mine → A.serves h fun n => P.mix σ mine (ownNumber n)
end
variable {P last c result f inputs first right valid serves} {x y : Scene} {h : Hid}
theorem bodyVal_leaves {σ σ' : Leaves F} {ρ vs body} (e : ∀ i ∈ ids body, σ i = σ' i) : bodyVal σ ρ vs [] body = bodyVal σ' ρ vs [] body :=
  congrArg _ (funext fun _ => cube_sumT_congr _ _ e (fun _ _ _ => rfl) fun _ _ _ _ => rfl)
theorem ghost_leaves {σ σ' : Leaves F} {g : Ghost} (e : ∀ i ∈ g.ids, σ i = σ' i) : g.val σ = g.val σ' := g.congr e
theorem cut_at {τ i} (m : i ∈ P.start) : P.cut τ i = τ i := if_pos m
theorem cut_congr {τ τ'} (e : ∀ i ∈ P.start, τ i = τ' i) : P.cut τ = P.cut τ' := funext fun i => ite_congr rfl (e i) fun _ => rfl
/-- Start, strings and messages give all that is shown. -/
theorem shown_eq (formed : P.Formed) (fx : P.Fits x) (fy : P.Fits y) (raw : x.raw = y.raw) (start : ∀ i ∈ P.start, x.τ i = y.τ i) {a} (pre : a <+: P.moves)
    (told : ∀ m ∈ a, (m matches .send .. | .query ..) → ∀ i ∈ showsOf m, x.τ i = y.τ i) : ∀ i ∈ P.shows a, x.τ i = y.τ i := by
  induction a using List.reverseRecOn with
  | nil => simpa [Play.shows] using start
  | append_singleton a m ih =>
    replace ih := ih ((List.prefix_append ..).trans pre) fun m u => told m (List.mem_append_left _ u)
    obtain ⟨b, e⟩ := pre; rw [List.append_assoc, List.singleton_append] at e
    have mem : m ∈ P.moves := e ▸ by simp
    have ρ : x.ρ = y.ρ := by unfold Scene.ρ; rw [raw]
    rw [Play.shows, List.flatMap_append, ← List.append_assoc, List.forall_mem_append, List.flatMap_singleton]
    refine ⟨ih, ?_⟩; have := told m (by simp); unfold showsOf at this ⊢; split
    · exact List.forall_mem_map.2 fun q u => by rw [(fx.draws _ _ _ _ _ _ e.symm).2 q u, (fy.draws _ _ _ _ _ _ e.symm).2 q u, raw]
    · exact this rfl
    · exact this rfl
    · rw [List.forall_mem_singleton, fx.defined _ _ _ mem, fy.defined _ _ _ mem, ρ]; exact bodyVal_leaves fun i u => ih i (formed.defined _ _ _ _ _ e.symm u)
    · rw [List.forall_mem_singleton, fx.ghosts _ _ mem, fy.ghosts _ _ mem]; exact ghost_leaves fun i u => ih i (formed.ghosts _ _ _ _ e.symm u)
    · nofun
theorem index_eq (fx : P.Fits x) (fy : P.Fits y) {a} (e : ∀ i ∈ P.shows a, x.τ i = y.τ i) {i} (u : i ∈ P.shows P.moves → i ∈ P.shows a) : x.τ i = y.τ i :=
  (em _).elim (e i ∘ u) fun n => (fx.hidden i n).trans (fy.hidden i n).symm
theorem of_keptAt {i w} (e : w ∈ P.keptAt i) : w ∈ P.kept ∧ w.id = i := ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some (p := fun x : Rows => x.id = i) e⟩
theorem keptAt_of (formed : P.Formed) {w} (m : w ∈ P.kept) : P.keptAt w.id = some w := by
  obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨w, m, decide_eq_true rfl⟩ : (P.keptAt w.id).isSome)
  exact e.trans (congrArg _ (List.inj_on_of_nodup_map formed.kept.1 (of_keptAt e).1 m (of_keptAt e).2))
section
variable [Setting] {A : Aim} {L : Ledger} {t : Tree} {τ : Leaves F} (formed : P.Formed) (R : RendersText P last f inputs first) (apart : PathApart P last c first)
  (Z : PathStaged P last c result inputs first right valid serves A L t τ)
theorem Script.Meets.own {p : Point} (m : last.Meets p) (data : ∀ q ∈ last.data, ¬Brought q.1) {σ} (e : ∀ i, ¬Brought i → σ i = p.τ i) : last.Meets { p with τ := σ } := by
  refine ⟨fun i vs b u n => ?_, fun i g u v n => ?_, fun r t u q v n w => (e _ n).trans (m.made r t u q v n w), m.coins, fun i s u n => by simpa only [e i n] using m.sent i s u n,
    fun i o M s j r u n n' => by simpa only [e i n, e M n'] using m.opened i o M s j r u n n', fun q u => (e _ (data q u)).trans (m.listed q u), fun q u n => (e _ n).trans (m.drawn q u n),
    fun a b s u v => by simpa only [e indexRows (not_brought (by decide)), e indexAns (not_brought (by decide))] using m.index a b s u v, fun q u n => ?_⟩
  · exact (e i (n i (.head _))).trans ((m.defined i vs b u n).trans (bodyVal_leaves fun j v => (e j (n j (.tail _ v))).symm))
  · exact (e i (n i (.head _))).trans ((m.ghosts i g u v n).trans (ghost_leaves fun j v => (e j (n j (.tail _ v))).symm))
  · dsimp only; rw [List.map_congr_left fun j v => e j (n j (.tail _ v)), e _ (n _ (.head _))]; exact m.circuit q u n
include formed R apart Z
theorem PathStaged.proved : Proved A last P.keptAt c World.bare.has L t := by
  obtain ⟨a, b, d⟩ := Z.fresh
  refine Z.plays.reached Z.foreseen (kept_first Z.foreseen (fun _ => id) (by simp [Script.loud, draws, apart.empty]))
    ⟨⟨by simp [b], by simp [b], fun i w m => ?_, by simp [b]⟩, by simp [Ledger.masks, Ledger.masksLate, b], fun i le _ => ⟨⟨Option.eq_none_iff_forall_ne_some.2 fun w m => ?_, by rw [b.1], by rw [d]⟩, by simp [b]⟩, by simp [a],
      fun i w m v u => ?_⟩ Z.honest <;> replace m := of_keptAt (a ▸ m) <;> obtain ⟨m, rfl⟩ := m
  · exact ⟨rfl, (formed.kept.2 w m).imp_right (.imp_right And.left)⟩
  · exact (apart.kept w m).1.not_ge le.1
  · obtain ⟨n, rows, u, -⟩ := (formed.covers (_, .oracle v) (R.covers ▸ List.mem_append_right _ u)).2; cases formed.fresh w m n rows u
theorem PathStaged.meets (fx : P.Fits x) (e : P.cut x.τ = τ) : (x.point f).Begins ∧ last.Meets (x.point f) ∧ ∀ (w : Rows) h, w.word h x.ground = w.word h Setting.ground := by
  subst e
  have start i u : x.τ i = Setting.start i := (cut_at (Z.start i u).1).symm.trans (Z.start i u).2
  have data q u := (cut_at (Z.data q u).1).symm.trans (Z.data q u).2
  refine ⟨⟨fun i u => start i (.inl u), fun q u => update_of_ne (fun e : q.1 = indexWord => Z.foreseen.start.2 q.2.1 q.2.2 (e ▸ u)) ..⟩,
    ⟨fun i vs b u _ => R.defined x fx i vs b (.inl u), fun i g u v _ => fx.ghosts i g (R.ghosts i g u v), fun r t u q v _ w => (R.made x fx r t u q v).trans ?_,
      fun k => by simp only [Scene.point, comp, Scene.ρ, R.keeps]; rfl, fun i s u _ => fx.sent i s ((R.send i s).2 u), fun i o M s j r u _ _ => ?_, data,
      fun q u _ => (cut_at (Z.drawn q u).1).symm.trans (Z.drawn q u).2, fun a b s u v => ?_, fun q u _ => (Z.law q u).imp_right fun law => law _ _ data fun i vs b m => R.defined x fx i vs b ?_⟩,
    fun w h => by unfold Rows.word; rw [← fx.domain, start _ (.inl Setting.dom.1), Setting.dom.2]⟩
  · obtain ⟨_, _, how⟩ := q; cases how <;> first | rfl | exact absurd rfl w
  · by_cases e : o = indexWord
    · subst e; exact (R.columns x fx i M s j r u).imp_right fun a _ => by simpa only [Scene.point, update_self] using a
    · exact ⟨fx.opened _ _ _ _ _ _ (R.query _ _ _ _ _ _ u e), (absurd · e)⟩
  · have ne : last.indexSteps ≠ #[] := fun e => by simp [e] at u
    rw [← start 0 (.inl Setting.dom.1), ← start indexZ (.inr ⟨ne, rfl⟩)]
    have k := Z.errors a b s u; rw [cut_at k.1] at k
    exact ⟨⟨(update_self indexWord _ Setting.start).trans ((R.index x fx a b s u v).1.trans (clip_congr fun l m => congrArg _ (k.2 l m))), Z.kinds.1,
      (Z.kinds.2 _ _ _ u).trans (Nat.sub_add_cancel v.2.2)⟩, (R.index x fx a b s u v).2⟩
  · exact (List.mem_append.1 m).imp (fun m => List.mem_append_left _ (List.mem_of_mem_take m)) fun m => by cases List.mem_singleton.1 m; exact ⟨⟨q, u, rfl⟩, rfl⟩
theorem PathStaged.fixed {σ σ' : Leaves F} (start : ∀ i ∈ P.start, σ i = σ' i) (ans : σ indexAns = σ' indexAns) (i) (u : last.fixed i) : σ i = σ' i := by
  simp only [Script.fixed, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, Array.mem_toList_iff] at u
  rcases u with rfl | ⟨q, u, rfl⟩ | ⟨q, u, rfl⟩; exacts [ans, start _ (Z.data q u).1, start _ (Z.drawn q u).1]
variable {say ledger} (Q : Result A last P.keptAt c World.bare.has L say t ledger)
include Q
omit formed in
theorem PathStaged.causal {a m b id shape} (e : P.moves = a ++ m :: b) (takes : m.takes = some (id, some shape)) {p q : Point} (same : ∀ i ∈ P.shows a, p.τ i = q.τ i)
    (hid : (∀ i ∈ [indexWord, indexAns], i ∈ P.shows P.moves → i ∈ P.shows a) → p.hid = q.hid ∧ p.τ indexAns = q.τ indexAns)
    (raw : ∀ k : KL.Name, k.1 < rounds a → p.raw k = q.raw k) (formed : P.Formed) : say id p = say id q := by
  obtain ⟨a', s, b', e', takes', le, told, index, inputs⟩ := R.order a m b id shape e takes
  exact Q.causal a' s b' id e' (by simp [Script.loud, apart.empty]) (by cases s <;> cases takes' <;> rfl) p q ⟨(hid index).1,
    Z.fixed formed R apart (fun i u => same i (List.mem_append_left _ u)) (hid index).2, fun i u => same i (told u), fun d u v => same _ (inputs d u v), fun k u => raw k (u.trans_le le)⟩
omit Z Q in
theorem covers_iff {id v} (n : ∀ w ∈ P.kept, ∀ z, v = .answers w.id z → ∃ s, .send id s ∈ P.moves) : (id, v) ∈ P.covers ↔ last.Covers id v := by
  rw [R.covers, List.mem_append]; refine or_iff_right fun u => ?_
  obtain ⟨a, w, m, z, -, -, e⟩ := apart.first _ u; exact (n w m z e).elim a
omit Q in
theorem PathStaged.sent {id v} (u : last.Covers id v) (s : v.sent) : ∃ shape, .send id shape ∈ P.moves := by
  have k := (formed.covers (id, v) (R.covers ▸ List.mem_append_right _ u)).2
  cases v <;> first | exact k.imp fun _ => And.left | exact k | exact s.elim | exact k.1.elim fun _ u => ⟨_, u.2⟩ | skip
  exact (Z.foreseen.answered _ _ _ u).imp fun _ => (R.send ..).2
/-- The run of a right state, with any own arrays. -/
theorem PathStaged.follows (fx : P.Fits x) (e : P.cut x.τ = τ) (fol : P.Follows (fun id x => say id (x.point f)) x h) (ok : right τ h.leaves) (mine) :
    let p := { x.point f with τ := P.mix x.τ mine }; On last World.bare.has L p h ∧ Follows last P.keptAt L say (· ∉ c.nums) p h := by
  intro p
  obtain ⟨begins, meets, word⟩ := Z.meets formed R apart fx e
  have off i (n : i ∉ P.own) : p.τ i = x.τ i := if_neg n
  have shown i (u : i ∈ P.shows P.moves) : p.τ i = x.τ i := off i (apart.own i · u)
  have sub {a b} (e : P.moves = a ++ b) : P.shows a ⊆ P.shows P.moves := by rw [e]; simp [Play.shows]
  have same {m id shape} (u : m ∈ P.moves) (takes : m.takes = some (id, some shape)) : say id p = say id (x.point f) := let ⟨a, b, e⟩ := List.append_of_mem u
    Z.causal R apart Q e takes (fun i u => shown i (sub e u)) (fun _ => ⟨rfl, off _ fun u => not_brought (by decide) (Z.own _ u)⟩) (fun _ _ => rfl) formed
  have mem {m i} (u : m ∈ P.moves) (v : i ∈ showsOf m) : i ∈ P.shows P.moves := List.mem_append_right _ (List.mem_flatMap.2 ⟨m, u, v⟩)
  refine ⟨⟨⟨fun i u => (off i fun v => Z.foreseen.start.1 i u (Z.own i v)).trans (begins.1 i u), begins.2⟩, meets.own Z.foreseen.data fun i n => off i (n ∘ Z.own i),
    Z.path h ok fun w m id z u => ?_, by simp [Z.fresh.2.2]⟩, fun id v _ u s => ?_, fun id o M s i r _ u ne W w => ?_⟩
  · obtain ⟨-, _, -, _, a, b, d⟩ := apart.first _ u; cases (Covered.answers.inj d).2
    rw [← e, cut_at a, cut_at b]; exact fol.kept w m id z (R.covers ▸ List.mem_append_left _ u)
  · obtain ⟨shape, m⟩ := Z.sent formed R apart u s
    rw [shown id (mem m (.head _)), same m rfl]
    refine (em _).imp (fol.sent id shape m) fun n => ?_
    simp only [not_forall, not_not] at n; obtain ⟨w, k, z, n⟩ := n
    obtain ⟨a, b, d⟩ := List.append_of_mem m
    obtain ⟨v', g, points⟩ := formed.sends a id shape b d
    cases List.inj_on_of_nodup_map formed.apart g n rfl
    refine ⟨_, z, one_cover Z.foreseen.apart Z.foreseen.keyed ((covers_iff formed R apart fun _ _ _ _ => ⟨_, m⟩).1 n) u, w, keptAt_of formed k, ?_⟩
    rw [(apart.kept w k).2, shown z (sub d (points _ _ rfl).1)]; exact fol.kept w k id z n
  · have m := R.query _ _ _ _ _ _ u ne
    rw [shown id (mem m (.head _)), off M (apart.positions _ _ _ _ _ _ m), fol.opened _ _ _ _ _ _ m]
    refine congrArg (opened · _ s i r) ?_
    obtain ⟨w, k, rfl⟩ | ⟨-, ⟨v, k⟩, rfl⟩ := w
    · rw [Play.word, show List.find? _ _ = some w from (congrFun Z.fresh.1 _).symm.trans k]; exact word w h
    · obtain ⟨n, rows, u, -⟩ := (formed.covers (_, .oracle v) (R.covers ▸ List.mem_append_right _ k)).2
      rw [Play.word, List.find?_eq_none.2 fun w k e => formed.fresh w k n rows (by rwa [of_decide_eq_true e]), same u rfl]; rfl
omit Q in
theorem PathStaged.beside (fx : P.Fits x) (fy : P.Fits y) (e : P.cut y.τ = τ) (a : P.Alike x y) : BesidePoint last c World.bare.has L (x.point f) (y.point f) := by
  obtain ⟨begins, meets, -⟩ := Z.meets formed R apart fy e
  obtain ⟨b, pre, plain, index⟩ := R.front
  have early := shown_eq formed fx fy a.raw a.start pre fun m u v => by have := plain m u; cases m <;> simp_all
  have veils {o r} (u : last.veils o r) : P.veils o r := fun v m => u v ((covers_iff formed R apart fun _ _ _ e => by cases e).1 m)
  have up {id v} (u : last.Covers id v) : (id, v) ∈ P.covers := R.covers ▸ List.mem_append_right _ u
  refine ⟨begins, meets, ⟨congrArg (update Setting.start indexWord) (index_eq fx fy early (index indexWord (by simp))), by simp only [Scene.point, a.raw], Z.fixed formed R apart a.start (index_eq fx fy early (index _ (by simp))),
    fun i u => a.masked i (up u), fun i o z u l v => a.answers i o z (up u) l (veils v), fun i o M s j r u ne l v => a.columns _ _ _ _ _ _ (R.query _ _ _ _ _ _ u ne) l (veils v),
    fun q u v => ?_, fun i q u => (a.late i q (up u)).1⟩, by simp [Script.Equal, Script.loud, apart.empty], by simp [Z.fresh.2.2]⟩
  obtain ⟨d, pre, m, told⟩ := R.handed q u
  exact shown_eq formed fx fy a.raw a.start pre (fun m g k i w => v i (told m g k w) (apart.late q u i (told m g k w))) _ m
omit Q in
theorem PathStaged.pass (p : P.Passes x) : last.Passes (x.point f) := fun k u n => let ⟨k', m, e⟩ := R.checks k u fun i v w => n i v (Z.own i w); (e x.τ x.ρ).symm.trans (p k' m)
end
theorem vouched_congr {y : Vouched} {τ τ' : Leaves F} (e : ∀ l ∈ y.read.flatten ++ y.said, τ l.id = τ' l.id) : y.at τ = y.at τ' := congrArg₂ (VouchedV.mk _)
  (List.map_congr_left fun _ a => List.map_congr_left fun l b => congrArg _ (e l (List.mem_append_left _ (List.mem_flatten_of_mem a b))))
  (List.map_congr_left fun l b => congrArg _ (e l (List.mem_append_right _ b)))
theorem mix_self {τ} : P.mix τ τ = τ := funext fun _ => ite_self _
/-- **The prover**, and that its messages are those of the hints. -/
theorem partial_of (formed : P.Formed) (R : RendersText P last f inputs first) (apart : PathApart P last c first)
    (S : Leaves F → Setting) (A : Leaves F → Aim) (L : Leaves F → Ledger) (t : Leaves F → Tree)
    (reads : ∀ τ τ', (∀ i ∈ P.start, τ i = τ' i) → right τ = right τ') (gives : ∀ τ h, valid τ h → right τ h.leaves)
    (staged : ∀ τ w, P.cut τ = τ → τ dom = domLeaf (groundOf (τ dom)) → right τ w → @PathStaged P last c result inputs first right valid serves (S τ) (A τ) (L τ) (t τ) τ) :
    ∃ Q : Partial P right valid serves, ∀ x h, P.Fits x → P.Follows Q.say x h → right x.τ h.leaves → let τ := P.cut x.τ
      (∀ id v, last.Covers id v → @SaysOn (S τ) last (@Scene.point f (S τ) x) h id (Q.say id x h) (t τ) 0 0 0 (L τ).mind P.keptAt) ∧
      (valid x.τ h → ∀ y ∈ last.record.vouched, @VouchedV.Right (S τ) (y.at x.τ)) := by
  have this τ : ∃ say ledger, if @PathStaged P last c result inputs first right valid serves (S τ) (A τ) (L τ) (t τ) τ
      then @Result (S τ) (A τ) last P.keptAt c (@World.has (S τ) (@World.bare (S τ))) (L τ) say (t τ) ledger else say = 0 := by
    let _ := S τ; split; exacts [PathStaged.proved formed R apart ‹_›, ⟨0, fun _ => L τ, rfl⟩]
  choose say ledger Q using this
  have new i : i ∉ c.nums := by simp [Script.nums, Script.loud, apart.empty]
  have Z {x : Scene} {w} (fx : P.Fits x) (ok : right x.τ w) := have ok := (reads _ _ fun _ => cut_at).symm ▸ ok
    And.intro ok (staged (P.cut x.τ) w (cut_congr fun _ => cut_at) (by rw [cut_at formed.domain]; exact fx.domain) ok)
  let say' id (x : Scene) := say (P.cut x.τ) id (@Scene.point f (S (P.cut x.τ)) x)
  have run {x h} (fx : P.Fits x) (fol : P.Follows say' x h) (ok : right x.τ h.leaves) (mine) := let _ := S (P.cut x.τ); have q := (if_pos (Z fx ok).2).mp (Q _)
    ((Z fx ok).2.follows formed R apart q fx rfl ⟨fol.1, fol.2, fol.3⟩ (Z fx ok).1 mine).elim (q.run _ h)
  have run' {x h} fx fol ok := mix_self ▸ @run x h fx fol ok x.τ
  have shaped τ : ShapedPath last (say τ) (· ∉ c.nums) := by let _ := S τ; have := Q τ; split at this; exacts [this.shaped, this ▸ shaped_zero]
  have two {x y h} (fx : P.Fits x) (fol : P.Follows say' x h) (ok : right x.τ h.leaves) (fy : P.Fits y) (bare : ∀ id, (id, .bare) ∈ P.covers → ∀ h, y.τ id = say' id y h ∨ y.τ id = x.τ id) (a : P.Alike x y) := let _ := S (P.cut x.τ)
    (run' fx fol ok).2.2.2.2.2 (y.point f) ((Z fx ok).2.beside formed R apart fx fy (cut_congr a.start).symm a) fun i _ u g =>
      by have := bare i (R.covers ▸ List.mem_append_right _ u) g; dsimp only [say'] at this; rwa [← cut_congr a.start] at this
  have bare i (u : (i, .bare) ∈ P.covers) (x : Scene) := let _ := S 0; (shaped (P.cut x.τ)).2 i (new i) ((covers_iff formed R apart fun _ _ _ e => by cases e).1 u) (@Scene.point f (S (P.cut x.τ)) x)
  refine ⟨⟨reads, gives, say', fun x _ => ledger (P.cut x.τ) (@Scene.point f (S (P.cut x.τ)) x), fun a m b id shape e takes x y fx fy past => ?_, fun m u id shape takes x h => ?_, bare,
    fun x h fx fol ok => (run' fx fol ok).1, fun x h fx fol ok w m => ?_, fun x h fx fol ok id shape m u => ?_, fun x h fx fol ok o n rows v m u => ?_,
    fun x y h h' fx fy fol fol' ok _ a _ => ?_, fun x h y fx fol ok px fy b py a => ?_, fun x h fx fol ok lucky => ?_,
    fun x h fx fol ok id shape q m u => ?_⟩, fun x h fx fol ok => ⟨fun id v u => ?_, fun a y m => ?_⟩⟩
  · dsimp only [say']; rw [← cut_congr fun i u => past.1 i (List.mem_append_left _ u)]
    let _ := S (P.cut x.τ); have := Q (P.cut x.τ); split at this; swap; · rw [this]; rfl
    exact PathStaged.causal R apart ‹_› this e takes past.1 (fun u => ⟨congrArg (update Setting.start indexWord) (index_eq fx fy past.1 (u indexWord (by simp))), index_eq fx fy past.1 (u _ (by simp))⟩)
      (fun k u => congrFun (past.2 _ u) _) formed
  · obtain ⟨a, b, e⟩ := List.append_of_mem u
    obtain ⟨_, s, _, e', takes', -⟩ := R.order a m b id shape e takes
    exact (shaped _).1 s (e' ▸ by simp) id shape takes' (new id) _ h
  all_goals let _ := S (P.cut x.τ)
  · exact (run' fx fol ok).2.1.1 _ w ((Z fx ok).2.fresh.1 ▸ keptAt_of formed m)
  · exact (run' fx fol ok).2.2.1.masked id shape (new id) ((R.send ..).1 m) ((covers_iff formed R apart fun _ _ _ e => by cases e).1 u)
  · obtain ⟨rule, m'⟩ := R.commit _ _ _ m
    obtain ⟨w, k, a, b⟩ := (run' fx fol ok).2.2.1.oracle o n rows rule v (new o) m' ((covers_iff formed R apart fun _ _ _ e => by cases e).1 u)
    refine ⟨w, k, a, b.trans (((Z fx ok).2.meets formed R apart fx rfl).2.2 w h).symm, fun id z g => ?_⟩
    obtain ⟨w', k', e⟩ := (run' fx fol ok).2.2.1.answers id o z (new id) ((covers_iff formed R apart (by rintro v j _ ⟨⟩; cases formed.fresh v j _ _ m)).1 g)
    cases k.symm.trans k'; exact e
  · rw [← cut_congr a.start]
    refine (two fx fol ok fy (fun i u g => .inl ?_) a).1
    obtain ⟨s, m⟩ := (formed.covers _ u).2
    exact (fol'.sent i s m fun w _ z v => by cases List.inj_on_of_nodup_map formed.apart u v rfl).trans (bare i u y _ _)
  · obtain ⟨-, equal, late⟩ := two fx fol ok fy b a
    have told i (u : i ∈ last.loud.filterMap Step.told) : x.τ i = y.τ i := (em _).elim (fun v =>
      (late ((Z fx ok).2.pass formed R apart px) ((Z fx ok).2.pass formed R apart py) i v).resolve_left (by simp [apart.empty])) (equal i u)
    refine funext fun i => index_eq fx fy (shown_eq formed fx fy a.raw a.start List.prefix_rfl fun m u v => ?_) id
    cases m <;> cases v <;> refine List.forall_mem_singleton.2 (told _ (List.mem_filterMap.2 ?_))
    exacts [⟨_, (R.send ..).1 u, rfl⟩, ⟨_, R.queried _ _ _ _ _ _ u, rfl⟩]
  · obtain ⟨v, ⟨mine, some⟩, all⟩ := (Z fx (gives _ _ ok)).2.passes _ h rfl ok
    have lucky mine : h.Lucky last.covers.toList (P.mix x.τ mine) := lucky.imp_right fun u i q c => by
      replace c : (i, .late q) ∈ P.covers := R.covers ▸ List.mem_append_right _ c
      obtain ⟨-, ⟨_, -, m⟩, early⟩ := formed.covers _ c; obtain ⟨a, b, e⟩ := List.append_of_mem m
      rw [Play.mix, if_neg fun o => apart.own q o (List.mem_append.2 ((List.mem_cons.1 (early _ _ _ e)).imp (fun k : q = dom => k ▸ formed.domain) fun k => by rw [e]; simp [k, -List.mem_flatMap]))]; exact u i q c
    have pass mine (s : serves x.τ h mine) k (u : k ∈ P.shared ++ P.reads) : k.check (P.mix x.τ mine) x.ρ := let ⟨k', m, e⟩ := R.checked k u
      (e _ x.ρ).trans (((run fx fol (gives _ _ ok) mine).2.2.2.1 (.inl k') (fun _ => ⟨v, all mine s, lucky mine⟩) (by simpa [Script.owed] using m)).resolve_left (by simp [Script.owed, apart.empty]))
    exact ⟨fun k u => (Claim.check_congr fun i m => (if_neg (apart.shared k u i m)).symm).trans (pass mine some k (List.mem_append_left _ u)),
      fun mine s k u => pass mine s k (List.mem_append_right _ u)⟩
  · exact (run' fx fol ok).2.2.1.late id shape q (new id) ((R.send ..).1 m) ((covers_iff formed R apart fun _ _ _ e => by cases e).1 u)
  · have := (run' fx fol ok).2.2.2.2.1 id v (new id) u
    rwa [(Z fx ok).2.fresh.1, Script.last, apart.empty.2.1, Script.nums, Script.loud, apart.empty.1] at this
  · obtain ⟨v, ⟨mine, some⟩, all⟩ := (Z fx ok).2.passes _ h rfl a
    have := ((run fx fol ok mine).2.2.2.1 (.inr y) nofun (by simpa [Script.owed] using m)).resolve_left (by simp [Script.owed, apart.empty])
    exact vouched_congr (τ := P.mix x.τ mine) (τ' := x.τ) (fun l u => if_neg (mt ((Z fx ok).2.own _) (this.2 l u))) ▸ this.1
end Readable.Direct
