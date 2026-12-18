-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- From an honest twin to the prover of the finished program. -/
import Direct.HonestPathText
import Direct.HonestSaid
import Direct.HonestPlan
import Direct.Join
import Prover.Texts
noncomputable section
open scoped Classical
namespace Readable
open KL Function Direct
local notation "F" => ZMod prime
local notation "Values" => List ℕ → ZMod prime
variable (P : Program) (X : Given) (Q : Play) (first : List (ℕ × Covered)) (mind : Direct.Mind)
  (wit : Leaves F → Leaves F → Prop) (whom : Leaves F → Hid → Leaves F → Prop)
def Given.Frames [S : Setting] : Prop :=
  S.parameters = X.parameters ∧ S.future = X.future ∧ S.shown = {i | i ∈ X.shown} ∧ S.words = {q | q ∈ X.words} ∧ S.files = X.files
/-- **The setting in which the prover starts**: the public arrays are right, and the index's tree has the code word itself. -/
structure Program.Opened [S : Setting] : Prop where
  gen : S.ground.gen = X.kinds.gen prime
  (given : X.Frames) (fits : X.Fits S.layout)
  drawn : ∀ q ∈ P.drawn, S.start q.1 = q.2.2.val S.ground.gen (S.string q.2.1)
  listed : ∀ q ∈ P.data, S.start q.1 = Direct.listed q.2.1 q.2.2
  errors : S.start indexErrors = 0
  rows : S.rows = P.indexShape.2
namespace Direct
/-- The states with a witness for the start τ, whose kept words give the first answers. -/
def firstLedger (τ : Leaves F) : Ledger :=
  { path h := wit τ h.leaves ∧ ∀ w ∈ Q.kept, ∀ id z, (id, .answers w.id z) ∈ first → clip [1, w.rows - 1] (τ id) = w.answers h (τ z)
    valid _ := True, mind, words := Q.keptAt }
def aimAt (notes : List (List ℕ)) (τ : Leaves F) : Aim := ⟨fun h m => ∃ a, whom τ h a ∧ ∀ n, ownNumber n ∈ Q.own → m n = a (ownNumber n), (· ∈ notes)⟩
def Play.clean (τ : Leaves F) : Leaves F := update (Q.cut τ) indexErrors 0
def Published (τ : Leaves F) : Prop := (∃ S : Setting, S.start = Q.clean τ ∧ P.Opened X) ∧ ∀ x ∈ P.near, ∀ l, In l [x.2.n - 1, x.1 - 1] → Q.cut τ indexErrors l = 0
def Ready (τ w : Leaves F) : Prop := Published P X Q τ ∧ wit (Q.clean τ) w
/-- **What the pages prove** of the steps m. -/
def ProvesText {α : Type} (role : Role) (m : Readable.P α) (notes : List (List ℕ)) : Prop := ∀ [S : Setting], X.Frames → ∃ (β : Type) (_ : Sem α β) (v : V β), den .bare m v ∧
  (Hinted role v ∧ mind = .start Q.keptAt) ∧ (P.Opened X → hp (aimAt Q whom notes S.start) v .start (firstLedger Q first mind wit S.start) fun _ _ L => L.Closed)
/-- **One prover**: the public start gives the setting and a tree, which is the prover of Prover/Texts in this role under names and
choices that the run plays. The tree gives all messages. -/
def SaysText (role : Role) (choices : Choices) (last : Script) (f : KL.Name → KL.Name) (say : ℕ → Scene → Hid → Values) : Prop :=
  ∃ (S : Leaves F → Setting) (tree : Leaves F → Tree), ∀ x h, Q.Fits x → Q.Follows say x h → Ready P X Q wit x.τ h.leaves →
    let _ := S (Q.cut x.τ); let t := tree (Q.cut x.τ); let y := x.point f
    (Setting.start = Q.clean x.τ ∧ P.Opened X) ∧ Plays last [] (opening choices).script .bare t ∧
    (∃ (β : Type) (v : V β) (names : Naming), Hinted role v ∧ t = (v.tree fun _ => []).fix names) ∧
    ∀ id c, last.Covers id c → ∃ keys, say id x h ∈ t.says y (last.inputs y) h id keys last.nums 0 0 (.start Q.keptAt) Q.keptAt
variable {P X Q first mind wit whom}
theorem clean_at {τ i} (m : i ∈ Q.start) (n : i ≠ indexErrors) : Q.clean τ i = τ i := (update_of_ne n ..).trans (cut_at m)
theorem cut_cut {τ} : Q.cut (Q.cut τ) = Q.cut τ := cut_congr fun _ => cut_at
abbrev blankSetting (plain : X.Bound ∧ dom ∈ X.shown) : Setting :=
  ⟨groundOf 0, X.parameters, fun _ => domLeaf (groundOf 0), {i | i ∈ X.shown}, {q | q ∈ X.words}, plain.1.1, plain.1.2, ⟨plain.2, rfl⟩, 0, X.files, default, X.future, 0⟩
theorem vouched_entry {S S' : Setting} (a : S.parameters = S'.parameters) (b : S.string = S'.string) (c : S.files = S'.files) : @VouchedV.entry S = @VouchedV.entry S' := by
  cases S; cases S'; cases a; cases b; cases c; rfl
/-- In right runs the noted messages follow from the drawn arrays and those that are noted. -/
def Partial.Vouches {right valid serves} (T : Partial Q right valid serves) (drawn : List ℕ) (all : List Vouched) : Prop :=
  ∀ x h y h', Q.Fits x ∧ Q.Follows T.say x h ∧ right x.τ h.leaves → Q.Fits y ∧ Q.Follows T.say y h' ∧ right y.τ h'.leaves → (∀ i ∈ drawn, x.τ i = y.τ i) →
    ∀ v ∈ all, (∀ l ∈ v.read.flatten, x.τ l.id = y.τ l.id) → ∀ l ∈ v.said, ∀ i < l.shape[0]!, x.τ l.id [i] = y.τ l.id [i]
/-- **The join.** The messages are those that the hints name. -/
theorem partial_run {α} {m : Readable.P α} {role choices a s f inputs} (plain : X.Bound ∧ dom ∈ X.shown) (run : m { X.parameters with choices } = .ok a s) (clean : s.clean)
    (formed : Q.Formed) (R : RendersText Q s.script f inputs first) (apart : PathApart Q s.script (Transcript.script { X.parameters with choices }) first)
    (few : s.counts.numbers ≤ 2 ^ 31) (solved : ∀ id, (id, .solved) ∈ Q.covers → id ∈ s.revealed)
    (shown : ∀ o v, (o, .oracle v) ∈ Q.covers → v.uniform.1 < v.uniform.2 → (∀ id z, (id, .answers o z) ∈ Q.covers → id ∈ s.revealed) ∧
      ∀ id M s' i r, .query id o M s' i r ∈ Q.moves → id ∈ s.revealed)
    (within : s.data.toList ⊆ P.data ∧ s.drawn.toList ⊆ P.drawn) (right : ∀ [Setting], P.Opened X → ∃ T, Right s.script T inputs)
    (start : (X.shown ++ (if s.indexSteps = #[] then [] else [indexZ, indexErrors]) ++ P.data.map (·.1) ++ P.drawn.map (·.1) ⊆ Q.start ∧
      ∀ i ∈ X.shown, ∀ n ≤ X.parameters.owns, i ≠ ownNumber n) ∧ indexWord ∉ X.words.map (·.1))
    (near : ∀ a b body, s.indexSteps.back? = some (.define indexRows [⟨a - 1, 0⟩, ⟨b - 1, 1⟩] body) → ∃ x ∈ P.near, [s.positions - 1, b - 1] = [x.2.n - 1, x.1 - 1])
    (other : indexErrors ∉ X.shown ++ P.data.map (·.1) ++ P.drawn.map (·.1) ∧ ∀ id f z, (id, .answers f z) ∈ first → [id, z] ⊆ X.shown)
    (own : ∀ i ∈ Q.own, ∃ n ≤ X.parameters.owns, i = ownNumber n) (some : ∀ τ h, wit τ h.leaves → ∃ a, whom τ h a) (proves : ProvesText P X Q first mind wit whom role m s.notes.toList) :
    ∃ T : Partial Q (Ready P X Q wit) (fun τ h => Ready P X Q wit τ h.leaves) (whom <| Q.clean ·), T.Vouches (P.drawn.map (·.1)) s.record.vouched ∧ SaysText P X Q wit role choices s.script f T.say := by
  obtain ⟨_, _, _, -, ⟨-, rfl⟩, -⟩ := @proves (blankSetting plain) ⟨rfl, rfl, rfl, rfl, rfl⟩
  set mind := Mind.start Q.keptAt
  have : Nonempty Setting := ⟨blankSetting plain⟩
  have : Nonempty Tree := ⟨.fail⟩
  let raw τ : Raw := Classical.epsilon fun r => ∀ q ∈ P.drawn, Q.clean τ q.1 = q.2.2.val (X.kinds.gen prime) (r q.2.1)
  let S τ : Setting := Classical.epsilon fun S => (S.start = Q.clean τ ∧ P.Opened X) ∧ S.string = raw τ
  have spec {τ w} (k : Ready P X Q wit τ w) := Classical.epsilon_spec (p := fun S : Setting => (S.start = Q.clean τ ∧ P.Opened X) ∧ S.string = raw τ) <|
    let ⟨U, a, o⟩ := k.1.1; ⟨{ U with string := raw τ }, ⟨a, @Program.Opened.mk P X { U with string := raw τ } o.gen o.given o.fits (by
      show ∀ q ∈ _, U.start _ = Made.val U.ground.gen (raw τ _) _
      rw [o.gen, a]; exact Classical.epsilon_spec (p := fun r : Raw => ∀ q ∈ P.drawn, Q.clean τ q.1 = q.2.2.val _ (r q.2.1)) ⟨_, a ▸ o.gen ▸ o.drawn⟩) o.listed o.errors o.rows⟩, rfl⟩
  let Is τ (t : Tree) := let _ := S τ; Plays s.script [] (opening choices).script .bare t ∧
    (∃ (β : Type) (v : V β) (names : Naming), Hinted role v ∧ t = (v.tree fun _ => []).fix names) ∧ t.Honest (aimAt Q whom s.notes.toList (Q.clean τ)) (firstLedger Q first mind wit (Q.clean τ))
  have key {τ w} (k : Ready P X Q wit τ w) : ((S τ).start = Q.clean τ ∧ @Program.Opened P X (S τ)) ∧ Is τ (Classical.epsilon (Is τ)) := by
    let _ := S τ
    have o : (S τ).start = Q.clean τ ∧ P.Opened X := (spec k).1
    obtain ⟨β, i, v, d, n, u⟩ := proves o.2.given
    rw [o.1] at u
    obtain ⟨g, plays⟩ := (played (choices := choices) (result := []) (out := fun _ => []) d (by rw [opening, o.2.given.1]; exact run) (fun _ _ _ => .nil)
      (run_clean (choices := choices) d (by rw [opening, o.2.given.1]; exact run) clean)).fix
    exact ⟨o, Classical.epsilon_spec ⟨_, plays, ⟨β, v, g, n.1, rfl⟩, (honest_tree (u o.2)).fix g⟩⟩
  obtain ⟨T, told⟩ := partial_of (result := []) (valid := fun τ h => Ready P X Q wit τ h.leaves) (serves := (whom <| Q.clean ·)) formed R apart S
    (aimAt Q whom s.notes.toList <| Q.clean ·) (firstLedger Q first mind wit <| Q.clean ·) (fun τ => Classical.epsilon (Is τ))
    (fun τ τ' e => by unfold Ready Published Play.clean; rw [cut_congr e]) (fun _ _ => id) fun τ w e _ k => by
      obtain ⟨⟨a, o⟩, plays, -, honest⟩ := key k
      let _ := S τ
      obtain ⟨g₁, g₂, g₃, g₄, -⟩ := o.given
      obtain ⟨_, r⟩ := right o
      rw [opening, g₁] at plays
      simp only [List.append_subset] at start
      simp only [List.mem_append, not_or] at other
      have at' {i l} (m : i ∈ l) (sub : l ⊆ Q.start) (n : indexErrors ∉ l) : i ∈ Q.start ∧ τ i = Setting.start i := ⟨sub m, (clean_at (sub m) fun x => n (x ▸ m)).symm.trans (congrFun a i).symm⟩
      have index (n : s.indexSteps ≠ #[]) : [indexZ, indexErrors] ⊆ Q.start := by have := start.1.1.1.1.2; rwa [if_neg n] at this
      have seen {i} m := (at' (i := i) m start.1.1.1.1.1 other.1.1.1).2.trans (congrFun a i)
      exact ⟨fun i m => m.elim (fun m => at' (g₃.le m) start.1.1.1.1.1 other.1.1.1) fun m => at' (List.mem_singleton.2 m.2) (List.cons_subset.2 ⟨index m.1 (.head _), nofun⟩) (by decide),
        fun _ _ _ u => ⟨index (fun x => by simp [Transcript.script, x] at u) (.tail _ (.head _)), fun l m => let ⟨x, v, y⟩ := near _ _ _ u
          (e ▸ k.1.2 x v l (y ▸ m) :).trans (congrFun o.errors l).symm⟩,
        fun q m => (at' (List.mem_map_of_mem (within.1 m.1)) start.1.1.1.2 other.1.1.2).imp_right (·.trans (o.listed q (within.1 m.1))),
        fun q m => (at' (List.mem_map_of_mem (within.2 m.1)) start.1.1.2 other.1.2).imp_right (·.trans (o.drawn q (within.2 m.1))), r.kinds, fun q m => (r.law q m).2,
        fun i m => by unfold Brought; rw [g₁]; exact own i m,
        plays.foreseen ⟨rfl, rfl, rfl⟩ few formed R solved shown (fun _ => id) r.future ⟨fun i m ⟨n, x, y⟩ => start.1.2 i (g₃.le m) n (g₁ ▸ x) y,
          fun n rows m => start.2 (List.mem_map_of_mem (f := (·.1)) (g₄.le m))⟩, plays, honest, ⟨rfl, ⟨rfl, rfl⟩, rfl⟩, fun h x y => ⟨x.2, fun w m id z u => by
          rw [← seen (other.2 _ _ _ u (.head _)), ← seen (other.2 _ _ _ u (.tail _ (.head _)))]; exact y w m id z u⟩,
        fun σ h c x => ⟨trivial, some _ h x.2, fun mine y => ⟨mine, by rwa [← c, Play.clean, cut_cut], fun _ m => if_pos m⟩⟩⟩
  have cut {τ w} (c : Ready P X Q wit τ w) : Ready P X Q wit (Q.cut τ) w := by unfold Ready Published Play.clean at c ⊢; rwa [cut_cut]
  refine ⟨T, fun x h y h' ⟨a, b, c⟩ ⟨a', b', c'⟩ same v m read l u i lt => ?_, S, fun τ => Classical.epsilon (Is τ), fun x h a b c => ?_⟩
  · obtain ⟨n, below, rfl⟩ := List.getElem_of_mem u
    have one {x : Scene} {h} (a : Q.Fits x) (b : Q.Follows T.say x h) (c : Ready P X Q wit x.τ h.leaves) : x.τ v.said[n].id [i] = @VouchedV.entry (S (Q.cut x.τ)) (v.at x.τ) n i := by simpa [Vouched.at, below] using (told x h a b c).2 c v m n (by simpa [Vouched.at]) i (by simpa [Vouched.at, below] using lt)
    obtain ⟨⟨-, -, o, -⟩, r⟩ := spec (cut c); obtain ⟨⟨-, -, o', -⟩, r'⟩ := spec (cut c')
    rw [one a b c, one a' b' c', vouched_entry (o.1.trans o'.1.symm) (r.trans (.trans ?_ r'.symm)) (o.2.2.2.2.trans o'.2.2.2.2.symm),
      Vouched.at, List.map_congr_left fun _ a => List.map_congr_left fun l b => congrArg _ (read l (List.mem_flatten_of_mem a b))]; · rfl
    exact congrArg Classical.epsilon (funext fun _ => propext (forall₂_congr fun q m => by simp only [Play.clean, cut_cut, update_apply, Play.cut, same _ (List.mem_map_of_mem m)]))
  let _ := S (Q.cut x.τ)
  obtain ⟨o, plays, is, -⟩ := key (cut c)
  exact ⟨o.imp_left (·.trans (by rw [Play.clean, cut_cut]; rfl)), plays, is, fun id v u => (((told x h a b c).1 id v u).says
    ((plays.numbered few).2 ⟨.nil, nofun, nofun, nofun⟩).1 (let ⟨_, _, _, _, e⟩ := is; e ▸ Tree.fix_firm ..)).2⟩
/-- From Rig.Ok. -/
theorem Rig.Ok.apart {R : Rig} (ok : R.Ok) {last c} (kept : ∀ w ∈ R.P.kept, w.id < 2 ^ 25 ∧ tops w.shape = [1, w.rows - 1])
    (old : ∀ q ∈ first, ∃ w ∈ R.P.kept, ∃ z ∈ R.P.start, q.1 ∈ R.P.start ∧ q.2 = .answers w.id z)
    (late : ∀ q ∈ last.delegated, ∀ i ∈ (last.ahead q.1).filterMap Step.told, i ∉ last.revealed) (empty : c.steps = #[] ∧ c.tosses = #[] ∧ c.checks = #[] ∧ c.revealed = [] ∧ c.record.vouched = []) :
    PathApart R.P last c first := by
  obtain ⟨_, _, left⟩ := ok.left
  have free i (m : i ∈ R.fin.shown) : i ∉ R.P.own := ok.play.2.1 ▸ (ok.tidied.shown i m).2
  refine ⟨fun i m n => free i (ok.shown n) m, fun id o M s i r m => free M ?_, fun k m => by
      rw [ok.play.2.2.1] at m; exact ok.play.2.1 ▸ of_decide_eq_true (List.mem_filter.1 m).2, kept,
    fun q m => ⟨fun shape n => ?_, old q m⟩, late, empty⟩
  · obtain ⟨a, b, e⟩ := List.append_of_mem m
    obtain ⟨_, _, _, -, -, -, k, g⟩ := ok.at e
    exact g.shown (k.shown (by cases k; assumption))
  · obtain ⟨_, -, _, -, u, -⟩ := old q m
    exact ((run_fixing ok.ran).2.2 _ (by rw [left]; exact List.mem_append_left _ n)).1 _ (.head _) (ok.tidy.shown _ (ok.play.1 ▸ u)).1
/-- The start of a run is such a setting. -/
theorem Rig.Begun.opened {R : Rig} {G data σ ρ D} (ok : R.Ok) (b : R.Begun G data σ ρ) (plain : X.Bound) (domain : dom ∈ X.shown)
    (law : P.data ⊆ Program.data D ∧ D.dataLaw X.files X.Fits ∈ R.cfg.book.laws) (fact : P.drawn = [] ∨ P.drawnFact X.kinds ∈ R.start.facts)
    (fixed : ∀ q ∈ P.shapes ++ P.drawn.map (fun q => (q.1, q.2.2.shape)) ++ P.near.toList.map fun x => (indexErrors, [x.2.n - 1, x.1 - 1]), q ∈ R.start.z.fixed ∧ q.1 ∈ R.P.start)
    (errors : ∀ x ∈ P.near, nilFact indexErrors (x.2.n - 1) (x.1 - 1) ∈ R.start.facts) (other : (∀ q ∈ P.data, q.1 ≠ indexErrors) ∧ ∀ q ∈ P.drawn, q.1 ≠ indexErrors) :
    Published P X R.P (R.scene σ ρ).τ ∧ ∀ i ∈ P.data.map (·.1), R.P.clean (R.scene σ ρ).τ i = σ i := by
  obtain ⟨layout, fits, a⟩ := Program.dataLaw_iff.1 ((b.one σ b.based.2).2 _ law.2 ⟨nofun, nofun⟩)
  obtain ⟨raw, c⟩ : ∃ raw : Raw, ∀ q ∈ P.drawn, σ q.1 = q.2.2.val (X.kinds.gen prime) (raw q.2.1) :=
    fact.elim (fun e => ⟨0, by simp [e]⟩) fun m => Program.drawnFact_iff.1 (b.facts _ m)
  have whole {q v} (m : q ∈ R.start.z.fixed ∧ q.1 ∈ R.P.start) (e : σ q.1 = v) (cut : clip q.2 v = v) (n : q.1 ≠ indexErrors) : R.P.clean (R.scene σ ρ).τ q.1 = v :=
    (clean_at m.2 n).trans ((Rig.scene_whole ok (ok.shown (List.mem_append_left _ m.2)) (ok.fixed m.1) (e ▸ cut)).trans e)
  simp only [List.forall_mem_append, Program.shapes, List.forall_mem_map, Option.mem_toList] at fixed
  have data q m := whole (fixed.1.1 q m) (a q (law.1 m)) (valueOf_cut ..) (other.1 q m)
  let S : Setting := ⟨{ G with gen := X.kinds.gen prime }, X.parameters, R.P.clean (R.scene σ ρ).τ, {i | i ∈ X.shown}, {q | q ∈ X.words}, plain.1, plain.2,
    ⟨domain, whole ⟨ok.points.1, ok.points.2.2.1 (.head _)⟩ b.based.1 (clip_clip ..) (by decide)⟩, raw, X.files, layout, X.future, P.indexShape.2⟩
  refine ⟨⟨⟨S, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fits,
    fun q m => whole (fixed.1.2 q m) (c q m) (clip_clip ..) (other.2 q m), data, update_self indexErrors 0 (R.P.cut (R.scene σ ρ).τ), rfl⟩, fun x m l u => ?_⟩, List.forall_mem_map.2 fun q m => (data q m).trans (a q (law.1 m)).symm⟩
  have k := fixed.2 x m
  refine (congrFun (cut_at k.2) l).trans ((Rig.scene_in ok (ok.shown (List.mem_append_left _ k.2)) (ok.fixed k.1) u).trans ?_)
  obtain ⟨e, he, rfl, -⟩ := In.exists_env (vs := [⟨x.2.n - 1, 0⟩, ⟨x.1 - 1, 1⟩]) (by simp) u ok_zero
  simpa using RulesKit.holds_zero.1 ((b.facts _ (errors x m) σ 0 0 (fun _ _ => rfl) nofun ⟨nofun, nofun⟩).1 _ (.head _)) e he
end Direct
end Readable
