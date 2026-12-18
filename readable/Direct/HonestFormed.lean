-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The form that a finished program owes the prover. -/
import Direct.HonestScene
namespace Readable.Direct
open KL Function

/-- The shape of an oracle's answers. -/
def answerShape (f rows : ℕ) (v : Veil) : List ℕ := if width f = 16 then [v.points - 1, rows - 1] else [(if rows = 16 then 7 else v.points * rows) - 1, 1]
/-- What follows from the run of the moves. -/
structure Play.Scoped (P : Play) : Prop where
  once : ∀ m ∈ P.moves, ∀ m' ∈ P.moves, ∀ id ∈ m.news, id ∈ m'.news → m = m'
  fresh : ∀ w ∈ P.kept, ∀ n rows, .commit w.id n rows ∉ P.moves
  defined : ∀ a id ps body b, P.moves = a ++ .define id ps body :: b → ids body ⊆ P.start ++ a.flatMap showsOf
  ghosts : ∀ a id g b, P.moves = a ++ .ghost (.is id g) :: b → g.ids ⊆ P.start ++ a.flatMap showsOf
/-- What is tested on covers and sizes. -/
structure Play.Sized (P : Play) : Prop where
  apart : (P.covers.map (·.1)).Nodup
  covers : ∀ q ∈ P.covers, q.1 < 2 ^ 34 ∧ match q.2 with
    | .masked => ∃ s, .send q.1 s ∈ P.moves ∧ volume s ≤ 2 ^ 64 ∧ (width q.1 ≠ 16 → s = [s.headD 0, 1])
    | .bare | .solved => ∃ s, .send q.1 s ∈ P.moves
    | .answers f _ => f ∈ P.kept.map (·.id) ∨ ∃ s, .send q.1 s ∈ P.moves
    | .oracle v => ∃ n rows, .commit q.1 n rows ∈ P.moves ∧ v.tails ≤ v.length ∧ 0 < v.length ∧ v.tails * rows ≤ 2 ^ 64 ∧
        (width q.1 ≠ 16 → v.uniform.2 = 0)
    | .late z => (∃ n < 2 ^ 21, .send q.1 (n :: if width q.1 ≠ 16 then [1] else []) ∈ P.moves) ∧
        ∀ a s b, P.moves = a ++ .send q.1 s :: b → z ∈ dom :: a.flatMap showsOf
  sends : ∀ a id s b, P.moves = a ++ .send id s :: b → ∃ c, (id, c) ∈ P.covers ∧ ∀ f z, c = .answers f z →
    z ∈ P.start ++ a.flatMap showsOf ∧ ∀ v n rows, (f, .oracle v) ∈ P.covers → .commit f n rows ∈ P.moves →
      width id = width f ∧ s = answerShape f rows v
structure Play.Formed (P : Play) : Prop extends P.Scoped, P.Sized where
  domain : dom ∈ P.start
  kept : (P.kept.map (·.id)).Nodup ∧ ∀ w ∈ P.kept, w.id < 2 ^ 34 ∧ w.ok ∧ w.tails * w.rows ≤ 2 ^ 64 ∧
    ∀ h h' : Hid, h.leaves = h'.leaves → w.load h = w.load h'

theorem run_apart {cfg} : ∀ {ms z y}, run cfg ms z = some y → z.ids.Nodup → (ms.flatMap (·.news) ++ z.ids).Nodup ∧ ∀ i ∈ z.ids, i ∈ y.shown → i ∈ z.shown
  | [], _, _, e, a => Option.some.inj e ▸ ⟨a, fun _ _ => id⟩
  | m :: ms, z, y, e, a => by
    obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e
    replace s := step_cases s
    obtain ⟨u, v⟩ := run_apart e (s.news.1 ▸ List.nodup_append.2 ⟨s.news.2.1, a, fun i m j n e => s.news.2.2 i m (e ▸ n)⟩)
    rw [s.news.1, ← List.append_assoc] at u
    exact ⟨(List.perm_append_comm.append_right _).nodup_iff.1 u, fun i n k => s.shown_old i n (v i (s.ids n) k)⟩
theorem run_shown {cfg} : ∀ {ms z y}, run cfg ms z = some y → z.ids.Nodup → z.shown ⊆ z.ids →
    y.ids.Nodup ∧ y.shown ⊆ y.ids ∧ y.shown ⊆ z.shown ++ ms.flatMap showsOf
  | [], _, _, e, a, b => Option.some.inj e ▸ ⟨a, b, by simp⟩
  | m :: ms, z, y, e, a, b => by
    obtain ⟨x, s, e⟩ := Option.bind_eq_some_iff.1 e
    replace s := step_cases s
    have one : ∀ i ∈ x.shown, i ∈ z.shown ∨ i ∈ showsOf m ∧ i ∈ m.news := fun i n => by
      cases s <;> try exact .inl n
      case draw => exact (List.mem_append.1 n).symm.imp_right fun n => ⟨n, n⟩
      case send | query => exact (List.mem_cons.1 n).symm.imp_right (by rintro rfl; exact ⟨.head _, .head _⟩)
      all_goals dsimp only at n; split at n; swap; · exact .inl n
      · exact (List.mem_cons.1 n).symm.imp_right (by rintro rfl; exact ⟨.head _, .head _⟩)
      · have hq := ‹ghostLeaf _ = _›
        rename_i told; revert told hq n; cases ‹Fact› <;> intro told n hq <;> try cases told
        cases hq; exact (List.mem_cons.1 n).symm.imp_right (by rintro rfl; exact ⟨.head _, .head _⟩)
    refine (run_shown e (s.news.1 ▸ List.nodup_append.2 ⟨s.news.2.1, a, fun i m j n e => s.news.2.2 i m (e ▸ n)⟩) fun i n =>
      (one i n).elim (s.ids <| b ·) fun n => s.news.1 ▸ List.mem_append_left _ n.2).imp_right (.imp_right fun k i n => ?_)
    have := k n; have := one i; simp only [List.flatMap_cons, List.mem_append] at *; tauto
/-- **From the run**, if all definitions are shown. -/
theorem Play.scoped_of_run {P : Play} {cfg z y} (e : run cfg P.moves z = some y) (apart : z.ids.Nodup) (old : z.shown ⊆ z.ids) (start : P.start = z.shown)
    (kept : ∀ w ∈ P.kept, w.id ∈ z.ids) (shown : ∀ m ∈ P.moves, showsOf m ⊆ y.shown) : P.Scoped := by
  obtain ⟨news, -, off⟩ := List.nodup_append.1 (run_apart e apart).1
  have at' {a : List Move} {m b} (u : P.moves = a ++ m :: b) : ∃ x x', Steps cfg x m x' ∧ x.shown ⊆ x.ids ∧ x.shown ⊆ P.start ++ a.flatMap showsOf ∧
      ∀ i ∈ showsOf m, i ∈ x'.ids → i ∈ x'.shown := by
    have m' := shown m (u ▸ List.mem_append_right _ (.head _))
    rw [u, run, List.foldlM_append] at e
    obtain ⟨x, r, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨x', s, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨k₁, k₂, k₃⟩ := run_shown r apart old
    exact ⟨x, x', step_cases s, k₂, start ▸ k₃, fun i n v => (run_apart e (run_shown (cfg := cfg) (ms := [m]) (by simp [run, s]) k₁ k₂).1).2 i v (m' n)⟩
  refine ⟨fun m a m' b i u v => ?_, fun w a n rows m => off _ (List.mem_flatMap.2 ⟨_, m, .head _⟩) _ (kept w a) rfl, fun a id ps body b u => ?_, fun a id g b u => ?_⟩
  · by_contra ne
    have : Std.Symm (List.Disjoint on Move.news) := ⟨fun _ _ => List.Disjoint.symm⟩
    exact (List.nodup_flatMap.1 news).2.forall a b ne u v
  all_goals obtain ⟨x, x', s, k₁, k₂, k₃⟩ := at' u; cases s
  · have := k₃ id (.head _) (.head _); dsimp only at this; split at this
    exacts [fun _ n => k₂ (‹ids body ⊆ _› n), absurd (k₁ this) ‹_›]
  · rename_i new _ hq; cases hq
    have := k₃ id (.head _) (.head _); dsimp only at this; split at this; swap; · exact absurd (k₁ this) new
    rename_i told
    exact fun _ n => k₂ (of_decide_eq_true (Option.isSome_ite.1 told).2.2 n)

end Readable.Direct
