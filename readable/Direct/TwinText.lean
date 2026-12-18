-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's twin is in form and sound. -/
import Direct.TidyKey
import Direct.TwinSound
import Direct.TwinValid
noncomputable section
namespace Readable.Twinned
open KL List Direct
/-- The programs are those of the texts on the weights' frame. -/
structure Expanded (t : Twinned) (K : Key) (f : Frame) (c : String → Choices) : Prop where
  framed : K.weights = f.committed K.weights.commit K.weights.link
  batch : (twinText f t.symbols).expand (c "twin") = .ok t.batch
  root : (linkText { f with n := t.symbols }).expand (c "root") = .ok t.root ∧ (linkText { f with n := t.symbols }).expand (c "root-link") = .ok t.link
variable {t : Twinned} {K : Key} {N H A L f c}
theorem expanded {x T n J} (texts : x.texts = .ok T) (framed : K.weights = T.modelFrame.committed K.weights.commit K.weights.link) (e : twinKey x K.weights n c = .ok J) (a b d g) :
    let t : Twinned := ⟨n, J.safeguard.commit, J.safeguard.link, J.batch, a, b, d, g⟩; t.Expanded K T.modelFrame c ∧ t.key K = { J with kinds := listedKinds } := by
  obtain ⟨_, u, e⟩ := except_ok e; cases texts.symm.trans u
  obtain ⟨_, u, e⟩ := except_ok e; obtain ⟨_, v, e⟩ := except_ok e; obtain ⟨_, w, ⟨⟩⟩ := except_ok e
  exact ⟨⟨framed, u, v, w⟩, rfl⟩
variable (e : t.Expanded K f c) (w : K.weights.Tidy)
include e w
theorem Expanded.formed : t.Plain K ∧ (t.key K).Tidy ∧ ∀ P ∈ [t.batch, t.root, t.link], P.Kept := by
  obtain ⟨a, b, d⟩ := twin_tidy (K := t.key K) w e.framed rfl e.batch e.root.1 e.root.2
  have u := (b _ (.head _)).2; have v := (b _ (.tail _ (.head _))).2
  exact ⟨⟨⟨v.1, u.1, u.2.1⟩, ⟨v.2.2, u.2.2, congrArg (·.spare) e.framed⟩, d⟩, a, fun P m => (b P m).1⟩
theorem Expanded.sound (sized : K.weights.Sized) (coded : K.Coded) : t.Sound K N A := by
  obtain ⟨p, tidy, -⟩ := e.formed w; obtain ⟨-, -, a, b, -⟩ := sized
  have g := committed_tidy (C := (t.key K).safeguard) (link_twinned _) (link_twinned _) rfl e.root.1 e.root.2 ⟨rfl, congrArg (fun C : Committed => C.rows + C.spare) e.framed⟩
  obtain ⟨W, _⟩ := K; obtain ⟨_, _, _, _, _, _, _, commit, link⟩ := W; cases e.framed
  refine ⟨fun l => ((link_proves (f := { f with n := t.symbols }) (Nat.pos_of_mul_pos_right b)).mono fun _ _ _ => trivial).enforces (R := fun _ => l = false → True) (g := true) tidy ?_ ⟨rfl, rfl, rfl, rfl, rfl, a⟩,
    (twinText f t.symbols).parameters, (twinText f t.symbols).future (c "twin"), listedKinds ++ t.batch.kinds, ⟨rfl, rfl⟩, fun G s D σ ρ y => ?_⟩
  · cases l; exacts [⟨⟨true, _, e.root.1, fun _ _ => .inl rfl⟩, g.2.2.2.1, nofun⟩, ⟨⟨true, _, e.root.2, fun _ _ => .inl rfl⟩, g.2.2.2.2.1, nofun⟩]
  obtain ⟨⟨u, v⟩, -⟩ := Key.batch_begun (K := t.key _) s (tidy.apart (p.coded coded)).2
  obtain ⟨same, future, shown, words, -⟩ := s.given
  refine (twin_enforces (C := (f.committed commit link).code) b.ne' (fun _ _ => by simp [Code.decoded, Code.tested, Code.johnson, Committed.code, codeOf, Frame.committed, add_comm]) same e.batch
    (by constructor <;> first | rfl | exact Subset.refl _) tidy.batch.1 (by simp only [Key.start, key, p.index]; exact (by decide : ∀ i ∈ [0, 2, 3, 9, 10], ¬Numbered i)) future (Key.generates s rfl) s.rows
    ⟨words ▸ .head _, by simp [shown, Key.batchGiven, givenAns, givenZ]⟩ ⟨words ▸ .tail _ (.head _), by simp [shown, Key.batchGiven, guardAns, guardZ]⟩ u.outside v.outside D σ ρ y).carry
    fun _ _ _ _ k m => (k m).imp fun _ => .imp_left fun k => ⟨?_, fun i x r z => ?_⟩
  · rw [s.ground] at k; exact forall_mem_cons.2 ⟨fun r z => (zero_add r).symm ▸ (k r z).1, forall_mem_singleton.2 fun r z => (zero_add r).symm ▸ (k r z).2.1⟩
  · have : In [i, r] [f.length + f.randomness - f.randomness - 1, f.cards * f.rows.sum + 0 - 1] := In.pair (by dsimp only at x; omega) (by dsimp only at z; omega)
    erw [u.secret, v.secret, clip_in _ this, clip_in _ this]; exact (k r z).2.2 i x
/-- **The text's twin passes**, beside a key that does, within the budgets. -/
theorem Expanded.passes (r : K.Runs N H A) (k : K.Tidy) (certified : ∀ G : Ground prime, G.gen = listedKinds.gen _ → Certified G A.certs) (coded : K.Coded) (formless : ∀ R ∈ (A.once false).laws, .format ∉ R.gives.debts) {H'} (b : K.Budgeted H')
    (small : (t.key K).small) (root : (t.key K).safeguard.Sized ∧ (t.key K).safeguard.Rare) (l : t.Laid K N L) :
    t.Passes K N H A L ∧ (t.key K).Budgeted (picks H) ∧ (t.key K).Sees (t.labels N) := by
  obtain ⟨p, tidy, kept⟩ := e.formed w
  have b' : (t.key K).Budgeted (picks H) := ⟨small, Bool.forall_bool.2 ⟨b.once false, root.1, root.2, fun l => ⟨(kept _ (by cases l <;> simp [Key.side, Committed.program, key])).1, _, (tidy.each true l).1⟩⟩,
    ⟨(kept _ (.head _)).1, _, tidy.batch.1⟩, fun _ => rfl⟩
  exact ⟨p.passes tidy coded r k certified formless (e.sound w (r.sized.1 false) coded) b' l, b', p.sees tidy coded⟩
end Readable.Twinned
