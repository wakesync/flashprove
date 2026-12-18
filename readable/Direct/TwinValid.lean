-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A twin in form, with sound programs, passes the checks of KL. -/
import Direct.TwinPapers
import Direct.ScopedPapers
import Direct.Starts
import Direct.Counted
noncomputable section
namespace Readable.Twinned
open KL KL.Klv KL.Bond List Direct Key
variable (t : Twinned) (K : Key) (N : Labels) (H : Hiding) (A : Asides) (L : Bridge.Setup)
/-- **What the pages prove**: the root's programs tie its copy, and the twin shows that both copies hold the same matrix. -/
structure Sound : Prop where
  root : ∀ l, let J := t.key K; let N' := t.labels N; let P := J.safeguard.program l; let T := (J.thin N' (t.asides K N A)).pair.side true; ∃ x future, (x.owns = 0 ∧ x.Plain) ∧
    ∀ [S : Setting] G, P.Begun (J.onceGiven N' x future true l) (T.cfg false) (T.start false) G → P.Enforces [P.result.1, P.result.2, copyRows] fun out _ => J.safeguard.Ties (S.start wts) out[0]! out[1]! out[2]! ∧ (l = false → True)
  twin : let J := t.key K; let N' := t.labels N; let T := (J.thin N' (t.asides K N A)).pair; ∃ x future kinds, (x.owns = 9 ∧ x.Plain) ∧
    ∀ [S : Setting] G, t.batch.Begun { J.batchGiven N' x future ⊤ with kinds } T.config T.begin G → t.batch.Enforces [] fun _ _ =>
      (∀ O ∈ [T.word, T.other], (Debt.good O 0 O.rows).Holds G S.start) ∧ ∀ c < K.weights.columns, ∀ r < K.weights.rows, S.start wts [c, r] = S.start guardWts [c, r]
variable {t K N H A L} (p : t.Plain K) (f : (t.key K).Tidy) (c : K.Coded)
include p
theorem Plain.starts {x future kinds} (a : x.owns = 9) : let J := t.key K; let T := (J.thin (t.labels N) (t.asides K N A)).pair
    t.batch.Starts t.batch { J.batchGiven (t.labels N) x future ⊤ with kinds } T.config T.begin ∧ (∀ i, i ∈ T.config.own ↔ ∃ n ≤ x.owns, i = ownNumber n) ∧
    ∀ i ∈ [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5], i ∈ T.begin.ids ∧ i ∉ T.config.own := by
  intro J T
  obtain ⟨-, ids, -, own⟩ := batch_ids (K := J) (N := t.labels N) (A := t.asides K N A)
  have own' : T.config.own = (range 10).map ownNumber := own.trans (congrArg _ p.own.1)
  have owns i : i ∈ T.config.own ↔ ∃ n ≤ x.owns, i = ownNumber n := by simp only [own', a, mem_map, mem_range, Nat.lt_succ_iff, eq_comm]
  have low i (m : i ∈ [8, 9, 10, 11, 12, 0, 1, 2, 3, 4, 5]) : i ∈ T.begin.ids ∧ i ∉ T.config.own := ⟨mem_of_mem_take (i := 11) m, by rw [own']; clear * - m; revert i; decide⟩
  refine ⟨⟨⟨rfl, ⟨rfl, rfl⟩, rfl, .head _⟩, fun n k => ?_, fun i m => (low i ?_).imp_right fun k n u e => k ((owns i).2 ⟨n, u, e⟩), ⟨Subset.refl _, .head _⟩, .inl p.data.2.2⟩, owns, low⟩
  · rw [ids]; exact (mem_cons.1 (own ▸ (owns _).2 ⟨n, k, rfl⟩ :)).elim (fun e => by simp [e, KL.mask]) (mem_append_right _)
  · simp only [batchGiven, J, key, p.data, p.index] at m; change i ∈ [0, 2, 3, 9, 10, 1, 8] at m; clear * - m; revert i; decide
include c
theorem Plain.coded : (t.key K).Coded := by
  rintro _ (_ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩); exacts [c _ (.head _), by simp [Program.near, key, p.index], by simp [Program.near, key, p.index]]
include f
theorem Plain.sees : (t.key K).Sees (t.labels N) := f.sees (p.coded c) ⟨p.index.2.2, one_ne_zero, fun _ => rfl, nofun⟩
theorem Plain.runs (r : K.Runs N H A) (s : t.Sound K N A) (sized : (K.weights.code t.symbols).johnson) : let J := t.key K; let N' := t.labels N; let R := J.ready N' (picks H)
    (J.slim N').pair.counted (fun g l => pick ((if g then R.guard else R.model) l)) (pick R.batch) (1 / 2 ^ 128) perCheck → J.Runs N' (picks H) (t.asides K N A) := by
  intro J N' R count
  let B := t.asides K N A; let T := (J.thin N' B).pair; have c := p.coded c; have apart := f.apart (N := N') c
  have size : J.safeguard.Sized := ⟨sized, sized, (r.sized.1 false).2.2⟩
  obtain ⟨-, ids, -⟩ := batch_ids (K := J) (N := N') (A := B)
  have once l := (f.once (N := N') (H := picks H) (A := B) c true l size (nil_sublist _) nofun).1
  have batch := (f.batched (N := N') (H := picks H) (A := B) (fun _ => rfl) (nil_sublist _) (by rw [ids]; show [wts, guardWts] ⊆ _; simp [wts, guardWts])).1
  refine ⟨⟨Bool.forall_bool.2 ⟨r.doors.1 false, rfl⟩, rfl⟩, ⟨Bool.forall_bool.2 ⟨r.form.1 false, once⟩, batch⟩, ⟨Bool.forall_bool.2 ⟨r.sound.1 false, fun l => ?_⟩, ?_⟩, apart,
    ⟨Bool.forall_bool.2 ⟨r.nameless.1 false, rfl⟩, rfl⟩, ⟨Bool.forall_bool.2 ⟨r.sized.1 false, size⟩, Nat.one_lt_two_pow nofun⟩, ?_, count⟩
  · obtain ⟨x, future, a, b⟩ := s.root l; obtain ⟨u, -, -, v, -⟩ := f.each true l; have k := f.safeguard.link
    exact onceSound (R := ⊤) (once_bound a.2.share) (once_starts (apart.1 true) a.1 v (by cases l; exacts [Subset.refl _, fun _ m => nomatch (k.1 ▸ m : _ ∈ [])]) (fun i => by cases l; exacts [(nomatch i.symm.trans (congrArg _ p.index.1)), nomatch i.symm.trans (congrArg _ k.2)]) (.head _))
      (u.opens (u.off (f.once_begins (N := N') (A := B) c true l).1)) u.bare (once l) size rfl rfl (fun _ _ _ => ⟨nofun, nofun⟩) b
  swap; · rw [Pair.indexed, show T.index = {} from p.unindexed (H := H)]; exact decide_eq_true ⟨rfl, .nil, nofun, nofun, nofun, ⟨nofun, nofun⟩, size.2.2.2.1, nofun⟩
  obtain ⟨x, future, kinds, a, b⟩ := s.twin; have u := f.batch.1; obtain ⟨start, owns, low⟩ := p.starts (N := N) (A := A) (future := future) (kinds := kinds) a.1
  refine batchSound (by exact batch_bound (N := N) (parameters := x) (future := future) (Fits := ⊤) a.2.share) start (u.opens (u.off (f.batch_begins (N := N') (A := B)).1)) u.bare batch (fun _ => rfl) rfl fun {S} G clients g _ => ⟨_, _, b G g, fun σ ρ same k => ⟨0, fun mine _ y => ?_⟩⟩
  obtain ⟨_, ⟨good, e⟩, -⟩ := k ⟨_, Program.passing (fun i h => by rw [owns] at h; rw [Brought, g.given.1]; exact h) y⟩
  refine ((J.batchGoal N' B).congr fun i h => have := low i ((by decide : [5, 12, 1, 2, 3, 8, 9, 10] ⊆ _) h); (if_neg this.2).trans (same i this.1)).2
    ⟨forall_mem_singleton.2 fun z v _ _ => ?_, forall_mem_cons.2 ⟨good _ (.head _), forall_mem_singleton.2 (good _ (.tail _ (.head _)))⟩⟩
  obtain ⟨-, -, a, b, -⟩ := size; have z := p.index.2.2
  simpa [stated, cube, sumT, Term.val, sumOver, prodF, Head.val, add_neg_eq_zero, var, Aff.val] using e _ ((v ⟨_, 0⟩).trans_lt (by dsimp only [J, key] at *; omega)) _ ((v ⟨_, 1⟩).trans_lt (by dsimp only [J, key] at *; omega))
/-- **A twin beside a key that passes.** -/
theorem Plain.passes (r : K.Runs N H A) (k : K.Tidy) (certified : ∀ G : Ground prime, G.gen = listedKinds.gen _ → Certified G A.certs) (formless : ∀ R ∈ (A.once false).laws, .format ∉ R.gives.debts) (s : t.Sound K N A) (b : (t.key K).Budgeted (picks H)) (l : t.Laid K N L) : t.Passes K N H A L :=
  ⟨p, l, p.runs f c r s (b.once true).1.1 ((congrArg₂ (Pair.counted _ · · _ _) (funext₃ fun g l b => by cases g <;> cases b <;> rfl) (funext fun b => by cases b <;> rfl)).trans b.counted), certified, k.undrawn, (b.numbers (N := t.labels N) (A := t.asides K N A) ⟨Bool.forall_bool.2 ⟨r.doors.1 false, rfl⟩, rfl⟩).1, formless⟩
end Readable.Twinned
