-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The files of emit hold the programs of the closed key. -/
import Direct.ScopedPapers
import Emit.Room
namespace Readable
open KL KL.Klv KL.Entry Emit
theorem except_bind {α β} {x : Except String α} {f : α → Except String β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by cases x; exacts [(nomatch h), ⟨_, rfl, h⟩]
theorem key_passes {x K passes} (h : key x = .ok K) (yes : [K.batch, K.weights.commit, K.weights.link, K.safeguard.commit, K.safeguard.link].all passes) : key x passes = .ok K := by
  unfold key at h ⊢
  obtain ⟨_, t, h⟩ := except_bind h; obtain ⟨_, a, h⟩ := except_bind h; obtain ⟨_, b, h⟩ := except_bind h; obtain ⟨_, c, h⟩ := except_bind h; obtain ⟨_, d, h⟩ := except_bind h; obtain ⟨_, e, ⟨⟩⟩ := except_bind h
  simp only [List.all_cons, Bool.and_eq_true] at yes
  simp only [t, bind, Except.bind, Text.expandChecked_passes a yes.1, Text.expandChecked_passes b yes.2.1, Text.expandChecked_passes c yes.2.2.1, Text.expandChecked_passes d yes.2.2.2.1, Text.expandChecked_passes e yes.2.2.2.2.1]; rfl
theorem read_picks {cfg shown checks} {P : Program} {h h' : Hidden} (e : h.watch = h'.watch) : Ahead.read cfg (P.moves h) shown checks = .read cfg (P.moves h') shown checks := by
  have a l : ∀ ms now seen acc, sighted (ms ++ pickMoves l) now seen acc = sighted ms now seen acc := fun ms => by
    induction ms with
    | nil => induction l with | nil => exact fun _ _ _ => rfl | cons _ _ ih => exact ih
    | cons m _ ih => intros; simp only [List.cons_append, sighted, ih]
  have b l ms : priced cfg.p (ms ++ pickMoves l) = priced cfg.p ms := by simp [priced, pickMoves]
  have c l ts : movesFrom h l ts = movesFrom h' l ts := by fun_induction movesFrom h l ts <;> simp only [movesFrom, *]
  simp only [Ahead.read, Program.moves, a, b, c]
/-- What the proof picks isn't kept. -/
theorem Key.kept_picks {K : Key} {N H} (none : H.batch.watch = fun _ => []) : K.kept N H = K.kept N {} := by
  have a g l cfg shown checks : Ahead.read cfg (K.onceSteps H g l) shown checks = .read cfg (K.onceSteps {} g l) shown checks := read_picks rfl
  simp only [kept, ready, a, read_picks (h' := {}) none]
namespace Room
variable {r : Room} {files files' : ℕ → ByteArray}
attribute [local irreducible] Readable.key Hash.blake batchFile twinFile twin Key.hashed
theorem checked_ok {K} (h : r.checked files = .ok K) : r.key files = .ok K := by
  obtain ⟨_, a, h⟩ := except_bind h; split at h <;> cases h
  exact congrArg _ (key_passes a (List.all_eq_true.2 fun P m => (Bool.and_eq_true_iff.1 (List.all_eq_true.1 ‹_› P m)).2))
theorem emitted_all {build twinBuild a b} (h : r.emitted files build twinBuild = .ok (a, b)) : ∃ K, r.key files = .ok K ∧
    (let N := r.labels files K; batchFile build (K.kept N {}) r.setup r.text = some a ∧ K.hashed N) ∧
    ∀ t ∈ b, ∃ R ∈ r.root, ∃ J, r.twin R K = .ok J ∧ let N := r.twinLabels files R K J; twinFile twinBuild (J.kept N {}) r.setup = some t ∧ J.hashed N := by
  have back {o : Option ByteArray} {p e x} (h : (o.filter fun _ => p).elim (throw e) pure = Except.ok (ε := String) x) : o = some x ∧ p := by
    cases o <;> cases p <;> cases h; exact ⟨rfl, rfl⟩
  obtain ⟨K, c, h⟩ := except_bind h; obtain ⟨_, u, h⟩ := except_bind h
  split at h; swap; · cases h; exact ⟨K, checked_ok c, back u, nofun⟩
  obtain ⟨K', v, h⟩ := except_bind h; dsimp only at h; split at h; swap; · cases h
  obtain ⟨_, w, ⟨⟩⟩ := except_bind h
  exact ⟨K, checked_ok c, back u, fun _ e => by cases e; exact ⟨_, ‹_›, K', v, back w⟩⟩
theorem emitted_ok {build twinBuild a b} (h : r.emitted files build twinBuild = .ok (a, b)) : ∃ K, r.key files = .ok K ∧
    batchFile build (K.kept (r.labels files K) {}) r.setup r.text = some a ∧
    ∀ t ∈ b, ∃ R ∈ r.root, ∃ K', r.twin R K = .ok K' ∧ twinFile twinBuild (K'.kept (r.twinLabels files R K K') {}) r.setup = some t :=
  let ⟨K, k, u, v⟩ := emitted_all h; ⟨K, k, u.1, fun t m => let ⟨R, x, J, y, z⟩ := v t m; ⟨R, x, J, y, z.1⟩⟩
theorem checked_lists {K} (e : r.checked files = .ok K) : [K.batch, K.weights.commit, K.safeguard.commit].all r.lists := by
  obtain ⟨_, -, h⟩ := except_bind e; split at h <;> cases h
  have b (P : Program) : r.lists P.blinded = r.lists P := by simp only [lists, Program.oneFile, Program.blinded]; cases P.circuit <;> rfl
  rename_i y; simp only [List.all_cons, Bool.and_eq_true] at y ⊢; unfold shown; split
  exacts [⟨(b _).trans y.1.1, (b _).trans y.2.1.1, y.2.2.2.1.1, rfl⟩, ⟨y.1.1, y.2.1.1, y.2.2.2.1.1, rfl⟩]
variable (r files files') in
/-- The files that have the key's numbers are the same. -/
def Agree : Prop := ∀ d ∈ r.circuits ++ (r.safeguard :: r.circuits ++ r.root.toList.map (·.number)).map (10000 + ·),
  files d = files' d
variable (same : r.Agree files files')
include same
theorem kept_congr {K : Key} {N N' : Labels} (h : [K.batch, K.weights.commit, K.safeguard.commit].all r.lists) (e : N.files = files) (e' : N' = { N with files := files' }) : K.kept N {} = K.kept N' {} := by
  have a P (m : P ∈ [K.batch, K.weights.commit, K.safeguard.commit]) : P.listed files = P.listed files' := List.filterMap_congr fun ⟨_, _, q⟩ u => by
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 h P m)
    cases q <;> try rfl
    obtain ⟨c, v, e⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 x _ u); rw [v] at y
    simp only [← of_decide_eq_true e, same _ (List.mem_append_left _ (of_decide_eq_true y))]
  have b g : (K.side g).commit.listed files = (K.side g).commit.listed files' := a _ (by cases g <;> simp [Key.side])
  simp only [Key.kept, Key.ready, Key.slim, Key.papersBy, Committed.half, e, e', a _ (.head _), b]
theorem checked_congr : r.checked files = r.checked files' := by
  have a P : (r.lists P && P.compiles files) = (r.lists P && P.compiles files') := by
    cases e : r.lists P; · rw [Bool.false_and, Bool.false_and]
    have := (Bool.and_eq_true_iff.1 e).2; unfold Program.compiles; revert this; cases P.circuit; · exact fun _ => by rw [Option.all_none, Option.all_none]
    intro y; have := same _ (List.mem_append_left _ (of_decide_eq_true y)); simp only [Option.all_some, this]
  simp only [checked, a]
variable {K J : Key} (h : [K.batch, K.weights.commit, K.safeguard.commit].all r.lists)
include h
theorem unlabelled_congr : K.unlabelled files = K.unlabelled files' ∧ ∀ g, (K.side g).alone.unlabelled files = (K.side g).alone.unlabelled files' :=
  ⟨funext fun _ => kept_congr same h rfl rfl, fun g => funext fun _ => kept_congr same (by cases g <;> simp_all [Committed.alone, Key.side, lists, Program.oneFile]) rfl rfl⟩
theorem labels_files : r.labels files' K = { r.labels files K with files := files' } := by
  have u := unlabelled_congr same h; have a := u.2 false; have b := u.2 true
  simp only [Agree, circuits, List.map_cons, List.cons_append, List.nil_append, List.forall_mem_cons, Key.side, cond] at same a b
  simp only [labels, proofNamed, indexNamed, freePart, Key.digest, u.1, a, b, same]
theorem twinLabels_files {R} (m : R ∈ r.root) (k : [J.batch, J.weights.commit, J.safeguard.commit].all r.lists) :
    r.twinLabels files' R K J = { r.twinLabels files R K J with files := files' } := by
  have u := unlabelled_congr same k; have := same (10000 + R.number) (by simp [Option.mem_def.1 m])
  simp only [twinLabels, labels_files same h, proofNamed, freePart, Key.digest, u.1, show J.safeguard.alone.unlabelled files = _ from u.2 true, this]; rfl
theorem hashed_congr {N : Labels} (e : N.files = files) : K.hashed { N with files := files' } = K.hashed N := by
  unfold Key.hashed; exact decide_eq_decide.2 (by simp only [Key.readsBack, decide_eq_true_eq, e, unlabelled_congr same h])
omit h
/-- **A key reads only the files that have its numbers.** -/
theorem emitted_congr : r.emitted files = r.emitted files' := by
  have bind {α β} {x : Except String α} {f g : α → Except String β} (h : ∀ a, x = .ok a → f a = g a) : x >>= f = x >>= g := by cases x; exacts [rfl, h _ rfl]
  funext build twinBuild; unfold emitted; rw [checked_congr same]
  refine bind fun K e => ?_
  have l := checked_lists e; dsimp only
  rw [kept_congr same l (N := r.labels files K) rfl (labels_files same l), ← hashed_congr same l (N := r.labels files K) rfl, ← labels_files same l]
  refine bind fun _ _ => ?_
  split; swap; · rfl
  exact bind fun J _ => ite_congr rfl (fun u => by
    have := twinLabels_files same l ‹_› u
    rw [kept_congr same u (N := r.twinLabels files _ K J) rfl this, ← hashed_congr same u (N := r.twinLabels files _ K J) rfl, ← this]) fun _ => bind nofun
end Room
end Readable
