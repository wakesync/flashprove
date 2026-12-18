-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The index, the delegation point and the end of a run. -/
import Gauge.Advice.Steps
import Protocol.Batch
namespace Readable.Advised
open KL
variable [Setting] {ω : World} {s : Transcript} {e : State}
@[denA] theorem den_drawn {A : Matrix} {name kind shape bound} : den ω (A.drawn name kind shape bound) (V.new ⟨shape, 0, false⟩) := acts fun ω _ _ _ _ _ _ _ m u v => by
  obtain ⟨r, rfl, rfl⟩ := new_ok u; ranA [Matrix.drawn] at v; obtain ⟨-, -, rfl, rfl⟩ := v
  exact ⟨_, le_rfl, den_held (m.next r), { m.named with clean := { m.clean with } }⟩
instance : Plain KL.Run.MatKind := {}
def V.sealIndex (n : ℕ) (a : ArrV) : V (WordV × LeafV) := V.test (a.grade = 0) (pure (⟨n, a.shape[1]!⟩, ⟨[2, a.shape[1]!], 0, false⟩))
@[denA] theorem den_sealIndex {n kinds a b} (h : den ω a b) : den ω (sealIndex n kinds a) (V.sealIndex n b) := den_test fun k => acts fun ω _ _ _ _ _ _ _ m u v => by
  cases u; have c := held_overPrime (kept (body_among h (k ▸ .refl) rfl)); rw [← h.1]; rw [← m.plain.2.2.2] at c
  obtain ⟨_ | ⟨_, _ | ⟨_, _ | _⟩⟩, a⟩ := a <;> try (cases v; done)
  obtain ⟨_, _, ⟨⟩, w⟩ := ok_bind.1 v; obtain ⟨_, _, r, ⟨⟩⟩ := ok_bind.1 w; obtain ⟨-, -, rfl⟩ := ok_require.1 r
  exact ⟨ω, le_rfl, ⟨⟨rfl, rfl⟩, den_start⟩, { m with clean := { m.clean with steps := by simp, defined := by simp, index := forall_push m.clean.steps c } }⟩
theorem den_index {n length width all v} (h : den ω (layIndex length width all) v) : den ω (defineIndex n length width all) (v >>= V.sealIndex n) := acts fun ω le s e _ _ _ _ m u w => by
  obtain ⟨_, _, ⟨⟩, w⟩ := ok_bind.1 w; obtain ⟨_, _, r, w⟩ := ok_bind.1 w; obtain ⟨-, -, rfl⟩ := ok_require.1 r; obtain ⟨_, _, x, ⟨⟩⟩ := ok_bind.1 w
  obtain ⟨ω, l, d, k⟩ := den_bind (M := P) h (fun _ _ _ _ => den_sealIndex) _ le { s with steps := #[], defined := {} } _ _ _ { m with clean := { m.clean with steps := by simp, defined := by simp } } u _ _ x
  exact ⟨ω, l, d, { k with clean := { k.clean with steps := m.clean.steps, defined := m.clean.defined } }⟩
@[denA] theorem den_polynomialIn {w y n} : den ω (polynomialIn w y n) V.fail := den_never
@[denA] theorem den_handOver {X y y' more more'} (h : den ω y y') (g : den ω more more') : den ω (handOver X y more)
    (V.test (y'.grade = 0 ∧ more'.isEmpty) (modifyGet fun s => (⟨[X.cards * X.fed], 0, false⟩, { s.tick with known := 0, pushed := 0 }))) :=
  den_test fun k => acts fun ω _ _ _ _ _ _ _ m u v => by
    cases g; swap; · cases k.2
    cases u; ranA [handOver] at v; obtain ⟨-, -, rfl, rfl⟩ := v
    refine ⟨ω, le_rfl, den_held (held_next (narrow := false)), { m.named with known := claimed_none, clean := { m.clean with delegated := ?_ } }⟩
    rintro _ ⟨⟩; exact List.forall_mem_cons.2 ⟨held_of h k.1, List.forall_mem_singleton.2 (held_next (narrow := false))⟩
instance : Sem Program Unit := ⟨fun _ _ _ => True, fun _ => id⟩
@[denA] theorem den_finish : den ω finish (pure ()) := den_reads fun _ _ _ _ _ => den_skip fun _ => den_pure trivial
@[denA] theorem den_finishBatch {own} : den ω (finishBatch own) (pure ()) := den_bind (g := pure) den_finish fun _ _ _ _ h => den_pure h
/-- **If gauge and text run, no step reads advice.** -/
theorem clean {m : P Program} {v : V Unit} {choices e P s} (h : ∀ ω, den ω m v) (plain : let p := Setting.parameters; p.advice = true ∧ p.direct = false ∧ p.share = 0)
    (ran : v { choices, work := Setting.parameters.work } = .ok () e) (u : m { Setting.parameters with choices } = .ok P s) : s.clean := by
  obtain ⟨_, -, -, k⟩ := h ⟨0, fun _ => default⟩ _ le_rfl { Setting.parameters with choices } { choices, work := Setting.parameters.work } _ _
    ⟨rfl, by simp [plain], by simp, by simp, by simp, claimed_none, .nil, .none, by simp, by constructor <;> simp, by simp⟩ ran _ _ u
  obtain ⟨a, b, c, d, f, g, -⟩ := k.clean
  refine Bool.or_eq_true_iff.2 (.inr (List.all_eq_true.2 ?_))
  simp only [readBySteps, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, Array.mem_toList_iff, Array.toList_append, Option.mem_toList]
  exact ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, fun _ z => let ⟨q, x, y⟩ := List.mem_filterMap.1 z; f q (Array.mem_toList_iff.1 x) _ y⟩, g⟩
end Readable.Advised
