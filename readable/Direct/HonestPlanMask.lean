-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Mask and bits, as the compiler asks for them. -/
import Direct.HonestReaders
import Direct.HonestPlan
namespace Readable.Direct
open KL
theorem Fastened.asked {cfg : Config} {z : KL.State} {told} (fin : z.final cfg) (h : Fastened cfg.own told z.checks) : ∃ maskCheck pin,
    View.masked ⟨[], [], [], maskCheck, [], [], []⟩ cfg z [] ∧ Claim.pins pin told ∧ pin.pending = [] ∧ (∀ k ∈ names pin.terms, k.1 < z.now) ∧
      entails z.now (z.checks.filter (!·.shared cfg)) pin [] := by
  obtain ⟨reads, sub, own, ⟨ts, b, c⟩, ks, us, d, e⟩ := h
  have key {ts} (g : Entail reads ts) : entails z.now (z.checks.filter (!·.shared cfg)) ⟨[], ts⟩ [] := by
    simp only [entails, decide_eq_true_eq]
    refine .inr fun p _ σ ρ all e ok ρ' x => g.2 p σ ρ' e fun b m => ?_
    have := all b (List.mem_filter.2 ⟨sub m, by simpa [Claim.shared] using own b m⟩) e ok ρ' x
    rwa [(fin.2.2 b (sub m)).1] at this
  refine ⟨([], ts), ⟨[], _⟩, decide_eq_true ⟨key c, b, .nil, rfl⟩, ?_, rfl, fun k m => let ⟨x, u, v⟩ := e.1 k m; (fin.2.2 x (sub u)).2.1 k v, key e⟩
  have none : us.filter (told ∈ ids [·]) = [] := List.filter_eq_nil_iff.2 fun t m u => d (by
    obtain ⟨_, x, y⟩ := List.mem_flatMap.1 (of_decide_eq_true u); cases List.mem_singleton.1 x; exact List.mem_flatMap.2 ⟨t, m, y⟩)
  rw [Claim.pins, List.filter_cons_of_pos (by simp [ids, leaf, Head.ids]), none]
  have still : varsOf (ks.map (.pow · 1, [])) = [] := List.flatMap_eq_nil_iff.2 (List.forall_mem_map.2 fun _ _ => rfl)
  exact decide_eq_true ⟨rfl, .inl rfl, [], by rw [still]; exact .head _, List.all_eq_true.2 (List.forall_mem_map.2 fun _ _ => rfl)⟩
theorem checks_trusting {cfg ms goal checks z y} (h : run cfg (trusting ms goal checks) z = some y) : checks ⊆ y.checks := by
  rw [trusting, run, List.foldlM_append] at h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, h, ⟨⟩⟩ := Option.bind_eq_some_iff.1 h
  cases step_cases h with | trust hs _ => ?_
  exact fun c m => List.mem_flatMap.2 ⟨_, List.mem_set (List.getElem?_eq_some_iff.1 hs).1 _, m⟩
/-- **Mask and bits of a batch.** -/
theorem _root_.Readable.Program.Pins.pinning {X : Program} (h : X.Pins) {S : Pair} {ms goal} (yes : S.passes) (left : S.online false = trusting ms goal X.checks)
    (same : S.batch.own.map (·.1) = X.own.map (·.id) ∧ S.told = X.told ∧ S.maskShape = tops X.mask) (few : S.verdicts ≤ 2 ^ 127) :
    ∃ maskCheck pin, Pinning S maskCheck pin := by
  obtain ⟨z, ran, met⟩ := (Option.any_eq_true ..).1 ((of_decide_eq_true yes).2.2.2.2 false).1
  obtain ⟨⟨reads, sub, k⟩, flat, told⟩ := h
  obtain ⟨c, pin, a, b⟩ := Fastened.asked (told := X.told) (of_decide_eq_true met).1
    ⟨reads, fun _ m => checks_trusting (left ▸ ran) (sub m), by rwa [show S.config.own = X.brought from congrArg (mask :: ·) same.1]⟩
  refine ⟨c, pin, ?_⟩
  rw [Pinning, Pair.final, ran, same.1, same.2.1, same.2.2, flat]
  exact ⟨a, few, told, b⟩
end Readable.Direct
