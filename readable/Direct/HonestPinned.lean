-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Batches and twins pin mask and bits. -/
import Direct.HonestBlind
import Direct.Twins.Link
import Protocol.Batch
noncomputable section
namespace Readable.Direct
open KL
theorem bind_ran {α β} {x : P α} {f : α → P β} {s b s'} (h : (x >>= f) s = .ok b s') : ∃ a t, x s = .ok a t ∧ f a t = .ok b s' := by
  cases e : x s <;> simp only [bind, EStateM.bind, e] at h; exacts [⟨_, _, rfl, h⟩, nomatch h]
theorem pins_finish {own : List Own} {s s' X n} (run : finish s = .ok X s') (numbers : own.map (·.number) = List.range' 1 n) (pos : 0 < own.getLast!.number)
    (h : Fastened ((List.range (own.getLast!.number + 1)).map ownNumber) own.getLast!.leaf.id s.checks.toList) :
    Program.Pins { X with own := own.map (·.leaf), told := own.getLast!.leaf.id } := by
  obtain ⟨reads, sub, a, k⟩ := h.finish run
  obtain ⟨-, -, _, _, -, -, e⟩ := finish_ok run
  have m : own.getLast! ∈ own := by cases own; exacts [(by cases pos), List.getLast_mem (List.cons_ne_nil _ _)]
  have lt := List.mem_range'_1.1 (numbers ▸ List.mem_map_of_mem (f := Own.number) m)
  refine ⟨⟨reads, sub, fun c u => (a c u).imp fun i => .imp_right fun v => ?_, k⟩, e ▸ rfl, List.mem_map_of_mem (List.mem_map_of_mem m)⟩
  obtain ⟨_ | j, v', rfl⟩ := List.mem_map.1 v; · exact .head _
  obtain ⟨o, w, e⟩ := List.mem_map.1 (numbers ▸ List.mem_range'_1.2 ⟨by omega, by have := List.mem_range.1 v'; omega⟩ : j + 1 ∈ own.map (·.number))
  exact .tail _ (e ▸ List.mem_map.2 ⟨_, List.mem_map_of_mem w, rfl⟩)
def twinAlone (first second : P Stack) (oracles : List Kept) : P Unit := do (Readable.twin (← first).oracle (← second).oracle oracles).run' {}
twin twinAlone
variable [Setting] {choices X s} (hidden : ∀ n, ownNumber n ∉ Setting.shown)
include hidden in
/-- **A batch.** -/
theorem batch_pins {proof v} (h : den .bare proof v) (run : (checkedByReaders proof >>= finishBatch) (opening choices) = .ok X s) : X.Pins := by
  obtain ⟨own, _, run, last⟩ := bind_ran run
  obtain ⟨a, _, run, rest⟩ := bind_ran run
  obtain ⟨_, t, checks, rest⟩ := bind_ran rest
  have key := pinned_run h run hidden checks
  obtain ⟨_, _, ⟨⟩, rest⟩ := bind_ran rest
  obtain ⟨_, _, need, ⟨⟩⟩ := bind_ran rest
  unfold require at need; split at need <;> cases need
  obtain ⟨_, _, last, ⟨⟩⟩ := bind_ran last
  exact pins_finish last (of_decide_eq_true ‹decide (_ ∧ _) = true›).1 key.2 key.1
/-- **A twin.** -/
theorem twin_pins {first second a b oracles c} (owns : Setting.parameters.owns = 9) (h : den .bare first a ∧ den .bare second b ∧ den .bare oracles c)
    (run : proveTwin first second oracles (opening choices) = .ok () s) : Fastened ((List.range 10).map ownNumber) (ownNumber 9) s.checks.toList := by
  obtain ⟨_, t, one, run⟩ := bind_ran run
  obtain ⟨_, u, two, run⟩ := bind_ran run
  have both : (checkOwn (· ⟨9, []⟩) >>= fun _ => checkOwn (· ⟨0, []⟩)) (opening choices) = .ok () u := by simp only [bind, EStateM.bind, one, two]
  have read n ω : den ω (checkOwn (· ⟨n, []⟩)) (V.checkOwn fun r => (r ⟨n, []⟩).toArrV) :=
    den_checkOwn fun _ _ _ _ r => have := den_app r (den_refl _ _); ⟨this.1, den_leaf this⟩
  obtain ⟨ω, _, st, -, means⟩ := means_last (den_bind (read 9 _) fun _ _ _ _ _ => read 0 _) both
  have ok {a s t} (h : checkOwn a s = .ok () t) (n : s.owns = 9) : t = { s with toWritten := (check (a fun x => { x with number := x.number % 10 }.leaf) s.toWritten).2 } := by
    simp only [checkOwn, require, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, n] at h; cases h; rfl
  cases ok one owns; cases ok two owns
  have le : World.bare ≤ ω := ⟨Nat.zero_le _, ω.base, ω.first, nofun⟩
  have kept := ((den_app (den_app (den_app twinAlone.den h.1) h.2.1) h.2.2 :) ω le _ _ _ _ (fun _ _ => .accept []) s.script [] means run
    fun _ _ _ _ _ _ => .accept .nil).later nofun
  have self {ts reads} (m : ⟨[], ts⟩ ∈ reads) : Entail reads ts := ⟨fun _ u => ⟨_, m, u⟩, fun _ _ _ _ _ all => all _ m⟩
  exact ⟨[⟨[], [KL.one (leaf (ownNumber 9) [])]⟩, ⟨[], [KL.one (leaf mask [])]⟩], fun c m => Array.mem_def.1 (kept.checks c (Array.mem_def.2 (by
      simp only [check, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Transcript.script, opening]; cases Setting.parameters.share != 0 <;> exact m))),
    by decide, ⟨[], nofun, self (.tail _ (.head _))⟩, [], [], nofun, self (.head _)⟩
theorem twinText_pins {f : Frame} {n a b c} (owns : Setting.parameters.owns = 9) (h : den .bare (f.copy.stack 1 1) a ∧ den .bare ({ f with n }.stack 8 1) b ∧
    den .bare f.oracles c) (run : (twinText f n).run (opening choices) = .ok X s) : X.Pins := by
  obtain ⟨_, _, first, last⟩ := bind_ran run
  obtain ⟨_, _, last, ⟨⟩⟩ := bind_ran last
  exact pins_finish (n := 9) last rfl (by decide) (twin_pins owns h first)
end Readable.Direct
