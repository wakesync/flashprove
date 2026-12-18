-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/TapeCheckOk.lean: a tape's two laws hold if their checks pass. -/
import KL.TapeCheck
import KL.TapeGridOk
namespace KL.Tape
open Finset Function HashCore.F128
variable {data : ℕ → Option Leaf} {file : ℕ → Option Filed} {gives : List Claim} {now : ℕ}

/-- **The tape computes the outputs.** -/
theorem computes_ok {τ : Leaves (ZMod p128)} {ρ needs thrift quick} (h : computes data file needs gives thrift quick) (hd : ∀ w id, ∀ q ∈ data id, Leaf.Is (Ex.val w) τ id q) (hf : ∀ d, ∀ q ∈ file d, q.Is τ d)
    (met : ∀ c ∈ needs, c.Holds τ ρ now) : ∀ c ∈ gives, c.Holds τ ρ now := fun c m e he ρ' ext => by
  simp only [computes, Option.any_eq_true, Bool.and_eq_true, Prod.exists, List.all_eq_true] at h
  obtain ⟨g, out, i, a, t, found, hint, -, l, run, h⟩ := h
  unfold aim at a; split at a; swap; cases a
  obtain ⟨⟨cells, last⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 a
  replace met c m : Met τ ρ' c := fun e he => met c m e he ρ' ext
  obtain ⟨s, x⟩ := (cells_iff found fun d _ => hf d).1 fun c m => met c (List.mem_of_mem_drop (cells ▸ m))
  obtain ⟨fix, outs⟩ := outputs_ok (φ := Ex.val (τ g.W [·])) run met
  obtain ⟨_, rfl, -⟩ := Grid.found found
  have inp r (lt : r < (g.k.top + 1) * (g.rx.top + 1)) : τ g.W [(g.wires ‹_›).spot r] = g.given τ r := by
    have := x _ (Nat.le_of_lt_succ (Nat.mod_lt r (Nat.succ_pos _))) _ (Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul lt))
    rwa [Nat.div_add_mod, add_left_comm] at this
  replace fix r u := (inp r (fix r u).1).trans (fix r u).2
  have holds {c y} := Wires.holds_ok s ((fix 0 (by omega)).trans Int.cast_zero) ((fix 1 (by omega)).trans Int.cast_one) (c := c) (x := y)
  obtain ⟨hom, laid⟩ := Seats.hom (w := (τ g.W [·])) (S := seated (g.wires ‹_›, hint) thrift) (fun y => by simp only [seated, Wires.seats]; split; exacts [holds ‹_ ∧ _›.2, rfl]) (fun _ _ => Ex.like_ok) fix
  obtain ⟨y, u, v⟩ := outs hom (hd _) inp _ (he g.k) _ (he i)
  have := holds (h _ (List.mem_zipIdx_iff_getElem?.2 (show l[(y, _).2]? = some (y, _).1 from u)))
  rw [laid, v, mul_comm (e g.k), (Run.div_add (Nat.lt_succ_of_le (he i))).1, (Run.div_add (Nat.lt_succ_of_le (he i))).2] at this
  rw [last] at m; rw [List.mem_singleton.1 m]
  refine (sumT_equal ..).trans (sub_eq_zero.2 ((cell_val ..).trans ?_))
  simpa [Grid.wires] using this

theorem Wires.solution {Z : Type} [CommRing Z] (t : Wires) (base : ℕ → Z) {r : ℕ → ℕ} (h : ∀ c, ∀ f < (t.gates c).2, r (t.at' ((t.gates c).1 + f)) < r c ∧ r (t.at' (t.G + ((t.gates c).1 + f))) < r c) :
    ∃ w, t.Solves w ∧ ∀ c, (t.gates c).2 = 0 → w c = base c := by
  let F (w : ℕ → Z) c := if 0 < (t.gates c).2 then ∑ f ∈ range (t.gates c).2, t.gate w ((t.gates c).1 + f) else base c
  have same {w w' c} (k : ∀ d, r d < r c → w d = w' d) : F w c = F w' c := if_congr .rfl (sum_congr rfl fun f u => by have := h c f (mem_range.1 u); rw [gate, gate, k _ this.1, k _ this.2]) rfl
  have stay n : ∀ c, r c < n → F^[n] base c = F^[r c + 1] base c := n.strong_induction_on fun n ih c lt => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt lt)
    rw [iterate_succ_apply', iterate_succ_apply']
    exact same fun d u => (ih n (by omega) d (by omega)).trans (ih _ lt d u).symm
  have fix c : F^[r c + 1] base c = F (fun c => F^[r c + 1] base c) c := (congrFun (iterate_succ_apply' ..) c).trans (same (stay _))
  exact ⟨_, fun c u => (fix c).trans (if_pos u), fun c u => (fix c).trans (if_neg (by omega))⟩
/-- **The tape has a solution.** -/
theorem solved_ok {p : ℕ} [Big p] {τ : Leaves (ZMod p)} {ρ ghosts} (h : solved file ghosts gives) (hf : ∀ d, ∀ q ∈ file d, q.Is τ d) (hg : ∀ g ∈ ghosts, τ g.1 = g.2.val τ) : ∀ c ∈ gives, c.Holds τ ρ now := by
  simp only [solved, ranked, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_map, Task.spawn, all_iff, List.mem_range] at h
  obtain ⟨g, -, t, found, ⟨m, all⟩, h⟩ := h
  obtain ⟨a, e, ok, -⟩ := Grid.found found
  obtain ⟨-, -, -, le, size, apart⟩ := of_decide_eq_true ok
  obtain ⟨tH, tC, ts, tz⟩ : t.H = g.H ∧ t.C = g.k.top + 1 ∧ t.start = g.start ∧ t.size = g.size := e ▸ ⟨rfl, rfl, rfl, rfl⟩
  unfold Grid.stop at le
  have small c (u : 0 < (t.gates c).2) : c < g.size := by
    unfold Wires.gates at u; dsimp only at u; split at u; · cases u
    rw [size, mul_comm, ← Nat.div_lt_iff_lt_mul (by omega), ← tH]; omega
  obtain ⟨w, s, base⟩ := t.solution (fun c => if c % g.H < g.stop then g.given τ ((g.k.top + 1) * (c % g.H - g.start) + c / g.H) else 0) (r := ((ranks t).getD · 0)) fun c f u => by
    have := h (c / (t.size / 64 + 1)) (Nat.div_lt_of_lt_mul (by have := small c (by omega); omega)) _ (Nat.mod_lt c (Nat.succ_pos _))
    rw [Nat.div_add_mod] at this; exact this f u
  have : ∃ x, ∀ c ∈ gives, c.Holds (update τ g.W (clip [g.size - 1] x)) 0 0 := ⟨(w <| ·.headD 0), fun c m e he ρ _ => by
    generalize hτ : update τ g.W _ = τ'
    have here c (u : c < g.size) : τ' g.W [c] = w c := by simp [← hτ, clip]; omega
    have rest k (u : k ≤ g.k.top) j (lo : g.start ≤ j) (hi : j < g.H) : τ' g.W [g.H * k + j] = if j < g.stop then g.given τ ((g.k.top + 1) * (j - g.start) + k) else 0 := by
      rw [here _ (by nlinarith), base _ (by rw [← tH, t.gates_at k (by omega), if_pos (by omega)]), (Run.div_add hi).1, (Run.div_add hi).2]
    have pos : 0 < t.size := tz ▸ volume_pos _
    rcases all c m with u | ⟨r, -, rfl, u⟩
    · refine (cells_iff found fun d m q k => ?_).2 ⟨fun c u => ?_, fun k u j v => ?_⟩ c u e he
      · rw [← hτ, Filed.Is, update_of_ne (ne_of_mem_of_not_mem (List.mem_append_right _ m) apart)]; exact hf d q k
      · simp only [here c (small c u), s c u, Wires.gate, Wires.at', fun n => here _ ((Nat.mod_lt n pos).trans_eq tz)]
      · rw [rest k u _ (by omega) (by omega), if_pos (by unfold Grid.stop; omega), ← hτ, Nat.add_sub_cancel_left]
        exact congrArg List.sum (List.map_congr_left fun x m => by rw [update_of_ne (ne_of_mem_of_not_mem (List.mem_append_left _ m) apart)])
    · have := he r
      simpa [zero, cube, cell_val] using (rest _ (he g.k) (g.stop + e r) (by unfold Grid.stop; omega) (by omega)).trans (if_neg (by omega))⟩
  have := Classical.epsilon_spec this
  rw [← show τ g.W = clip _ _ from hg _ m, update_eq_self] at this
  exact fun c m e he ρ _ => this c m e he ρ nofun
end KL.Tape
