-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalNear.lean: behind kld near, the curves of a spec's function lie near the real functions. -/
import KL.FinalSpecRuns
import KL.NearWalk
import KL.NearWords
import KL.ReadHybridCurves
import KL.SeatGeneralHeads
import KL.EvalBf16Stored
import KL.TransformerTables
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Says
open Dsl (Inputs)
theorem Proof.suited (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) : suits setup.schedules setup.layout text ∨ Says.Menu.suits setup.schedules setup.layout := by
  have r := read.stated; split_ifs at r with y
  · exact (of_decide_eq_true y).2.imp (fun a => (of_decide_eq_true a).2.1) fun a => (Bool.and_eq_true_iff.1 a).2
  obtain ⟨⟨X, a⟩, e⟩ := Option.ne_none_iff_exists'.1 r.1; obtain ⟨⟨⟩, -, -, b⟩ := Entry.further_some (r.2.symm.trans e)
  unfold Further.takes at b; split_ifs at b; exacts [.inr (of_decide_eq_true b).2.1, .inl (of_decide_eq_true b).2.1.1]
attribute [-instance] KL.Menu.Depth.plain in
theorem Proof.near (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) (near : inputs.read.near = .ok ())
    {w : setup.Weights} {program machine detectors secret} (h : setup.Reads text w program machine detectors secret) (room : inputs.rows ≤ program.context) : machine.Near program inputs.rows := by
  obtain ⟨_, k⟩ := Option.isSome_iff_exists.1 tie.walked.1; have tests := Dsl.Spec.near_key near (Dsl.ok_of k); have s := Proof.suited setup read
  obtain ⟨⟨⟨_, n₀, F⟩, -⟩, -⟩ := w.plain.2.2; obtain ⟨Q, n, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans n₀)
  obtain ⟨_, _, ⟨P, D, U, rfl, rfl, -⟩ | ⟨_, -, r, m, -, u⟩, -⟩ := h
  · replace s := s.resolve_left fun a => by have := (of_decide_eq_true a).2.2; rw [U] at this; cases this
    rw [Says.Menu.suits, U] at s; rw [U] at tests
    obtain rfl := List.mem_singleton.1 (Says.Menu.pair_eq U ▸ show Q ∈ pair setup.schedules setup.layout from List.mem_of_getElem? n)
    obtain ⟨_, _, -, -, -, -, law, ⟨-, -, c⟩, -⟩ := Says.Menu.chosen s F
    exact (law _ ((room.trans_eq c).trans Says.Menu.context_le)).2 tests
  replace s := s.resolve_right fun a => by
    unfold Says.Menu.suits at a; split at a; swap; · cases a
    rename_i U; simp [programs, readers, U, Lineup.whole] at m
  obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.1 n; obtain ⟨j, rfl⟩ := List.getElem?_eq_some_iff.1 m
  have := (near_reads s tests).get i j _ F _ (tie.sized.1 _ (List.getElem_mem i)).1.2
  split at u <;> obtain ⟨e, rfl⟩ := u; exacts [e ▸ this, by rw [Dsl.Machine.Near, e]; exact this]
/-- **Behind a yes of kld near**, the member in the weights runs as the program that the files read off them, whose curves, turns and scales meet the bars of KL/NearWords on all requests of the key. -/
theorem curvesAreNear (setup : Setup) {pin texts text tokens} (read : setup.Read pin texts (some text) tokens) {inputs : Inputs} (tie : inputs.Ties setup.schedules setup.layout text) (near : inputs.read.near = .ok ()) (weights : setup.Weights) :
    ∃ member ∈ inputs.read.opened weights.tensors, ∃ (program : _) (machine : Dsl.Machine), (∃ detectors secret, setup.Reads text weights program machine detectors secret) ∧
      Eval.Same (Eval.eval inputs.read member) (machine.meaning program) inputs.rows member.unit ∧ machine.HeldTo program inputs.rows :=
  let ⟨_, _, _, _, r, law, _⟩ := Proof.gives setup read tie weights; let ⟨M, m, o, _⟩ := Proof.opensMember setup read tie r
  ⟨M, m, _, _, ⟨_, _, r⟩, o.same, law.heldTo (Proof.near setup read tie near r law.1.2.1)⟩
attribute [-instance] KL.Menu.Depth.plain in
open Eval in
/-- **The fixed curves of the integer schemes**, behind the yes for a class; exp16 only at the spec's dial. -/
theorem fixedCurvesInIntegers {spec : Dsl.Spec} {depth dial} (near : spec.near = .ok ()) (frame : spec.walk = .ok (.menu depth dial)) :
    ((IsSigmoid 30 Hybrid.sigmoid.value ∧ IsExp Hybrid.exp ∧ IsLogSoftplus Hybrid.logSoftplus.value (2 ^ 25 - 1) ∧ IsDoubling 26 (Hybrid.exp2Decay.valueInScan false) (6 * 2 ^ 22 - 1)) ∧
      (IsSquared (Hybrid.relu2 12 5) (255 * 2 ^ 12) ∧ IsSquared (Hybrid.relu2 13 6) (255 * 2 ^ 13)) ∧
      ∀ C ∈ [Hybrid.siluX false, Hybrid.siluX true, Hybrid.siluBC, Hybrid.siluZ false, Hybrid.siluZ true], let reach := (2 ^ C.k * ((C.pieces.getLastD ⟨0, 0, 0, 0, []⟩).start + 2 ^ C.h) - 1).toNat; IsSilu C.value reach reach) ∧
    (IsExp General.exp ∧ IsSigmoid 11 General.sigmoid) ∧ (dial = Dsl.Spec.dial → IsExp (Int.ExpTable.exp16 17).at) := by
  obtain ⟨_, a, h⟩ := Dsl.Walk.bind_ok near; cases a.symm.trans frame
  obtain ⟨-, z, ⟨y, x⟩, ⟨p, -⟩, c, s, -⟩ := of_decide_eq_true (Dsl.Walk.need_ok h)
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, -⟩ := Says.Hybrid.follows z y x
  simp only [List.forall_mem_cons, funext Hybrid.sigmoid_val, funext Hybrid.falling_eq, funext Hybrid.step_val, funext Hybrid.decay_near, funext (Hybrid.value_val _), funext Hybrid.vector_val, funext (Hybrid.gate_val _), General.exp_eq, General.sigmoid_eq] at f₃ ⊢
  refine ⟨⟨⟨f₁, f₂, f₄, f₅⟩, f₆, f₃.1, f₃.2.1, f₃.2.2.1, f₃.2.2.2.1, f₃.2.2.2.2.1, nofun⟩, ⟨power_of p, sigmoid_of s⟩, ?_⟩
  have k (C) (e : dial.cells = some C) : IsExp (Llama.soft C 0).weight := by rw [e, Option.all_some] at c; exact exp_of c
  intro e; rw [funext (Int.ExpTable.at_cells (C := Ints.exp16 17) rfl)]; exact k _ (congrArg (·.cells) e)
open Eval.Bf16 in
/-- **The fixed curves of bf16** need no test. sigmoid and the powers under rounded_scores are defined by the real functions. -/
theorem fixedCurvesInBf16 : (∀ x : ℚ, 0 ≤ x ∧ x < 144 → 0.99636 ≤ exp2Neg x * (2 : ℝ) ^ (x : ℝ) ∧ exp2Neg x * (2 : ℝ) ^ (x : ℝ) ≤ 1.003744) ∧
    (∀ x : ℚ, -25345 / 256 ≤ x ∧ x ≤ 2 ^ 132 → 1 / 2 ^ 136 < |x| → let real := x / (1 + Real.exp (-x)); |Eval.Bf16.silu x - real| ≤ (if -8 ≤ x then 0.0134 else 0.091) * |real|) ∧ ∀ x < -25345 / 256, Eval.Bf16.silu x = 0 :=
  silu_eq ▸ ⟨fun _ => Bf16.decay_near, fun _ a b => (Bf16.silu_near a b).1, fun _ => Bf16.silu_zero⟩
end KL.Final
