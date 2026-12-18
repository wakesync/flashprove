-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Sets.Fastest.L0
import Sets.Fastest.L1
import Sets.Fastest.L2
import Sets.Fastest.L3
import Sets.Fastest.L4
import Sets.Fastest.L5
import Sets.Fastest.L6
import Sets.Fastest.L7
import Sets.Fastest.L8
import Sets.Fastest.L9
import Sets.Fastest.L10
import Sets.Fastest.L11
import Sets.Fastest.L12
import Sets.Fastest.L13
import Sets.Fastest.L14
import Sets.Fastest.L15
import Sets.Fastest.L16
import Sets.Fastest.L17
import Sets.Fastest.L18
import Sets.Fastest.L19
import Sets.Fastest.L20
import Sets.Fastest.L21
import Sets.Fastest.L22
import Sets.Fastest.L23
import Sets.Fastest.L24
import Sets.Fastest.L25
import Sets.Fastest.L26
import Sets.Fastest.L27
import Sets.Fastest.L28
import Sets.Fastest.L29
import Sets.Fastest.L30
import Sets.Fastest.L31
import Sets.Fastest.L32
import Sets.Fastest.L33
import Sets.Fastest.L34
import Sets.Fastest.L35
import Sets.Fastest.L36
import Sets.Fastest.L37
import Sets.Fastest.L38
import Sets.Fastest.L39
import Sets.Fastest.L40
import Sets.Fastest.L41
import Sets.Fastest.L42
import Sets.Fastest.L43
import Sets.Fastest.L44
import Sets.Fastest.L45
import Sets.Fastest.L46
import Sets.Fastest.L47
import Consts.Turns.C0
import Consts.Turns.C1
import Consts.Turns.C2
import Consts.Turns.C3
import Consts.Turns.C4
import Consts.Turns.C5
import Consts.Turns.C6
import Consts.Turns.C7
import Consts.Turns.Facts
import Sets.Fastest.Once
import Sets.Fastest.Rules
open KL KL.Dsl KL.Ten KL.Klv KL.Bridge KL.Ends KL.Spec KL.Eval.Int Consts
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000
namespace Fastest
attribute [local irreducible] columnOk Ten.Block.ok fitsAt walks in
theorem each : (∀ p < 64, columnOk 500000 2048 8192 4197184 4197184 p) ∧ (∀ b ∈ blocks, b.ok Z) ∧ (∀ i < 48, fitsAt .short i && fitsAt .far i) ∧
    List.Forall₂ (fun q b => walks q.2 q.1 b) layers.zipIdx blocks := by
  refine ⟨fun p h => ?_, ?_, fun i h => ?_, ?_⟩
  · interval_cases p; exacts [column0, column1, column2, column3, column4, column5, column6, column7, column8, column9, column10, column11, column12, column13, column14, column15, column16, column17, column18, column19, column20, column21, column22, column23, column24, column25, column26, column27, column28, column29, column30, column31, column32, column33, column34, column35, column36, column37, column38, column39, column40, column41, column42, column43, column44, column45, column46, column47, column48, column49, column50, column51, column52, column53, column54, column55, column56, column57, column58, column59, column60, column61, column62, column63]
  · simp only [blocks, List.forall_mem_cons]; exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ok8, ok9, ok10, ok11, ok12, ok13, ok14, ok15, ok16, ok17, ok18, ok19, ok20, ok21, ok22, ok23, ok24, ok25, ok26, ok27, ok28, ok29, ok30, ok31, ok32, ok33, ok34, ok35, ok36, ok37, ok38, ok39, ok40, ok41, ok42, ok43, ok44, ok45, ok46, ok47, List.forall_mem_nil _⟩
  · interval_cases i; exacts [fits0, fits1, fits2, fits3, fits4, fits5, fits6, fits7, fits8, fits9, fits10, fits11, fits12, fits13, fits14, fits15, fits16, fits17, fits18, fits19, fits20, fits21, fits22, fits23, fits24, fits25, fits26, fits27, fits28, fits29, fits30, fits31, fits32, fits33, fits34, fits35, fits36, fits37, fits38, fits39, fits40, fits41, fits42, fits43, fits44, fits45, fits46, fits47]
  · exact .cons walks0 <| .cons walks1 <| .cons walks2 <| .cons walks3 <| .cons walks4 <| .cons walks5 <| .cons walks6 <| .cons walks7 <| .cons walks8 <| .cons walks9 <| .cons walks10 <| .cons walks11 <| .cons walks12 <| .cons walks13 <| .cons walks14 <| .cons walks15 <| .cons walks16 <| .cons walks17 <| .cons walks18 <| .cons walks19 <| .cons walks20 <| .cons walks21 <| .cons walks22 <| .cons walks23 <| .cons walks24 <| .cons walks25 <| .cons walks26 <| .cons walks27 <| .cons walks28 <| .cons walks29 <| .cons walks30 <| .cons walks31 <| .cons walks32 <| .cons walks33 <| .cons walks34 <| .cons walks35 <| .cons walks36 <| .cons walks37 <| .cons walks38 <| .cons walks39 <| .cons walks40 <| .cons walks41 <| .cons walks42 <| .cons walks43 <| .cons walks44 <| .cons walks45 <| .cons walks46 <| .cons walks47 <| .nil
theorem turns : Table 500000 2048 8192 4197184 Z.cos Z.sin := table each.1 (by decide) ⟨55709, by decide, by swift⟩
theorem rows : Z.rows = 8192 := by rw [Settings.rows, turns.size]
theorem ok : Z.ok := decide_eq_true ⟨by swift, by swift, turns.small, turns.small', by swift, Array.all_eq_true'.2 fun b m => each.2.1 b (Array.mem_def.1 m), by swift⟩
theorem fits (R : Reach) : @Settings.fits Z R := by
  have : 65536 ≤ 2048 * R.spans := by obtain ⟨_ | _⟩ := R <;> decide
  unfold Settings.fits Settings.turn; rw [turns.top _ this]
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun k _ => decide_eq_true (turns.le k), by clear this; clear R; swift⟩, List.all_eq_true.2 fun i m => ?_⟩
  have k := Bool.and_eq_true_iff.1 (each.2.2.1 i (List.mem_range.1 m)); obtain ⟨_ | _⟩ := R; exacts [k.1, k.2]
theorem full : Z.full := by rw [Settings.full, passes, fits, fits, plain, Bool.or_true]; rfl
theorem sane : Z.sane := decide_eq_true ⟨by swift, ⟨by rw [rows, turns.size]; decide, turns.size'.trans turns.size.symm, turns.some⟩, by swift⟩
end Fastest
