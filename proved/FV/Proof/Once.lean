-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- once.rs, on the program that Low.onceProgram wrote, against one half of Kept.heads. -/
import FV.Gen.Funs
import FV.Proof.OnceProof
import FV.Proof.Head
import KL.OnceCommit
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo FV.Hash FV.TreeKit
open Quick.Run (L L_toByteArray)
open KL.Hash (blake drawn)
open FlashProve.Compiler (Bytes littleEndian number tagged)
namespace FV.Once

theorem head_spec {k safeguard text rounds proof more} {id : Std.Array U8 32#usize} {front : Slice U8} (names : Slice U8)
    (first : KL.File.first (blake true) (drawn true) (partOf (Head.half k safeguard) safeguard text) rounds (fun i => (number (bytes id.val)).testBit i) proof more =
      some (bytes front.val, ((bytes front.val).drop 34).take 32, (bytes front.val).drop 66)) :
    once.head id front names ⦃ head =>
      KL.File.link (blake true) (drawn true) (partOf (Head.half k safeguard) safeguard text) rounds (fun i => (number (bytes id.val)).testBit i) proof (arr names.val) more =
        some (Head.link k safeguard (bytes head.val)) ⦄ok := by
  unfold once.head; simp only [lift, bind_tc_ok]
  ob take_spec _ _ _ => copy ⟨-, hcopy⟩; ob o_same _ _ => _ one; ob o_assert _ => _ yes
  replace one : bytes copy.val = [1, 0, 0, 0] := by rw [one yes]; simp [Array.make]; rfl
  ob take_spec _ _ _ => root ⟨room, hroot⟩; ob take_spec _ _ _ => copies ⟨-, hcopies⟩
  ob single_spec _ => places hplaces; ob tagged_spec _ _ => leaf hleaf; ob single_spec _ => nodes hnodes
  ob TreePaths.paths_spec _ _ _ _ _ _ => last path; ob o_assert _ => _ ended
  ob tagged_spec _ _ => a ha; ob joined_spec _ _ => _ h1; ob joined_spec _ _ => _ h2; ob tagged_spec _ _ => b hb
  ob joined_spec _ _ => _ h3; ob joined_spec _ _ => _ h4; ob o_sub _ _ => n hn; ob part_spec _ _ _ => index ⟨-, hindex⟩
  refine ospec_mono (joined_spec _ _) fun head h5 => ?_
  replace room : 36 ≤ names.val.length := by scalar_tac
  replace hcopy : ((bytes names.val).drop 0).take 4 = [1, 0, 0, 0] := by simp [← one, hcopy]
  replace hroot : ((bytes names.val).drop (0 + 4)).take 32 = bytes root.val := by simp [hroot]
  replace hindex : bytes index.val = (bytes front.val).drop 66 := by rw [hindex, List.take_of_length_le (by simp; scalar_tac)]; simp
  replace path : KL.File.pathL (blake true) (arr names.val) 1 (((bytes front.val).drop 34).take 32) 0 (tagged 21 (bytes root.val)) 36 = some ((), names.val.length) := by
    have : arr leaf.val = blake true (tagged 21 (bytes root.val)).toByteArray := arr_eq (by simpa [H, KL.File.hashL] using hleaf)
    rw [ended, show arr copies.val = (((bytes front.val).drop 34).take 32).toByteArray by simp [arr, hcopies]] at path
    simpa [KL.File.pathL, TreePaths.known, hplaces, hnodes, Distinct.nums, this] using path
  rw [KL.File.link, first, Option.bind_some]
  refine whole_at ?_
  rw [bind_at (takeL_at (by omega)), bind_at (takeL_at (by omega)), hcopy, hroot, bind_at (guard_at (by decide))]
  refine (bind_at path).trans <| (bind_at (takeL_at (n := 0) le_rfl)).trans <| (bind_at (guard_at rfl)).trans <| congrArg (fun x => some (x, _)) ?_
  have parts : bytes head.val = (bytes id.val ++ bytes a.val ++ bytes b.val) ++ (bytes root.val ++ (bytes front.val).drop 66) := by simp [h5, h4, h3, h1, hindex]
  have size : (bytes id.val ++ bytes a.val ++ bytes b.val).length = 96 := by simp
  rw [Head.link, ← List.drop_drop (i := 32) (j := 96), parts, List.take_left' size, List.drop_left' size, List.take_left' (by simp), List.drop_left' (by simp),
    digestBytes_of (by simp), ha, hb]
  simp [h2, one, H]

theorem check_spec {k safeguard} {program : alloc.vec.Vec U8} (lowered : Low.onceProgram k safeguard = .ok (file program)) (given : files.Committed) :
    once.check program.deref given ⦃ head => ∀ plain : Bool, (plain → given.link = none) →
      Head.checked k safeguard plain given.commitment (file given.proof) (given.link.map file) (file given.names) =
        some (Head.link k safeguard (ByteIo.bytes head.val)) ⦄ok := by
  replace lowered : Low.Once.program (if safeguard then k.papers.index else {}) (Head.half k safeguard) safeguard
      (if safeguard then k.guard else k.model).1 (if safeguard then k.guardLink else k.link).1 = .ok (arr program.val) := by
    cases safeguard <;> exact lowered
  obtain ⟨code, linkCode, hp, runs, linkRuns⟩ := Low.Once.program_ok (T := k.papers) lowered
  have kind {l : List U8} {x} (h : (bytes l).head? = some x) : (L ((arr l).extract 0 1)).head? = some x := by
    rw [← h, ← L_arr]; simp [L, ByteArray.data_extract, List.head?_take]
  unfold once.check
  have hplan : bytes program.deref.val = L (arr program.val) := by rw [L_arr, deref_val]
  ob first_spec hp hplan 0#u8 _ _ ((Head.half k safeguard).committed safeguard).label code _ (by decide) rfl rfl runs => front ⟨zero, first⟩
  rw [← deref_val front] at first
  rcases given.link with _ | link
  · refine ospec_mono (head_spec _ first) fun head h plain _ => ?_
    rw [deref_val] at h
    cases plain
    exacts [(if_pos (kind zero)).trans h, h]
  · ob first_spec hp hplan 1#u8 _ _ (if safeguard then "link2" else "link") linkCode _ (by decide) rfl rfl linkRuns => front' ⟨one, second⟩
    rw [← deref_val front'] at second
    refine ospec_mono (head_spec _ second) fun head h plain none => ?_
    rw [deref_val] at h
    cases plain; swap; cases none rfl
    exact (if_pos (kind zero)).trans ((if_pos ⟨kind one, Option.isSome_iff_exists.2 ⟨_, first⟩⟩).trans h)

theorem alone {k safeguard} {program : alloc.vec.Vec U8} (lowered : Low.onceProgram k safeguard = .ok (file program)) (given : files.Committed) :
    once_proof.first program.deref 0#u8 given.id given.proof ⦃ _ => (k.commit safeguard false given.commitment (file given.proof)).isSome ⦄ok := by
  replace lowered : Low.Once.program (if safeguard then k.papers.index else {}) (Head.half k safeguard) safeguard
      (if safeguard then k.guard else k.model).1 (if safeguard then k.guardLink else k.link).1 = .ok (arr program.val) := by
    cases safeguard <;> exact lowered
  obtain ⟨code, linkCode, hp, runs, -⟩ := Low.Once.program_ok (T := k.papers) lowered
  refine ospec_mono (first_spec hp (by rw [L_arr, deref_val]) 0#u8 _ _ ((Head.half k safeguard).committed safeguard).label code _ (by decide) rfl rfl runs) fun _ h => ?_
  cases safeguard <;> exact Option.isSome_iff_exists.2 ⟨_, h.2⟩
end FV.Once
