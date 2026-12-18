-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsDesk.lean: the files' layer under a key. -/
import KL.DeskLink
import KL.PathsModes
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function Paths
open Quick.Run (L L_toByteArray)
variable {W G V O : Type} {h : Hash} {H : ByteArray → ByteArray} {C : ByteArray → ℕ → Drawn} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h)
  (hC : ∀ state count i, (C state count).num i = if i < count then number ((Cell.value (L state) (.place i)).evaluate h) else 0)
  {model : Committed ℕ W} {guard : Committed ℕ G} {configuration : Bytes} {slots masks masks' : ℕ} {rounds : List Bytes → Bytes → Bytes → Bytes → Rounds ℕ O} {tests : O → Tests V} {pieces : List Bytes}
local notation "P" => shaped O model (some guard) configuration slots masks masks' rounds tests pieces
include hH
theorem asClient_eq (prompt output f q) : Check.at h (asClient P false prompt output (L f) q) = receipt H slots masks (Prod.map id tests q) prompt output f := by
  refine (Sim.whole (f := id) ?_).trans Option.map_id'
  refine Sim.bind (takeL_sim _) fun form => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ =>
      Sim.bind (f := id) ?_ fun _ => .ask <| .ask <| Sim.bind (f := id) (by rw [hashL_eq hH]; exact pathL_sim hH _ _ _ _) fun _ => .guard .rfl
  simp only [id]
  split
  · exact Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => .ask (.pure (by rw [hashL_eq hH]; rfl))
  · exact fun _ => by simp; rfl
theorem asBitsRead_eq (fs : List ByteArray) (q) : Check.at h (asBitsRead P (fs.map L) q) = allShownBits H slots masks' (Prod.map id tests q) fs := by
  simp only [asBitsRead, Check.at_bind, Check.at_mapM, List.mapM_map, List.map_map, comp, allShownBits]
  congr 1
  · congr 1; funext f
    refine (Sim.whole (f := id) ?_).trans Option.map_id'
    refine Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ =>
      .ask <| .ask <| Sim.bind (f := id) (by rw [hashL_eq hH]; exact pathL_sim hH _ _ _ _) fun _ => ?_
    simp only [id, Prod.map]
    cases (tests q.2).verdict _ _; exacts [.fail, .pure rfl]
  · funext l; simp only [Check.at_guard]; split <;> rfl
end KL.File
