-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.FirstBytes

/-! The parser reads each script from the strings under its own names. -/

namespace Proofs.Picked.Scripts
open KL KL.Klv KL.Main KL.Bridge

theorem ok_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b} (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x
  · cases h
  · exact ⟨_, rfl, h⟩

def sheetAt (k : String) (a : Option ByteArray) : Except String (Option Sheet) :=
  a.mapM fun a => (Parse.read Sheet a).mapError (s!"{k}: " ++ ·)

def tiedSheet (k : String) (a b : Option ByteArray) : Except String (Option (Sheet × Tie)) := do
  (← sheetAt k a).mapM fun F => do let x ← Parse.read (ℕ × ℕ × ℕ) (b.getD .empty); pure (F, (⟨F.moves, x.1, x.2.1, x.2.2⟩ : Tie))

def halfMoves (a b c d : Option (Sheet × Tie)) : List (List Move) :=
  a.elim [[]] fun F => (F.2 :: (b.map (·.2)).toList ++ (c.map (alone ·.2, d.map (alone ·.2))).elim [] fun l => l.1 :: l.2.toList).map (·.moves)

theorem movesOf_half (tapes code rows tail frame bound index a b c d) :
    movesOf (half tapes (bare code rows tail frame bound index) a b c d) = halfMoves a b c d := by cases a <;> rfl

def secondAt (F : Sheet) (a other : Option ByteArray) : Except String (Option Sheet) :=
  if other.any fun x => a = some x then pure (some F) else sheetAt "again" other

theorem parsed {src T g} (h : papers src = .ok (T, g)) : ∃ a F once second, src "batch" = some a ∧
    (batchOf a (src "batch.index")).mapError ("batch: " ++ ·) = .ok F ∧ (programs.mapM fun k => tiedSheet k (src k) (src (k ++ ".tie"))) = .ok once ∧
    secondAt F.1 (src "batch") (src "again") = .ok second ∧ movesOf T.model = halfMoves once[0]! once[1]! once[4]! once[5]! ∧
    movesOf T.guard = halfMoves once[2]! once[3]! once[6]! once[7]! ∧ T.moves = (F.1.moves, second.map (·.moves)) := by
  unfold papers at h
  dsimp only [Task.spawn] at h
  split at h; swap; · cases h
  rename_i a batch
  obtain ⟨F, hF, h⟩ := ok_bind h
  obtain ⟨once, ho, h⟩ := ok_bind h
  rw [List.mapM_map] at ho
  refine ⟨a, F, once, ?_⟩
  unfold secondAt
  split at h <;> rename_i twice <;> obtain ⟨second, hs, h⟩ := ok_bind h <;>
    refine ⟨second, batch, hF, ho, by first | exact (if_pos twice).trans hs | exact (if_neg twice).trans hs | exact (if_neg twice).trans ((if_neg twice).symm.trans hs), ?_⟩ <;>
    clear hs ho hF <;> (split at h; · cases h) <;> (try obtain ⟨⟨⟩, -, h⟩ := ok_bind (α := PUnit) h) <;> obtain ⟨_, -, h⟩ := ok_bind h <;>
    split at h <;> obtain ⟨_, -, h⟩ := ok_bind h <;> obtain ⟨_, -, h⟩ := ok_bind h <;> (try obtain ⟨_, -, h⟩ := ok_bind h) <;>
    obtain rfl := (Prod.mk.inj (Except.ok.inj h)).1 <;> exact ⟨movesOf_half .., movesOf_half .., rfl⟩

theorem each {src : Sources} {once} (h : (programs.mapM fun k => tiedSheet k (src k) (src (k ++ ".tie"))) = .ok once) :
    ∀ i < 8, tiedSheet programs[i]! (src programs[i]!) (src (programs[i]! ++ ".tie")) = .ok once[i]! := by
  generalize e : (fun k => tiedSheet k (src k) (src (k ++ ".tie"))) = f at h
  simp only [programs, List.mapM_cons, List.mapM_nil] at h
  iterate 8 (replace h := ok_bind h; obtain ⟨_, _, h⟩ := h; replace h := ok_bind h; obtain ⟨_, h, ⟨⟩⟩ := h)
  cases h
  intro i lt
  refine (congrFun e _).trans ?_
  interval_cases i <;> assumption

theorem same_scripts {src src' T T' g g'} (h : papers src = .ok (T, g)) (h' : papers src' = .ok (T', g')) (part : ℕ)
    (same : ∀ name ∈ rolesOf part, src name = src' name) : programsOf T part = programsOf T' part := by
  obtain ⟨a, F, once, second, b₁, b₂, b₃, b₄, m₁, m₂, m₃⟩ := parsed h
  obtain ⟨a', F', once', second', c₁, c₂, c₃, c₄, n₁, n₂, n₃⟩ := parsed h'
  have tied (l : List String) (same : ∀ name ∈ l.flatMap fun k => [k, k ++ ".tie"], src name = src' name) (i) (lt : i < 8) (m : programs[i]! ∈ l) :
      once[i]! = once'[i]! := by
    have u := each b₃ i lt
    rw [same _ (List.mem_flatMap.2 ⟨_, m, .head _⟩), same _ (List.mem_flatMap.2 ⟨_, m, .tail _ (.head _)⟩)] at u
    exact Except.ok.inj (u.symm.trans (each c₃ i lt))
  obtain _ | _ | part := part
  · have k := tied _ same
    exact m₁.trans (n₁.trans (by rw [k 0 (by decide) (.head _), k 1 (by decide) (.tail _ (.head _)), k 4 (by decide) (.tail _ (.tail _ (.head _))),
      k 5 (by decide) (.tail _ (.tail _ (.tail _ (.head _))))])).symm
  · have k := tied _ same
    exact m₂.trans (n₂.trans (by rw [k 2 (by decide) (.head _), k 3 (by decide) (.tail _ (.head _)), k 6 (by decide) (.tail _ (.tail _ (.head _))),
      k 7 (by decide) (.tail _ (.tail _ (.tail _ (.head _))))])).symm
  have batch := same "batch" (.head _)
  have index := same "batch.index" (.tail _ (.tail _ (.tail _ (.head _))))
  have other := same "again" (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  obtain rfl := Option.some.inj (b₁.symm.trans (batch.trans c₁))
  rw [index] at b₂
  obtain rfl := Except.ok.inj (b₂.symm.trans c₂)
  rw [batch, other] at b₄
  obtain rfl := Except.ok.inj (b₄.symm.trans c₄)
  show T.moves.1 :: T.moves.2.toList = T'.moves.1 :: T'.moves.2.toList
  rw [m₃, n₃]

end Proofs.Picked.Scripts
