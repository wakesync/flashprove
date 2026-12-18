-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Once
import Proofs.Keyed.Side

/-! Both encodings of any kernel, each under its own key. -/

noncomputable section
namespace Proofs.Iop
open Statements FlashProve KL.Paths
open HashCore.F128 (p128)

theorem SameOnce.side {F A R frame} (B : SameOnce F A R frame) {Secret g} {part : Compiler.Committed ℕ Secret} {link : Compiler.LinkProof ℕ}
    (shaped : F.encoding.Shaped g part) (label : link.label = (roleTags g).link) :
    F.encoding.Side g part link (fun x => A.unsealsOnce frame x.1 x.2) fun x => some (A.onceKey R x.1.1 x.2) := by
  have own {h key} (yes : Check.at h (F.encoding.checkKey key) = some ()) : key.srcSeal = key.commitment ∧ IndexKey.of key.src = key ∧ key.tag.1.drop 32 = (key.commitment.drop 32).take 32 := by
    rw [Encoding.checkKey, B.index_eq] at yes
    obtain ⟨l, l'⟩ := PublicIndex.lengths h yes
    have e : key.srcSeal = key.commitment := if_pos l
    exact ⟨e, congrArg₂ IndexKey.mk (take_tag l _) e, by rw [IndexKey.tag_val l l', List.drop_left' l]⟩
  refine ⟨fun h key _ => Option.ext fun ⟨⟩ => (B.take_iff h key.tag key.srcSeal).trans ⟨fun ⟨k, _⟩ => ?_, fun k => ?_⟩, fun h key yes => ?_⟩
  · by_cases l : key.identifier.length = 32
    · rwa [show IndexKey.of (key.tag, key.srcSeal) = key from congrArg₂ IndexKey.mk (take_tag l _) (if_pos l)] at k
    · rw [Encoding.checkKey, B.index_eq] at k
      simpa [IndexKey.of, IndexKey.srcSeal, l] using (PublicIndex.lengths h k).2
  · have e := (own k).2.1
    rw [IndexKey.src] at e; rw [e]; exact ⟨k, rfl⟩
  · obtain ⟨a, b, c⟩ := own yes
    have k := B.keyed (tag := key.tag) (sealed := key.srcSeal) (a ▸ c) shaped label
    rwa [show IndexKey.of (key.tag, key.srcSeal) = key from b] at k

/-- Any accepted system, with or without an index. -/
theorem system_side {S : KL.System p128} (yes : S.accepts) (pt : S.pt = KL.Word.point) (formed : S.once.near.isSome → S.FormedOnce) {F : CommitmentFormat} {c frame}
    (e : F = Before.formatOf S 0 c (fun _ => S.onceData) frame) :
    F.encoding.Side false (S.scheme.dress S.schemeLayout).salted ⟨S.schemeLayout.linkLabel, S.scheme.rounds S.schemeLayout true⟩
      (fun x => if S.once.near.isSome then S.unsealsOnce frame x.1 x.2 else pure ()) fun x => if S.once.near.isSome then some (S.onceKey (fun _ => S) x.1.1 x.2) else none := by
  by_cases has : S.once.near.isSome
  · simp only [if_pos has]
    exact SameOnce.side ⟨yes, pt, formed has, ⟨0, c, Nat.zero_le _, e⟩, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ => rfl⟩ (system_shaped e) rfl
  · simp only [if_neg has]
    have m := system_matches yes pt e (near_none has)
    exact .plain m.1 m.2

/-- A format with other frames. -/
abbrev reformed (F : CommitmentFormat) (frame proofFrame : Bytes) (new : Option Bytes) : CommitmentFormat :=
  { F with label := frame, proofLabel := proofFrame, index := F.index.map (new.getD ·) }

theorem reformed_encoding (F : CommitmentFormat) (frame proofFrame new) : (reformed F frame proofFrame new).encoding =
    { F.encoding with label := frame, proofLabel := proofFrame, index := F.encoding.index.map fun I => { I with label := new.getD I.label } } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _ | _⟩ := F <;> rfl

theorem reformed_self (F : CommitmentFormat) : (reformed F F.label F.proofLabel none).encoding = F.encoding := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _ | _⟩ := F <;> rfl

theorem reformed_eq (S : KL.System p128) (spare c arrays old frame proofFrame new) : reformed (Before.formatOf S spare c arrays old) frame proofFrame new =
    Before.formatOf { S with frame, bound := proofFrame } spare c arrays (new.getD old) :=
  congrArg (fun i => { Before.formatOf { S with frame, bound := proofFrame } spare c arrays old with index := i }) (Option.map_map ..)

theorem apart_iff {P : HolographicProtocol} {has : Bool → Bool} {frames : Bool → Bytes} {frame}
    (w : P.weights.index.map (·.label) = if has false then some (frames false) else none) (s : P.safeguard.index.map (·.label) = if has true then some (frames true) else none)
    (i : P.indices.map (·.label) = [frame]) : P.IndicesApart ↔ ((∀ g, has g) → frames false ≠ frames true) ∧ ∀ g, has g → frames g ≠ frame := by
  obtain ⟨J, _, e, rfl, n⟩ := List.map_eq_cons_iff.1 i
  rw [HolographicProtocol.IndicesApart, e, List.map_eq_nil_iff.1 n]
  generalize P.weights.index = u at w
  generalize P.safeguard.index = v at s
  cases u <;> cases v <;> cases a : has false <;> cases b : has true <;> simp only [a, b, Option.map_none, Option.map_some, Bool.false_eq_true, if_false, if_true, reduceCtorEq, Option.some.injEq] at w s <;>
    (try rw [← w]) <;> (try rw [← s]) <;> simp [a, b, *]

theorem Side.enc {F S frames g Secret} {part : Compiler.Committed ℕ Secret} {link} (B : Side F S frames g part link) : F.encoding.Side g part link (S.takeOnce frames g) (S.onceKey g) := by
  unfold KL.Guarded.takeOnce KL.Guarded.onceKey
  by_cases has : S.hasIndex g
  · simp only [if_pos has]; exact (B.indexed has).side B.shaped B.label
  · simp only [if_neg has]; exact .plain (B.plain has).1 (B.plain has).2

theorem Side.frame {F S frames g Secret} {part : Compiler.Committed ℕ Secret} {link} (B : Side F S frames g part link) :
    F.encoding.index.map (·.label) = if S.hasIndex g then some (frames g) else none := by
  rw [B.index_eq]; split <;> rfl

end Proofs.Iop
