-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DeskLink.lean: the files' layer with links. -/
import KL.Desk
import Face.CompilerLink
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L L_toByteArray)
variable {S W G V : Type} {h : Hash} {s : List Bytes}

/-- The setup's file, and the link if there is one: the link that the batch takes over. A names file that fits the setup's head is made for its check. -/
def linked (H : ByteArray → ByteArray) (C : ByteArray → ℕ → Drawn) (part : Committed ℕ S) (label : String) (once again : Bytes → Q ℕ Bytes) (c : Commitment) (w : ByteArray) (later : Option ByteArray) (n : ByteArray)
    (more : List (ℕ × TreeShape × Bytes) := []) : Option (Link ℕ) :=
  if (L (w.extract 0 1)).head? = some 0 then match later with
    | none => link H C part once c w n more
    | some f => if (L (f.extract 0 1)).head? = some 1 ∧ (first H C part once c w more).isSome then link H C { part with label } again c f n else none
  else none
theorem check_first (part : Committed ℕ S) (c w n k) : ∃ rest : Bytes × Bytes × Bytes → Check (Link ℕ), part.check s c w n k = part.first s c w k >>= rest ∧
    ∀ l, (part.via l).check s c w n none = (part.via l).first s c w none >>= rest := ⟨_, rfl, fun _ => rfl⟩
theorem first_kept {part : Committed ℕ S} {l c w x} (e : Check.at h ((part.via l).first s c w none) = some x) : Check.at h (part.first s c w (some ((part.keep c w).evaluate h))) = some x := by
  simp only [Committed.first, Reading.at_whole, Reading.at_bind, Reading.at_read, Reading.at_liftM, Reading.at_guard, Option.bind_some, if_true, reduceCtorEq, if_false, finished, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Reading.at_pure] at e ⊢
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, _, ⟨g, rfl⟩, _, -, rfl⟩, -, rfl⟩ := e
  exact ⟨_, ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, _, ⟨c, rfl⟩, _, ⟨d, rfl⟩, _, ⟨g, rfl⟩, ((), []), rfl, rfl⟩, rfl, rfl⟩
variable {H : ByteArray → ByteArray} {C : ByteArray → ℕ → Drawn} (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h)
  (hC : ∀ state count i, (C state count).num i = if i < count then number ((Cell.value (L state) (.place i)).evaluate h) else 0)
include hH hC in
theorem linked_eq (part : Committed ℕ S) (l : LinkProof ℕ) {once again} (e : ∀ o, part.rounds s o = (once o).rounds) (e' : ∀ o, l.rounds s o = (again o).rounds) (c w later n) :
    ((Check.at h (part.resolve l s c (L w) none (Option.map L later) none)).bind fun q => Check.at h (part.check s c q.1 (L n) q.2)) = linked H C part l.label once again c w later n := by
  have hd (a : ByteArray) : (L (a.extract 0 1)).head? = (L a).head? := by simp [L, ByteArray.extract, ByteArray.copySlice, List.head?_take]
  simp only [Committed.resolve, linked, hd, Check.at_bind, Check.at_guard]
  split; swap; rfl
  cases later with
  | none => exact link_eq hH hC part e ..
  | some f =>
    simp only [Option.map_some, Check.at_bind, Check.at_guard, Option.bind_some, first_eq hH hC part e, Check.at_liftM, Check.at_pure]
    by_cases g : (L f).head? = some 1 <;> simp only [g, if_true, if_false, true_and, false_and, Option.bind_some, Option.bind_none]
    cases first H C part once c w; rfl
    refine Eq.trans ?_ (link_eq hH hC (part.via l) e' c f n)
    obtain ⟨rest, a, b⟩ := check_first (s := s) part c (L f) (L n) (some ((part.keep c (L f)).evaluate h))
    rw [b, Check.at_bind, Option.bind_some]
    cases x : Check.at h ((part.via l).first s c (L f) none); rfl
    simp only [Option.bind_some, a, Check.at_bind, first_kept x]
variable {O : Type} {model : Committed ℕ W} {guard : Committed ℕ G} {configuration : Bytes} {slots masks masks' : ℕ} {rounds : List Bytes → Bytes → Bytes → Bytes → Rounds ℕ O} {tests : O → Tests V} {pieces : List Bytes}
  {g : ProofFiles} {cs : Commitment × Commitment} {later : LinkFiles} {a b : Option (Link ℕ)} {fast : Bytes → Bytes → Bytes → Q ℕ (Tests V)} {f : ByteArray}
local notation "P" => shaped O model (some guard) configuration slots masks masks' rounds tests pieces
variable {l l' : LinkProof ℕ} (e : ∀ o d d', (fast o d d').rounds = mapped tests (rounds ((drawString pieces).evaluate h) o d d')) (bare : model.publicFiles = []) (hf : g.batch = L f)
  (ha : ((Check.at h (model.resolve l ((drawString pieces).evaluate h) cs.1 g.weights none later.1 none)).bind fun q => Check.at h (model.check ((drawString pieces).evaluate h) cs.1 q.1 g.names q.2)) = a)
  (hb : ((Check.at h (guard.resolve l' ((drawString pieces).evaluate h) cs.2 g.safeguardWeights none later.2 none)).bind fun q => Check.at h (guard.check ((drawString pieces).evaluate h) cs.2 q.1 g.safeguardNames q.2)) = b)
include hH hC e bare hf ha hb
theorem resolved {β : Type} {k : ProofFiles × KeptDigests → Check β} {k'} (hk : ∀ w w' kept found, let g' := { g with weights := w, safeguardWeights := w' }
      (Check.at h ((P).checkBatch cs g' kept)).map (Prod.map id tests) = found → Check.at h (k (g', kept)) = found.bind k') :
    Check.at h ((P).resolve ⟨l, l'⟩ cs g later >>= k) = (a.bind fun a => b.bind fun b => batch H C configuration a b fast f).bind k' := by
  subst ha hb
  simp only [Protocol.resolve, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_pure]
  cases Check.at h (model.resolve l ((drawString pieces).evaluate h) cs.1 g.weights none later.1 none); rfl
  cases Check.at h (guard.resolve l' ((drawString pieces).evaluate h) cs.2 g.safeguardWeights none later.2 none); simp
  exact hk _ _ _ _ (batch_eq hH hC e bare hf rfl rfl)
theorem receipt_linked {prompt output x} (hc : cs.2 = g.safeguardCommitment) (hx : g.client = L x) : Check.at h ((P).checkLinked ⟨l, l'⟩ false cs.1 prompt output g later) =
    (a.bind fun a => b.bind fun b => batch H C configuration a b fast f).bind fun q => receipt H slots masks q prompt output x := by
  obtain ⟨c, c'⟩ := cs; cases hc
  exact resolved hH hC e bare hf ha hb fun _ _ _ _ e => receipt_at hH e hx
theorem reports_linked (fs : List ByteArray) : Check.at h ((P).bitCheckLinked ⟨l, l'⟩ cs g later (fs.map L)) =
    (a.bind fun a => b.bind fun b => batch H C configuration a b fast f).bind fun q => allShownBits H slots masks' q fs :=
  resolved hH hC e bare hf ha hb fun _ _ _ _ e => reports_eq hH e fs
end KL.File
