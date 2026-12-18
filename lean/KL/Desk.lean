-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Desk.lean: batch, clients and bit check on arrays of bytes, with or without a safeguard; the batch is checked once. -/
import KL.FileRun
namespace KL.File
open FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L L_toByteArray)

/-- What a batch leaves for clients and bit checks. -/
structure Tests (V : Type) where
  holds : (slot : ℕ) → (masks : Bytes) → (prompt output : List Token) → Bool
  verdict : (slot : ℕ) → (masks : Bytes) → Option V
def noLink : Link ℕ := ⟨List.replicate 96 0, [], ([], [])⟩
section
variable {V : Type} (H : ByteArray → ByteArray) (C : ByteArray → ℕ → Drawn)
def batch (configuration : Bytes) (model guard : Link ℕ) (rounds : Bytes → Bytes → Bytes → Q ℕ (Tests V)) (f : ByteArray) : Option (Bytes × Tests V) := whole f do
  let options ← takeL f 2
  let slotsRoot ← takeL f 32
  let free ← takeL f 32
  pure (slotsRoot, ← (rounds options model.data.1 guard.data.1).start H C f "batch" (configuration ++ [] ++ model.statement ++ options ++ slotsRoot ++ free ++ guard.statement) (model.roots ++ guard.roots))
variable (slots masks : ℕ) (q : Bytes × Tests V)
def receipt (prompt output : List Token) (f : ByteArray) : Option Unit := whole f do
  let form ← takeL f 1
  let slot ← takeL f 4
  let otherSeals ← takeL f 64
  let salt ← takeL f 40
  let masks ← takeL f masks
  let reply ← (if form = [0] then do
      let salt ← takeL f 40
      let mask ← takeL f 20
      pure (hashL H (tagged 23 (salt ++ mask)), some mask)
    else failure)
  pathL H f slots q.1 (number slot) (tagged 22 (hashL H (tagged 6 (salt ++ masks ++ [] ++ reply.1 ++ wordBytes prompt.tail ++ wordBytes output)) ++ otherSeals))
  guard (q.2.holds (number slot) masks prompt output)
def shownBits (f : ByteArray) : Option (ℕ × V) := whole f do
  let slot ← takeL f 4
  let otherSeals ← takeL f 64
  let salt ← takeL f 32
  let masks ← takeL f masks
  pathL H f slots q.1 (number slot) (tagged 22 (otherSeals ++ hashL H (tagged 24 (salt ++ masks))))
  match q.2.verdict (number slot) masks with
  | some verdict => pure (number slot, verdict)
  | none => failure
def allShownBits (evidence : List ByteArray) : Option (List (ℕ × V)) :=
  (((evidence.map fun f => Task.spawn fun _ => shownBits H slots masks q f).map Task.get).mapM id : Option _).bind fun l => if (l.map (·.1)).Perm (List.range slots) then some l else none
end

def mapped {α β : Type} (f : α → β) : Rounds ℕ α → Rounds ℕ β
  | .accept a => .accept (f a)
  | .reject => .reject
  | .message n k => .message n fun x => mapped f (k x)
  | .oracle n s k => .oracle n s (mapped f k)
  | .coins n k => .coins n fun x => mapped f (k x)
  | .draw n k => .draw n fun x => mapped f (k x)
  | .query n s m k => .query n s m fun x => mapped f (k x)
  | .work n k => .work n (mapped f k)
variable {h : Hash} {H : ByteArray → ByteArray} {C : ByteArray → ℕ → Drawn} {W S V : Type}
theorem run_mapped {α β : Type} (f : α → β) (r : Rounds ℕ α) : ∀ t roots file, Reading.at h ((mapped f r).run t roots) file = (Reading.at h (r.run t roots) file).map (Prod.map f id) := by
  induction r <;> intro t roots file <;> simp only [mapped, Rounds.run, Reading.at_bind, Option.map_bind, comp_def, *] <;> rfl
/-- The protocols of the kernel. -/
@[reducible] def shaped (O : Type) (model : Committed ℕ W) (safeguard : Option (Committed ℕ S)) (configuration : Bytes) (slots masks masks' : ℕ)
    (rounds : List Bytes → Bytes → Bytes → Bytes → Rounds ℕ O) (tests : O → Tests V) (pieces : List Bytes := []) : Protocol W S V :=
  { Name := ℕ, Outcome := O, Proof := ProofFiles, files := id, randomString := pieces, model, safeguard, configuration, label := "batch", slots, prompts := ⟨List.tail, fun _ => [], List.tail⟩
    rounds := fun s o d d' => rounds s o d.1 d'.1, maskLength := fun _ => masks, holds := fun _ o slot m _ => (tests o).holds slot m, verdictMaskLength := masks', verdict := fun o => (tests o).verdict }
variable (hH : ∀ x, L (H x) = (Compiler.hash (L x)).evaluate h) (hC : ∀ state count i, (C state count).num i = if i < count then number ((Cell.value (L state) (.place i)).evaluate h) else 0)
  {O : Type} {model : Committed ℕ W} {safeguard : Option (Committed ℕ S)} {configuration : Bytes} {slots masks masks' : ℕ} {rounds : List Bytes → Bytes → Bytes → Bytes → Rounds ℕ O} {tests : O → Tests V} {pieces : List Bytes}
  {g : ProofFiles} {found : Option (Bytes × Tests V)}
local notation "P" => shaped O model safeguard configuration slots masks masks' rounds tests pieces
local notation "theString" => DeterministicOracleAlgorithm.evaluate h (drawString pieces)
include hH
theorem receipt_at {c prompt output f kept} (e : (Check.at h ((P).checkBatch (c, g.safeguardCommitment) g kept)).map (Prod.map id tests) = found) (hf : g.client = L f) :
    Check.at h ((P).checkClient false c prompt output g kept) = found.bind fun q => receipt H slots masks q prompt output f := by
  rw [Protocol.checkClient, Check.at_bind, ← e, Option.bind_map]
  refine congrArg _ (funext fun q => ?_)
  simp only [hf]
  refine (Sim.whole (f := id) ?_).trans Option.map_id'
  refine Sim.bind (takeL_sim _) fun form => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ =>
      Sim.bind (f := id) ?_ fun _ => .ask <| .ask <| Sim.bind (f := id) (by rw [hashL_eq hH]; exact pathL_sim hH _ _ _ _) fun _ => .guard .rfl
  simp only [id]
  split
  · exact Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => .ask (.pure (by rw [hashL_eq hH]; rfl))
  · exact fun _ => by simp; rfl
theorem receipt_eq {c prompt output f} (e : (Check.at h ((P).checkBatch (c, g.safeguardCommitment) g (none, none))).map (Prod.map id tests) = found) (hf : g.client = L f) :
    ((P).verify c prompt output g).evaluate h = (found.bind fun q => receipt H slots masks q prompt output f).isSome :=
  (evaluate_bind ..).trans (congrArg Option.isSome (receipt_at hH e hf))
theorem reports_eq {cs kept} (e : (Check.at h ((P).checkBatch cs g kept)).map (Prod.map id tests) = found) (fs : List ByteArray) :
    Check.at h ((P).bitCheck cs g (fs.map L) kept) = found.bind fun q => allShownBits H slots masks' q fs := by
  rw [Protocol.bitCheck, Check.at_bind, ← e, Option.bind_map]
  refine congrArg _ (funext fun q => ?_)
  simp only [Check.at_bind, Check.at_mapM, List.mapM_map, List.map_map, comp, allShownBits]
  congr 1
  · congr 1; funext f
    refine (Sim.whole (f := id) ?_).trans Option.map_id'
    refine Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ =>
      .ask <| .ask <| Sim.bind (f := id) (by rw [hashL_eq hH]; exact pathL_sim hH _ _ _ _) fun _ => ?_
    simp only [id, Prod.map]
    cases (tests q.2).verdict _ _; exacts [.fail, .pure rfl]
  · funext l; simp only [Check.at_guard]; split <;> rfl
include hC
theorem batch_at (fast : _ → _ → _ → Q ℕ (Tests V)) (f) (a b : Link ℕ) : Check.at h (Reading.whole (L f) do
      let o ← read 2; let r ← read 32; let free ← read 32
      pure (r, ← (fast o a.data.1 b.data.1).rounds.start "batch" (configuration ++ [] ++ a.statement ++ o ++ r ++ free ++ b.statement) (a.roots ++ b.roots))) = batch H C configuration a b fast f :=
    (Sim.whole (f := id) (by exact Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (takeL_sim _) fun _ => Sim.bind (start_sim hH hC _ _ _ _) fun _ => .pure rfl)).trans Option.map_id'
theorem batch_congr {q q' : _ → _ → _ → Q ℕ (Tests V)} (e : ∀ o d d', (q o d d').rounds = (q' o d d').rounds) (a b f) : batch H C configuration a b q f = batch H C configuration a b q' f := by
  simp only [← batch_at hH hC, e]
theorem batch_eq {cs : Commitment × Commitment} {fast f} {kept : KeptDigests} {a b : Option (Link ℕ)} (e : ∀ o d d', (fast o d d').rounds = mapped tests (rounds theString o d d')) (bare : model.publicFiles = []) (hf : g.batch = L f)
    (ha : Check.at h (model.check theString cs.1 g.weights g.names kept.1) = a) (hb : safeguard.elim (some noLink) (fun part => Check.at h (part.check theString cs.2 g.safeguardWeights g.safeguardNames kept.2)) = b) :
    (Check.at h ((P).checkBatch cs g kept)).map (Prod.map id tests) = a.bind fun a => b.bind fun b => batch H C configuration a b fast f := by
  rw [Protocol.checkBatch, Check.at_bind, Check.at_liftM, Option.bind_some, Check.at_bind, Option.map_bind]
  refine congrArg₂ _ ha (funext fun a => ?_)
  rw [comp, Check.at_bind, Option.map_bind]
  refine congrArg₂ _ (by cases safeguard <;> exact hb) (funext fun b => ?_)
  have := batch_at hH hC (configuration := configuration) fast f a b
  have fin {α β : Type} (f : α → β) (x : Option (α × Bytes)) : (finished x).map f = finished (x.map (Prod.map f id)) := by cases x <;> simp [finished]
  simp only [← this, hf, comp, Reading.at_whole, fin, e, Rounds.start, Reading.at_bind, Reading.at_liftM, run_mapped, Option.map_bind, Option.bind_map, comp_def, Option.bind_some, Reading.at_pure,
    Committed.fileHashes, bare]
  rfl
end KL.File
