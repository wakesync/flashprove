-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NamedGame.lean: verdicts are sound by name at the error for equal files. After FaceProof/ChargedOnce/Verdicts of the library and KL/FinalAny (offRule). -/
import KL.NamedRun
import KL.AnyFiles
import KL.GuardModes
noncomputable section
namespace KL.ByName
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {W G V : Type} {h : Hash}
theorem split_at {α β} {B : Check α} {E : Check (α × β)} (split : B = E >>= fun x => pure x.1) : Check.at h B = (Check.at h E).map (·.1) ∧ Check.asked h B = Check.asked h E := by
  rw [split, Check.at_bind, Check.asked_bind]; cases Check.at h E <;> exact ⟨rfl, List.append_nil _⟩
abbrev named {α : Type} (r : Option (α × Transcript)) : Option Bytes := r.bind fun last => if last.2.pending = [] then some last.2.state else none
theorem listed_quiet (a x) : Silent (Compiler.asks h (listed a x)) ∧ FewAlg (listed a x) 1 Any := by
  rcases a with _ | a; · exact ⟨silent_nil, trivial⟩
  cases x; · exact ⟨silent_nil, trivial⟩
  refine ⟨fun y m => ?_, by decide, fun _ => trivial⟩
  simp only [listed, asks_bind, asks_hash, asks_pure, List.append_nil, List.mem_singleton] at m
  rw [m, use_tagged (by omega)]; omega
/-- One check of a batch, and then the tests of a client, the bit check's reading and the line. -/
def onceBy (P : Protocol W G V) (E : Check ((Bytes × P.Outcome) × Transcript)) (files : ProofFiles) (prompts : List (List Token)) (output : List Token) (evidence : List Bytes) (further : Bytes) :=
  E.run >>= fun r => listed (named r) further >>= fun line =>
    P.thenAll (OptionT.mk (pure (r.map (·.1)))) false prompts output files evidence >>= fun rest => pure (line, rest)
section
variable {P : Protocol W G V} {E : Check ((Bytes × P.Outcome) × Transcript)} {batch : Check (Bytes × P.Outcome)} {files : ProofFiles} {prompts : List (List Token)} {output : List Token} {evidence : List Bytes} {further : Bytes}
  (split : batch = E >>= fun x => pure x.1)
local notation "last" => Check.at h E
include split
theorem by_eq : (onceBy P E files prompts output evidence further).evaluate h = ((listed (named last) further).evaluate h, (P.thenAll batch false prompts output files evidence).evaluate h) ∧
    ∃ more, Silent more ∧ Compiler.asks h (P.thenAll batch false prompts output files evidence) = Check.asked h batch ++ more ∧
      Compiler.asks h (onceBy P E files prompts output evidence further) = Check.asked h batch ++ (Compiler.asks h (listed (named last) further) ++ more) := by
  simp only [onceBy, evaluate_bind, evaluate_pure, asks_bind, asks_pure, thenAll_evaluate, thenAll_asks, split_at split, List.append_nil]
  refine ⟨rfl, _, ?_, rfl, rfl⟩
  cases Option.map _ last with
  | none => exact silent_nil
  | some b =>
    refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent _ false p _ _ b h y hy, ?_⟩
    split; exacts [fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent _ b file h y hy, silent_nil]
theorem by_bound {A n slots} (few : batch.run.asExperimentStep.QueryBound A) (small : P.slots ≤ slots ∧ slots ≤ 2 ^ 32) (wide : prompts.length ≤ n) :
    (onceBy P E files prompts output evidence further).asExperimentStep.QueryBound (A + (1 + (n * 35 + slots * 34))) := by
  rw [split, OptionT.run_bind, Option.elimM] at few
  refine bound_swap (fun r m _ => ?_) _ _ few
  have one := FewAlg.queryBound (listed_quiet (h := fun _ _ => false) (named r) further).2
  rw [← bind_pure (listed ..)] at one
  refine ManyProofsKit.qb_mono (Nat.le_add_left ..) (bound_swap (fun line k _ => ?_) _ _ one)
  have := thenAll_bound (protocol := P) (check := OptionT.mk (pure (r.map (·.1)))) (rest := fun _ => failure) (A := k) (textOnly := false) (o := output) (files := files) (evidence := evidence) (by cases r <;> cases k <;> trivial) small wide
  rw [← bind_pure (Protocol.thenAll ..), add_assoc] at this
  exact bound_swap (k := 0) (fun _ m _ => by cases m <;> trivial) _ _ this
theorem by_read (slot) : (Check.at h (batch >>= P.bitCheckRest evidence)).bind (·.lookup slot) = (P.together ((onceBy P E files [] [] evidence further).evaluate h).2.2).bind (·.lookup slot) := by
  rw [(by_eq split).1, ← thenAll_read, ← Check.at_bind]
theorem by_costs {H : Game.Log} {N} [DecidableEq N] {Z : Family N} {g B} (l : Logged h H (Compiler.asks h (onceBy P E files prompts output evidence further))) (k : Check.Costs h H (Z.weight g H) batch B) :
    ((Compiler.asks h (onceBy P E files prompts output evidence further)).map (Z.weight g H)).sum ≤ B := by
  obtain ⟨-, rest, quiet, -, d⟩ := by_eq (h := h) split (files := files) (prompts := prompts) (output := output) (evidence := evidence) (further := further)
  rw [d] at l ⊢; rw [List.map_append, List.sum_append, Family.weight_silent _ _ H (silent_append.2 ⟨(listed_quiet ..).1, quiet⟩), add_zero]; exact k (logged_append.1 l).1
variable {X : Bytes → List Dig} {H : Game.Log} (good : Game.Good X H) (lg : Logged h H (Compiler.asks h (onceBy P E files prompts output evidence further))) {root : Bytes} {outcome : P.Outcome} (ran : Check.at h batch = some (root, outcome))
include good lg ran
theorem by_reads {slot v} (e : (P.together ((onceBy P E files prompts output evidence further).evaluate h).2.2).bind (·.lookup slot) = some v) {Fits} (n x) :
    SealedAt P.prompts Fits P.slots n H (Dig.ofBytes root) slot x → P.verdict outcome slot x.verdictMasks = some v := by
  obtain ⟨a, more, -, b, d⟩ := by_eq (h := h) split (files := files) (prompts := prompts) (output := output) (evidence := evidence) (further := further)
  rw [a, thenAll_evaluate, ran] at e; rw [thenAll_asks, ran] at b; rw [d, ← List.append_cancel_left b] at lg
  simp only [logged_append, Option.elim_some] at lg e
  obtain ⟨verdicts, ht, hl⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨vs, hm, hp⟩ := Option.bind_eq_some_iff.1 ht
  obtain rfl := Option.some.inj (Option.ite_none_right_eq_some.1 hp).2
  have within := mem_of_lookup_nat hl
  by_cases z : evidence.length = P.slots; swap
  · rw [if_neg z, List.mapM_nil] at hm; cases hm; cases within
  rw [if_pos z, option_mapM_id] at hm; rw [if_pos z] at lg
  obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ within
  exact ((slot_read (protocol := P) (Check.does_of_at ef)).2 _ H good fun y hy => lg.2.2.2 y (List.mem_flatMap.2 ⟨file, mf, hy⟩)).2 _ _
omit good in
theorem by_passes {q} (e : (q, true) ∈ ((onceBy P E files prompts output evidence further).evaluate h).2.1) :
    ∃ qs, Check.Does h (P.clientRest false q output files (root, outcome)) () qs ∧ Logged h H qs := by
  obtain ⟨a, more, -, b, d⟩ := by_eq (h := h) split (files := files) (prompts := prompts) (output := output) (evidence := evidence) (further := further)
  rw [a, thenAll_evaluate, ran] at e; rw [thenAll_asks, ran] at b; rw [d, ← List.append_cancel_left b] at lg
  simp only [logged_append, Option.elim_some] at lg e
  obtain ⟨_, hq, z⟩ := List.mem_map.1 e
  obtain ⟨rfl, pass⟩ := Prod.mk.inj z
  obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
  exact ⟨_, Check.does_of_at pass, fun y hy => lg.2.2.1 y (List.mem_flatMap.2 ⟨_, hq, hy⟩)⟩
omit good ran in
theorem by_named (e : ((onceBy P E files prompts output evidence further).evaluate h).1.isSome) : ∃ b u qs, Check.Does h E (b, u) qs ∧ Logged h H qs ∧
    Check.Does h batch b qs ∧ u.pending = [] ∧ Logged h H (Compiler.asks h (listed (some u.state) further)) ∧ ((onceBy P E files prompts output evidence further).evaluate h).1 = (listed (some u.state) further).evaluate h := by
  obtain ⟨a, more, -, -, d⟩ := by_eq (h := h) split (files := files) (prompts := prompts) (output := output) (evidence := evidence) (further := further)
  have k := split_at (h := h) split
  rw [a] at e ⊢; rw [d, logged_append, logged_append, k.2] at lg
  rcases z : last with _ | ⟨b, u⟩ <;> rw [z] at e lg k; · cases e
  by_cases p : u.pending = []; swap; · rw [named, Option.bind_some, if_neg p] at e; cases e
  rw [named, Option.bind_some, if_pos p] at lg ⊢
  exact ⟨b, u, _, Check.does_of_at z, lg.1, k, p, lg.2.1, rfl⟩
end
end KL.ByName
