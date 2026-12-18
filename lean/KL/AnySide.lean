-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnySide.lean: the compiler's lemmas on one commitment, asked only of inputs that begin with its own bytes. After FaceProof/RoundLink, TieIop/Costs, TieLinks/Side and ChargedOnce/Game of the library. -/
import FaceProof.ChargedOnce.Verdicts
import KL.PathsOnce
set_option autoImplicit false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {Name Secret : Type} [DecidableEq Name] {h : Hash} {H : Log}
theorem game (Z : Family Name) {k : ℕ} (few : ∀ x, (Z.X x).length ≤ max 5 k)
    {Fine : Game.Fn → Prop} {string B : ℝ≥0∞} (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) {C X R State ρ : Type} (one two : C → Commitment) {cq pq V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty X R} {answer : C → X → DeterministicOracleAlgorithm R}
    {res : C → QueryLog → List (X × R) → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hp : ∀ c s, (party c s).Bound pq n) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c s log (sent : List X) H, (party c s).Sends (fun x => (answer c x).evaluate h) sent →
      (∀ d ∈ [one c, two c], Ended Z.X (cq + pq) h d log (sent.flatMap fun x => asks h (answer c x)) H) → Fine (short (fn h)) →
      res c log (sent.map fun x => (x, (answer c x).evaluate h)) ∈ E →
      ¬ Z.Clean (short (fn h)) H ∧ ∑ y ∈ (sent.flatMap fun x => asks h (answer c x)).toFinset, Z.weight (short (fn h)) H y ≤ B) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)) E
      ≤ ((cq + pq : ℕ) : ℝ≥0∞) * Z.bound + B + string + collisionErrorAt k (cq + pq + n * V) := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := Z.fair (((cq + pq : ℕ) : ℝ≥0∞) * Z.bound + B)
  let a' : Alg ρ := committer.withQueryLog.bind fun a =>
    .query (bitsOfBytes ((digOfDigest (one a.1.1)).bytes ++ (digOfDigest (two a.1.1)).bytes)) fun _ =>
      ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' E) ?_
  · refine congrArg (eventProbability · E) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c st log xs u,
      Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h ((party c st).interact (answer c)) (bitsOfBytes ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) :: xs) u ys ∧
      r = res c log u := fun h r ys e => by
    obtain ⟨⟨⟨c, st⟩, log⟩, xs, e1, e⟩ := reach_bind e
    obtain ⟨u, ws, e2, rfl, rfl⟩ := reach_bind (a := (party c st).interact (answer c)) e
    obtain ⟨e1, e0⟩ := reach_log e1
    exact ⟨c, st, log, xs, u, e1, by rw [← preimage_eq, e0]; simp, e2, rfl⟩
  refine (fair_prob_le (N := cq + pq + n * V + 1) few fair bound {g | ¬ Fine g} (fun h r ys e => ?_) fun h r ys e m nt k => ?_).trans ?_
  · obtain ⟨c, st, log, xs, u, e1, -, e2, -⟩ := cut h r ys e
    obtain ⟨-, -, -, len, -⟩ := party_path (hv c) (hp c st) e2
    have := (e1.bound hc).2
    simp only [List.length_cons, List.length_nil] at *; omega
  · obtain ⟨c, st, log, xs, u, e1, e0, e2, rfl⟩ := cut h r ys e
    obtain ⟨sent, rfl, l, -, lg, ac⟩ := party_path (hv c) (hp c st) e2
    have sends := party_sends e2
    rw [List.map_map, show ((fun x : X × R => x.1) ∘ fun x => (x, (answer c x).evaluate h)) = id from rfl, List.map_id] at sends
    have s2 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s2
    have both : ∀ d ∈ [one c, two c], Ended Z.X (cq + pq) h d log (sent.flatMap fun x => asks h (answer c x)) (logOf h ys) := fun d md => by
      refine ⟨k, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => ?_⟩, fun φ top w t z p => ?_⟩
      · have pl : digOfDigest d ∈ places Z.X ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) := by
          rcases List.mem_pair.1 md with rfl | rfl
          exacts [(both_places _ _).1, (both_places _ _).2.1]
        have q' := k.mem_of_seen s2 q (seen_place ((of_logOf xs).mem_push _) pl)
        have k' := k.mono s2
        unfold push at q' k'
        split at q'
        · exact q'
        · next n =>
          rw [if_neg n] at k'
          refine (List.mem_cons.1 q').resolve_left fun z => k'.2.1 (Finset.mem_union_left _ ?_)
          rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl
      · rw [Nat.cast_add, add_mul]
        refine (ac φ top w t p).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
        have first : sumL φ (logOf h xs) ≤ cq * top := by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1
        rw [logOf_bytes, push]
        split
        · exact first
        · rw [sumL, z _ (by
            simp only [site, List.headD_cons]
            rw [use_even (by simp [Dig.length_bytes])]; omega), zero_add]; exact first
    obtain ⟨shown, cost⟩ := cover h c st log sent _ sends both (not_not.1 nt) m
    have spent := ((both _ List.mem_cons_self).once _ _ _ (Z.price_le _) (fun _ => Z.price_silent _) fun _ => Z.price_le_weight _).trans (add_le_add le_rfl cost)
    by_contra n
    exact shown fun τ s b => n (bad _ _ τ spent s b)
  · rw [collisionAt_eq]
    refine (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans (le_of_eq ?_)
    ring

def further (p : Spot Name) (extra : List (Name × Oracle)) : Spot Name := { p with oracles := p.oracles ++ extra }
/-- Committed.EstablishesAt with further oracles. -/
def Establishes (part : Committed Name Secret) (extra : List (Name × Oracle)) (string : List Bytes) (errors : Bytes → List ℝ≥0∞) (est : Oracle → Prop) (tied : Oracle → Bytes × Bytes → Oracle → Prop) (anchor : Oracle) (point : Bytes) : Prop :=
  ∀ options root answer (copies : ℕ → Oracle), root.length = 32 → answer.length = part.answerLength → (∀ copy, part.copy.2.Holds (copies copy)) → (part.rounds string options).Enforces
    (fun index => est (sampled (point ++ answer) anchor) ∧ part.tiesClaim tied (sampled (point ++ answer) anchor) copies index) ([(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] ++ extra) (errors options)
/-- The family starts the proof and the sample of this commitment at its inputs. The proof may query words under more roots. -/
structure Begun (Z : Family Name) (h : Hash) (H : Log) (part : Committed Name Secret) (string : List Bytes) (Sep : Oracle → Bytes → Prop) (errors : Bytes → List ℝ≥0∞) (claim : Oracle → (ℕ → Oracle) → Bytes → Prop)
    (more : List (Name × TreeShape × Bytes) := []) : Prop where
  regular : part.anchor.2.Regular ∧ part.copy.2.Regular ∧ ∀ o, (part.rounds string o).Regular Z.bound (errors o) 0 0
  proof : ∀ r : Bytes, r.length = 32 * part.publicFiles.length + 66 → let x := firstInput part.label (part.configuration ++ r)
    digAt x (part.at + 2) ∈ Z.X x ∧ digAt x (part.at + 34) ∈ Z.X x ∧ ∀ d L, (x, d) :: L <:+ H → Z.start (short (fn h)) ((x, d) :: L) = further (part.spotOf string errors claim ((x, d) :: L) x) (oraclesAt H more)
  point : ∀ r : Bytes, r.length = 32 → let x := firstInput part.sampleLabel (r ++ part.sampleFrame)
    digAt x part.pointAt ∈ Z.X x ∧ ∀ d L, (x, d) :: L <:+ H → Z.start (short (fn h)) ((x, d) :: L) = part.pointSpot Sep Z.bound ((x, d) :: L) x
  trees : ∀ e ∈ more, e.2.1.Regular := by exact nofun
namespace Begun
variable {Z : Family Name} {part : Committed Name Secret} {string Sep errors claim more} {B : ℝ≥0∞} (k : Begun Z h H part string Sep errors claim more) (good : Game.Good Z.X H)
include k good
theorem first_sound (of : Of (fn h) H) (sample : part.Samples Sep Z.bound)
    (enforces : ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Sep anchor point → ∀ options root answer (copies : ℕ → Oracle), root.length = 32 →
      answer.length = part.answerLength → (∀ copy, part.copy.2.Holds (copies copy)) → (part.rounds string options).Enforces
        (claim (sampled (point ++ answer) anchor) copies) ([(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] ++ oraclesAt H more) (errors options))
    {c : Commitment} {weights : Bytes} {r : Bytes × Bytes × Bytes} {qs : List Bytes} (r1 : Check.Does h (Paths.firstWith part more string c weights) r qs) (logged : Logged h H qs) :
    (∃ a : Bytes, a.length = 66 ∧ r.1 = a ++ r.2.2) ∧ r.2.2.length = part.indexLength ∧ ∃ y, (y, digOfDigest c) ∈ H ∧ use y = 7 ∧
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → claim (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes r.2.1)) r.2.2) := by
  obtain ⟨head, root', index'⟩ := r
  unfold Paths.firstWith at r1
  rw [Reading.does_whole] at r1
  rw [Reading.read_bind] at r1
  obtain ⟨options, _, lo, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨anchor, _, la, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨copies, _, lc, rfl, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨index, _, li, rfl, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.guard_bind] at r1
  obtain ⟨⟨-, ec⟩, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.does_bind] at r1
  obtain ⟨_, _, q3, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_pure] at r3
  obtain ⟨e, rfl, rfl⟩ := r3
  obtain ⟨rfl, rfl, rfl⟩ : head = _ ∧ root' = _ ∧ index' = _ := by simpa only [Prod.mk.injEq] using e
  rw [Reading.does_bind] at r1
  obtain ⟨tree, _, _, _, r0, r1, rfl⟩ := r1
  obtain ⟨salt, answer, -, -, ltree, lans, -, -, ea, rfl⟩ := does_unseal.1 r0
  rw [Reading.does_bind] at r1
  obtain ⟨found, _, q4, _, r1, r3, rfl⟩ := r1
  rw [Reading.does_guard] at r3
  obtain ⟨rfl, rfl, rfl⟩ := r3
  simp only [Committed.commitment, asks_bind, asks_digestOf, logged_append, logged_cons, logged_nil, evaluate_bind,
    evaluate_digestOf, and_true, List.append_nil] at logged ec ⊢
  obtain ⟨⟨-, l7⟩, -, ⟨l1, l0⟩, l4⟩ := logged
  have lsample : ((part.point tree).evaluate h ++ answer).length = 32 + part.answerLength := by
    rw [List.length_append, point_length, lans]
  have opened := openAt_seal good l1 ltree lsample
  have sealed := oracleAt_seal good l1 (by rw [List.length_append, ltree, lsample]; omega)
  rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened sealed
  clear ea
  generalize hfh : part.fileHashes.evaluate h = fh at *
  have lf : fh.length = 32 * part.publicFiles.length := hfh ▸ fileHashes_length part
  set st := part.configuration ++ fh ++ options ++ anchor ++ root' with hst
  have xo : ((firstInput part.label st).drop part.at).take 2 = options := by
    rw [show st = (part.configuration ++ fh) ++ (options ++ (anchor ++ root')) by simp [hst]]
    exact first_take _ _ _ _ (by simp [Committed.at, lf]) lo
  have xa : digAt (firstInput part.label st) (part.at + 2) = Dig.ofBytes anchor := by
    rw [show st = (part.configuration ++ fh ++ options) ++ (anchor ++ root') by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo]; omega) la
  have xc : digAt (firstInput part.label st) (part.at + 34) = Dig.ofBytes root' := by
    rw [show st = (part.configuration ++ fh ++ options ++ anchor) ++ (root' ++ []) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo, la]; omega) lc
  have places := k.proof (fh ++ options ++ anchor ++ root') (by simp [lf, lo, la, lc]); rw [show part.configuration ++ (fh ++ options ++ anchor ++ root') = st by simp [hst]] at places
  obtain ⟨okA, okC, reg⟩ := k.regular
  obtain ⟨-, sound0⟩ := Z.start_sound good of (errors := [Z.bound])
    (claim := Sep (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (does_sampling (part := part) tree []) l0 (by simp)
    ⟨by decide, by simp, fun _ => trivial⟩ fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree :=
        first_digAt _ [] _ _ rfl ltree
      rw [(k.point tree ltree).2 _ _ s, Committed.pointSpot, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (k.point tree ltree).1)) okA, xt]
      rfl
  obtain ⟨-, sound⟩ := Z.start_sound good of (errors := errors options) r1 l4 (List.forall_mem_append.2 ⟨by simpa [seal_regular] using okA, k.trees⟩) (reg _) fun d L s => by
    have m := seen_place (List.mem_cons_self (a := (firstInput part.label st, d)) (l := L)) (extra_mem places.1)
    rw [places.2.2 _ _ s, Committed.spotOf, ← openAt_stable good s m okA, ← oracleAt_stable good s m (seal_regular part),
      ← copyAt_stable good s (seen_place List.mem_cons_self (extra_mem places.2.1)) okC, xo, xa, xc, opened]
    simp only [oraclesAt, List.map_append]; rfl
  subst ec
  refine ⟨⟨_, by simp [lo, la, lc], rfl⟩, li, _, l7, use_tagged (by omega) _, fun nb => ?_⟩
  · have ya : digAt (tagged 7 (part.frame ++ fh ++ anchor)) part.rootAt = Dig.ofBytes anchor := by
      rw [← List.append_nil anchor, tagged_digAt 7 _ _ _ (by simp [Committed.rootAt, lf]) la, List.append_nil]
    have enf := enforces _ _ (oracleAt_holds _ _ _) (point_length part tree) (sound0 nb (sample _ (oracleAt_holds _ _ _))) options tree answer
      (part.copyAt H (Dig.ofBytes root')) ltree lans fun _ => oracleAt_holds _ _ _
    rw [ya, opened]
    exact sound nb (by simpa only [oraclesAt, List.map_append, List.map_cons, List.map_nil, sealed] using enf)
variable (bad : ¬ Z.Clean (short (fn h)) H)
include bad
theorem point_costs {tree : Bytes} (lt : tree.length = 32) (lg : Logged h H (asks h (part.point tree))) :
    ((asks h (part.point tree)).map (Z.weight (short (fn h)) H)).sum ≤ Z.bound := by
  have e : Reading.asked h ((sampling Name).start part.sampleLabel (tree ++ part.sampleFrame) []) [] = asks h (part.point tree) :=
    (does_sampling (part := part) tree []).2
  have := Z.start_costs good bad [] (rounds := sampling Name) (label := part.sampleLabel) (statement := tree ++ part.sampleFrame) (roots := [])
    (file := []) (errors := [Z.bound]) (claim := Sep (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (by simp)
    ⟨by decide, by simp, fun _ => trivial⟩ (fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree := first_digAt _ [] _ _ rfl lt
      rw [(k.point tree lt).2 _ _ s, Committed.pointSpot, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (k.point tree lt).1)) k.regular.1, xt]
      rfl) (e ▸ lg)
  rw [e] at this
  simpa using this
theorem unseal_costsAt (sealRoot file : Bytes) : Reading.Costs h H (Z.weight (short (fn h)) H) (part.unseal sealRoot) file Z.bound := by
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight (short (fn h)) H)).sum = 0 := fun _ => Z.weight_silent _ H
  unfold Committed.unseal
  refine (Reading.costs_bind (B := 0) (B' := Z.bound) (fun _ => le_rfl) fun a mid _ d => ?_).mono (by simp)
  refine (Reading.costs_bind (B := 0) (B' := Z.bound) (opening_costs good quiet (seal_regular part) _ _ _) fun found _ _ d => ?_).mono (by simp)
  obtain ⟨salt, content, -, lc, -, rfl, -, -⟩ := does_openSeal.1 d
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine (Reading.costs_lift (B' := 0) (k.point_costs good bad (by rw [List.length_take]; omega)) fun _ => ?_).mono (add_zero _).le
  exact Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl
theorem proof_costs (most : ∀ o, Z.bound + (errors o).sum ≤ B) {options anchor copies : Bytes} (lo : options.length = 2) (la : anchor.length = 32) (lc : copies.length = 32) (index file : Bytes) :
    Reading.Costs h H (Z.weight (short (fn h)) H) (part.unseal anchor >>= fun tree => (part.rounds string options).start part.label
      (part.configuration ++ part.fileHashes.evaluate h ++ options ++ anchor ++ copies)
      ([(part.anchor.1, part.anchor.2, tree), (part.sealName, part.sealShape, anchor)] ++ more) >>= fun found => guard (found = index)) file B := by
  refine (Reading.costs_bind (k.unseal_costsAt good bad anchor file) fun tree _ l0 r0 => ?_).mono (most options)
  obtain ⟨salt, answer, -, -, ltree, lans, -, -, ea, eq⟩ := does_unseal.1 r0
  rw [eq] at l0
  have opened := openAt_seal good (logged_cons.1 l0).1 ltree (by rw [List.length_append, point_length, lans])
  rw [← Dig.ofBytes_bytes (fn h (part.sealInput _ _)), ← ea] at opened
  clear ea eq r0
  refine Reading.costs_last ?_ fun _ _ _ => Reading.costs_hush (HushR.guard' _) fun _ => Z.weight_silent _ H
  generalize hfh : part.fileHashes.evaluate h = fh
  have lf : fh.length = 32 * part.publicFiles.length := hfh ▸ fileHashes_length part
  set st := part.configuration ++ fh ++ options ++ anchor ++ copies with hst
  have xo : ((firstInput part.label st).drop part.at).take 2 = options := by
    rw [show st = (part.configuration ++ fh) ++ (options ++ (anchor ++ copies)) by simp [hst]]
    exact first_take _ _ _ _ (by simp [Committed.at, lf]) lo
  have xa : digAt (firstInput part.label st) (part.at + 2) = Dig.ofBytes anchor := by
    rw [show st = (part.configuration ++ fh ++ options) ++ (anchor ++ copies) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo]; omega) la
  have xc : digAt (firstInput part.label st) (part.at + 34) = Dig.ofBytes copies := by
    rw [show st = (part.configuration ++ fh ++ options ++ anchor) ++ (copies ++ []) by simp [hst]]
    exact first_digAt _ _ _ _ (by simp [Committed.at, lf, lo, la]; omega) lc
  have places := k.proof (fh ++ options ++ anchor ++ copies) (by simp [lf, lo, la, lc]); rw [show part.configuration ++ (fh ++ options ++ anchor ++ copies) = st by simp [hst]] at places
  obtain ⟨okA, okC, reg⟩ := k.regular
  refine Z.start_costs good bad [] (claim := claim (part.openAt H (Dig.ofBytes anchor)) (part.copyAt H (Dig.ofBytes copies)))
    (List.forall_mem_append.2 ⟨by simpa [seal_regular] using okA, k.trees⟩) (reg _) fun d L s => ?_
  have m := seen_place (List.mem_cons_self (a := (firstInput part.label st, d)) (l := L)) (extra_mem places.1)
  rw [places.2.2 _ _ s, Committed.spotOf, ← openAt_stable good s m okA, ← oracleAt_stable good s m (seal_regular part),
    ← copyAt_stable good s (seen_place List.mem_cons_self (extra_mem places.2.1)) okC, xo, xa, xc, opened]
  simp only [oraclesAt, List.map_append]; rfl
theorem first_costs (most : ∀ o, Z.bound + (errors o).sum ≤ B) (c file) : Check.Costs h H (Z.weight (short (fn h)) H) (Paths.firstWith part more string c file) B := by
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight (short (fn h)) H)).sum = 0 := fun _ => Z.weight_silent _ H
  refine Check.costs_whole (Reading.costs_read fun options _ lo _ => Reading.costs_read fun anchor _ la _ => Reading.costs_read fun copies _ lc _ =>
    Reading.costs_read fun index _ _ _ => Reading.costs_silent quiet (silent_commitment _) fun _ => Reading.costs_guard fun _ =>
      Reading.costs_silent quiet (silent_fileHashes part) fun _ => ?_)
  exact Reading.costs_last (k.proof_costs good bad most lo la lc _ _) fun _ _ _ => Reading.costs_pure
end Begun
section
variable {Z : Family Name} {part : Committed Name Secret} {link : LinkProof Name} {string Sep errors later} {est : Oracle → Prop} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
  (k : Begun Z h H part string Sep errors fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) (k' : Begun Z h H (part.via link) string Sep later (part.tiesClaim fun a data copy => est a → tied a data copy)) (good : Game.Good Z.X H)
include k k' good
/-- An accepted check, through a link or not, ties the named copy. -/
theorem form (of : Of (fn h) H) (sample : part.Samples Sep Z.bound) (sound : ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p →
      part.EstablishesAt string errors est tied a p ∧ (part.via link).TiesAt string later (fun a data copy => est a → tied a data copy) a p)
    {setup names f : Bytes} {linkFile kept c found q0 q1} (r0 : Check.Does h (part.resolve link string c setup none linkFile none) (f, kept) q0) (l0 : Logged h H q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) (l1 : Logged h H q1) : LinkForm Z h H part tied c found := by
  obtain ⟨p, q, r0, r1, sub, -⟩ := resolve_via r0 r1
  obtain ⟨l0, l1⟩ := logged_append.1 (show Logged h H (p ++ q) from fun y m => logged_append.2 ⟨l0, l1⟩ y (sub m))
  have mine := fun {file r q} => k.first_sound good of (weights := file) (r := r) (qs := q) (c := c) sample fun a p x y z => (sound a p x y z).1
  rw [check_split, Check.does_bind] at r1
  obtain ⟨⟨head, root, index⟩, q2, q3, r1, r2, rfl⟩ := r1
  obtain ⟨l1, l2⟩ := logged_append.1 l1
  have fin : (∃ a : Bytes, a.length = 66 ∧ head = a ++ index) → ∀ y, (y, digOfDigest c) ∈ H → use y = 7 → index.length = part.indexLength →
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → part.tiesClaim tied (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes root)) index) → LinkForm Z h H part tied c found := by
    rintro ⟨a, la, rfl⟩ y my uy li sound
    obtain ⟨-, hd, nm, rt, values, copy, e1, e2, e3, e4, e5, one, le, linked, e6⟩ := second_named (part := part) good la r2 l2
    exact ⟨hd, nm, rt, y, e1, e2, e3, e4, my, uy, fun nb => by rw [e5, ← e6]; exact sound nb li copy values one le linked⟩
  cases linkFile
  · obtain ⟨form, li, y, my, uy, sound⟩ := mine r1 l1
    exact fin form y my uy li fun nb => (sound nb).2
  · rw [Committed.before, if_pos (by rfl), Check.does_bind] at r0
    obtain ⟨r, q, _, r0, -, rfl⟩ := r0
    obtain ⟨-, -, y, my, -, shown⟩ := mine r0 (logged_append.1 l0).1
    obtain ⟨form, li, y', my', uy', sound⟩ := k'.first_sound good of sample (fun a p x y z => (sound a p x y z).2) r1 l1
    obtain rfl : y = y' := good.inj my my'
    exact fin form y my uy' li fun nb a copy values b c d => sound nb a copy values b c d (shown nb).1
variable (bad : ¬ Z.Clean (short (fn h)) H) {A B : ℝ≥0∞} (most : ∀ o, Z.bound + (errors o).sum ≤ A)
include bad most
theorem resolve_costs (most' : ∀ o, Z.bound + (later o).sum ≤ B) (c setup linkFile) :
    Check.Costs h H (Z.weight (short (fn h)) H) (part.resolve link string c setup none linkFile none) (if linkFile.isSome then A + B else 0) := by
  unfold Committed.resolve
  refine guard_costs ?_
  cases linkFile with
  | none => exact fun _ => le_rfl
  | some file =>
    refine guard_costs (Check.costs_bind (k.first_costs good bad most c setup) fun _ _ _ => ?_)
    exact Check.costs_last (k'.first_costs good bad most' c file) fun _ _ => Check.costs_silent (fun _ => Z.weight_silent _ H) (silent_keep _) fun _ => le_rfl
omit k' in
theorem check_costs {setup f : Bytes} {linkFile kept c q0} (r0 : Check.Does h (part.resolve link string c setup none linkFile none) (f, kept) q0) (names) :
    Check.Costs h H (Z.weight (short (fn h)) H) (part.check string c f names kept) (if linkFile.isSome then 0 else A) := by
  unfold Committed.resolve at r0
  rw [Check.does_bind] at r0
  obtain ⟨_, _, _, -, r0, -⟩ := r0
  cases linkFile with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Check.does_pure.1 r0).1
    exact Check.costs_last (k.first_costs good bad most c f) fun r _ => second_costs (fun _ => Z.weight_silent _ H) c names r
  | some file =>
    simp only [Check.does_bind, Check.does_pure, Prod.mk.injEq] at r0
    obtain ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨⟨-, rfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := r0
    exact kept_costs (fun _ => Z.weight_silent _ H) string c f names _
end
theorem firstWith_head {part : Committed Name Secret} {more string c file r} (e : Check.at h (Paths.firstWith part more string c file) = some r) :
    r = (part.head file, ((part.head file).drop 34).take 32, (part.head file).drop 66) := by
  have run := Check.does_of_at e
  generalize asks h _ = qs at run
  simp only [Paths.firstWith, Reading.does_whole, Reading.does_bind, Reading.does_read, Reading.does_pure] at run
  obtain ⟨o, _, _, _, ⟨lo, rfl, -⟩, ⟨a, _, _, _, ⟨la, rfl, -⟩, ⟨b, _, _, _, ⟨lb, rfl, -⟩, ⟨x, _, _, _, ⟨lx, rfl, -⟩, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨_, _, _, _, -, ⟨rfl, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := run
  have e (z) : part.head (o ++ (a ++ (b ++ (x ++ z)))) = o ++ a ++ b ++ x := by
    rw [Committed.head, show o ++ (a ++ (b ++ (x ++ z))) = (o ++ a ++ b ++ x) ++ z by simp, List.take_left' (by simp [*]; omega)]
  rw [e, List.drop_left' (i := 66) (by simp [*]), List.append_assoc _ b, List.drop_left' (i := 34) (by simp [*]), List.take_left' lb]
section
variable {Z : Family Name} {part : Committed Name Secret} {link : LinkProof Name} {K : Paths.Once Name} {string Sep errors later} {est : Oracle → Prop} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
/-- The pieces of an accepted check under a key. -/
theorem under_split {setup names f : Bytes} {linkFile kept c found q0 q1} (r0 : Check.Does h (K.under part link string c setup linkFile) (f, kept) q0) (l0 : Logged h H q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) (l1 : Logged h H q1) : ∃ r q, (Check.Does h (K.first part string c setup) r q ∧ Logged h H q) ∧ ∃ r' q', (Check.Does h (part.second c names r') found q' ∧ Logged h H q') ∧
      (r' = r ∨ ∃ q, Check.Does h ((K.linked part link).first string c f none) r' q ∧ Logged h H q) := by
  rw [check_split, Check.does_bind] at r1
  obtain ⟨r', _, q', a, b, rfl⟩ := r1
  simp only [Paths.Once.under, Check.does_bind] at r0
  obtain ⟨_, _, _, -, ⟨r, q, _, d, r0, rfl⟩, rfl⟩ := r0
  simp only [logged_append] at l0 l1
  refine ⟨r, q, ⟨d, l0.2.1⟩, r', q', ⟨b, l1.2⟩, ?_⟩
  cases linkFile <;> simp only [Check.does_bind, Check.does_pure, Prod.mk.injEq] at r0
  · obtain ⟨_, _, _, -, ⟨⟨rfl, -⟩, -⟩, -⟩ := r0
    exact .inl ((first_head a.1).1.trans (firstWith_head d.1).symm)
  · obtain ⟨_, _, _, -, ⟨u, v, _, e, ⟨_, _, _, -, ⟨⟨rfl, -⟩, -⟩, -⟩, rfl⟩, rfl⟩ := r0
    simp only [logged_append] at l0
    exact .inr ⟨v, ((first_head a.1).1.trans (first_head e.1).1.symm) ▸ e, l0.2.2.2.1⟩
theorem under_kept {setup f : Bytes} {linkFile kept c q0} (r0 : Check.Does h (K.under part link string c setup linkFile) (f, kept) q0) : ∃ d, kept = some d := by
  simp only [Paths.Once.under, Check.does_bind] at r0
  obtain ⟨_, _, _, -, ⟨_, _, _, -, r0, -⟩, -⟩ := r0
  cases linkFile <;> simp only [Check.does_bind, Check.does_pure, Prod.mk.injEq] at r0
  · obtain ⟨_, _, _, -, ⟨⟨-, rfl⟩, -⟩, -⟩ := r0; exact ⟨_, rfl⟩
  · obtain ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨⟨-, rfl⟩, -⟩, -⟩, -⟩, -⟩ := r0; exact ⟨_, rfl⟩
variable (k : Begun Z h H (K.keyed part) string Sep errors (fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) [(K.name, K.shape, K.root)])
  (k' : Begun Z h H (K.linked part link) string Sep later (part.tiesClaim fun a data copy => est a → tied a data copy)) (good : Game.Good Z.X H)
include k k' good
/-- The same under a key. -/
theorem formUnder (of : Of (fn h) H) (sample : part.Samples Sep Z.bound) (sound : ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p →
      Establishes (K.keyed part) (oraclesAt H [(K.name, K.shape, K.root)]) string errors est tied a p ∧ (K.linked part link).TiesAt string later (fun a data copy => est a → tied a data copy) a p)
    {setup names f : Bytes} {linkFile kept c found q0 q1} (r0 : Check.Does h (K.under part link string c setup linkFile) (f, kept) q0) (l0 : Logged h H q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) (l1 : Logged h H q1) : LinkForm Z h H part tied c found := by
  obtain ⟨r, q, ⟨a, la⟩, ⟨head, root, index⟩, q', ⟨r2, l2⟩, via⟩ := under_split r0 l0 r1 l1
  obtain ⟨form, li, y, my, uy, shown⟩ := k.first_sound good of sample (fun a p x y z => (sound a p x y z).1) a la
  have fin : (∃ a : Bytes, a.length = 66 ∧ head = a ++ index) → index.length = part.indexLength →
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → part.tiesClaim tied (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes root)) index) → LinkForm Z h H part tied c found := by
    rintro ⟨a, la, rfl⟩ li sound
    obtain ⟨-, hd, nm, rt, values, copy, e1, e2, e3, e4, e5, one, le, linked, e6⟩ := second_named (part := part) good la r2 l2
    exact ⟨hd, nm, rt, y, e1, e2, e3, e4, my, uy, fun nb => by rw [e5, ← e6]; exact sound nb li copy values one le linked⟩
  obtain rfl | ⟨q, b, lb⟩ := via
  · exact fin form li fun nb => (shown nb).2
  · obtain ⟨form, li, y', my', -, sound⟩ := k'.first_sound good of sample (fun a p x y z => (sound a p x y z).2) b lb
    obtain rfl : y = y' := good.inj my my'
    exact fin form li fun nb a copy values b c d => sound nb a copy values b c d (shown nb).1
theorem under_costs (bad : ¬ Z.Clean (short (fn h)) H) {A B : ℝ≥0∞} (most : ∀ o, Z.bound + (errors o).sum ≤ A) (most' : ∀ o, Z.bound + (later o).sum ≤ B) (c setup linkFile) :
    Check.Costs h H (Z.weight (short (fn h)) H) (K.under part link string c setup linkFile) (A + B) := by
  have last (f) : Check.Costs h H (Z.weight (short (fn h)) H) (liftM (part.keep c f) >>= fun d => pure (f, some d)) 0 := Check.costs_silent (fun _ => Z.weight_silent _ H) (silent_keep _) fun _ => le_rfl
  refine guard_costs (Check.costs_bind (k.first_costs good bad most c setup) fun _ _ _ => ?_)
  cases linkFile
  · exact (last _).mono zero_le
  · exact guard_costs (Check.costs_last (k'.first_costs good bad most' c _) fun _ _ => last _)
end
/-- An accepted check has hashed the frame and a root to the commitment. -/
theorem check_input {part : Committed Name Secret} {string c file names kept found qs} (run : Check.Does h (part.check string c file names kept) found qs) (logged : Logged h H qs) :
    ∃ root : Bytes, root.length = 32 ∧ (part.input h root, digOfDigest c) ∈ H := by
  rw [check_split, Check.does_bind] at run
  obtain ⟨r, q1, q2, r1, -, rfl⟩ := run
  unfold Committed.first at r1
  rw [Reading.does_whole, Reading.read_bind] at r1
  obtain ⟨_, _, -, -, r1⟩ := r1
  rw [Reading.read_bind] at r1
  obtain ⟨root, _, la, -, r1⟩ := r1
  iterate 2
    rw [Reading.read_bind] at r1
    obtain ⟨_, _, -, -, r1⟩ := r1
  rw [Reading.lift_bind] at r1
  obtain ⟨_, r1, rfl⟩ := r1
  rw [Reading.guard_bind] at r1
  simp only [asks_commitment, logged_append] at logged
  exact ⟨root, la, r1.1.2 ▸ digOf_commitment part h root ▸ logged.1.1.2 _ List.mem_cons_self⟩
end KL.AnyFiles
