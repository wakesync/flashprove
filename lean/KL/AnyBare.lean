-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyBare.lean: KL/AnySide and KL/AnyFiles with no credit for work. Checks run with their work, and the family has the marked rounds. Proofs copied from there and from KL/BareModes‡. -/
import KL.AnyFiles
import KL.BareSides
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.AnyFiles
open FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
section
variable {Name Secret : Type} [DecidableEq Name] {h : Hash} {H : Log}
theorem gameSteps (Z : Family Name) (free : Z.Workless) {k : ℕ} (few : ∀ x, (Z.X x).length ≤ max 5 k)
    {Fine : Game.Fn → Prop} {string B : ℝ≥0∞} (rare : ∫⁻ h, (if ¬ Fine (short (fn h)) then 1 else 0) ∂μ ≤ string) {C X R State ρ : Type} (one two : C → Commitment) {cq cr pq pr V n : ℕ}
    {committer : Alg (C × State)} {party : C → State → AdaptiveParty X R} {answer : C → X → DeterministicOracleAlgorithm R} {res : C → QueryLog → List (X × R) → ρ} {E : Set ρ}
    (hc : committer.QueryBound cq) (hc' : committer.CountBound MovesState cr) (hp : ∀ c s, (party c s).Bound pq n) (hp' : ∀ c s, (party c s).CountBound MovesState pr) (hv : ∀ c x, (answer c x).asExperimentStep.QueryBound V)
    (cover : ∀ h c log (sent : List X) H, (∀ d ∈ [one c, two c], Ended Z.X (cq + pq) h d log (sent.flatMap fun x => asks h (answer c x)) H) → Fine (short (fn h)) →
      res c log (sent.map fun x => (x, (answer c x).evaluate h)) ∈ E → ¬ Z.Clean (short (fn h)) H ∧ ∀ x ∈ sent, ((asks h (answer c x)).map (Z.weight (short (fn h)) H)).sum ≤ B) :
    Prob (committer.withQueryLog.bind fun a => ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)) E
      ≤ ((cr + pr : ℕ) : ℝ≥0∞) * Z.bound + n * B + string + collisionErrorAt k (cq + pq + n * V) := by
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := Z.fair (((cr + pr : ℕ) : ℝ≥0∞) * Z.bound + n * B)
  let a' : Alg ρ := committer.withQueryLog.bind fun a => .query (bitsOfBytes ((digOfDigest (one a.1.1)).bytes ++ (digOfDigest (two a.1.1)).bytes)) fun _ =>
    ((party a.1.1 a.1.2).interact (answer a.1.1)).bind fun r => .done (res a.1.1 a.2 r)
  refine le_trans (le_of_eq (lintegral_congr fun h => ?_) : _ ≤ Prob a' E) ?_
  · refine congrArg (eventProbability · E) (run_congr (fun _ => ?_) _)
    rfl
  have cut : ∀ h r ys, Reach h a' [] r ys → ∃ c st log xs u, Reach h committer [] (c, st) xs ∧ preimage log = preAt (logOf h xs) ∧
      Reach h ((party c st).interact (answer c)) (bitsOfBytes ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) :: xs) u ys ∧ r = res c log u := fun h r ys e => by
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
    obtain ⟨sent, rfl, l, lg, ac⟩ := party_path_steps (hp c st) (hp' c st) e2
    obtain ⟨sent', e', -, -, -, ac'⟩ := party_path (hv c) (hp c st) e2
    obtain rfl : sent = sent' := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) e'
    have s2 := suffix_logOf (h := h) (reach_suffix e2)
    rw [logOf_bytes] at s2
    have mark {φ : Log → ℝ≥0∞} {t} (z : ∀ τ, use (site τ) ≠ 2 ∧ use (site τ) ≠ 44 → φ τ = 0) (first : sumL φ (logOf h xs) ≤ t) :
        sumL φ (logOf h (bitsOfBytes ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) :: xs)) ≤ t := by
      rw [logOf_bytes, push]
      split
      · exact first
      · rw [sumL, z _ (by
          simp only [site, List.headD_cons]
          rw [use_even (by simp [Dig.length_bytes])]; omega), zero_add]; exact first
    obtain ⟨shown, cost⟩ := cover h c log sent _ (fun d md => ⟨k, of_logOf ys, lg, ⟨_, (suffix_push _ _ _).trans s2, e0, fun y q => by
      have pl : digOfDigest d ∈ Game.places Z.X ((digOfDigest (one c)).bytes ++ (digOfDigest (two c)).bytes) := by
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
        rw [← (Prod.mk.inj z).2]; exact List.mem_toFinset.2 pl⟩, fun φ top w t z p => by
      rw [Nat.cast_add, add_mul]
      exact (ac' φ top w t p).trans (add_le_add (add_le_add (mark z (by simpa [logOf, mkLog, sumL] using sumL_reach t hc e1)) le_rfl) le_rfl)⟩) (not_not.1 nt) m
    have spent := (ac _ _ _ (Z.price_le (short (fn h))) (fun _ => free.price _) fun _ => Z.price_le_weight _).trans (add_le_add (add_le_add (mark (t := cr * Z.bound) (fun _ u => free.price _ u.1)
      (by simpa [logOf, mkLog, sumL] using sumL_reach_steps (Z.price_le _) (fun _ => free.price _) hc' e1)) le_rfl) (sum_flatMap_asks l cost))
    rw [← add_mul, ← Nat.cast_add] at spent
    by_contra n
    exact shown fun τ s b => n (bad _ _ τ spent s b)
  · rw [collisionAt_eq]
    refine (add_le_add (le_trans (le_of_eq (by congr!)) rare) le_rfl).trans (le_of_eq ?_)
    ring
section
variable {α : Type} {Z : Family Name} (free : Z.Workless) (good : Game.Good Z.X H) {rounds : Rounds Name α} {label : String} {statement file rest : Bytes} {roots : List (Name × TreeShape × Bytes)} {claim : α → Prop} {errors : List ℝ≥0∞}
include free good
theorem free_sound {a qs} (run : Reading.Does h (rounds.start label statement roots) file a rest qs) (logged : Logged h H qs) (shapes : ∀ e ∈ roots, e.2.1.Regular) (regular : rounds.marked.Regular Z.bound errors 0 0)
    (start : ∀ d L, (firstInput label statement, d) :: L <:+ H → Z.start (short (fn h)) ((firstInput label statement, d) :: L) = ⟨α, claim, rounds.marked, oraclesAt H roots, errors⟩) :
    (qs.map (Z.weight (short (fn h)) H)).sum ≤ errors.sum ∧ ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → rounds.marked.Enforces claim (oraclesAt H roots) errors → claim a) :=
  Z.start_free free tests_asked good (startT_asked (Name := Name) (α := α) ▸ run) logged shapes regular start
theorem free_costs (bad : ¬ Z.Clean (short (fn h)) H) (a₀ : α) (shapes : ∀ e ∈ roots, e.2.1.Regular) (regular : rounds.marked.Regular Z.bound errors 0 0)
    (start : ∀ d L, (firstInput label statement, d) :: L <:+ H → Z.start (short (fn h)) ((firstInput label statement, d) :: L) = ⟨α, claim, rounds.marked, oraclesAt H roots, errors⟩) :
    Reading.Costs h H (Z.weight (short (fn h)) H) (rounds.start label statement roots) file errors.sum :=
  startT_asked (Name := Name) (α := α) ▸ Z.start_freeCosts free tests_asked good bad a₀ shapes regular start
end
def freeSpot (part : Committed Name Secret) (string : List Bytes) (errors : Bytes → List ℝ≥0∞) (claim : Oracle → (ℕ → Oracle) → Bytes → Prop) (L : Log) (x : Bytes) : Spot Name :=
  ⟨Bytes, claim (part.openAt L (digAt x (part.at + 2))) (part.copyAt L (digAt x (part.at + 34))), (part.rounds string ((x.drop part.at).take 2)).marked,
    [(part.anchor.1, (part.openAt L (digAt x (part.at + 2))).tail), (part.sealName, oracleAt L part.sealShape (digAt x (part.at + 2)))], errors ((x.drop part.at).take 2)⟩
/-- As Begun, with marked rounds and the sample at its own error. -/
structure Idle (Z : Family Name) (h : Hash) (H : Log) (part : Committed Name Secret) (string : List Bytes) (Sep : Oracle → Bytes → Prop) (low : ℝ≥0∞) (errors : Bytes → List ℝ≥0∞) (claim : Oracle → (ℕ → Oracle) → Bytes → Prop)
    (more : List (Name × TreeShape × Bytes) := []) : Prop where
  small : low ≤ Z.bound
  freeRegular : part.anchor.2.Regular ∧ part.copy.2.Regular ∧ ∀ o, (part.rounds string o).marked.Regular Z.bound (errors o) 0 0
  freeProof : ∀ r : Bytes, r.length = 32 * part.publicFiles.length + 66 → let x := firstInput part.label (part.configuration ++ r)
    digAt x (part.at + 2) ∈ Z.X x ∧ digAt x (part.at + 34) ∈ Z.X x ∧ ∀ d L, (x, d) :: L <:+ H → Z.start (short (fn h)) ((x, d) :: L) = further (freeSpot part string errors claim ((x, d) :: L) x) (oraclesAt H more)
  freePoint : ∀ r : Bytes, r.length = 32 → let x := firstInput part.sampleLabel (r ++ part.sampleFrame)
    digAt x part.pointAt ∈ Z.X x ∧ ∀ d L, (x, d) :: L <:+ H → Z.start (short (fn h)) ((x, d) :: L) = part.pointSpot Sep low ((x, d) :: L) x
  trees : ∀ e ∈ more, e.2.1.Regular
namespace Idle
variable {Z : Family Name} {part : Committed Name Secret} {string Sep errors claim more} {B low : ℝ≥0∞} (k : Idle Z h H part string Sep low errors claim more)
include k
variable (free : Z.Workless) (good : Game.Good Z.X H)
include free good
theorem first_free (of : Of (fn h) H) (sample : part.Samples Sep low)
    (enforces : ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Sep anchor point → ∀ options root answer (copies : ℕ → Oracle), root.length = 32 →
      answer.length = part.answerLength → (∀ copy, part.copy.2.Holds (copies copy)) → (part.rounds string options).marked.Enforces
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
  have places := k.freeProof (fh ++ options ++ anchor ++ root') (by simp [lf, lo, la, lc]); rw [show part.configuration ++ (fh ++ options ++ anchor ++ root') = st by simp [hst]] at places
  obtain ⟨okA, okC, reg⟩ := k.freeRegular
  obtain ⟨-, sound0⟩ := Z.start_sound good of (errors := [low])
    (claim := Sep (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (does_sampling (part := part) tree []) l0 (by simp)
    ⟨by decide, by simpa using k.small, fun _ => trivial⟩ fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree :=
        first_digAt _ [] _ _ rfl ltree
      rw [(k.freePoint tree ltree).2 _ _ s, Committed.pointSpot, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (k.freePoint tree ltree).1)) okA, xt]
      rfl
  obtain ⟨-, sound⟩ := free_sound free good (errors := errors options) r1 l4 (List.forall_mem_append.2 ⟨by simpa [seal_regular] using okA, k.trees⟩) (reg _) fun d L s => by
    have m := seen_place (List.mem_cons_self (a := (firstInput part.label st, d)) (l := L)) (extra_mem places.1)
    rw [places.2.2 _ _ s, freeSpot, ← openAt_stable good s m okA, ← oracleAt_stable good s m (seal_regular part),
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
    ((asks h (part.point tree)).map (Z.weight (short (fn h)) H)).sum ≤ low := by
  have e : Reading.asked h ((sampling Name).start part.sampleLabel (tree ++ part.sampleFrame) []) [] = asks h (part.point tree) :=
    (does_sampling (part := part) tree []).2
  have := Z.start_costs good bad [] (rounds := sampling Name) (label := part.sampleLabel) (statement := tree ++ part.sampleFrame) (roots := [])
    (file := []) (errors := [low]) (claim := Sep (oracleAt H part.anchor.2 (Dig.ofBytes tree))) (by simp)
    ⟨by decide, by simpa using k.small, fun _ => trivial⟩ (fun d L s => by
      have xt : digAt (firstInput part.sampleLabel (tree ++ part.sampleFrame)) part.pointAt = Dig.ofBytes tree := first_digAt _ [] _ _ rfl lt
      rw [(k.freePoint tree lt).2 _ _ s, Committed.pointSpot, ← oracleAt_stable good s (seen_place List.mem_cons_self (extra_mem (k.freePoint tree lt).1)) k.freeRegular.1, xt]
      rfl) (e ▸ lg)
  rw [e] at this
  simpa using this
theorem unseal_costsAt (sealRoot file : Bytes) : Reading.Costs h H (Z.weight (short (fn h)) H) (part.unseal sealRoot) file low := by
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight (short (fn h)) H)).sum = 0 := fun _ => Z.weight_silent _ H
  unfold Committed.unseal
  refine (Reading.costs_bind (B := 0) (B' := low) (fun _ => le_rfl) fun a mid _ d => ?_).mono (by simp)
  refine (Reading.costs_bind (B := 0) (B' := low) (opening_costs good quiet (seal_regular part) _ _ _) fun found _ _ d => ?_).mono (by simp)
  obtain ⟨salt, content, -, lc, -, rfl, -, -⟩ := does_openSeal.1 d
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  refine (Reading.costs_lift (B' := 0) (k.point_costs free good bad (by rw [List.length_take]; omega)) fun _ => ?_).mono (add_zero _).le
  exact Reading.costs_guard fun _ _ => show (([] : List Bytes).map _).sum ≤ 0 from le_rfl
theorem proof_freeCosts (most : ∀ o, low + (errors o).sum ≤ B) {options anchor copies : Bytes} (lo : options.length = 2) (la : anchor.length = 32) (lc : copies.length = 32) (index file : Bytes) :
    Reading.Costs h H (Z.weight (short (fn h)) H) (part.unseal anchor >>= fun tree => (part.rounds string options).start part.label
      (part.configuration ++ part.fileHashes.evaluate h ++ options ++ anchor ++ copies)
      ([(part.anchor.1, part.anchor.2, tree), (part.sealName, part.sealShape, anchor)] ++ more) >>= fun found => guard (found = index)) file B := by
  refine (Reading.costs_bind (k.unseal_costsAt free good bad anchor file) fun tree _ l0 r0 => ?_).mono (most options)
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
  have places := k.freeProof (fh ++ options ++ anchor ++ copies) (by simp [lf, lo, la, lc]); rw [show part.configuration ++ (fh ++ options ++ anchor ++ copies) = st by simp [hst]] at places
  obtain ⟨okA, okC, reg⟩ := k.freeRegular
  refine free_costs free good bad [] (claim := claim (part.openAt H (Dig.ofBytes anchor)) (part.copyAt H (Dig.ofBytes copies)))
    (List.forall_mem_append.2 ⟨by simpa [seal_regular] using okA, k.trees⟩) (reg _) fun d L s => ?_
  have m := seen_place (List.mem_cons_self (a := (firstInput part.label st, d)) (l := L)) (extra_mem places.1)
  rw [places.2.2 _ _ s, freeSpot, ← openAt_stable good s m okA, ← oracleAt_stable good s m (seal_regular part),
    ← copyAt_stable good s (seen_place List.mem_cons_self (extra_mem places.2.1)) okC, xo, xa, xc, opened]
  simp only [oraclesAt, List.map_append]; rfl
theorem first_freeCosts (most : ∀ o, low + (errors o).sum ≤ B) (c file) : Check.Costs h H (Z.weight (short (fn h)) H) (Paths.firstWith part more string c file) B := by
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight (short (fn h)) H)).sum = 0 := fun _ => Z.weight_silent _ H
  refine Check.costs_whole (Reading.costs_read fun options _ lo _ => Reading.costs_read fun anchor _ la _ => Reading.costs_read fun copies _ lc _ =>
    Reading.costs_read fun index _ _ _ => Reading.costs_silent quiet (silent_commitment _) fun _ => Reading.costs_guard fun _ =>
      Reading.costs_silent quiet (silent_fileHashes part) fun _ => ?_)
  exact Reading.costs_last (k.proof_freeCosts free good bad most lo la lc _ _) fun _ _ _ => Reading.costs_pure
end Idle
section
variable {Z : Family Name} {part : Committed Name Secret} {link : LinkProof Name} {string Sep errors later} {low : ℝ≥0∞} {est : Oracle → Prop} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
  (k : Idle Z h H part string Sep low errors fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) (k' : Idle Z h H (part.via link) string Sep low later (part.tiesClaim fun a data copy => est a → tied a data copy)) (free : Z.Workless) (good : Game.Good Z.X H)
include k k' free good
/-- An accepted check, through a link or not, ties the named copy. -/
theorem freeForm (of : Of (fn h) H) (sample : part.Samples Sep low) (sound : ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p →
      part.marked.EstablishesAt string errors est tied a p ∧ (part.via link).marked.TiesAt string later (fun a data copy => est a → tied a data copy) a p)
    {setup names f : Bytes} {linkFile kept c found q0 q1} (r0 : Check.Does h (part.resolve link string c setup none linkFile none) (f, kept) q0) (l0 : Logged h H q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) (l1 : Logged h H q1) : LinkForm Z h H part tied c found := by
  obtain ⟨p, q, r0, r1, sub, -⟩ := resolve_via r0 r1
  obtain ⟨l0, l1⟩ := logged_append.1 (show Logged h H (p ++ q) from fun y m => logged_append.2 ⟨l0, l1⟩ y (sub m))
  have mine := fun {file r q} => k.first_free free good of (weights := file) (r := r) (qs := q) (c := c) sample fun a p x y z => (sound a p x y z).1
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
    obtain ⟨form, li, y', my', uy', sound⟩ := k'.first_free free good of sample (fun a p x y z => (sound a p x y z).2) r1 l1
    obtain rfl : y = y' := good.inj my my'
    exact fin form y my uy' li fun nb a copy values b c d => sound nb a copy values b c d (shown nb).1
variable (bad : ¬ Z.Clean (short (fn h)) H) {A B : ℝ≥0∞} (most : ∀ o, low + (errors o).sum ≤ A)
include bad most
theorem resolve_freeCosts (most' : ∀ o, low + (later o).sum ≤ B) (c setup linkFile) :
    Check.Costs h H (Z.weight (short (fn h)) H) (part.resolve link string c setup none linkFile none) (if linkFile.isSome then A + B else 0) := by
  unfold Committed.resolve
  refine guard_costs ?_
  cases linkFile with
  | none => exact fun _ => le_rfl
  | some file =>
    refine guard_costs (Check.costs_bind (k.first_freeCosts free good bad most c setup) fun _ _ _ => ?_)
    exact Check.costs_last (k'.first_freeCosts free good bad most' c file) fun _ _ => Check.costs_silent (fun _ => Z.weight_silent _ H) (silent_keep _) fun _ => le_rfl
omit k' in
theorem check_freeCosts {setup f : Bytes} {linkFile kept c q0} (r0 : Check.Does h (part.resolve link string c setup none linkFile none) (f, kept) q0) (names) :
    Check.Costs h H (Z.weight (short (fn h)) H) (part.check string c f names kept) (if linkFile.isSome then 0 else A) := by
  unfold Committed.resolve at r0
  rw [Check.does_bind] at r0
  obtain ⟨_, _, _, -, r0, -⟩ := r0
  cases linkFile with
  | none =>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Check.does_pure.1 r0).1
    exact Check.costs_last (k.first_freeCosts free good bad most c f) fun r _ => second_costs (fun _ => Z.weight_silent _ H) c names r
  | some file =>
    simp only [Check.does_bind, Check.does_pure, Prod.mk.injEq] at r0
    obtain ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨_, _, _, -, ⟨⟨-, rfl⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := r0
    exact kept_costs (fun _ => Z.weight_silent _ H) string c f names _
end
section
variable {Z : Family Name} {part : Committed Name Secret} {link : LinkProof Name} {K : Option (Key Name)} {string Sep errors later} {low : ℝ≥0∞} {est : Oracle → Prop} {tied : Oracle → Bytes × Bytes → Oracle → Prop}
  (k : Idle Z h H part string Sep low errors (fun a cps ix => est a ∧ part.tiesClaim tied a cps ix) (rootOf K).toList ∧ Idle Z h H (part.via link) string Sep low later (part.tiesClaim fun a data copy => est a → tied a data copy))
  (free : Z.Workless) (good : Game.Good Z.X H)
include k free good
/-- Both under a key or not. -/
theorem freeFormBy (of : Of (fn h) H) (sample : part.Samples Sep low) (sound : ∀ a p, part.anchor.2.Holds a → p.length = 32 → Sep a p →
      Establishes part.marked (oraclesAt H (rootOf K).toList) string errors est tied a p ∧ (part.via link).marked.TiesAt string later (fun a data copy => est a → tied a data copy) a p)
    {setup names f : Bytes} {linkFile kept c found q0 q1} (r0 : Check.Does h (Paths.Once.resolve part link (heldBy part link K) string c setup linkFile) (f, kept) q0) (l0 : Logged h H q0)
    (r1 : Check.Does h (part.check string c f names kept) found q1) (l1 : Logged h H q1) : LinkForm Z h H part tied c found := by
  rcases K with _ | K; · exact freeForm (part := part) (link := link) k.1 k.2 free good of sample sound r0 l0 r1 l1
  obtain ⟨r, q, ⟨a, la⟩, ⟨head, root, index⟩, q', ⟨r2, l2⟩, via⟩ := under_split (part := part) r0 l0 r1 l1
  obtain ⟨form, li, y, my, uy, shown⟩ := k.1.first_free free good of sample (fun a p x y z => (sound a p x y z).1) a la
  have fin : (∃ a : Bytes, a.length = 66 ∧ head = a ++ index) → index.length = part.indexLength →
      ((∀ τ, τ <:+ H → ¬ Z.Bad (short (fn h)) τ) → part.tiesClaim tied (part.openAt H (digAt y part.rootAt)) (part.copyAt H (Dig.ofBytes root)) index) → LinkForm Z h H part tied c found := by
    rintro ⟨a, la, rfl⟩ li sound
    obtain ⟨-, hd, nm, rt, values, copy, e1, e2, e3, e4, e5, one, le, linked, e6⟩ := second_named (part := part) good la r2 l2
    exact ⟨hd, nm, rt, y, e1, e2, e3, e4, my, uy, fun nb => by rw [e5, ← e6]; exact sound nb li copy values one le linked⟩
  obtain rfl | ⟨q, b, lb⟩ := via
  · exact fin form li fun nb => (shown nb).2
  · obtain ⟨form, li, y', my', -, sound⟩ := k.2.first_free free good of sample (fun a p x y z => (sound a p x y z).2) b lb
    obtain rfl : y = y' := good.inj my my'
    exact fin form li fun nb a copy values b c d => sound nb a copy values b c d (shown nb).1
theorem freePaysBy (bad : ¬ Z.Clean (short (fn h)) H) {A B : ℝ≥0∞} (most : ∀ o, low + (errors o).sum ≤ A) (most' : ∀ o, low + (later o).sum ≤ B) (c setup linkFile) : ∃ x y, x + y ≤ A + B ∧
    Check.Costs h H (Z.weight (short (fn h)) H) (Paths.Once.resolve part link (heldBy part link K) string c setup linkFile) x ∧
    ∀ f kept q names, Check.Does h (Paths.Once.resolve part link (heldBy part link K) string c setup linkFile) (f, kept) q → Check.Costs h H (Z.weight (short (fn h)) H) (part.check string c f names kept) y := by
  rcases K with _ | K
  · exact ⟨_, _, by cases linkFile <;> simp, resolve_freeCosts k.1 k.2 free good bad most most' c setup linkFile, fun _ _ _ _ r => check_freeCosts k.1 free good bad most r _⟩
  refine ⟨_, 0, (add_zero _).le, guard_costs (Check.costs_bind (k.1.first_freeCosts free good bad most c setup) fun _ _ _ => ?_), fun _ _ _ _ r => ?_⟩
  · have last (f) : Check.Costs h H (Z.weight (short (fn h)) H) (liftM (part.keep c f) >>= fun d => pure (f, some d)) 0 := Check.costs_silent (fun _ => Z.weight_silent _ H) (silent_keep _) fun _ => le_rfl
    cases linkFile; · exact (last _).mono zero_le
    exact guard_costs (Check.costs_last (k.2.first_freeCosts free good bad most' c _) fun _ _ => last _)
  obtain ⟨_, rfl⟩ := under_kept (part := part) r; exact kept_costs (part := part) (fun _ => Z.weight_silent _ H) _ _ _ _ _
end
end
variable {N O V I : Type} [DecidableEq N] {h : Hash} {H : Log} {M : I → Member N O V} {round total low : ℝ≥0∞} {fine more} {Known : I → Step → Log → Prop}
/-- The member with marks in the place of work. -/
@[reducible] def Member.marked (m : Member N O V) : Member N O V :=
  { m with model := m.model.marked, guard := m.guard.marked, link := m.link.marked, link' := m.link'.marked, rounds := fun s o x y => (m.rounds s o x y).marked }
theorem workless : (family (fun i => (M i).marked) round fine more Known).Workless := fun g τ => by
  suffices ∀ p : Spot N, p = (family (fun i => (M i).marked) round fine more Known).start g τ → p.rounds.WorkAtMost 0 from this _ rfl
  intro p e; simp only [family] at e
  split at e
  · next z =>
    subst e
    generalize z.choose.1 = i, z.choose.2 = k
    rcases k with _ | ⟨_ | _, _ | _ | _⟩ <;> first | exact marked_none _ | exact fun _ => trivial
  · split at e <;> subst e
    · exact fun _ => trivial
    · trivial
def Sampled (τ : Log) : Prop := ∃ b r, site τ = firstInput (label (some (b, none))) r
/-- The family of the marked members, with the samples of the commitments at a lower error. -/
def lowered (M : I → Member N O V) (round low : ℝ≥0∞) (fine : (Bytes → Dig) → Prop) (more : Bytes → List Dig) (Known : I → Step → Log → Prop) : Family N :=
  let Z := family (fun i => (M i).marked) round fine more Known
  { Z with start g τ := if Sampled τ then { Z.start g τ with errors := [low] } else Z.start g τ, string g g' e := by rw [Z.string g g' e] }
theorem lowered_free : (lowered M round low fine more Known).Workless := fun g τ => by
  have := workless (M := M) (round := round) (fine := fine) (more := more) (Known := Known) g τ
  simp only [lowered]; by_cases e : Sampled τ
  · rw [if_pos e]; exact this
  · rw [if_neg e]; exact this
theorem lowered_other {g k st d L} (n : ∀ b, k ≠ some (b, none)) : (lowered M round low fine more Known).start g ((firstInput (label k) st, d) :: L) =
    (family (fun i => (M i).marked) round fine more Known).start g ((firstInput (label k) st, d) :: L) := if_neg fun ⟨b, _, e⟩ => n b (first_inj e).1
theorem lowered_three {g st d L} : (lowered M round low fine more Known).start g ((firstInput "sample3" st, d) :: L) =
    (family (fun i => (M i).marked) round fine more Known).start g ((firstInput "sample3" st, d) :: L) := if_neg fun ⟨_, _, e⟩ => label_ne e
theorem idle_of {S : Type} {part : Committed N S} {string Sep errors claim roots} (small : low ≤ round) {b l} (names : part.label = label (some (b, some l)) ∧ part.sampleLabel = label (some (b, none)))
    (k : Begun (family (fun i => (M i).marked) round fine more Known) h H part.marked string Sep errors claim roots) : Idle (lowered M round low fine more Known) h H part string Sep low errors claim roots :=
  ⟨small, k.regular, fun r e => let q := k.proof r e; ⟨q.1, q.2.1, fun d L s => .trans (if_neg fun ⟨_, _, x⟩ => nomatch (first_inj ((congrArg (firstInput · _) names.1).symm.trans x)).1) (q.2.2 d L s)⟩, fun r e => let q := k.point r e
    ⟨q.1, fun d L s => (if_pos ⟨b, _, congrArg (firstInput · _) names.2⟩).trans (congrArg (fun p : Spot N => { p with errors := [low] }) (q.2 d L s))⟩, k.trees⟩
namespace Roster
variable (R : Roster (fun i => (M i).marked) round total fine more Known) (lower : low ≤ round ∧ ∀ i τ b, ((M i).side τ b).part.Samples ((M i).side τ b).Sep low) (i : I) (good : Game.Good (places more) H) (known : ∀ k, Known i k H)
local notation "σ" => pieceOf (short (fn h))
local notation "Z" => lowered M round low fine more Known
include R
theorem string_free : (drawString (M i).pieces).evaluate h = (M i).string σ := R.string_eq i
include lower good known
theorem begunModel (under : ∀ k ∈ (M i).onceKey false, k.Under H) : let w := ((M i).marked.side σ false).price round fine σ; let part := (M i).model
    Idle Z h H part ((M i).string σ) (M i).Sep low w.1 (fun a cps ix => w.2.2 a ∧ part.tiesClaim ((M i).tied σ false) a cps ix) (rootOf ((M i).onceKey false)).toList ∧
    Idle Z h H (part.via (M i).link) ((M i).string σ) (M i).Sep low w.2.1 (part.tiesClaim fun a data copy => w.2.2 a → (M i).tied σ false a data copy) :=
  let k := dressed (R.begun (h := h) good known false under); let n := R.labels i σ false; ⟨idle_of lower.1 ⟨n.1 false, n.2.1⟩ k.1, idle_of lower.1 ⟨n.1 true, n.2.1⟩ k.2⟩
theorem begunGuard (under : ∀ k ∈ (M i).onceKey true, k.Under H) : let w := ((M i).marked.side σ true).price round fine σ; let part := (M i).guard
    Idle Z h H part ((M i).string σ) (M i).Sep' low w.1 (fun a cps ix => w.2.2 a ∧ part.tiesClaim ((M i).tied σ true) a cps ix) (rootOf ((M i).onceKey true)).toList ∧
    Idle Z h H (part.via (M i).link') ((M i).string σ) (M i).Sep' low w.2.1 (part.tiesClaim fun a data copy => w.2.2 a → (M i).tied σ true a data copy) :=
  let k := dressed (R.begun (h := h) good known true under); let n := R.labels i σ true; ⟨idle_of lower.1 ⟨n.1 false, n.2.1⟩ k.1, idle_of lower.1 ⟨n.1 true, n.2.1⟩ k.2⟩
variable {c : Commitment × Commitment} {model guard : Link N}
theorem rest_free {tied tied'} (k1 : LinkForm Z h H (M i).model tied c.1 model) (k2 : LinkForm Z h H (M i).guard tied' c.2 guard) (f1 : Framed H (M i).model.frame (digOfDigest c.1)) (f2 : Framed H (M i).guard.frame (digOfDigest c.2))
    (under : ∀ k ∈ (M i).key, k.Under H) {options root free : Bytes} (lo : options.length = 2) (ls : root.length = 32) (lf : free.length = 32) : (∀ e ∈ model.roots ++ guard.roots ++ (M i).roots, e.2.1.Regular) ∧ ∃ x x' y y',
      oraclesAt H (model.roots ++ guard.roots ++ (M i).roots) = [((M i).model.copy.1, x), ((M i).guard.copy.1, x')] ++ ((M i).marked.top σ).key.toList.map (·.1, ((M i).marked.top σ).word H) ∧ ((M i).model.copy.2.Holds x ∧ (M i).guard.copy.2.Holds x') ∧ ((y, digOfDigest c.1) ∈ H ∧ (y', digOfDigest c.2) ∈ H) ∧
      ((Z).Clean (short (fn h)) H → tied ((M i).model.openAt H (digAt y (M i).model.rootAt)) model.data x ∧ tied' ((M i).guard.openAt H (digAt y' (M i).guard.rootAt)) guard.data x') ∧
      ∀ d L, let u := firstInput "batch" ((M i).configuration ++ (M i).model.fileHashes.evaluate h ++ model.statement ++ options ++ root ++ free ++ guard.statement); (u, d) :: L <:+ H → (Z).start (short (fn h)) ((u, d) :: L) =
        ⟨O, fun o => ((M i).marked.top σ).granted (((M i).marked.top σ).word H) → ((M i).marked.top σ).claim model.data guard.data x x' (heldAt (M i).slots (M i).masks H (Dig.ofBytes root)) o, ((M i).rounds ((M i).string σ) options model.data guard.data).marked,
          oraclesAt H (model.roots ++ guard.roots ++ (M i).roots), ((M i).marked.top σ).price round fine σ options⟩ := by
  obtain ⟨head, names, copy, y, e1, e2, e3, e4, my, -, e5⟩ := k1
  obtain ⟨head', names', copy', y', g1, g2, g3, g4, my', -, g5⟩ := k2
  have p := (R.priced i σ).1
  have eo : oraclesAt H (model.roots ++ guard.roots ++ (M i).roots) = [((M i).model.copy.1, (M i).model.namedAt H names), ((M i).guard.copy.1, (M i).guard.namedAt H names')] ++ ((M i).marked.top σ).key.toList.map (·.1, ((M i).marked.top σ).word H) := by
    rw [e2, g2, ← e4, ← g4]; unfold Member.roots Top.word Member.top; cases (M i).key <;> rfl
  refine ⟨by
    rw [e2, g2]
    refine List.forall_mem_cons.2 ⟨(p false).1.2.1, List.forall_mem_cons.2 ⟨(p true).1.2.1, fun e m => ?_⟩⟩
    obtain ⟨k, a, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 m); exact (R.keys i k a).1.1, _, _, y, y', eo, ⟨oracleAt_holds .., oracleAt_holds ..⟩, ⟨my, my'⟩, fun nb => ⟨e5 nb, g5 nb⟩, fun d L s => ?_⟩
  refine (lowered_other (k := none) (fun _ => nofun)).trans ?_
  change (family _ round fine more Known).start _ ((firstInput "batch" _, _) :: _) = _
  rw [R.batch good (known _) lo ls lf ⟨f1, f2⟩ under (by
    rw [e1, g1, digestBytes_eq, digestBytes_eq, List.length_eq_zero_iff.1 ((fileHashes_length (M i).model).trans (by rw [show (M i).model.publicFiles = [] from (R.labels i σ false).2.2]; rfl)), List.append_nil]) s, eo, e3, g3]
  rfl
theorem key_freeCosts (bad : ¬ (Z).Clean (short (fn h)) H) (s) : Check.Costs h H ((Z).weight (short (fn h)) H) ((M i).marked.takes s) ((M i).marked.errs s) := by
  have quiet : ∀ qs, Silent qs → (qs.map ((Z).weight (short (fn h)) H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  unfold Member.takes Member.errs
  cases e : (M i).marked.keyAt s with
  | none => exact fun _ => le_rfl
  | some k =>
    have K := R.keysAt i s k e
    have hush {u} (a : u = 7 ∨ u = 9) (x) : Silent (asks h (Compiler.hash (tagged u x))) := fun y m => by
      rw [asks_hash, List.mem_singleton] at m; rw [m, use_tagged (by omega)]; omega
    refine guard_costs' fun l => Check.costs_silent quiet (hush (.inr rfl) _) (Check.costs_silent quiet (hush (.inl rfl) _) (Check.costs_last (fun lg => ?_) fun _ _ _ => by unfold guard; split <;> exact le_rfl))
    have a : Reading.asked h ((sampling N).start "sample3" (k.root ++ k.frame) []) [] = Check.asked h (liftM (k.part.point k.root)) :=
      (does_sampling (part := k.part) k.root []).2.trans (Check.does_liftM.2 ⟨rfl, rfl⟩).2.symm
    rw [← a] at lg ⊢
    simpa [Key.root] using (Z).start_costs good bad [] (rounds := sampling N) (roots := []) (errors := [k.error]) (by simp) ⟨by decide, by simpa [lowered, family] using K.1.2.1, fun _ => trivial⟩
      (fun d L s => lowered_three.trans (R.pointed good e (K.2.1 _ known) (List.length_take_of_le (by omega)) _ d L s)) lg
theorem key_free (of : Of (fn h) H) (nb : (Z).Clean (short (fn h)) H) {u qs} (run : Check.Does h (M i).front u qs) (logged : Logged h H qs) :
    ((∀ k ∈ ((M i).marked.top σ).key, k.2.1.Holds (((M i).marked.top σ).word H)) ∧ ((M i).marked.top σ).granted (((M i).marked.top σ).word H)) ∧
    ∀ b, let d := (M i).marked.side σ b; (∀ k ∈ d.key, k.2.1.Holds (d.word H)) ∧ d.granted (d.word H) := by
  refine granted (M := fun i => (M i).marked) i fun s k e => ?_
  obtain ⟨_, run, logged⟩ := taken (M := fun i => (M i).marked) i run logged s k e
  have K := R.keysAt i s k e
  obtain ⟨under, same, l⟩ := Key.passed run logged
  exact same ▸ ((Z).start_sound good of (errors := [k.error]) (does_sampling (part := k.part) k.root []) l (by simp) ⟨by decide, by simpa [lowered, family] using K.1.2.1, fun _ => trivial⟩
    (fun d L s => lowered_three.trans (R.pointed good e (K.2.1 _ known) (List.length_take_of_le (by have := under.1; omega)) _ d L s))).2 nb (K.1.2.2 _ _ (oracleAt_holds ..))
/-- What the check of a batch costs, refused or accepted. -/
theorem freeCosts [Inhabited O] (bad : ¬ (Z).Clean (short (fn h)) H) (files links) :
    Check.Costs h H ((Z).weight (short (fn h)) H) ((M i).batch c files links) (4 * low + total + 3 * (1 / 2 ^ 256)) := by
  have quiet : ∀ qs, Silent qs → (qs.map ((Z).weight (short (fn h)) H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  have p := R.priced i σ; have idle := lowered_free (M := M) (round := round) (low := low) (fine := fine) (more := more) (Known := Known)
  have up (e : Bytes → List ℝ≥0∞) (o) : low + (e o).sum ≤ low + most e := add_le_add le_rfl (le_iSup (fun o => (e o).sum) o)
  rw [Member.batch_eq]
  refine (Check.costs_bind (B' := 4 * low + (((M i).marked.side σ false).price round fine σ).cost + (((M i).marked.side σ true).price round fine σ).cost + most (((M i).marked.top σ).price round fine σ)) (Check.costs_bind (R.key_freeCosts lower i good known bad none) fun _ _ _ => Check.costs_bind (R.key_freeCosts lower i good known bad (some false)) fun _ _ _ => R.key_freeCosts lower i good known bad (some true)) fun _ l0 r0 => ?_).mono
    (le_of_eq_of_le (by unfold Member.sampling; ring) ((add_le_add le_rfl p.2.2).trans_eq (add_assoc (4 * low) ..).symm))
  have under := Roster.under i r0 l0
  obtain ⟨x, y, xy, a, a'⟩ := freePaysBy (R.begunModel (h := h) lower i good known (under.2 _)) idle good bad (up _) (up _) c.1 files.weights links.1
  obtain ⟨u, v, uv, b, b'⟩ := freePaysBy (R.begunGuard (h := h) lower i good known (under.2 _)) idle good bad (up _) (up _) c.2 files.safeguardWeights links.2
  unfold Member.inner Member.resolve Paths.resolve
  simp only [bind_assoc, pure_bind]
  refine Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := (M i).protocol.toProtocol)) ?_
  rw [R.string_free]
  refine (Check.costs_bind a fun ⟨f, k⟩ _ ra => Check.costs_bind (B' := y + (v + most (((M i).marked.top σ).price round fine σ))) b fun ⟨g, k'⟩ _ rb =>
    Check.costs_silent quiet (Protocol.RoundByRound.Regular.silent_string (protocol := (M i).protocol.toProtocol)) ?_).mono ?_
  · rw [R.string_free]
    refine Check.costs_bind (a' _ _ _ _ ra) fun model l1 r1 => Check.costs_bind (b' _ _ _ _ rb) fun guard l2 r2 => ?_
    refine Check.costs_whole (Reading.costs_read fun options _ lo _ => Reading.costs_read fun root _ ls _ => Reading.costs_read fun free _ lf _ => ?_)
    refine Reading.costs_silent quiet (silent_fileHashes _) fun _ => Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure
    obtain ⟨reg, _, _, _, _, -, -, -, -, start⟩ := R.rest_free (h := h) lower (c := c) (model := model) (guard := guard) (tied := fun _ _ _ => True) (tied' := fun _ _ _ => True) i good known (check_form Z good r1 l1).2 (check_form Z good r2 l2).2 (framed good (R.labels i σ false).2.2 (part := (M i).model) r1 l1).1 (framed good (R.labels i σ true).2.2 (part := (M i).guard) r2 l2).1 under.1 lo ls lf
    exact (free_costs idle good bad default reg (p.2.1.1 ..) start).mono (le_iSup (fun o => (((M i).marked.top σ).price round fine σ o).sum) options)
  · have two (a b c d e : ℝ≥0∞) : a + (b + (c + (d + e))) = a + c + (b + d) + e := by ring
    refine le_of_eq_of_le (two ..) ((add_le_add (add_le_add xy uv) le_rfl).trans ?_)
    exact le_of_eq (by unfold Prices.cost; ring)
/-- What an accepted batch shows. -/
theorem freeShows (of : Of (fn h) H) (ok : fine σ) (nb : (Z).Clean (short (fn h)) H) {files links root outcome qs}
    (run : Check.Does h ((M i).batch c files links) (root, outcome) qs) (logged : Logged h H qs) : (Framed H (M i).model.frame (digOfDigest c.1) ∧ Framed H (M i).guard.frame (digOfDigest c.2)) ∧ ∃ y y', (((y, digOfDigest c.1) ∈ H ∧ digAt y (M i).model.rootAt ∈ places more y) ∧
      (y', digOfDigest c.2) ∈ H ∧ digAt y' (M i).guard.rootAt ∈ places more y') ∧ ∃ w ∈ (M i).extract ((M i).model.openAt H (digAt y (M i).model.rootAt)), ∀ slot < (M i).slots, ∀ e,
        SealedAt form' (fun _ => True) (M i).slots (M i).masks H (Dig.ofBytes root) slot e → (M i).goal w ((M i).extract' ((M i).guard.openAt H (digAt y' (M i).guard.rootAt))) outcome slot e := by
  have p := R.priced i σ; have idle := lowered_free (M := M) (round := round) (low := low) (fine := fine) (more := more) (Known := Known)
  rw [Member.batch_eq, Check.does_bind] at run
  obtain ⟨_, _, _, r0, run, rfl⟩ := run
  obtain ⟨l0, logged⟩ := logged_append.1 logged
  have key := R.key_free lower i good known of nb r0 l0; have under := Roster.under i r0 l0
  have a := R.begunModel (h := h) lower i good known (under.2 _); have b := R.begunGuard (h := h) lower i good known (under.2 _)
  have sound (s) x y u v w := let d := (M i).marked.side σ s; And.imp_left (fun z => d.words H ▸ z _ (key.2 s).1 (key.2 s).2) ((p.1 s).2.2 ok x y u v w)
  unfold Member.inner Member.resolve Paths.resolve at run
  simp only [bind_assoc, pure_bind] at run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [R.string_free, Check.does_bind] at run
  obtain ⟨⟨f, k⟩, _, _, ra, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨⟨g, k'⟩, _, _, rb, run, rfl⟩ := run
  rw [Check.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [R.string_free, Check.does_bind] at run
  obtain ⟨model, _, _, r1, run, rfl⟩ := run
  rw [Check.does_bind] at run
  obtain ⟨guard, _, q, r2, run, rfl⟩ := run
  rw [Reading.does_whole, Reading.read_bind] at run
  obtain ⟨options, _, lo, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨slots, _, ls, -, run⟩ := run
  rw [Reading.read_bind] at run
  obtain ⟨free, file, lf, -, run⟩ := run
  rw [Reading.lift_bind] at run
  obtain ⟨_, run, rfl⟩ := run
  rw [Reading.does_bind] at run
  obtain ⟨found, _, q3, _, r3, run, rfl⟩ := run
  rw [Reading.does_pure] at run
  obtain ⟨e, rfl, rfl⟩ := run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  simp only [logged_append] at logged
  obtain ⟨-, la, lb, -, l1, l2, -, l3, -⟩ := logged
  have f1 := framed good (R.labels i σ false).2.2 (part := (M i).model) r1 l1; have f2 := framed good (R.labels i σ true).2.2 (part := (M i).guard) r2 l2
  obtain ⟨reg, x, x', y, y', eo, holds, my, tied, start⟩ := R.rest_free (h := h) lower (model := model) (guard := guard) i good known (freeFormBy a idle good of (lower.2 i σ false) (sound false) ra la r1 l1) (freeFormBy b idle good of (lower.2 i σ true) (sound true) rb lb r2 l2) f1.1 f2.1 under.1 lo ls lf
  obtain ⟨w, ew, all⟩ := R.joins _ _ _ _ _ _ _ _ _ _ (tied nb).1 (tied nb).2 ((free_sound idle good r3 l3 reg (p.2.1.1 ..) start).2 nb (eo ▸ enforces_mono (fun _ a _ => a) _ (p.2.1.2 ok _ _ _ _ _ _ _ holds.1 holds.2 key.1.1 key.1.2)) key.1.2)
  refine ⟨⟨f1.1, f2.1⟩, y, y', ⟨⟨my.1, f1.2 _ my.1⟩, my.2, f2.2 _ my.2⟩, w, ew, fun slot lt e se => ?_⟩
  have := all slot lt
  rwa [held_eq se] at this
end Roster
end KL.AnyFiles
