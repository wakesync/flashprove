-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/LoneOnce.lean: a one-time proof that is checked alone, under any tag and seal of its index. -/
import KL.AnyWalk
import Face.FileAlone
noncomputable section
namespace KL.AnyFiles
open KL.Visit FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory Counted
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N : Type} [DecidableEq N]
/-- A tag of 64 bytes, and a seal. -/
abbrev Stamp : Type := {tag : Bytes // tag.length = 64} × Bytes
abbrev stampedAt {S : Type} (part : Committed N S) (head tail : Bytes) (rounds : Stamp → Bytes → Rounds N Bytes) (s : Stamp) : Committed N S := { part with configuration := head ++ s.1.1 ++ tail, rounds := fun _ => rounds s }
/-- The proof hashes the tag between head and tail, and queries the word under the seal's root. -/
structure Solo (N : Type) [DecidableEq N] (round total slight : ℝ≥0∞) (queries : ℕ) where
  (Secret Found : Type)
  part : Committed N Secret
  name : N
  shape : TreeShape
  (frame head tail : Bytes)
  rounds : Stamp → Bytes → Rounds N Bytes
  extract : Oracle → Option Found
  Shows : Found → Prop
  (Sep Parts : Oracle → Bytes → Prop)
  errors : Bytes → List ℝ≥0∞
  labels : part.label = "weights" ∧ part.sampleLabel = "sample" ∧ part.publicFiles = []
  samples : part.Samples Sep round
  parts : shape.Regular ∧ slight ≤ round ∧ ∀ word, shape.Holds word → chance (List.range 1) (fun point => ¬ Parts word point.flatten) ≤ slight
  regular : ∀ s, (stampedAt part head tail rounds s).Regular round errors
  sum : ∀ o, (errors o).sum ≤ total
  finds : ∀ s word, shape.Holds word → Parts word ((s.2.drop 32).take 32) → ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Sep anchor point → ∀ options root answer, root.length = 32 → answer.length = part.answerLength →
    (rounds s options).Enforces (fun _ => ∃ x ∈ extract (sampled (point ++ answer) anchor), Shows x) ([(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] ++ [(name, word)]) (errors options)
  few : ∀ s c file, Few (Paths.firstWith (stampedAt part head tail rounds s) [(name, shape, s.2.take 32)] [] c file) queries Any
/-- By label: the proof, its sample, the sample of a seal, and other first steps. -/
def soloCap (round total slight : ℝ≥0∞) (l : String) : ℝ≥0∞ := if l = "weights" then total else if l = "sample" then round else if l = "sample3" then slight else if ∃ k, l = label k then 0 else ⊤
omit [DecidableEq N] in
theorem Key.few (k : Key N) : Few k.check 4 Any :=
  Counted.step (guardC _) (fun _ _ => Counted.step (liftC (few_hash _)) (fun _ _ => Counted.step (liftC (few_hash _)) (fun _ _ => Counted.step (liftC (few_point ..)) (fun _ _ => few_le (guardC _) (Nat.zero_le _)) (by omega)) (by omega)) (by omega)) (Nat.zero_le _)
namespace Solo
variable {round total slight queries} (x : Solo N round total slight queries)
abbrev «at» := stampedAt x.part x.head x.tail x.rounds
def key (s : Stamp) : Key N := ⟨x.name, x.shape, x.frame, s.1.1.take 32, s.2, slight⟩
/-- **The check**: the seal's ID and sample, then the file. -/
def run (c : Commitment) (s : Stamp) (file : Bytes) : Check Unit := (x.key s).check >>= fun _ => Paths.firstWith (x.at s) [(x.name, x.shape, s.2.take 32)] [] c file >>= fun _ => pure ()
/-- The places of digests that the game watches. -/
def sites (y : Bytes) : List Dig := [42, 43, 43 + x.head.length].map (digAt y) ++ [64, 32].map fun o => digAt y ((unH y).length - o)
def Opens (τ : Game.Log) (s : Stamp) : Prop := ∃ r : Bytes, r.length = 66 ∧ site τ = firstInput "weights" ((x.at s).configuration ++ r) ∧ (x.key s).Under τ
def family (X : Bytes → List Dig) : Family N := ⟨X, round, fun _ τ =>
  if e : ∃ s, x.Opens τ s then further ((x.at e.choose).spotOf [] x.errors (fun a _ _ => ∃ y ∈ x.extract a, x.Shows y) τ (site τ)) (oraclesAt τ [(x.name, x.shape, e.choose.2.take 32)])
  else if ∃ st, site τ = firstInput "sample" st then x.part.pointSpot x.Sep round τ (site τ)
  else if ∃ st, site τ = firstInput "sample3" st then (x.key (⟨.replicate 64 0, List.length_replicate⟩, [])).part.pointSpot x.Parts slight τ (site τ) else ⟨Unit, fun _ => True, .reject, [], []⟩, fun _ _ _ => rfl⟩
theorem few_run (c s file) : Few (x.run c s file) (4 + queries) Any := Counted.step (Key.few _) (fun _ _ => Counted.step (x.few ..) (fun _ _ => done trivial) (by omega)) (by omega)
theorem walks (c s file) : Walks ["sample3", "sample", "weights"] (x.run c s file) := fun b g h H good => by
  refine (Check.costs_bind (B' := b.T "sample" + b.T "weights") (Key.walks (some (x.key s)) b g h H good) fun _ _ _ => Check.costs_last ?_ fun _ _ _ => le_rfl).mono (by simp)
  obtain @⟨_, _, Z, T, caps⟩ := b; replace caps := caps g; have trees := (x.regular s).trees
  have quiet : ∀ qs, Silent qs → (qs.map (Z.weight g H)).sum = 0 := fun _ => Family.weight_silent _ _ H
  rw [← x.labels.1, ← x.labels.2.1]
  refine Check.costs_whole (Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ => Reading.costs_read fun _ _ _ _ =>
    Reading.costs_silent quiet (silent_commitment _) fun _ => Reading.costs_guard fun _ => Reading.costs_silent quiet (silent_fileHashes (x.at s)) fun _ => Reading.costs_last ?_ fun _ _ _ => Reading.costs_pure)
  exact Reading.costs_bind (unseal_left good caps _ _) fun _ _ _ _ => Reading.costs_last (start_left good caps (trees.2.2 ..)
    (List.forall_mem_cons.2 ⟨trees.1, List.forall_mem_cons.2 ⟨seal_regular (x.at s), List.forall_mem_singleton.2 x.parts.1⟩⟩) _ _ _) fun _ _ _ => Reading.costs_hush (HushR.guard' _) quiet
omit [DecidableEq N] in
theorem other {l l' st st'} (a : ShortLabel l) (b : ShortLabel l') (e : firstInput l st = firstInput l' st') : l = l' := eq_of_starts a b (e ▸ starts_first l st)
theorem not_opens {l st d L} (short : ShortLabel l) (ne : l ≠ "weights") : ¬ ∃ s, x.Opens ((firstInput l st, d) :: L) s := fun ⟨_, _, _, e, _⟩ => ne (other short (label_short (some (false, some false))) e)
theorem caps (X g) : Caps (x.family X) g (soloCap round total slight) := fun l st d L => by
  have one : ShortLabel "sample" := label_short (some (false, none))
  unfold soloCap; split_ifs with a b c e; rotate_right; · exact le_top
  · subst a; simp only [family]; split; · exact x.sum _
    have w : ShortLabel "weights" := label_short (some (false, some false))
    rw [if_neg fun ⟨_, e⟩ => absurd (other w one e) (by decide), if_neg fun ⟨_, e⟩ => absurd (other w three_short e) (by decide)]; exact zero_le
  · subst b; simp only [family]; rw [dif_neg (x.not_opens one a), if_pos ⟨_, rfl⟩]; exact (add_zero _).le
  · subst c; simp only [family]; rw [dif_neg (x.not_opens three_short a), if_neg fun ⟨_, e⟩ => b (other three_short one e), if_pos ⟨_, rfl⟩]; exact (add_zero _).le
  · obtain ⟨k, rfl⟩ := e; simp only [family]
    rw [dif_neg (x.not_opens (label_short k) a), if_neg fun ⟨_, e⟩ => b (other (label_short k) one e), if_neg fun ⟨_, e⟩ => c (other (label_short k) three_short e)]; exact le_rfl
variable {X : Bytes → List Dig} (sub : ∀ y, x.sites y ⊆ X y) {h : Hash} {H L : Game.Log}
include sub
theorem last {y n o} (m : o ∈ [64, 32]) (e : n + o = (unH y).length) : digAt y n ∈ X y := sub _ (List.mem_append_right _ (List.mem_map.2 ⟨o, m, by rw [← e, Nat.add_sub_cancel]⟩))
theorem early {y n} (m : n ∈ [42, 43, 43 + x.head.length]) : digAt y n ∈ X y := sub _ (List.mem_append_left _ (List.mem_map_of_mem m))
/-- As Key.Under.seen. -/
theorem seen {s} (under : (x.key s).Under H) (good : Game.Good X H) (t : L <:+ H) (m : Dig.ofBytes (x.key s).id ∈ seen X L) : (x.key s).Under L ∧ Dig.ofBytes (s.2.take 32) ∈ seen X L := by
  have ld := Dig.length_bytes
  obtain ⟨l, u, v, e, a, b⟩ := under
  rw [← e, Dig.ofBytes_bytes] at m
  replace b := good.mem_of_seen t b m
  have z : digAt (tagged 7 ((x.key s).frame ++ u.bytes)) (x.key s).frame.length = u := by
    rw [← List.append_nil u.bytes, tagged_digAt 7 _ _ _ rfl (ld u), Dig.ofBytes_bytes]
  have pl := x.last sub (y := tagged 7 ((x.key s).frame ++ u.bytes)) (n := (x.key s).frame.length) (o := 32) (by decide) (by simp [unH_tagged, ld])
  rw [z] at pl
  replace a := good.mem_of_seen t a (seen_place b (extra_mem pl))
  refine ⟨⟨l, u, v, e, a, b⟩, seen_place a ?_⟩
  have := tagged_digAt 9 [] (s.2.take 32) (s.2.drop 32) rfl (List.length_take_of_le (show 32 ≤ s.2.length from le_trans (by omega) l))
  rw [List.nil_append, List.take_append_drop] at this
  exact this ▸ name_mem _
omit sub in
theorem unique (good : Game.Good X L) {s t} (a : x.Opens L s) (b : x.Opens L t) : s = t := by
  obtain ⟨r, l, e, -, d, n, id, a, a'⟩ := a; obtain ⟨r', l', e', -, d', n', id', b, b'⟩ := b
  have k := (List.append_inj' (List.append_cancel_left (tagged_inj (by omega) (e.symm.trans e'))) (l.trans l'.symm)).1
  have tag : s.1 = t.1 := Subtype.ext (List.append_cancel_left (List.append_cancel_right k))
  obtain rfl : n = n' := (Dig.ofBytes_bytes n).symm.trans ((congrArg _ (id.trans ((congrArg (·.1.take 32) tag).trans id'.symm))).trans (Dig.ofBytes_bytes n'))
  obtain rfl : d = d' := (Dig.ofBytes_bytes d).symm.trans ((congrArg _ (List.append_cancel_left (tagged_inj (by omega) (good.inj a' b')))).trans (Dig.ofBytes_bytes d'))
  exact Prod.ext tag (tagged_inj (by omega) (good.inj a b))
/-- **In a clean log, the rows under a file that passes show the claim.** -/
theorem shown {q c log qs s file u} (ended : Ended X q h c log qs H) (does : Check.Does h (x.run c s file) () u) (logged : Logged h H u) (clean : (x.family X).Clean (short (fn h)) H) :
    ∃ y ∈ x.part.extractor x.extract c log, x.Shows y := by
  obtain ⟨a, b, none⟩ := x.labels; have good := ended.good; have one : ShortLabel "sample" := label_short (some (false, .none))
  simp only [run, Check.does_bind] at does
  obtain ⟨_, _, _, taken, ⟨r, _, _, does, -, rfl⟩, rfl⟩ := does
  simp only [logged_append] at logged; obtain ⟨l0, logged, -⟩ := logged
  obtain ⟨under, same, l⟩ := Key.passed taken l0
  have long : (s.2.take 32).length = 32 := List.length_take_of_le (le_trans (by omega) under.1)
  have parted : x.Parts (Compiler.oracleAt H x.shape (Dig.ofBytes (s.2.take 32))) (x.key s).sample := by
    refine same ▸ ((x.family X).start_sound good ended.of (errors := [slight]) (does_sampling (part := (x.key s).part) (x.key s).root []) l (by simp) ⟨by decide, by simpa [family] using x.parts.2.1, fun _ => trivial⟩
      fun d L t => ?_).2 clean (x.parts.2.2 _ (Compiler.oracleAt_holds ..))
    refine (dif_neg (x.not_opens three_short (by decide))).trans ((if_neg fun ⟨_, e⟩ => absurd (other three_short one e) (by decide)).trans ((if_pos ⟨_, rfl⟩).trans ?_))
    have xt : digAt (firstInput "sample3" (s.2.take 32 ++ x.frame)) 43 = Dig.ofBytes (s.2.take 32) := first_digAt _ [] _ _ (by decide +kernel) long
    replace t : (firstInput "sample3" (s.2.take 32 ++ x.frame), d) :: L <:+ H := t
    rw [← xt, oracleAt_stable good t (seen_place List.mem_cons_self (extra_mem (x.early sub (n := 43) (by simp)))) x.parts.1, Committed.pointSpot,
      show (x.key _).part.pointAt = 43 from (by decide +kernel : 36 + (labelBytes "sample3").length = 43)]; rfl
  have begun : Begun (x.family X) h H (x.at s) [] x.Sep x.errors (fun a _ _ => ∃ y ∈ x.extract a, x.Shows y) [(x.name, x.shape, s.2.take 32)] := by
    refine ⟨⟨(x.regular s).1, (x.regular s).2.1, (x.regular s).2.2.1 _⟩, fun r e => ?_, fun r _ => ⟨x.early sub (by rw [Committed.pointAt, show (x.at s).sampleLabel = _ from b]; exact .head _), fun _ _ _ => ?_⟩, List.forall_mem_singleton.2 x.parts.1⟩; swap
    · rw [show (x.at s).sampleLabel = _ from b]; exact (dif_neg (x.not_opens one (by decide))).trans (if_pos ⟨_, rfl⟩)
    have n : (x.at s).at + 66 = (unH (firstInput (x.at s).label ((x.at s).configuration ++ r))).length := by rw [first_length, List.length_append, e, Committed.at]; omega
    refine ⟨x.last sub (o := 64) (by decide) n, x.last sub (o := 32) (by decide) n, fun d L t => ?_⟩
    rw [show (x.at s).label = _ from a] at t ⊢
    have id : digAt (firstInput "weights" ((x.at s).configuration ++ r)) (43 + x.head.length) = Dig.ofBytes (s.1.1.take 32) := by
      show digAt (firstInput _ (_ ++ s.1.1 ++ _ ++ r)) _ = _
      rw [← List.take_append_drop 32 s.1.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
      exact first_digAt _ _ _ _ rfl (List.length_take_of_le (by rw [s.1.2]; decide))
    obtain ⟨u, v⟩ := x.seen sub under good t (seen_place List.mem_cons_self (extra_mem (id ▸ x.early sub (by simp))))
    have own : x.Opens _ s := ⟨r, by rw [e, show (x.at s).publicFiles = [] from none]; rfl, rfl, u⟩
    have k : ∃ s, x.Opens _ s := ⟨s, own⟩
    refine (dif_pos k).trans ?_
    rw [x.unique (good.mono t) k.choose_spec own, oraclesAt, oraclesAt, List.map_singleton, List.map_singleton, oracleAt_stable good t v x.parts.1]; rfl
  obtain ⟨-, -, y, my, -, found⟩ := begun.first_sound good ended.of x.samples (fun a p k l t o root answer _ lr la _ => x.finds s _ (Compiler.oracleAt_holds ..) parted a p k l t o root answer lr la) does logged
  obtain ⟨z, m, k⟩ := found clean
  obtain ⟨root, n, m'⟩ := firstWith_input does logged
  rw [Committed.input, List.length_eq_zero_iff.1 ((fileHashes_length (x.at s)).trans (by rw [show (x.at s).publicFiles = [] from none]; rfl)), List.append_nil] at m'
  exact ⟨z, (ended.extractor x.part _ (x.regular s).1 my (good.inj m' my ▸ x.last sub (o := 32) (by decide) (by simp [unH_tagged, n, none]))).trans m, k⟩
omit sub
/-- **Soundness for one proof**, which brings tag and seal. -/
theorem sound {Tape F : Type} [Inhabited F] (stamp : F → Stamp) (file : F → Bytes) {check : Commitment → F → DeterministicOracleAlgorithm Bool}
    (runs : ∀ h c π, (check c π).evaluate h = true → (Check.at h (x.run c (stamp π) (file π))).isSome) (draw commit) :
    SoundForWith (fileAlone (Raw := x.Found) (Tape := Tape) draw commit check) (x.part.extractor x.extract) (fun y _ _ => x.Shows y) (Errors.compiled ⟨round, slight + (round + total), 0⟩ (4 + queries)) := by
  intro cq pq State committer hc prover hp
  rw [Sh.Game.sound_form]
  let own (c π) : DeterministicOracleAlgorithm Bool := do pure (← (x.run c (stamp π) (file π)).run).isSome
  let Z := x.family x.sites
  obtain ⟨Φ, Ψ, fair, bound, bad⟩ := Z.fair (((cq + pq : ℕ) : ℝ≥0∞) * round + (slight + (round + total)))
  refine le_trans (lintegral_mono fun h => ?_) ((game₂ id id (second := prover) (X := Z.X) (fun _ => le_rfl) fair bound ∅ (third := fun c v => own c v.2.2) (res := fun c log v r => (x.part.extractor x.extract c log, v.1, v.2.1, r))
    (E := {(extracted, prompt, output, accepted) | accepted = true ∧ ¬ ∃ weights, extracted = some weights ∧ x.Shows weights}) (V := 4 + queries) hc hp
    (fun c v => FewAlg.queryBound (Q := Any) (FewAlg.bind (x.few_run ..) (fun _ _ => trivial) le_rfl)) fun h c log v H both _ ⟨yes, no⟩ => ?_).trans ?_); rotate_right
  · simp only [Errors.compiled, Set.mem_empty_iff_false, if_false, lintegral_const, zero_mul, zero_add, add_zero]; exact (add_comm ..).le
  · simp only [ManyProofsKit.run_bind, ManyProofsKit.run_step, PMF.pure_bind, ManyProofsKit.run_done]
    refine ManyProofsKit.ep_bind_le fun a => ManyProofsKit.ep_bind_le fun v => ?_
    simp only [eventProbability, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq]
    split; swap; · exact zero_le
    rename_i k; rw [if_pos ⟨(evaluate_bind ..).trans (runs h _ _ k.1), k.2⟩]
  have e := both c (.head _)
  simp only [own, evaluate_bind, evaluate_pure, asks_bind, asks_pure, List.append_nil] at yes e
  obtain ⟨⟨⟩, ran⟩ := Option.isSome_iff_exists.1 yes; have does := Check.does_of_at ran
  have cost := x.walks c (stamp v.2.2) (file v.2.2) ⟨_, Z, _, x.caps _⟩ (short (fn h)) h H e.good e.logged
  by_contra k
  exact no (x.shown (fun _ => List.Subset.refl _) e does e.logged fun τ s b => k (bad _ _ τ ((e.account _ _ _ (Z.price_le _) (fun _ => Z.price_silent _) fun _ => Z.price_le_weight _).trans
    (add_le_add le_rfl (cost.trans_eq (by simp [soloCap])))) s b))
end Solo
end KL.AnyFiles
