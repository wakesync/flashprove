-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PolicyRoster.lean: proofs at any members under any told pairs, beside one-time proofs that are checked alone. -/
import KL.PolicyGame
import KL.LoneOnce
noncomputable section
namespace KL.AnyFiles
open KL.OneLog KL.Visit FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N O V I : Type} [DecidableEq N] {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} {Known : I → Step → Game.Log → Prop}
/-- A one-time proof that is checked alone, and what it shows of the extracted rows. -/
structure Lone (N : Type) [DecidableEq N] (round total : ℝ≥0∞) (queries : ℕ) where
  (Secret Found : Type)
  part : Committed N Secret
  extract : Oracle → Option Found
  Shows : Found → Prop
  Sep : Oracle → Bytes → Prop
  errors : Bytes → List ℝ≥0∞
  labels : part.label = "weights" ∧ part.sampleLabel = "sample" ∧ part.publicFiles = []
  samples : part.Samples Sep round
  regular : part.Regular round errors
  sum : ∀ o, (errors o).sum ≤ total
  finds : ∀ anchor point, part.anchor.2.Holds anchor → point.length = 32 → Sep anchor point → ∀ options root answer, root.length = 32 → answer.length = part.answerLength →
    (part.rounds [] options).Enforces (fun _ => ∃ x ∈ extract (sampled (point ++ answer) anchor), Shows x) [(part.anchor.1, anchor), (part.sealName, [root ++ (point ++ answer)])] (errors options)
  few : ∀ c file, Few (part.first [] c file none) queries Any
def Begins (k : Step) (τ : Game.Log) : Prop := ∃ st, site τ = firstInput (label k) st
theorem begins {k k' st d L} : Begins k ((firstInput (label k') st, d) :: L) ↔ k' = k := ⟨fun ⟨_, e⟩ => (first_inj e).1, fun e => ⟨st, e ▸ rfl⟩⟩
def cap (round total other : ℝ≥0∞) (l : String) : ℝ≥0∞ := if l = "weights" then total else if l = "sample" then round else if (∃ k, l = label k) ∨ l = "sample3" then other else ⊤
omit [DecidableEq N] in
theorem capped {Z : Family N} {g other} (k : ∀ k st d L, (Z.start g ((firstInput (label k) st, d) :: L)).errors.sum ≤ if k = some (false, some false) then total else if k = some (false, none) then round else other)
    (three : ∀ st d L, (Z.start g ((firstInput "sample3" st, d) :: L)).errors.sum ≤ other) : Caps Z g (cap round total other) := fun l st d L => by
  unfold cap; split_ifs with a b c
  exacts [a ▸ k (some (false, some false)) .., b ▸ k (some (false, none)) .., by obtain ⟨j, rfl⟩ | rfl := c; swap; exact three ..; have := k j st d L; rwa [if_neg (by rintro rfl; exact a rfl), if_neg (by rintro rfl; exact b rfl)] at this, le_top]
namespace Lone
variable {queries} (x : Lone N round total queries) (more)
def family : Family N := ⟨places more, round, fun _ τ => if Begins (some (false, some false)) τ then x.part.spotOf [] x.errors (fun a _ _ => ∃ y ∈ x.extract a, x.Shows y) τ (site τ)
  else if Begins (some (false, none)) τ then x.part.pointSpot x.Sep round τ (site τ) else ⟨Unit, fun _ => True, .reject, [], []⟩, fun _ _ _ => rfl⟩
theorem caps (g) : Caps (x.family more) g (cap round total 0) := capped (fun k st d L => by
  simp only [family, begins]; split_ifs; exacts [x.sum _, (add_zero _).le, le_rfl]) fun st d L => by
  have no k : ¬ Begins k ((firstInput "sample3" st, d) :: L) := fun ⟨_, e⟩ => label_ne e
  simp only [family, no, if_false]; exact le_rfl
theorem shown {q h c log qs H file r} (ended : Ended (places more) q h c log qs H) {u} (does : Check.Does h (x.part.first [] c file none) r u) (logged : Logged h H u)
    (clean : (x.family more).Clean (short (fn h)) H) : ∃ y ∈ x.part.extractor x.extract c log, x.Shows y := by
  obtain ⟨a, b, none⟩ := x.labels
  have begun : Begun (x.family more) h H x.part [] x.Sep x.errors fun a _ _ => ∃ y ∈ x.extract a, x.Shows y := by
    refine ⟨⟨x.regular.1, x.regular.2.1, x.regular.2.2.1 _⟩, fun r e => ?_, fun r _ => ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (by rw [Committed.pointAt, b]; decide +kernel))), fun _ _ _ => ?_⟩, nofun⟩
    · have n : x.part.at + 66 = (unH (firstInput x.part.label (x.part.configuration ++ r))).length := by rw [first_length, List.length_append, e, Committed.at]; omega
      exact ⟨last_mem (o := 64) (by decide) n, last_mem (o := 32) (by decide) n, fun _ _ _ => if_pos ⟨_, congrArg (firstInput · _) a⟩⟩
    · rw [b]; exact (if_neg (mt (begins (k := some (false, some false)) (k' := some (false, .none))).1 (by decide))).trans (if_pos ⟨_, rfl⟩)
  obtain ⟨-, -, y, my, -, found⟩ := begun.first_sound ended.good ended.of x.samples (fun a p k l s o root answer _ lr la _ => x.finds a p k l s o root answer lr la) does logged
  obtain ⟨z, m, k⟩ := found clean
  refine ⟨z, (ended.extractor _ _ x.regular.1 my ?_).trans m, k⟩
  unfold Committed.first at does
  rw [Reading.does_whole, Reading.read_bind] at does
  obtain ⟨_, _, -, -, does⟩ := does
  rw [Reading.read_bind] at does
  obtain ⟨root, _, l, -, does⟩ := does
  iterate 2
    rw [Reading.read_bind] at does
    obtain ⟨_, _, -, -, does⟩ := does
  rw [Reading.lift_bind] at does
  obtain ⟨_, does, rfl⟩ := does
  rw [Reading.guard_bind] at does
  simp only [asks_commitment, logged_append] at logged
  have m : (x.part.input h root, digOfDigest c) ∈ H := does.1.2 ▸ digOf_commitment x.part h root ▸ logged.1.2 _ List.mem_cons_self
  rw [Committed.input, List.length_eq_zero_iff.1 ((fileHashes_length x.part).trans (by rw [none]; rfl)), List.append_nil] at m
  exact ended.good.inj m my ▸ last_mem (o := 32) (by decide) (by simp [unH_tagged, l, none])
end Lone
/-- The family of a proof that is checked alone, with or without a seal. -/
structure Aside (N : Type) [DecidableEq N] (round total : ℝ≥0∞) (more : Bytes → List Dig) (queries : ℕ) where
  base : Family N
  slight : ℝ≥0∞
  small : 3 * slight ≤ 2 * round
  capped : ∀ g, Caps base g (soloCap round total slight)
def Aside.family {queries} (x : Aside N round total more queries) : Family N := { x.base with X := places more, bound := round }
theorem Aside.caps {queries} (x : Aside N round total more queries) (g) : Caps x.family g (soloCap round total x.slight) := x.capped g
theorem Aside.pays {queries} (x : Aside N round total more queries) {n : ℕ} (le : n ≤ 3) : n * x.slight + (round + round) ≤ 4 * round :=
  (add_le_add ((mul_le_mul_left (by exact_mod_cast le) _).trans x.small) le_rfl).trans_eq (by ring)
def Lone.aside {queries} (x : Lone N round total queries) (more) : Aside N round total more queries :=
  ⟨x.family more, 0, by simp, fun g l st d L => (x.caps more g l st d L).trans_eq (by unfold cap soloCap; by_cases l = "sample3" <;> simp [*])⟩
def Solo.aside {slight n} (x : Solo N round total slight n) (more) (small : 3 * slight ≤ 2 * round) (queries) : Aside N round total more queries := ⟨x.family (places more), slight, small, x.caps _⟩
variable (R : Roster M round total fine more Known)
include R
theorem members_caps (g) : Caps (AnyFiles.family M round fine more Known) g (cap round (total + 3 * (1 / 2 ^ 256)) ⊤) := capped (three := fun _ _ _ => le_top) fun k st d L => by
  show (dite ..: Spot N).errors.sum ≤ _
  split; swap
  · split; swap; · exact zero_le
    rename_i e; obtain ⟨-, -, _, -, a⟩ := e.choose_spec
    exact (label_ne a.symm).elim
  rename_i e; obtain ⟨⟨r, a⟩, -⟩ := e.choose_spec; generalize e.choose.1 = i, e.choose.2 = j at a
  obtain rfl : k = j := by rcases j with _ | ⟨_, _ | _⟩; exacts [(first_inj a.2.1).1, (first_inj a.2).1, (first_inj a.2.1).1]
  split_ifs with u v; rotate_left; · exact v ▸ (add_zero _).le
  · exact le_top
  subst u; exact ((le_iSup (fun o => ((Side.price round fine _ _).1 o).sum) _).trans (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add)))).trans (R.priced i (pieceOf g)).2.2
variable {J : Type} {queries tests : ℕ} (lone : J → Aside N round total more queries)
omit R in
variable (M fine more Known) in
def families (i : Option J) : Family N := i.elim (AnyFiles.family M round fine more Known) fun j => (lone j).family
local notation "Z" => families M fine more Known lone
local notation "price" => tests * round + (4 * round + total + 3 * (1 / 2 ^ 256))
omit R in
variable (M fine more Known tests) in
/-- A check without a batch: its queries, its cost in each family, and what it shows. -/
def Extra (run : Check Unit) (told : List Commitment) (Shows : QueryLog → Prop) : Prop := Few run (tests + queries) Any ∧
  (∀ i h H, Game.Good (places more) H → ¬ (Z i).Clean (short (fn h)) H → Check.Costs h H ((Z i).weight (short (fn h)) H) run price) ∧
  ∀ q h log qs H u, (∀ d ∈ told, Ended (places more) q h d log qs H) → fine (pieceOf (short (fn h))) → Check.Does h run () u → Logged h H u → (∀ i, (Z i).Clean (short (fn h)) H) → Shows log
omit R in
theorem Extra.imp {run told P Q} (k : Extra M fine more Known tests lone run told P) (f : ∀ log, P log → Q log) : Extra M fine more Known tests lone run told Q :=
  ⟨k.1, k.2.1, fun q h log qs H u a b c d e => f _ (k.2.2 q h log qs H u a b c d e)⟩
omit R [DecidableEq N] in
theorem two : round + round ≤ 4 * round := by rw [← two_mul]; gcongr; norm_num
theorem Roster.alone {told c} (m : c ∈ told) (j file) {x : Lone N round total queries} (own : lone j = x.aside more := by rfl) :
    Extra M fine more Known tests lone (x.part.first [] c file none >>= fun _ => pure ()) told fun log => ∃ y ∈ x.part.extractor x.extract c log, x.Shows y := by
  refine ⟨Counted.step (x.few ..) (fun _ _ => Counted.done trivial) (by omega), fun i h H good _ => Check.costs_last (fun l => ?_) fun _ _ _ => le_rfl, fun q h log qs H u all _ run l nb => ?_⟩
  · have walk b g := walks_first x.regular.trees [] c file b g h H; rw [x.labels.1, x.labels.2.1] at walk
    refine le_add_left (le_trans (b := round + (total + 3 * (1 / 2 ^ 256))) ?_ (by rw [add_assoc]; exact add_le_add (le_self_add.trans two) le_rfl))
    cases i
    · exact (walk ⟨_, _, _, members_caps R⟩ _ good l).trans_eq (by simp [cap])
    · exact (walk ⟨_, _, _, (lone _).caps⟩ _ good l).trans (le_of_eq_of_le (by simp [soloCap]) (add_le_add le_rfl le_self_add))
  · obtain ⟨_, _, _, ran, -, rfl⟩ := Check.does_bind.1 run; have := nb (some j); rw [families, Option.elim_some, own] at this; exact x.shown more (all _ m) ran (logged_append.1 l).1 this
theorem members_three (g) : Caps (AnyFiles.family M round fine more Known) g fun l => if l = "sample3" then round else cap round (total + 3 * (1 / 2 ^ 256)) ⊤ l := fun l st d L => by
  dsimp only; split; swap; · exact members_caps R g l st d L
  subst l
  show (dite ..: Spot N).errors.sum ≤ _
  rw [dif_neg (by rintro ⟨⟨_, k⟩, ⟨_, a⟩, -⟩; rcases k with _ | ⟨_, _ | _⟩; exacts [label_ne a.2.1, label_ne a.2, label_ne a.2.1])]
  split; swap; · exact zero_le
  rename_i e; exact (add_zero _).le.trans (R.keysAt _ _ _ e.choose_spec.1).1.2.1
/-- The same under any tag and seal, if the game watches the place of the ID. -/
theorem Roster.solo {told c} (m : c ∈ told) (j stamp file) {slight n small} {x : Solo N round total slight n} (own : lone j = x.aside more small queries) (few : 4 + n ≤ tests + queries) (place : ∀ y, digAt y (43 + x.head.length) ∈ more y) :
    Extra M fine more Known tests lone (x.run c stamp file) told fun log => ∃ y ∈ x.part.extractor x.extract c log, x.Shows y := by
  refine ⟨few_le (x.few_run ..) few, fun i h H good _ l => le_add_left ?_, fun q h log qs H u all _ run l nb => ?_⟩
  · cases i
    · exact (x.walks c stamp file ⟨_, _, _, members_three R⟩ _ h H good l).trans (le_of_eq_of_le (by simp [cap, add_assoc]) ((add_le_add two le_rfl).trans (add_assoc ..).ge))
    · exact (x.walks c stamp file ⟨_, _, _, (lone _).caps⟩ _ h H good l).trans (le_add_right (le_trans (by simp [soloCap, ← add_assoc]; gcongr; exact le_self_add) (add_le_add ((lone _).pays (n := 1) (by decide)) le_rfl)))
  have := nb (some j); rw [families, Option.elim_some, own] at this
  refine x.shown (fun y => List.append_subset.2 ⟨List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨?_, List.forall_mem_singleton.2 (List.mem_append_right _ (place y))⟩⟩), List.forall_mem_map.2 fun o k => ?_⟩) (all _ m) run l this
  iterate 2 exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (by decide)))
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun o => digAt y ((unH y).length - o)) (by revert o; decide)))
omit R in
theorem gated {α : Type} (gate : DeterministicOracleAlgorithm Bool) (x : Check α) (h) : let y := liftM gate >>= fun ok : Bool => if ok then x else failure
    Check.at h y = (if gate.evaluate h then Check.at h x else none) ∧ Check.asked h y = Compiler.asks h gate ++ if gate.evaluate h then Check.asked h x else [] := by
  dsimp only; rw [Check.asked_bind, Check.at_bind, Check.at_liftM, show Check.asked h (liftM gate) = _ from (Check.does_liftM.2 ⟨rfl, rfl⟩).2]
  cases gate.evaluate h <;> exact ⟨rfl, rfl⟩
omit R in
theorem gate_costs {α : Type} {gate : DeterministicOracleAlgorithm Bool} (brief : Few gate tests Any) {x : Check α} {i h H g B} (k : Logged h H (Compiler.asks h gate) → gate.evaluate h = true → Check.Costs h H ((Z i).weight g H) x B) :
    Check.Costs h H ((Z i).weight g H) (liftM gate >>= fun ok : Bool => if ok then x else failure) (tests * round + B) := fun l => by
  rw [(gated ..).2] at l ⊢; rw [logged_append] at l; rw [List.map_append, List.sum_append]
  refine add_le_add ((List.sum_le_card_nsmul _ round (List.forall_mem_map.2 fun _ _ => iSup₂_le fun _ _ => (Family.price_le ..).trans_eq (by cases i <;> rfl))).trans (by rw [List.length_map, nsmul_eq_mul]; gcongr; exact asks_le brief)) ?_
  split; swap; · exact zero_le
  rw [if_pos ‹_›] at l; exact k l.1 ‹_› l.2
omit [DecidableEq N] R in
theorem cap_zero {slight} (k) (u : label k ≠ "weights") (v : label k ≠ "sample") : soloCap round total slight (label k) = 0 := (if_neg u).trans ((if_neg v).trans ((if_neg (by revert k; decide +kernel)).trans (if_pos ⟨k, rfl⟩)))
omit R in
/-- The check of a one-time proof, with its link if there is one. -/
def held {S : Type} (part : Committed N S) (link : LinkProof N) (string : List Bytes) (c : Commitment) (file : Bytes) (later : Option Bytes) (names : Bytes) : Check (Link N) :=
  part.resolve link string c file none later none >>= fun r => part.check string c r.1 names r.2
omit R in
def hold {W G : Type} (pieces : List Bytes) (model : Committed N W) (guard : Committed N G) (link link' : LinkProof N) (c : Commitment × Commitment) (files : ProofFiles × LinkFiles) : Check Unit := do
  let string ← drawString pieces
  let _ ← held model link string c.1 files.1.weights files.2.1 files.1.names
  let _ ← held guard link' string c.2 files.1.safeguardWeights files.2.2 files.1.safeguardNames
omit R in
/-- The same under keys for the one-time proofs. -/
def holdBy {W G : Type} (K K' : Option (Key N)) (pieces : List Bytes) (model : Committed N W) (guard : Committed N G) (link link' : LinkProof N) (c : Commitment × Commitment) (files : ProofFiles × LinkFiles) : Check Unit :=
  K.elim (pure ()) Key.check >>= fun _ => K'.elim (pure ()) Key.check >>= fun _ => liftM (drawString pieces) >>= fun string =>
  (Paths.Once.resolve model link (heldBy model link K) string c.1 files.1.weights files.2.1 >>= fun r => model.check string c.1 r.1 files.1.names r.2) >>= fun _ =>
  (Paths.Once.resolve guard link' (heldBy guard link' K') string c.2 files.1.safeguardWeights files.2.2 >>= fun r => guard.check string c.2 r.1 files.1.safeguardNames r.2) >>= fun _ => pure ()
theorem Roster.held {i} (leafy : Leafy (M i).protocol) {gate : DeterministicOracleAlgorithm Bool} (brief : Few gate tests Any) (opens : ∀ h H, Logged h H (Compiler.asks h gate) → gate.evaluate h = true → ∀ k, Known i k H)
    (found : ∀ σ a d x, ((M i).tied σ false a d x → ((M i).extract a).isSome) ∧ ((M i).tied σ true a d x → ((M i).extract' a).isSome)) {told} {c : Commitment × Commitment} (m : c.1 ∈ told ∧ c.2 ∈ told) (files) :
    let run := holdBy ((M i).onceKey false) ((M i).onceKey true) (M i).pieces (M i).model (M i).guard (M i).link (M i).link' c files; Few run queries Any → Extra M fine more Known tests lone (liftM gate >>= fun ok : Bool => if ok then run else failure) told fun log =>
      (Told more gate (M i).model.frame c.1 log ∧ ((M i).model.extractor (M i).extract c.1 log).isSome) ∧ Told more gate (M i).guard.frame c.2 log ∧ ((M i).guard.extractor (M i).extract' c.2 log).isSome := by
  intro run few
  have under {K : Option (Key N)} {h H u qs} (r : Check.Does h (K.elim (pure ()) Key.check) u qs) (l : Logged h H qs) x (e : x ∈ K) : ∃ qs, Check.Does h x.check () qs ∧ Logged h H qs := ⟨_, by rwa [show K = some x from e] at r, l⟩
  have seen {K : Option (Key N)} {h H} (k : ∀ x ∈ K, ∃ qs, Check.Does h x.check () qs ∧ Logged h H qs) x (e : x ∈ K) : x.Under H := let ⟨_, a, b⟩ := k x e; (Key.passed a b).1
  refine ⟨Counted.step (Q := Any) (liftC brief) (fun ok _ => by cases ok; exacts [failC, few_le few (by omega)]) (by omega), fun j h H good bad => gate_costs lone brief fun l yes => ?_, fun q h log qs H u all ok does l nb => ?_⟩
  · have quiet {f B} := Check.costs_silent (h := h) (H := H) (β := Unit) (f := f) (B := B) (W := (Z j).weight (short (fn h)) H) (fun _ => Family.weight_silent _ _ H) (Protocol.RoundByRound.Regular.silent_string (protocol := (M i).protocol.toProtocol))
    cases j
    · have up (e : Bytes → List ℝ≥0∞) (o) : (AnyFiles.family M round fine more Known).bound + (e o).sum ≤ round + most e := add_le_add le_rfl (le_iSup (fun o => (e o).sum) o)
      let w b := ((M i).side (pieceOf (short (fn h))) b).price round fine (pieceOf (short (fn h)))
      refine (Check.costs_bind (R.key_costs i good (opens _ _ l yes) bad (some false)) fun _ l0 r0 => Check.costs_bind (B' := 4 * round + ((w false).cost + (w true).cost)) (R.key_costs i good (opens _ _ l yes) bad (some true)) fun _ l1 r1 => quiet ?_).mono ?_
      · obtain ⟨x, y, xy, a, a'⟩ := paysBy (link := (M i).link) (dressed (R.begun (h := h) good (opens _ _ l yes) false (seen (under r0 l0)))) good bad (up _) (up _) c.1 files.1.weights files.2.1
        obtain ⟨u, v, uv, b, b'⟩ := paysBy (link := (M i).link') (dressed (R.begun (h := h) good (opens _ _ l yes) true (seen (under r1 l1)))) good bad (up _) (up _) c.2 files.1.safeguardWeights files.2.2
        rw [R.string_eq]
        exact (Check.costs_bind (Check.costs_bind a fun _ _ r => a' _ _ _ _ r) fun _ _ _ => Check.costs_last (Check.costs_bind b fun _ _ r => b' _ _ _ _ r) fun _ _ _ => le_rfl).mono ((add_le_add xy uv).trans_eq (by unfold Prices.cost; ring))
      rw [add_assoc (4 * round) total]; refine le_trans ?_ (add_le_add le_rfl (R.priced i (pieceOf (short (fn h)))).2.2)
      exact le_iff_exists_add.2 ⟨most (((M i).top (pieceOf (short (fn h)))).price round fine (pieceOf (short (fn h)))) + (M i).errs none, by unfold Member.sampling; ring⟩
    rename_i j; have caps := (lone j).caps
    refine (Check.costs_bind (Key.walks _ ⟨_, _, _, caps⟩ _ h H good) fun _ _ _ => Check.costs_bind (B' := round + round + (total + 0)) (Key.walks _ ⟨_, _, _, caps⟩ _ h H good) fun _ _ _ => quiet ?_).mono ?_; swap
    · exact le_add_right (le_of_eq_of_le (by simp [soloCap]; ring) (add_le_add ((lone j).pays (n := 2) (by decide)) le_rfl))
    generalize (drawString _).evaluate h = s
    obtain ⟨x, y, xy, a, a'⟩ := held_left (h := h) good (caps (short (fn h))) leafy.1.model leafy.2.1 (fun k m => (R.onceKeys i false k m).1.1) s c.1 files.1.weights files.2.1 files.1.names
    obtain ⟨u, v, uv, b, b'⟩ := held_left (h := h) good (caps (short (fn h))) (leafy.1.safeguard _ rfl) (leafy.2.2 _ rfl) (fun k m => (R.onceKeys i true k m).1.1) s c.2 files.1.safeguardWeights files.2.2 files.1.safeguardNames
    refine (Check.costs_bind (Check.costs_bind a fun _ _ r => a' _ r) fun _ _ _ => Check.costs_last (Check.costs_bind b fun _ _ r => b' _ r) fun _ _ _ => le_rfl).mono ((add_le_add xy uv).trans ?_)
    have a := R.labels i 0 false; have b := R.labels i 0 true
    rw [show (M i).protocol.model.sampleLabel = _ from a.2.1, show (M i).protocol.model.label = _ from a.1 false, show (M i).protocol.links.model.label = _ from a.1 true, show (M i).guard.sampleLabel = _ from b.2.1,
      show (M i).guard.label = _ from b.1 false, show (M i).protocol.links.safeguard.label = _ from b.1 true]
    simp (disch := decide) only [cap_zero, add_zero]
    exact le_of_eq (by simp [soloCap, label]; ring)
  obtain ⟨e, rfl⟩ : Check.at h _ = some () ∧ Check.asked h _ = u := does
  rw [(gated ..).1, Option.ite_none_right_eq_some] at e; rw [(gated ..).2, if_pos e.1, logged_append] at l
  have does : Check.Does h run () (Check.asked h run) := Check.does_of_at e.2
  generalize Check.asked h run = u at does l; have good := (all _ m.1).good
  have p := (R.priced i (pieceOf (short (fn h)))).1
  unfold run holdBy at does; rw [Check.does_bind] at does; obtain ⟨_, _, _, k0, does, rfl⟩ := does; rw [Check.does_bind] at does; obtain ⟨_, _, _, k1, does, rfl⟩ := does
  rw [Check.lift_bind, R.string_eq] at does; simp only [Check.does_bind] at does
  obtain ⟨_, ⟨_, _, _, ⟨_, _, _, ra, r1, rfl⟩, ⟨_, _, _, ⟨_, _, _, rb, r2, rfl⟩, -, rfl⟩, rfl⟩, rfl⟩ := does
  simp only [logged_append] at l; obtain ⟨l, m0, m1, -, ⟨la, l1⟩, ⟨lb, l2⟩, -⟩ := l
  have a := dressed (R.begun (h := h) good (opens _ _ l e.1) false (seen (under k0 m0))); have b := dressed (R.begun (h := h) good (opens _ _ l e.1) true (seen (under k1 m1)))
  have f1 := framed good (R.labels i 0 false).2.2 (part := (M i).model) r1 l1; have f2 := framed good (R.labels i 0 true).2.2 (part := (M i).guard) r2 l2
  obtain ⟨_, _, _, y, -, -, -, -, my, -, t⟩ := formBy (link := (M i).link) a good (all _ m.1).of (R.samples i _ false) (R.established i good (opens _ _ l e.1) (all _ m.1).of ok (nb none) false (under k0 m0)) ra la r1 l1
  obtain ⟨_, _, _, y', -, -, -, -, my', -, t'⟩ := formBy (link := (M i).link') b good (all _ m.1).of (R.samples i _ true) (R.established i good (opens _ _ l e.1) (all _ m.1).of ok (nb none) true (under k1 m1)) rb lb r2 l2
  have known {f d} (m : d ∈ told) (q : Framed H f (digOfDigest d)) : Told more gate f d log := let ⟨L, s, z, k⟩ := (all d m).first; ⟨h, L, H, good, s, z, l, e.1, q.imp fun _ q => ⟨q.1, k _ q.2⟩⟩
  exact ⟨⟨known m.1 f1.1, (all _ m.1).extractor _ _ (p false).1.1 my (f1.2 _ my) ▸ (found ..).1 (t (nb none))⟩, known m.2 f2.1, (all _ m.2).extractor _ _ (p true).1.1 my' (f2.2 _ my') ▸ (found ..).2 (t' (nb none))⟩
end KL.AnyFiles
