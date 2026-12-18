-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/StarOnly.lean: which inputs provers and services hash. After KL/RidePlays and KL/RideTop, with states that are answers of the hash function. -/
import KL.Star
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Star
open VerifiableInference Ride HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
variable {α β Name Secret W S V Report : Type} {h : Hash} {ok : BitString → Prop}
/-- The property holds at inputs of even length, of trees, files and searches, and within transcripts at states that are answers. -/
structure Lets' (h : Hash) (ok : BitString → Prop) : Prop where
  even : ∀ b : Bytes, Even b.length → ok (bitsOfBytes b)
  use : ∀ u ∈ [1, 7, 9, 11, 16, 18, 21, 22, 44], ∀ x, ok (bitsOfBytes (tagged u x))
  inner : ∀ y, ∀ label ∈ innerLabels, ∀ data, ok (chainInput (digestBytes (h y)) label data)
  cell : ∀ y, ∀ u ∈ [3, 8, 12], ∀ x, ok (bitsOfBytes (tagged u (digestBytes (h y) ++ x)))
/-- And at the inputs of seals. -/
def Seals (ok : BitString → Prop) : Prop := ∀ u ∈ [6, 23, 24, 26], ∀ x, ok (bitsOfBytes (tagged u x))
def Answer (h : Hash) (state : Bytes) : Prop := ∃ y, state = digestBytes (h y)
theorem chain' {state label data} (yes : ok (chainInput state label data)) : Only h ok (chain state label data) ∧ Answer h ((chain state label data).evaluate h).state := ⟨(only_chain yes).1, _, rfl⟩
namespace Lets'
variable (lets : Lets' h ok)
include lets
theorem tagged (u : ℕ) (x : Bytes) (m : u ∈ [1, 7, 9, 11, 16, 18, 21, 22, 44] := by decide) : Only h ok (hash (tagged u x)) := only_hash (lets.use u m x)
theorem leaf (rule : LeafRule) (place : ℕ) (salt content : Bytes) (even : rule = .whole → Even content.length) : Only h ok (rule.hash place salt content) := by
  cases rule with
  | salted tree padded => exact lets.tagged 1 _
  | whole => exact only_hash (lets.even _ (even rfl))
  | parts count =>
    refine (only_mapM fun i _ => only_hash ?_).bind (only_hash ?_) <;> split
    exacts [lets.even _ (by rw [‹List.length _ = _›]; decide), lets.use 16 (by decide) _, lets.even _ (Ride.even_flatten (by simp)), lets.use 18 (by decide) _]
theorem levelAbove : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelAbove l)
  | [], _ | [_], _ => only_pure _
  | a :: b :: l, all => (only_hash (lets.even _ (by rw [List.length_append, all a (by simp), all b (by simp)]; decide))).bind
    ((levelAbove l fun d m => all d (by simp [m])).bind (only_pure _))
theorem levelsAbove : ∀ (k : ℕ) (l : List Bytes), (∀ d ∈ l, d.length = 32) → Only h ok (levelsAbove k l)
  | 0, _, _ => only_pure _
  | k + 1, l, all => (lets.levelAbove l all).bind ((levelsAbove k _ ((levelAbove_facts h l).2.1 all)).bind (only_pure _))
theorem fours : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelOfFours l)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => only_pure _
  | a :: b :: c :: d :: l, all => (only_hash (lets.even _ (by simp only [List.length_append, all a (by simp), all b (by simp), all c (by simp), all d (by simp)]; decide))).bind
    ((fours l fun d m => all d (by simp [m])).bind (only_pure _))
theorem build {shape : TreeShape} {leaves : Leaves} (even : shape.EvenAt leaves) : Only h ok (shape.build leaves) := by
  refine (only_mapM fun place m => lets.leaf _ _ _ _ fun e => even e place (List.mem_range.1 m)).bind ?_
  have long : ∀ d ∈ ((List.range shape.leaves).mapM fun place => shape.rule.hash place (leaves place).1 (leaves place).2).evaluate h, d.length = 32 := by simp [length_leafHash]
  dsimp only
  split
  · exact (lets.fours _ long).bind ((lets.levelsAbove _ _ (levelOfFours_facts h _).2.1).bind (only_pure _))
  · exact (lets.levelsAbove _ _ long).bind (only_pure _)
theorem flush {t : Transcript} (l : Answer h t.state) : Only h ok t.flush ∧ Answer h (t.flush.evaluate h).state := by
  unfold Transcript.flush
  split
  exacts [⟨only_pure _, l⟩, let ⟨_, e⟩ := l; chain' (e ▸ lets.inner _ _ (by decide) _)]
theorem absorb {t : Transcript} (l : Answer h t.state) (label data) (inner : label ∈ innerLabels := by decide) : Only h ok (t.absorb label data) ∧ Answer h ((t.absorb label data).evaluate h).state :=
  have ⟨a, _, e⟩ := lets.flush l
  have b := chain' (h := h) (e ▸ lets.inner _ label inner data)
  ⟨a.bind b.1, by rw [Transcript.absorb, evaluate_bind]; exact b.2⟩
theorem value {state : Bytes} (l : Answer h state) (cell : Cell) : Only h ok (cell.value state) := by
  obtain ⟨y, rfl⟩ := l
  cases cell
  exacts [only_hash (lets.cell y 3 (by decide) _), only_hash (lets.cell y 8 (by decide) _), only_hash (List.append_assoc .. ▸ lets.cell y 12 (by decide) _)]
theorem search (bits : ℕ) (state : Bytes) : ∀ tries first, Only h ok (search bits state tries first)
  | 0, _ => only_pure _
  | tries + 1, first => (lets.tagged 44 _).bind (by
    split
    exacts [only_pure _, search bits state tries _])
variable [DecidableEq Name]
theorem run (s : Strategy Name α) : s.EvenLeaves → ∀ (t : Transcript) trees file, Answer h t.state → Only h ok (s.run t trees file) := by
  induction s with
  | done => exact fun _ _ _ _ l => only_pure _
  | message _ _ ih => exact fun e _ _ _ l => ih e _ _ _ l
  | oracle _ _ _ _ ih => exact fun e t _ _ l => (lets.build e.1).bind ((lets.absorb l _ _).1.bind (ih e.2 _ _ _ (lets.absorb l _ _).2))
  | coins _ _ ih => exact fun e t _ _ l => (lets.flush l).1.bind ((only_mapM fun _ _ => lets.value (lets.flush l).2 _).bind (ih _ (e _) _ _ _ (lets.flush l).2))
  | draw _ _ ih => exact fun e t _ _ l => have a := lets.absorb (lets.flush l).2 "drawn" []
      (lets.flush l).1.bind ((only_mapM fun _ _ => lets.value (lets.flush l).2 _).bind (a.1.bind (ih _ (e _) _ _ _ a.2)))
  | answer _ _ marked _ ih =>
    intro e t _ _ l
    cases marked
    exacts [(lets.flush l).1.bind (ih e _ _ _ (lets.flush l).2), (lets.absorb l "open" []).1.bind (ih e _ _ _ (lets.absorb l "open" []).2)]
  | work _ _ ih => exact fun e t _ _ l => have a d := lets.absorb (lets.flush l).2 "c" d
      (lets.flush l).1.bind ((lets.search _ _ _ _).bind ((a _).1.bind (ih _ (e _) _ _ _ (a _).2)))
theorem write {attempts : Attempts Name α} (even : ∀ second, (attempts second).2.EvenLeaves) {label} {statement : Bytes → Bytes} (first : ∀ o, ok (chainInput zeros label (statement o))) (retry trees) :
    Only h ok (attempts.write retry label statement trees) := by
  have one (second : Bool) : Only h ok (chain zeros label (statement (attempts second).1) >>= fun t => (attempts second).2.run t trees [] >>= fun r => pure ((attempts second).1, r)) :=
    (chain' (first _)).1.bind ((lets.run _ (even _) _ _ _ (chain' (first _)).2).bind (only_pure _))
  refine (one false).bind ?_
  split
  exacts [one true, only_pure _]
theorem statement (a b c d) : Only h ok (statementOf a b c d) := (lets.tagged 9 _).bind ((lets.tagged 9 _).bind (only_pure _))
theorem files (files : List Bytes) : Only h ok (do pure (← files.mapM fun file => hash (Compiler.tagged 9 file)).flatten : DA Bytes) := (only_mapM fun _ _ => lets.tagged 9 _).bind (only_pure _)
theorem string (pieces) : Only h ok (drawString pieces) := only_mapM fun _ _ => lets.tagged 11 _
theorem commitment (part : Committed Name Secret) (root) : Only h ok (part.commitment root) := (lets.files _).bind fun _ m => List.mem_singleton.1 m ▸ lets.use 7 (by decide) _
theorem release {part : Committed Name Secret} (s) (prover : part.Prover) (plain : Plain part) (even : ∀ a b second, (prover.attempts s a b second).2.EvenLeaves)
    (first : ∀ y, Begins part y → ok y) : Calm h ok (part.release s prover) := by
  have point {d} (l) := chain' (h := h) (first _ ⟨d, .inr ⟨l, rfl⟩⟩)
  refine ⟨(lets.build (even_salted plain.1 _)).bind ((only_mapM fun _ _ => lets.build (even_salted plain.2.1 _)).bind ((only_mapM fun _ _ => lets.tagged 21 _).bind
    ((lets.levelsAbove _ _ (by simp)).bind (((point (TreeShape.length_root ..)).1.bind (lets.value (point (TreeShape.length_root ..)).2 _)).bind ((lets.build (even_salted (by simp [Committed.sealShape, LeafRule.saltLength]) _)).bind
    ((lets.commitment part _).bind ((lets.files _).bind ((lets.write (even _ _) (fun _ => by simp only [List.append_assoc]; exact first _ ⟨_, .inl rfl⟩) _ _).bind (only_pure _))))))))), fun copy => ?_⟩
  simp only [Committed.release, evaluate_bind, evaluate_pure]
  exact lets.statement _ _ _ _
theorem sealing (seals : Seals ok) (a b s) : Only h ok (sealing a b s) :=
  (only_hash (seals 23 (by decide) _)).bind ((only_hash (seals 6 (by decide) _)).bind ((only_hash (seals 26 (by decide) _)).bind ((only_hash (seals 24 (by decide) _)).bind ((lets.tagged 22 _).bind (only_pure _)))))
omit [DecidableEq Name]
theorem both (p : Protocol W S V) (c : p.Committers) (model : ∀ s, Calm h ok (p.model.release s c.model)) (guard : ∀ s part e, Calm h ok (Committed.release part s (c.safeguard part e))) :
    (Only h ok (p.release c) ∧ ∀ copy, Only h ok (((p.release c).evaluate h).1.statement copy) ∧ Only h ok (((p.release c).evaluate h).2.statement copy)) ∧
    ∀ (prover : p.Prover) seals retry, (∀ s a b second, (prover.attempts s a b second).2.EvenLeaves) → (∀ d, ok (chainInput zeros p.label (p.configuration ++ d))) → Only h ok (p.writeBatch c prover seals retry) := by
  have any (s) : ∀ (o : Option (Committed p.Name S)) (k : ∀ part, o = some part → part.Prover), (∀ part e, Calm h ok (Committed.release part s (k part e))) → Calm h ok (o.pelim (pure {}) fun part e => part.release s (k part e))
    | none, _, _ => ⟨only_pure _, fun _ => only_pure _⟩
    | some part, _, yes => yes part rfl
  have two s := any s _ c.safeguard (guard s)
  have all : Only h ok (p.release c) := (lets.string _).bind ((model _).1.bind ((two _).1.bind (only_pure _)))
  refine ⟨⟨all, ?_⟩, fun prover seals retry even first => all.bind ?_⟩ <;> simp only [Protocol.release, evaluate_bind, evaluate_pure]
  · exact fun _ => ⟨(model _).2 _, (two _).2 _⟩
  exact (only_mapM fun _ _ => lets.tagged 22 _).bind ((lets.levelsAbove _ _ (by simp)).bind ((lets.files _).bind (((model _).2 _).bind (((two _).2 _).bind
    ((lets.string _).bind ((lets.write (even _ _ _) (fun _ => by simp only [List.append_assoc]; exact first _) _ _).bind (only_pure _)))))))
end Lets'
theorem only_side {a : Release Name} (k : Only h ok (a.statement 1)) : Only h ok (sideOf a) := k.bind (only_pure _)
/-- The property holds at the four seals of a seat. -/
def SealsAt (ok : BitString → Prop) (s : Seat) : Prop := ∀ z ∈ [(23, s.replySalt), (6, s.salt), (26, s.nameSalt), (24, s.verdictSalt)], ∀ x, ok (bitsOfBytes (tagged z.1 (z.2 ++ x)))
theorem Seals.at (seals : Seals ok) (s) : SealsAt ok s := fun z m _ => seals _ (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl | rfl | rfl <;> simp) _
theorem only_prove' {p : Protocol W S V} {c : p.Committers} {prover : p.Prover} (seats : ∀ slot < p.slots, SealsAt ok (prover.seat slot)) (write : ∀ seals, Only h ok (p.writeBatch c prover seals true)) (names) :
    Only h ok (p.prove c prover names) := by
  refine (only_mapM fun slot m => ?_).bind ((write _).bind (only_pure _))
  have k := seats slot (List.mem_range.1 m)
  refine (only_hash (k (23, _) (by simp) _)).bind ((only_hash (by simp only [List.append_assoc]; exact k (6, _) (by simp) _)).bind ((only_hash (k (26, _) (by simp) _)).bind (only_bind.2 ⟨?_, nofun⟩)))
  split
  exacts [only_hash (k (24, _) (by simp) _), only_pure _]

/-! ## Randomized programs -/
/-- On every path at this hash function. -/
def Avoids (h : Hash) (ok : BitString → Prop) : ROA α → Prop
  | .done _ => True
  | .query x k => ok x ∧ Avoids h ok (k (h x))
  | .sample _ k => ∀ i, Avoids h ok (k i)
theorem Avoids.bind {k : α → ROA β} : ∀ {a : ROA α}, Avoids h ok a → (∀ x ∈ (a.run h).support, Avoids h ok (k x)) → Avoids h ok (a.bind k)
  | .done _, _, v => v _ ((PMF.mem_support_pure_iff ..).2 rfl)
  | .query _ _, u, v => ⟨u.1, u.2.bind v⟩
  | .sample _ _, u, v => fun i => (u i).bind fun x m => v x ((PMF.mem_support_bind_iff ..).2 ⟨i, PMF.mem_support_uniformOfFintype i, m⟩)
theorem Avoids.map {a : ROA α} (u : Avoids h ok a) (f : α → β) : Avoids h ok (a.bind fun x => .done (f x)) := u.bind fun _ _ => trivial
theorem Avoids.quiet : ∀ {a : ROA α}, a.QueryBound 0 → Avoids h ok a
  | .done _, _ => trivial
  | .query _ _, b => b.elim
  | .sample _ _, b => fun i => Avoids.quiet (b i)
theorem Avoids.step : ∀ {d : DA α}, Only h ok d → Avoids h ok d.asExperimentStep
  | .done _, _ => trivial
  | .query _ _, o => ⟨o _ (.head _), Avoids.step fun y m => o y (.tail _ m)⟩
theorem Avoids.each : ∀ {n} {α : Fin n → Type} {f : ∀ i, ROA (α i)}, (∀ i, Avoids h ok (f i)) → Avoids h ok (each f)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, u => (u 0).bind fun _ _ => (Avoids.each fun i => u i.succ).map _
theorem Avoids.run {h' : Hash} (same : ∀ y, ok y → h' y = h y) : ∀ {a : ROA α}, Avoids h ok a → a.run h' = a.run h
  | .done _, _ => rfl
  | .query x k, u => (congrArg (fun d => (k d).run h') (same x u.1)).trans (u.2.run same)
  | .sample _ _, u => congrArg (PMF.bind _) (funext fun i => (u i).run same)
theorem Avoids.values {v} (none : ∀ y, ok y → v y = none) {a : ROA α} (u : Avoids h ok a) : a.run (hashWithValues v h) = a.run h := u.run fun y o => by simp [hashWithValues, none y o]

variable {A : Node Report} {bounds sizes opens asks} (good : A.Good bounds sizes opens asks) (lets : Lets' h ok) (first : ∀ y, A.Begins y → ok y) (x : A.Secrets)
include good lets first
theorem Node.before (m r) : let a := (A.protocol m).release (A.honest.committers m x r)
    (Only h ok a ∧ ∀ copy, Only h ok ((a.evaluate h).1.statement copy) ∧ Only h ok ((a.evaluate h).2.statement copy)) ∧ ∀ t texts seals retry, Only h ok ((A.protocol m).writeBatch (A.honest.committers m x r) (A.honest.strategy m x r t texts) seals retry) := by
  obtain ⟨a, G, has, b, -⟩ := good.plain m; have ⟨d, e, f⟩ := good.even m x r
  exact (lets.both _ _ (fun s => lets.release s _ a (d s) fun y k => first y ⟨m, .inr ⟨_, .head _, .inl k⟩⟩) fun s part k => lets.release s _ (Option.mem_unique has k ▸ b) (e part k s)
    fun y u => first y ⟨m, .inr ⟨_, .head _, .inr ⟨part, k, u⟩⟩⟩).imp_right fun k t texts _ _ => k _ _ _ (f t texts) fun d => first _ ⟨m, .inl ⟨d, rfl⟩⟩
theorem Node.after (m r n fresh) : let side := A.honest.afterLink A.later n fresh
    Only h ok (side.release m x r) ∧ ∀ t texts seals retry, Only h ok ((A.later.after m).writeBatch (side.committers m x r) (side.strategy m x r t texts) seals retry) := by
  obtain ⟨a, G, has, b, -⟩ := good.plain m; have ⟨d, f⟩ := good.evenLater m x r n fresh
  have via {N S : Type} (link : LinkProof N) (q) : ∀ (o : Option (Committed N S)) f part e, (proverVia link (some q) o f part e).attempts = q.attempts | some _, _, _, rfl => rfl
  exact (lets.both (A.later.after m) _ (fun s => lets.release s _ a (fun _ _ _ => (d ..).1) fun y k => first y ⟨m, .inr ⟨_, .tail _ (.head _), .inl k⟩⟩) fun s part e => lets.release s _
    (by obtain ⟨_, u, rfl⟩ := Option.map_eq_some_iff.1 e; cases Option.mem_unique has u; exact b)
    (fun u v w => Eq.mpr (congrArg (fun z : List Bytes → Bytes → Bytes → Attempts _ _ => (z s u v w).2.EvenLeaves) (via ..)) (d ..).2)
    fun y u => first y ⟨m, .inr ⟨_, .tail _ (.head _), .inr ⟨part, e, u⟩⟩⟩).imp (·.1.bind (only_pure _)) fun k t texts _ _ => k _ _ _ (f t texts) fun d => first _ ⟨m, .inl ⟨d, rfl⟩⟩
theorem Node.only_sides (r) : Only h ok (A.sides x r) :=
  have k := (Node.before good lets first x A.honest.first r).1
  k.1.bind ((only_side (k.2 1).1).bind ((only_side (k.2 1).2).bind ((lets.string _).bind (only_pure _))))
theorem Node.avoids_start : Avoids h ok (A.service x).start :=
  (((Avoids.quiet good.form.draws.1).bind fun r _ => (Avoids.step (d := A.honest.release A.honest.first x r) ((Node.before good lets first x _ r).1.1.bind (only_pure _))).map _).map _).map _
omit good lets first in
theorem Node.part_quiet (σ j a) : ((A.service x).part σ j a).QueryBound 0 := by
  simp only [Node.service, LinkingService.within]; cases batchAt σ.1 j <;> trivial
theorem Node.avoids_batch (seals : Seals ok) (σ m requests) : Avoids h ok ((A.service x).batch σ m requests) := by
  obtain ⟨t, c, r, a⟩ := σ
  simp only [Node.service, LinkingService.within]
  split; swap; · trivial
  obtain _ | m := m <;> refine Avoids.map (Avoids.map ?_ _) _
  · exact (Avoids.quiet good.draw).bind fun f _ => (Avoids.step (Node.after good lets first x _ r _ f).1).map _
  obtain _ | ⟨j, f⟩ := c <;> refine (Avoids.quiet (good.form.draws.2 m)).bind fun t _ => (Avoids.step (only_prove' (fun _ _ => seals.at _) (fun _ => ?_) _)).map _
  exacts [(Node.before good lets first x m r).2 _ _ _ _, (Node.after good lets first x m r j f).2 _ _ _ _]
omit good first
theorem Stock.only_release {K : Stock} {room abort} (good : K.Good room abort sizes) (first : ∀ y, Begins K.part y → ok y) (y d) : Only h ok (K.release y d) :=
  have k := lets.release (part := K.part.salted) [] ((K.committer y d.1).salted d.2) good.plain (fun _ _ _ => (good.even ..).salted _) first
  k.1.bind ((only_side (k.2 1)).bind (only_pure _))
theorem Stock.avoids_make {K : Stock} {room abort} (good : K.Good room abort sizes) (first : ∀ y, Begins K.part y → ok y) (y) : Avoids h ok (K.make y) :=
  (Avoids.quiet (withSalts_noQuery good.draw ..)).bind fun d _ => (Avoids.step (Stock.only_release lets good first y d)).map _
end FlashProve.Compiler.Star
