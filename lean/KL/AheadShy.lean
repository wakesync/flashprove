-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AheadShy.lean: provers ask for no index's sample or ID. The first part is the text of KL/StarOnly, with IDs asked behind salted leaves alone. -/
import KL.JointFrom
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ahead
open VerifiableInference Ride HashCore HashCore.ZK Star Joint Kits
open RandomizedOracleAlgorithm (each)
attribute [-simp] evaluate_hash
local notation "DA" => DeterministicOracleAlgorithm
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
variable {α β Name Secret W S V Report : Type} {h : Hash} {ok : BitString → Prop}
/-- As Star.Lets', with seals and first states; an ID is asked behind the answer to a salted leaf. -/
structure Shy (h : Hash) (ok : BitString → Prop) : Prop where
  even : ∀ b : Bytes, Even b.length → ok (bitsOfBytes b)
  use : ∀ u ∈ [1, 9, 11, 16, 18, 21, 22, 44, 6, 23, 24, 26], ∀ x, ok (bitsOfBytes (tagged u x))
  inner : ∀ y, ∀ label ∈ innerLabels, ∀ data, ok (chainInput (digestBytes (h y)) label data)
  cell : ∀ y, ∀ u ∈ [3, 8, 12], ∀ x, ok (bitsOfBytes (tagged u (digestBytes (h y) ++ x)))
  first : ∀ label ∈ ["batch", "link", "link2", "weights", "safeguard", "sample", "sample2"], ∀ d, ok (chainInput zeros label d)
  id : ∀ y x, ok (bitsOfBytes (tagged 7 (x ++ digestBytes (h (bitsOfBytes (tagged 1 y))))))
  rest : ∀ y, ¬HasUse [2, 3, 7] y → ok y
namespace Shy
variable (lets : Shy h ok)
include lets
theorem tagged (u : ℕ) (x : Bytes) (m : u ∈ [1, 9, 11, 16, 18, 21, 22, 44, 6, 23, 24, 26] := by decide) : Only h ok (hash (tagged u x)) := only_hash (lets.use u m x)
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
  | j + 1, l, all => (lets.levelAbove l all).bind ((levelsAbove j _ ((levelAbove_facts h l).2.1 all)).bind (only_pure _))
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
theorem sealed (part : Committed Name Secret) (leaves) : Only h ok (part.commitment ((part.sealShape.build leaves).evaluate h).root) :=
  (lets.files _).bind fun _ m => List.mem_singleton.1 m ▸ lets.id _ _
theorem release {part : Committed Name Secret} (s) (prover : part.Prover) (plain : Plain part) (other : Other part) (even : ∀ a b second, (prover.attempts s a b second).2.EvenLeaves) : Calm h ok (part.release s prover) := by
  have point {d} := chain' (h := h) (lets.first _ (.tail _ (other _ (.tail _ (.head _)))) d)
  refine ⟨(lets.build (even_salted plain.1 _)).bind ((only_mapM fun _ _ => lets.build (even_salted plain.2.1 _)).bind ((only_mapM fun _ _ => lets.tagged 21 _).bind
    ((lets.levelsAbove _ _ (by simp)).bind ((point.1.bind (lets.value point.2 _)).bind ((lets.build (even_salted (by simp [Committed.sealShape, LeafRule.saltLength]) _)).bind
    ((lets.sealed part _).bind ((lets.files _).bind ((lets.write (even _ _) (fun _ => lets.first _ (.tail _ (other _ (.head _))) _) _ _).bind (only_pure _))))))))), fun copy => ?_⟩
  simp only [Committed.release, evaluate_bind, evaluate_pure]
  exact lets.statement _ _ _ _
theorem sealing (a b s) : Only h ok (sealing a b s) := (lets.tagged 23 _).bind ((lets.tagged 6 _).bind ((lets.tagged 26 _).bind ((lets.tagged 24 _).bind ((lets.tagged 22 _).bind (only_pure _)))))
omit [DecidableEq Name]
theorem seals : Seals ok := fun u m => lets.use u (by revert u; decide)
section
variable {p : Protocol W S V} {c : p.Committers} (made : Made p c)
include made
theorem both : Only h ok (p.release c) ∧ ∀ copy, Only h ok (((p.release c).evaluate h).1.statement copy) ∧ Only h ok (((p.release c).evaluate h).2.statement copy) := by
  obtain ⟨a, Q, has, b⟩ := made
  have model s := lets.release s c.model a.1 a.2.1 (a.2.2 s)
  have any (s) : ∀ (o : Option (Committed p.Name S)) (k : ∀ part, o = some part → part.Prover), (∀ part e, Calm h ok (Committed.release part s (k part e))) → Calm h ok (o.pelim (pure {}) fun part e => part.release s (k part e))
    | none, _, _ => ⟨only_pure _, fun _ => only_pure _⟩
    | some part, _, yes => yes part rfl
  have two s := any s _ c.safeguard fun part e => by cases Option.mem_unique has e; exact lets.release s _ b.1 b.2.1 (b.2.2 s)
  refine ⟨(lets.string _).bind ((model _).1.bind ((two _).1.bind (only_pure _))), ?_⟩
  simp only [Protocol.release, evaluate_bind, evaluate_pure]
  exact fun _ => ⟨(model _).2 _, (two _).2 _⟩
theorem prove {q : p.Prover} (laid : Laid q) (names) : Only h ok (p.prove c q names) := by
  have k := lets.both made
  refine only_prove' (fun _ _ => lets.seals.at _) (fun _ => k.1.bind ?_) _
  exact (only_mapM fun _ _ => lets.tagged 22 _).bind ((lets.levelsAbove _ _ (by simp)).bind ((lets.files _).bind ((k.2 _).1.bind ((k.2 _).2.bind
    ((lets.string _).bind ((lets.write (fun _ => (laid.2.2.2 ..).1) (fun _ => laid.1 ▸ lets.first _ (.head _) _) _ _).bind (only_pure _)))))))
end
section
variable {N : Node Report} (shaped : Shaped N) (x : N.Secrets)
include shaped
theorem outset (w) : Avoids h ok (outset N x w) := (Avoids.quiet shaped.1.1).bind fun _ _ => (Avoids.step (d := N.honest.release _ x _) ((lets.both (shaped.2 ..).1.1).1.bind (only_pure _))).map _
theorem start : Avoids h ok (N.service x).start :=
  (((Avoids.quiet shaped.1.1).bind fun r _ => (Avoids.step (d := N.honest.release N.honest.first x r) ((lets.both (shaped.2 ..).1.1).1.bind (only_pure _))).map _).map _).map _
theorem batch (σ m requests) : Avoids h ok ((N.service x).batch σ m requests) := by
  obtain ⟨t, c, r, a⟩ := σ
  simp only [Node.service, LinkingService.within]
  split; swap; · trivial
  obtain _ | m := m <;> refine Avoids.map (Avoids.map ?_ _) _
  · exact (Avoids.quiet shaped.1.2.1).bind fun f _ => (Avoids.step (d := (N.honest.afterLink N.later _ f).release _ x r) ((lets.both ((shaped.2 ..).2 _ f).1).1.bind (only_pure _))).map _
  obtain _ | ⟨j, f⟩ := c <;> refine (Avoids.quiet (shaped.1.2.2 m)).bind fun t _ => (Avoids.step ?_).map _
  exacts [lets.prove (shaped.2 ..).1.1 ((shaped.2 ..).1.2 ..) _, lets.prove ((shaped.2 ..).2 ..).1 (((shaped.2 ..).2 ..).2 ..) _]
theorem sides (r) : Only h ok (N.sides x r) :=
  have k := lets.both (shaped.2 N.honest.first x r).1.1
  k.1.bind ((only_side (k.2 1).1).bind ((only_side (k.2 1).2).bind ((lets.string _).bind (only_pure _))))
end
theorem stock {K : Stock} (k : Alone K) (y) : Avoids h ok (K.make y) := (Avoids.quiet (withSalts_noQuery k.1 ..)).bind fun d _ => (Avoids.step (d := K.release y d)
  (have u := lets.release (part := K.part.salted) [] ((K.committer y d.1).salted d.2) k.2.1 k.2.2.1 fun _ _ _ => (k.2.2.2 ..).salted _; u.1.bind ((only_side (u.2 1)).bind (only_pure _)))).map _
theorem bond {B : Bond} (k : Ties B) (D o s side) : Only h ok (B.make D o s side) :=
  (lets.sealing _ _ _).bind ((lets.write (fun _ => (k.2 ..).1.salted _) (fun _ => k.1 ▸ lets.first _ (.head _) _) _ _).bind (only_pure _))
theorem roots {T : Star Report} (node : ∀ i, Shaped (T.node i)) (stock : ∀ j, Alone (T.stock j)) (bond : ∀ e, Ties (T.bond e)) (z r) : Avoids h ok (T.files z r) :=
  (Avoids.each fun i => .step (lets.sides (node i) _ _)).bind fun _ _ => (Avoids.each fun j => lets.stock (stock j) _).bind fun _ _ =>
    (Avoids.each fun e => (Avoids.quiet (own_quiet _)).bind fun _ _ => Avoids.step (lets.bond (bond e) _ _ _ _)).map _
theorem posts {n} {K : Fin n → Stock} (k : ∀ j, Alone (K j)) (y) : Avoids h ok (posts K y) := Avoids.each fun j => (lets.stock (k j) _).map _
end Shy
/-- A service asks for no index's sample or ID. -/
def Timid {I : Interface} (s : Service I) : Prop := ∀ h ok, Shy h ok → Avoids h ok s.start ∧ ∀ σ, (∀ m l, Avoids h ok (s.batch σ m l)) ∧ ∀ t a, Avoids h ok (s.part σ t a)
namespace Timid
variable {I : Interface} {X : Type} {s : Service I}
theorem node {N : Node Report} (shaped : Shaped N) (x) : Timid (N.service x) := fun _ _ k => ⟨k.start shaped x, fun _ => ⟨k.batch shaped x _, fun _ _ => .quiet (Node.part_quiet ..)⟩⟩
theorem also (k : Timid s) {more : s.State → RA X} (files : ∀ h ok, Shy h ok → ∀ σ, Avoids h ok (more σ)) : Timid (s.also more) := fun h ok u => ⟨(k h ok u).1.bind fun _ _ => (files h ok u _).map _, (k h ok u).2⟩
theorem showing (k : Timid s) (f : I.Published → X) : Timid (s.showing f) := fun h ok u => ⟨(k h ok u).1.map _, (k h ok u).2⟩
variable {n : ℕ} {M : Fin n → Type} {t : ∀ i, Service (I.moded (M i))} (k : ∀ i, Timid (t i))
include k
theorem all : Timid (Service.all t) := fun h ok u => ⟨(Avoids.each fun i => (k i h ok u).1).map _, fun σ => ⟨fun _ _ => (((k _ h ok u).2 _).1 ..).map _, fun j _ => by
  simp only [Service.all]; cases σ.2[j]?; exacts [trivial, (((k _ h ok u).2 _).2 ..).map _]⟩⟩
theorem together {N} {draw : RA N} (quiet : draw.QueryBound 0) {a} (start : ∀ h ok, Shy h ok → ∀ i ν, Avoids h ok (a i ν)) : Timid (together draw t a) := fun h ok u =>
  ⟨(Avoids.quiet quiet).bind fun _ _ => (Avoids.each fun i => start h ok u i _).map _, (all k h ok u).2⟩
end Timid
theorem timid_board (Note Report) : Timid (board Note Report) := fun _ _ _ => ⟨trivial, fun _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩⟩
theorem timid_sites {Tail X} [Fintype Tail] [Nonempty Tail] {S : Sites Report Tail} (node : ∀ i, Shaped (S.node i)) {more : _ → RA X} (files : ∀ h ok, Shy h ok → ∀ r, Avoids h ok (more r)) (x) : Timid (Joint.service S more x) :=
  (Timid.together (I := Ride.Linked Unit Report) (fun i => .node (node i) _) Sites.quiet fun _ _ u i _ => u.outset (node i) ..).also fun h ok u _ => files h ok u _
theorem timid_court {Mode Note Files n k} {O : Fin n → Type} {s : Service (ownFace Mode Files Report)} {o : ∀ j, Service (Ride.Linked (O j) Report)} {K : Fin k → Stock} (a : Timid s) (b : ∀ j, Timid (o j)) (c : ∀ j, Alone (K j)) (y) :
    Timid (court Note K (member Note s o) y) :=
  have each : ∀ w, Timid (member Note s o w) | .first => a.showing _ | .board => (timid_board _ _).showing _ | .other j => (b j).showing _
  (Timid.all (I := anyFace Files Report) fun i => each (who i)).also fun _ _ u _ => u.posts c _
end FlashProve.Compiler.Ahead
