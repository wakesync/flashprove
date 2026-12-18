-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- One key: commitments, batch, readers and sizes. -/
import Top.Program
import Proofs.Iop.Files
noncomputable section
open scoped Classical Proofs
set_option backward.isDefEq.respectTransparency.types false
namespace Readable.Top
open Statements _root_.Check
open KL.Klv hiding once
open Conform hiding Held
variable {T : Papers} {K : Key} {X : Free} {done : Job → Bool}

theorem kinds_eq {x} (h : sameKind T K x) (ξ) : drawnArray (matricesOf K.kinds) ξ x = drawnArray (matricesOf T.kinds) ξ x := by
  cases x <;> try rfl
  simp only [sameKind, decide_eq_true_eq, List.forall_mem_cons] at h
  simp only [drawnArray, matricesOf, h.1, h.2.1]
theorem origin_eq (h : numbers T K) (u : Bool) (lists : List (ℕ × Bool × Array ℕ)) (part : KL.Part) (data) (layout : List ℕ) (s i) :
    publicArraysOf T u part.data (lists.map (fun (id, back, _) => (id, .pick (layout.mapIdx fun k e => if back then k % K.spans - e else e).toArray)) ++ data) s i =
      K.array layout s (originIn (bif u then T.index.made else []) lists part data i) := by
  unfold publicArraysOf originIn
  cases part.data.lookup i with
  | none => rfl
  | some shape =>
    have listed : ((lists.map (fun ((id, back, _) : ℕ × Bool × Array ℕ) => (id, Datum.pick (layout.mapIdx fun k e => if back then k % K.spans - e else e).toArray)) ++ data).lookup i).elim 0 (listedArray shape) =
        K.array layout s ((lists.lookup i).elim ((data.lookup i).elim .zero (.listed shape)) (.placed shape ·.1)) := by
      induction lists with
      | nil => simp only [List.map_nil, List.nil_append, List.lookup_nil, Option.elim_none]; cases data.lookup i <;> rfl
      | cons x l ih => obtain ⟨j, _⟩ := x; simp only [List.map_cons, List.cons_append, List.lookup_cons]; cases i == j; exacts [ih, rfl]
    cases u; · exact listed
    simp only [cond_true]
    cases e : T.index.made.lookup i; · exact listed
    simp only [Option.elim, Key.array, kinds_eq ((of_decide_eq_true h).2.2.2.1.2 _ (KL.mem_of_lookup e)), (of_decide_eq_true h).2.2.2.1.1]
theorem ok_of {ε α} {x : Except ε α} {a} (h : x.toOption = some a) : x = .ok a := by cases x <;> cases h; rfl
theorem single_at {α} [DecidableEq α] {t : Tries α} (h : single t) (b : Bool) : (if b then t.2.getD t.1 else t.1) = t.1 := by
  obtain ⟨a, _ | _⟩ := t <;> cases b <;> simp_all [single]

abbrev reformat (S S' : CommitmentFormat) : CommitmentFormat := { S with radius := 0, proof := S'.proof, arrays := S'.arrays }
abbrev side (K : Key) (g : Bool) := bif g then K.safeguard else K.weights
abbrev name (T : Papers) (g : Bool) (c : (List ℕ → Scalar) → Prop) : Named := let H := halfOf T g; ⟨H.frame, H.bound, H.indexFrame, c⟩
theorem sized_at (h : numbers T K) (g) : sized (halfOf T g) (bif g then T.index.spare else 0) (side K g) := by
  cases g; exacts [(of_decide_eq_true h).1.1, (of_decide_eq_true h).1.2]
theorem format_eq (h : numbers T K) (g c) : let S := K.format X (side K g) (name T g c); S = reformat (formatOf T g c) S := by
  obtain ⟨a, b⟩ := of_decide_eq_true (sized_at h g)
  generalize side K g = C at a b; cases C
  simp only [List.cons.injEq, and_true] at a
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := a
  simp only [Key.format, reformat, formatOf, ← b]
  cases (halfOf T g).part.near.filter (·.2.exact) <;> rfl

variable (sound : ∀ J, done J → J.Done) (h : numbers T K)
include sound h
omit sound in
theorem once_ok [mode : Circuits] {done : Bool → Job → Bool} (sound : ∀ l J, done l J → J.Done) (g c)
    (yes : ∀ l, ((T.pair.side g).aheadTie l false).toOption.any (once (done l) X.files T K g l)) :
    let S := formatOf T g c; let S' := K.format X (side K g) (name T g c)
    (∃ x : Proofs S.encoding, (reformat S S').encoding = x.put) ∧
    (mode.compared → (∀ s, ∃ G : KL.Ground HashCore.F128.p128, ∀ L ∈ (halfOf T g).part.laws, L.needs.Holds G (S.arrays s) 0 0 → L.gives.Holds G (S.arrays s) 0 0) →
      K.CommitComputes X (side K g) (name T g c)) := by
  intro S S'
  let C := side K g; let P (l : Bool) := if l then C.link else C.commit; let H := halfOf T g
  let o := originIn (bif g then T.index.made else []) [] H.part H.data
  have idx : S.index.isSome = C.commit.index.isSome := Option.isSome_map.trans (of_decide_eq_true (sized_at h g)).2
  have val s i : S.arrays s i = K.array [] s (o i) := origin_eq h g [] ..
  simp only [Option.any_eq_true, Conform.once, Bool.and_eq_true] at yes
  choose A run one ok using yes
  have proof l b : S.proof l b = ⟨(Side.described (A l) [] [] o).schedule (matricesOf K.kinds), (H.tries l).1.z, (H.tries l).1.ans⟩ := by
    have e := described (matricesOf T.kinds) (KL.Programs.aheadTie_ok (ok_of (run l))).2 [] o
    rw [ReadingEq.once_start _ H.indexFrame] at e
    rw [program_kinds (ok l) _ (matricesOf T.kinds)]; erw [e]
    refine (congrArg (fun t : KL.Tie => OneTimeProof.mk (scheduleOf (matricesOf T.kinds) [] t.moves (Script.start H H.part S.index.isSome) []) t.z t.ans) (single_at (one l).1.1 b)).trans ?_
    cases g <;> cases l <;> rfl
  have k l s x y z := program_ok (sound l) (ok l) (matricesOf K.kinds) (K.array [] s) rfl (σ := (S.start s x y z).1) (τ := ((reformat S S').start s x y z).1) (fun i => by
      erw [← val]; change ite _ _ (_ ∧ _ = S'.arrays s i)
      simp only [CommitmentFormat.start, CommitmentFormat.arraysAt, withDomain, knownArrays, idx]
      change if i ∈ _ ++ if C.commit.index.isSome then _ else _ then _ else _
      clear * -
      cases C.commit.index.isSome <;> simp [Function.update_apply, KL.indexZ] <;> grind) z
  have same l b s x y z : Same Eq ([(1, 1)] ++ named (C.commit.index.isSome && !l)) ((S.verifier l b s x y z).map (S.sample l b))
      (((reformat S S').verifier l b s x y z).map ((reformat S S').sample l b)) := by
    have as (S : CommitmentFormat) : S.verifier l b s x y z = verifier (S.proof l b).schedule (S.index.isSome && !l) (S.start s x y z).1 z :=
      if_congr (by simp) rfl rfl
    rw [as, as, proof, idx]
    refine (k l s x y z).1.map fun u v e => ?_
    simp only [CommitmentFormat.sample, proof]
    erw [e.equal _ (.head _), e.equal _ (.tail _ (.head _))]; rfl
  refine ⟨⟨⟨(reformat S S').encoding.offline, _, fun b s x y z => ?_, fun b s x y z => by have := same true b s x y z; rwa [Bool.not_true, Bool.and_false] at this⟩, ?_⟩, fun on laws has s x y z => ?_⟩
  · simpa [CommitmentFormat.encoding, idx] using same false b s x y z
  · refine congrArg (fun i => { (reformat S S').encoding with index := i }) ?_
    show S.index.map _ = S.index.map _
    cases e : S.index; · rfl
    rw [proof]
    exact congrArg some (program_index (sound _) (ok false) (matricesOf K.kinds) (by simp [← show _ = Option.isSome (side K g).commit.index from idx, e])
      (σ := S.arrays) (τ := S'.arrays) (fun s i j e _ => (val ..).trans (congrArg _ e)) _)
  · obtain ⟨G, laws⟩ := laws s
    rw [format_eq h]
    exact (k false s x y z).2.2 on (by simpa using has) G (funext (val s) ▸ laws :) fun _ _ => rfl

omit sound h in
structure Swap (Φ : Statements.Parameters) where
  (weights safeguard : CommitmentFormat) (batch : Bool → Schedule) (brought : List ℕ)
  arrays : Φ.BatchLayout → List Bytes → Arrays Scalar
  index : Option (Bytes × (List Bytes → Arrays Scalar))
  client : Φ.BatchLayout → ℕ → List Token → List Token → Option (Arrays Scalar)
  bits : Φ.BatchLayout → ℕ → ℕ → Arrays Scalar
omit sound h in
abbrev Swap.put {Φ} (s : Swap Φ) : Statements.Parameters :=
  { Φ with weights := reformat Φ.weights s.weights, safeguard := reformat Φ.safeguard s.safeguard, logits _ := 0, batch := s.batch
           unveilArrays := s.brought, arrays := s.arrays, index := s.index, clientArrays := s.client, bitsArrays := s.bits }
variable {F : KL.Final.PublicFiles} {N : ConstrainedModel} (files indexCommitments)
omit sound h in
abbrev free (T : Papers) (N : ConstrainedModel) : Free :=
  ⟨name T false N.IsWeights, name T true N.IsSafeguard, T.describe, T.indexFrame, files, indexCommitments⟩
omit sound h in
def swap (K : Key) (X : Free) (F N) : Swap (parametersOf F N) := let Ψ := K.parameters X (batchShapeOf F.schedules F.shared)
  ⟨Ψ.weights, Ψ.safeguard, Ψ.batch, Ψ.unveilArrays, Ψ.arrays, Ψ.index, Ψ.clientArrays, Ψ.bitsArrays⟩
omit sound in
theorem shape_eq : K.shape = batchShapeOf T !T.lists.isEmpty ∧ K.shared = !T.lists.isEmpty := by
  obtain ⟨-, ⟨a, b⟩, c, -, ⟨d, e⟩, -⟩ := of_decide_eq_true h
  simp only [List.cons.injEq, and_true] at a
  have le {l m : List (Array ℕ)} (s : l ⊆ m) (j) : (l.map (·.getD j 0)).foldr max 0 ≤ (m.map (·.getD j 0)).foldr max 0 :=
    List.max_le_of_forall_le _ _ fun x u => List.le_max_of_le (List.map_subset _ s u) le_rfl
  have f j := le_antisymm (le e j) (le d j)
  refine ⟨?_, by by_cases z : T.spans = 0 <;> cases u : T.lists <;> cases v : K.batch.earliest <;> simp_all [Key.shared]⟩
  simp only [Key.shape, ← b.1]
  simp only [batchShapeOf, ← a.1, ← a.2.1, ← c, f]
  have := b.2; revert this
  by_cases z : T.spans = 0 <;> cases T.lists <;> simp [Function.comp_def, z]
omit sound h in
theorem parameters_eq (h : numbers F.schedules K) (kind : F.shared = !F.schedules.lists.isEmpty)
    (ends : N.model.tokens = F.schedules.terms.vocabulary ∧ N.model.firstToken = F.schedules.terms.start) :
    let X := free files indexCommitments F.schedules N; K.parameters X = (swap K X F N).put := by
  intro X
  obtain ⟨-, ⟨a, -⟩, -, ⟨b, -⟩, -, c, -⟩ := of_decide_eq_true h
  simp only [List.cons.injEq, and_true] at a
  rw [(shape_eq h).1, ← kind]
  let f (w g t s) (x y z : ℕ) (r : List (Bytes × ℕ)) (m) : Statements.Parameters := { K.parameters X (batchShapeOf F.schedules F.shared) with
    weights := w, safeguard := g, logits _ := 0, tokens := t, firstToken := s, bitsBound := x, scores := {c | y.testBit c}, highestTemperature := z
    randomString := r.flatMap fun (name, length) => (List.range length).map (name ++ littleEndian 8 ·), maskShape := m }
  show f _ _ F.schedules.terms.vocabulary F.schedules.terms.start K.verdicts K.scores K.hottest K.strings (tops K.batch.mask) =
    f _ _ N.model.tokens N.model.firstToken F.schedules.verdicts F.schedules.scores F.schedules.hottest F.schedules.index.labels F.schedules.maskShape
  rw [ends.1, ends.2, a.2.2.1, a.2.2.2.1, a.2.2.2.2, b, c]
  exact congrArg₂ (f · · _ _ _ _ _ _ _) (format_eq h false _) (format_eq h true _)

omit h in
theorem batch_ok [mode : Circuits] (h : numbers F.schedules K) (kind : F.shared = !F.schedules.lists.isEmpty)
    (yes : (F.schedules.pair.ahead false).toOption.any (batch done files F.schedules K)) :
    let Φ := parametersOf F N; let Ψ := (swap K (free files indexCommitments F.schedules N) F N).put
    Ψ.publicIndex = Φ.publicIndex ∧ ∀ p s x y z,
      (∀ b, Same (fun u v => Ψ.acceptsSlot p b v = Φ.acceptsSlot p b u ∧ Ψ.readBits p b v = Φ.readBits p b u)
        ([(1, 1), (8, 8)] ++ named true) (Φ.verifier p b s x y z) (Ψ.verifier p b s x y z)) ∧
      ∀ (_ : mode.compared) (G : KL.Ground HashCore.F128.p128), (∀ L ∈ F.schedules.part.laws, L.needs.Holds G (Φ.arrays p s) 0 0 → L.gives.Holds G (Φ.arrays p s) 0 0) →
        K.batch.Computes files (Ψ.batch false) (Ψ.start p s x y z) z := by
  intro Φ Ψ
  let T := F.schedules; let o := originIn T.index.made T.lists T.part T.data
  simp only [Option.any_eq_true, batch, Bool.and_eq_true, decide_eq_true_eq] at yes
  obtain ⟨A, run, ⟨one, twice⟩, ok⟩ := yes
  have plan b : Φ.batch b = (Side.described A (KL.cardsAt T.cards false) (KL.mask :: T.own) o).schedule (matricesOf K.kinds) := by
    have e := described (matricesOf T.kinds) (KL.Pair.ahead_ok (ok_of run)).1 (KL.cardsAt T.cards b) o
    rw [← ReadingEq.begin_eq] at e
    rw [program_kinds ok _ (matricesOf T.kinds)]
    refine .trans (.trans ?_ e.symm) (by cases b; exacts [rfl, congrArg (fun l => Schedule.mk (stepsOf _ l _) _ _) twice])
    exact congrArg₂ (scheduleOf _ _ · _ ·) (single_at one b) (by cases b <;> simp [KL.cardsAt, T])
  have val p s i : Φ.arrays p s i = K.array (BatchLayout.entries p) s (o i) := by
    refine .trans ?_ (origin_eq h true ..)
    have : K.spans = (batchShapeOf T F.shared).track := kind ▸ congrArg (·.track) (shape_eq h).1
    rw [this]
    refine congrArg (fun l => publicArraysOf T true T.part.data (l ++ T.data) s i) ?_
    split; · rfl
    rw [show T.lists = [] by simp_all [T]]; rfl
  refine ⟨congrArg some ((program_index sound ok (matricesOf K.kinds) rfl (fun s i j e n => ?_) _).trans (by rw [← plan false])), fun p s x y z => ?_⟩
  · refine (origin_eq h true [] T.part T.data [] s i).trans (congrArg _ (.trans ?_ (congrArg Origin.unplaced e)))
    revert n; simp only [Side.described, originIn, cond_true]
    cases T.part.data.lookup i <;> cases T.index.made.lookup i <;> cases T.lists.lookup i <;> cases T.data.lookup i <;> simp [Origin.unplaced]
  obtain ⟨same, ⟨len, apart, apart'⟩, computes⟩ := program_ok sound ok (matricesOf K.kinds) (K.array (BatchLayout.entries p) s) rfl
    (σ := (Φ.start p s x y z).1) (τ := (Ψ.start p s x y z).1) (fun i => by
      erw [← val]; change ite _ _ (_ ∧ _ = Ψ.arrays p s i)
      simp only [Parameters.start, Parameters.arraysAt, withDomain, knownArrays, show Φ.index.isSome from rfl, show Ψ.index.isSome from rfl, if_true,
        show Ψ.weights.rows + Ψ.weights.spareRows = Φ.weights.rows + Φ.weights.spareRows from rfl,
        show Ψ.safeguard.rows + Ψ.safeguard.spareRows = Φ.safeguard.rows + Φ.safeguard.spareRows from rfl]
      clear * -; simp [Function.update_apply, KL.indexZ]; grind) z
  refine ⟨fun b => ?_, fun on G laws => computes on rfl G (funext (val p s) ▸ laws :) fun _ _ => rfl⟩
  rw [← plan b] at same
  refine same.mono fun u v e => ?_
  let own := K.batch.own.map (·.id)
  obtain ⟨-, -, terms, -, -, -, told⟩ := of_decide_eq_true h
  replace len : T.own.length = own.length := Nat.succ.inj len
  replace apart := List.nodup_cons.1 apart; replace apart' := List.nodup_cons.1 apart'
  have reads (f : ℕ → List ℕ → Scalar) {a a' : Arrays Scalar} (k : ∀ i ∈ T.own, a i = f (T.own.idxOf i)) (k' : ∀ i ∈ own, a' i = f (own.idxOf i)) (mask) :
      Ψ.Reads b v a' mask ↔ Φ.Reads b u a mask := by
    have := Bool.eq_iff_iff.1 (e.reads (fun i => if i = 7 then entriesOf 16 Φ.maskShape mask else Φ.withOwn u.1 a i)
      (fun i => if i = 7 then entriesOf 16 Φ.maskShape mask else Ψ.withOwn v.1 a' i) (fun i n => ?_) (fun i n => ?_) ?_)
    · simp only [List.all_eq_true] at this
      simp only [Parameters.Reads, plan]
      refine List.forall_mem_map.trans (.trans ?_ List.forall_mem_map.symm)
      exact (forall₂_congr fun _ _ => solves_eq ..).trans (this.symm.trans (forall₂_congr fun _ _ => (solves_eq ..).symm))
    · erw [List.map_fst_zip (l₁ := _ :: _) (l₂ := _ :: _) (Nat.succ_le_succ len.le)] at n
      exact (if_neg (List.ne_of_not_mem_cons n)).trans (if_neg n)
    · erw [List.map_snd_zip (l₁ := _ :: _) (l₂ := _ :: _) (Nat.succ_le_succ len.ge)] at n
      exact (if_neg (List.ne_of_not_mem_cons n)).trans (if_neg n)
    rintro q (_ | ⟨_, m⟩); · rfl
    obtain ⟨m₁, m₂⟩ := List.of_mem_zip (a := q.1) (b := q.2) m
    obtain ⟨n, lt, rfl⟩ := List.mem_iff_getElem.1 m
    rw [List.getElem_zipWith] at m₁ m₂ ⊢
    refine ((if_neg (ne_of_mem_of_not_mem m₁ apart.1)).trans (if_pos (.tail _ m₁))).trans (.trans ?_ ((if_neg (ne_of_mem_of_not_mem m₂ apart'.1)).trans (if_pos (.tail _ m₂))).symm)
    rw [k _ m₁, k' _ m₂, apart.2.idxOf_getElem, apart'.2.idxOf_getElem]
  refine ⟨funext₂ fun slot mask => funext₂ fun x y => propext (and_congr_right' (and_congr_right' ?_)), funext₂ fun slot mask => ?_⟩
  · show (∃ a ∈ ite _ _ _, _) ↔ ∃ a ∈ ite _ _ _, _
    split; swap; · simp
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left', ← terms]
    exact reads (fun n l => (batchShapeOf T F.shared).clientArray T.terms.marked slot (request x y) n l) (fun _ _ => rfl) (fun _ _ => rfl) _
  · refine congrArg (List.find? · _) (funext fun bits => decide_eq_decide.2 ?_)
    refine reads (fun n l => if n = T.own.idxOf T.told then bits else if n = 9 ∧ l.headD 0 = slot then 1 else 0) (fun i m => ?_) (fun i m => ?_) _
    · exact funext fun _ => if_congr (List.idxOf_inj m).symm rfl rfl
    · exact funext fun _ => if_congr (told ▸ (List.idxOf_inj m).symm) rfl rfl
end Readable.Top
