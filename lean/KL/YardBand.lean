-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardBand.lean: a site of a camp is a band of one troupe, so it serves as KL/KeysLinkServe says. -/
import KL.YardFleet
import KL.YardServe
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace KL
open Function FlashProve FlashProve.Compiler FlashProve.Compiler.Ride VerifiableInference Counted
open FlashProve.Compiler.Kits (filled Master)
open _root_.KL.Guarded
variable {p : ℕ} [Big p]
theorem Stack.Link.first_eq {D : Stack p} (L : D.Link) (N x) (t : Slot p N) (d σ) : (filled ((L.lode N).part false)).salted.release [] (((L.lode N).prover false x t d).salted σ) = D.store.release x (renew t.tape d, σ) := by
  have a := D.tail_renew t.tape d; have b := Stack.tail_later (D := D) t.tape d
  unfold Keys.Store.release Committed.release Committed.sealLeaf Committed.sealShape Committed.point Committed.commitment Committed.fileHashes Committed.Prover.salted
  simp only [Stack.store, Stack.bare, Stack.word, a, b]
  rfl
theorem Stack.Link.link_eq {D : Stack p} (L : D.Link) (N x) (t : Slot p N) (d f σ) : (filled ((L.lode N).part true)).salted.release [] (((L.lode N).prover true x t f).salted σ) = L.renewal.store.release x ((renew t.tape d, f), σ) := by
  have a := D.tail_renew t.tape d; have b := Stack.tail_later (D := D) t.tape f
  have c : renew (renew t.tape d) f = renew t.tape f := funext fun s => by unfold renew; split <;> simp [*]
  have e : L.renewal.store.committer x (renew t.tape d, f) = ⟨D.root x, D.A.tailOf D.H t.tape 0, (D.store.committer x f).copy, fun _ => L.renewal.attempts x (renew t.tape f)⟩ := by
    show (⟨D.root x, D.A.tailOf D.H (renew t.tape d) 0, fun _ => (D.store.committer x (renew (renew t.tape d) f)).copy [], fun _ => L.renewal.attempts x (renew (renew t.tape d) f)⟩ : L.renewal.store.part.Prover) = _
    rw [a, c]; simp only [Stack.store, Stack.bare, Stack.word, Iop.Scheme.Prover.dress, b]
  have k : (((L.lode N).prover true x t f).salted σ).attempts [] = ((L.renewal.store.committer x (renew t.tape d, f)).salted σ).attempts [] := by rw [e]; funext _ _ z; cases z <;> rfl
  unfold Keys.Store.release Committed.release
  erw [k]; rw [e]; rfl
theorem Troupe.real_tails {I} (C : Troupe p I) {d d' : C.S.Both C.H} (u : C.S.model.tailOf _ d.1 1 = C.S.model.tailOf _ d'.1 1) (v : C.S.safe.tailOf _ d.2 1 = C.S.safe.tailOf _ d'.2 1) (m x) : C.real m x d = C.real m x d' := by
  funext t l s a b c
  have e : ((C.crew s x).at m.1).startBoth (C.plan m.1) m.2 (C.W.load s x) d a b = ((C.crew s x).at m.1).startBoth (C.plan m.1) m.2 (C.W.load s x) d' a b := by unfold startBoth; dsimp only; erw [u, v]; rfl
  unfold Troupe.real attemptBoth; erw [e]
/-- Salts for the places beyond the last leaf. -/
def filledUp {Tail : Type} (n : ℕ) (μ : Master Tail) : Master Tail := (μ.1, fun i => if i < n then μ.2.1 i else littleEndian 32 0, μ.2.2)
theorem padded_full {Tail : Type} [Fintype Tail] [Nonempty Tail] {h P} {μ : Master Tail} {σ : Salts} (d : Yard.Drawn h P μ) (f : σ.Full 32) : ((filledUp P.anchor.2.leaves μ).onto σ).Full 32 := fun j => by
  obtain ⟨_, -, d₁⟩ := mem_bind d; obtain ⟨a, u, d₂⟩ := mem_bind d₁; obtain ⟨b, v, rfl⟩ := mem_map_run d₂
  have z : (zeroSalts 32 j).length = 32 := by simp [zeroSalts]
  simp only [Kits.Master.onto, filledUp]; split_ifs with _ _ lt
  exacts [(ghost_length (always_of_quiet h (Twin2.drawList_quiet ..) u) _ lt).trans z.symm, by simp [littleEndian, zeroSalts], (length_of_drawBytes v).trans z.symm, f j]
theorem Stack.Firm.padded {D : Stack p} {L : D.Link} {a b ε N} (f : D.Firm a b ε) (f' : L.stack.Firm a b ε) (link x d σ h) (μ : Master (Slot p N)) : let A := L.lode N
    ((filled (A.part link)).salted.release [] ((A.prover link x μ.1 d).salted (μ.onto σ))).evaluate h = ((filled (A.part link)).salted.release [] ((A.prover link x μ.1 d).salted ((filledUp (A.part false).anchor.2.leaves μ).onto σ))).evaluate h := by
  intro A
  have k {R : System p} {H W w d z second} (y : R.accepts) : Kits.Within KL.given R.code.n (Strategy.answer [dom] [0] false ((R.attemptOnce H W false w d second z).dress (R.layoutOf false (R.offline second).moves) 0 0 0 true)) :=
    And.intro (fun m => absurd (List.mem_singleton.1 m) (show KL.given ≠ dom by decide)) <| Kits.within_dress (shape := ⟨R.code.n, 0, .whole, false⟩) _ (f := true) (taken := 0) List.lookup_cons_self ((R.once_follows H W y w d second z).regular (fun j => (R.low' _ _ j).1) (R.trees_start y false (more := []) rfl fun _ _ => rfl))
  have w z second : Kits.Within (A.part link).anchor.1 (A.part link).anchor.2.leaves (A.tries link x μ.1 d z second).2 := by
    cases link; exacts [k (W := D.W) (w := D.root x) (d := renew μ.1.tape d) f.yes, k (R := L.stack.A) (H := L.stack.H) (W := L.W) (w := D.root x) (d := renew μ.1.tape d) f'.yes]
  have build {shape : TreeShape} {u v : Compiler.Leaves} (k : ∀ place < shape.leaves, u place = v place) : ((shape.build u).evaluate h).root = ((shape.build v).evaluate h).root ∧
      ∀ l, (∀ place ∈ l, place < shape.leaves) → ((shape.build u).evaluate h).opening l = ((shape.build v).evaluate h).opening l := by
    simp only [TreeShape.build, evaluate_bind, evaluate_mapM, List.map_congr_left fun i m => congrArg (fun y : _ × _ => (shape.rule.hash i y.1 y.2).evaluate h) (k i (List.mem_range.1 m))]
    split <;> simp only [evaluate_bind, evaluate_pure] <;> exact ⟨trivial, fun l m => congrArg (· ++ _) (List.flatMap_congr fun i j => by rw [k i (m i j)])⟩
  have n : (A.part false).anchor.2.leaves = (A.part link).anchor.2.leaves := by cases link <;> rfl
  obtain ⟨a, b⟩ := build (u := (A.part link).anchor.2.salted (fun i => ([], A.word x μ.1 i)) μ.2.1) (v := (A.part link).anchor.2.salted (fun i => ([], A.word x μ.1 i)) (filledUp (A.part false).anchor.2.leaves μ).2.1) fun i m => congrArg (·, _) (if_pos (n ▸ m)).symm
  have run z second σ t more := (w z second).run (h := h) σ t [] (T := ((A.part link).anchor.1, _) :: more) (T' := ((A.part link).anchor.1, _) :: more) fun name l u => by
    simp only [List.lookup_cons]; split; exacts [congrArg some (b l (u (beq_iff_eq.1 ‹_›))), rfl]
  have e : (filledUp (A.part false).anchor.2.leaves μ).2.2 = μ.2.2 := rfl
  unfold Committed.release Committed.sealLeaf Committed.Prover.salted Attempts.salted Attempts.write
  simp only [Lode.prover, Kits.Master.onto, e, evaluate_bind, evaluate_pure, if_true, one_ne_zero, if_false, a, run, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, apply_ite (DeterministicOracleAlgorithm.evaluate h)]
namespace Camp
variable (B : Camp p)
abbrev band (i : B.Site) : Band p := ⟨1, fun _ => B.I i, fun _ => B.C i, B.model, fun _ => B.guard (B.ward i), fun _ => B.mix i, fun _ => B.join i, (B.C i).S.index.pieces, fun _ => id, B.trees⟩
abbrev linksAt (i : B.Site) : (B.band i).Links := ⟨B.link, fun _ => B.relink (B.ward i)⟩
/-- First proofs and links of the stacks pass each site's checks. -/
def Hands : Prop := ∀ i, (B.band i).Lends ∧ (B.linksAt i).Lend
variable {B} {admits adm : B.Admits} {x : (B.real admits).Secrets} {i : B.Site} {μ ν : Master (Slot p B.size)} {h : Hash}
/-- What the band keeps for these copies. -/
def kept (adm : B.Admits) (μ ν : Master (Slot p B.size)) (y : ((B.real admits).keys i).Kept) : ((B.band i).real fun _ => adm i).Kept :=
  (y.1, ((renew μ.1.tape y.2.1.1.1, μ.onto y.2.1.1.2), y.2.1.2), fun _ => ((renew ν.1.tape (y.2.2 0).1.1, ν.onto (y.2.2 0).1.2), (y.2.2 0).2))
theorem begun {y} (m : (B.real admits).Copied x h i μ ν false y) (full : (μ.onto y.2.1.1.2).Full 32 ∧ (ν.onto (y.2.2 0).1.2).Full 32) : ((B.band i).real fun _ => adm i).Begun (x.1, fun _ => x.2 _) h (kept adm μ ν y) :=
  ⟨m.1, ⟨full.1, m.2.1.2.trans (congrArg (·.evaluate h) (B.link.first_eq ..))⟩, fun _ => ⟨full.2, m.2.2.2.trans (congrArg (·.evaluate h) ((B.relink _).first_eq ..))⟩⟩
theorem now {first y} (a : (B.real admits).Copied x h i μ ν false first) (m : y = first ∨ (B.real admits).Copied x h i μ ν true y) : ((B.linksAt i).keys (fun _ => adm i) fun _ => (B.C i).real).Now (x.1, fun _ => x.2 _) h (kept adm μ ν first) (kept adm μ ν y) := by
  refine m.imp (congrArg _) fun m => ?_
  have one {D : Stack p} (L : D.Link) {z} {μ : Master (Slot p B.size)} {d f σ τ r r'} (e : r = ((filled ((L.lode B.size).part true)).salted.release [] (((L.lode B.size).prover true z μ.1 f).salted (μ.onto τ))).evaluate h) :
      ((renew μ.1.tape f, μ.onto τ), r) = (L.renewal.relinked z ((renew μ.1.tape d, μ.onto σ), r') (f, τ)).evaluate h := by
    have s : mergeSalts (μ.onto σ) τ = μ.onto τ := by funext j; obtain ⟨_ | _, _⟩ := j <;> rfl
    have c : renew (renew μ.1.tape d) f = renew μ.1.tape f := funext fun s => by unfold renew; split <;> simp [*]
    simp only [Keys.Store.Renewal.relinked, evaluate_bind, evaluate_pure, s, e, L.link_eq _ _ _ d]; exact congrArg (fun a => ((a, _), _)) c.symm
  exact ⟨m.1.trans a.1.symm, ⟨(_, _), m.2.1.1, one B.link m.2.1.2⟩, fun _ => ⟨(_, _), m.2.2.1, one (B.relink _) m.2.2.2⟩⟩
theorem files_eq (lends : B.Lends) (y m t l) : ((B.real admits).keys i).files ((B.real admits).at' x i) h y ⟨0, m⟩ t l = ((B.band i).real fun _ => adm i).files (x.1, fun _ => x.2 _) h (kept adm μ ν y) ⟨(0 : Fin 1), m⟩ t l := by
  have e := (B.C i).real_tails (((lends.tails i (y.2.1.1.1, (y.2.2 0).1.1)).1.trans (Stack.tail_later μ.1.tape _).symm).trans (lends.tails i (renew μ.1.tape y.2.1.1.1, renew ν.1.tape (y.2.2 0).1.1)).1.symm)
    (((lends.tails i (y.2.1.1.1, (y.2.2 0).1.1)).2.trans (Stack.tail_later ν.1.tape _).symm).trans (lends.tails i (renew μ.1.tape y.2.1.1.1, renew ν.1.tape (y.2.2 0).1.1)).2.symm) m (B.mix i (x.1, x.2 _))
  let q := ((B.real admits).keys i).prover ((B.real admits).at' x i) y ⟨0, m⟩ t (Keys.Desk.texts l)
  let q' := ((B.band i).real fun _ => adm i).prover (x.1, fun _ => x.2 _) (kept adm μ ν y) ⟨(0 : Fin 1), m⟩ t (Keys.Desk.texts l)
  have k : q.attempts = q'.attempts := congrArg (fun f : (B.C i).S.Reel (B.C i).H → _ → List Bytes → Bytes → Bytes → Bool → _ => fun s (a b : Keys.Data) => Attempts.salted (fun c : Bool => (([0, c.toUInt8] : Bytes), (f t.1 (Keys.Desk.texts l) s a.1 b.1 c).dress (((B.C i).room m.1).batchLayout c) 0 0 0 true)) t.2) e
  show (Kits.proveOn _ _ _ _ ⟨1, zeros, q.seat, q.attempts⟩).evaluate h = (Kits.proveOn _ _ _ _ ⟨1, zeros, q'.seat, q'.attempts⟩).evaluate h
  rw [k]; rfl
variable {w b n start : ℕ} {g ε : ℝ≥0∞} (r : ∀ i, (B.C i).Steady w b n g ε) (firm : B.Firm w start ε)
include firm in
theorem pad {link y} (m : (B.real admits).Copied x h i μ ν link y) : (B.real admits).Copied x h i (filledUp ((B.real admits).model.part false).anchor.2.leaves μ) (filledUp (((B.real admits).guard (B.ward i)).part false).anchor.2.leaves ν) link y :=
  ⟨m.1, ⟨m.2.1.1, m.2.1.2.trans (firm.1.1.padded firm.1.2 ..)⟩, m.2.2.1, m.2.2.2.trans ((firm.2 _).1.padded (firm.2 _).2 ..)⟩
/-- The commitment on a master. -/
def _root_.FlashProve.Compiler.Lode.id {Tail : Type} (A : Lode Tail) (h : Hash) (x : A.Root) (μ : Master Tail) : Commitment := ((filled (A.part false)).salted.commit [] () ((A.word x μ.1, A.answer x μ.1), μ.onto default)).evaluate h
theorem ids {y} (m : (B.real admits).Copied x h i μ ν false y) : y.2.1.2.commitment = (B.real admits).model.id h x.1 μ ∧ (y.2.2 0).2.commitment = ((B.real admits).guard (B.ward i)).id h (x.2 _) ν := by
  rw [m.2.1.2, m.2.2.2]; constructor <;> exact (Committed.release_commitment h _ [] _).trans (Kits.commit_same rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl ..)
include r firm in
set_option maxHeartbeats 1000000 in
/-- **A site serves**, on any masters that were drawn. -/
theorem Hands.shows (hands : B.Hands) (lends : B.Lends) (met : ∀ m l, adm i m l → (B.C i).Met (B.mix i (x.1, x.2 _)) m l) (L first blank V trees) {b' q a} :
    HoldsInEveryRun (((B.real admits).site x i μ ν).within (B.budget i)) (Limits.withLinks ⟨adm i, b', q, a⟩) fun h v => Yard.Drawn h ((B.real admits).model.part false) μ ∧ Yard.Drawn h (((B.real admits).guard (B.ward i)).part false) ν →
      (SearchesFind h → (B.C i).Shows L first blank V trees (B.mix i (x.1, x.2 _)) (B.budget i) h v) ∧ v.commitment = (B.real admits).model.id h x.1 μ ∧ v.published.map (·.safeguardCommitment) = [((B.real admits).guard (B.ward i)).id h (x.2 _) ν] := by
  let D (h : Hash) := Yard.Drawn h ((B.real admits).model.part false) μ ∧ Yard.Drawn h (((B.real admits).guard (B.ward i)).part false) ν
  have start {h y} (d : D h) (m : (B.real admits).Copied x h i μ ν false y) := begun (adm := adm) (pad firm m) ⟨padded_full d.1 m.2.1.1, padded_full d.2 m.2.2.1⟩
  have all := Yard.site_shows (Y := B.real admits) (x := x) (i := i) (μ := μ) (ν := ν) (b := b') (q := q) (p := a) (adm := adm i) ⟨⟨fun _ => trivial, fun _ => trivial⟩, fun _ _ => trivial⟩ (Good := fun _ => True)
    (Q := fun h y m l files => D h → SearchesFind h → (B.C i).WroteBeside (B.mix i (x.1, x.2 _)) h (y.2.1.2.commitment, (y.2.2 0).2.commitment) (y.2.1.2.weightsFile, (y.2.2 0).2.weightsFile) m l files)
    fun h first y m t l _ a c full ok d finds => by
      erw [files_eq (adm := adm) (μ := filledUp ((B.real admits).model.part false).anchor.2.leaves μ) (ν := filledUp (((B.real admits).guard (B.ward i)).part false).anchor.2.leaves ν) lends]
      have key := (hands i).1.wroteLinked (t := t) (m := m) (l := l) (fun _ => r i) ⟨firm.1.1, fun _ => (firm.2 _).1⟩ ⟨firm.1.2, fun _ => (firm.2 _).2⟩ (x := (x.1, fun _ => x.2 _)) (fun _ => met) (hands i).2 (k := (0 : Fin 1)) finds (start d a) (now (pad firm a) (c.imp_right (pad firm))) full ok
      exact key
  intro run h v seen d
  obtain ⟨y, made, shown, within, lies, each⟩ := all run h v seen trivial
  obtain ⟨c, u⟩ : v.commitment = y.2.1.2.commitment ∧ v.published = (B.real admits).files y := Prod.mk.inj shown
  refine ⟨fun finds => ⟨_, by rw [u]; rfl, ?_, within, fun t m f own more e => let ⟨_, _, a, b⟩ := lies t m f own more e; a ▸ b, fun j s e => ?_⟩, c.trans (ids made).1, by rw [u, ← (ids made).2]; rfl⟩
  · obtain ⟨_, _, -, -, opens⟩ := (hands i).1.held (fun _ => r i) ⟨firm.1.1, fun _ => (firm.2 _).1⟩ (start d made) (0 : Fin 1); rw [c]; exact (opens first).2
  obtain ⟨requests, files, _, ⟨wrote, rfl⟩, shared, part, mine⟩ := each j s e
  obtain ⟨same, verdicts, read, pass⟩ := wrote d finds
  refine ⟨_, ⟨rfl, by rw [shared], by rw [shared]; exact same, verdicts, by rw [shared, c]; exact read, fun request slot own m => ?_⟩, part⟩
  obtain ⟨k, at', e₁, e₂⟩ := mine request slot own m; replace e₁ : slot = k := e₁; subst e₁ e₂
  refine (em _).elim (fun rel => (if_pos rel).mpr ?_) fun rel => (if_neg rel).mpr (if_neg rel)
  obtain ⟨lt, right, number, check⟩ := pass _ request at' rel
  exact ⟨lt, right, _, if_pos rel, number, by rw [shared, c]; exact check⟩
theorem lies {limits} : HoldsInEveryRun (((B.real admits).site x i μ ν).within (B.budget i)) limits fun _ => Keyed.Lies := fun run h view seen => by
  obtain ⟨σ, j⟩ := Keys.invariant (((B.real admits).site x i μ ν).within (B.budget i)) run h (fun v σ => Keyed.Lies v ∧ v.links.getLast?.getD v.published = (B.real admits).files σ.2.1)
    (fun _ m => by obtain ⟨_, u, rfl⟩ := mem_map_run m; obtain ⟨_, -, rfl⟩ := mem_map_run u; exact ⟨⟨nofun, nofun⟩, rfl⟩) (fun _ _ _ _ j => j)
    (fun u ⟨turns, now, bitChecks⟩ ⟨move, members⟩ _ ⟨j, last⟩ s m₁ => by
      replace m₁ : s ∈ (RandomizedOracleAlgorithm.run h (if (B.budget i).Allows turns move then _ else _)).support := m₁
      split at m₁; swap
      · obtain rfl := Proof.mem_done m₁; exact ⟨Keyed.Proof.lies_snoc j _ nofun nofun, (congrArg (fun l : List (List ProofFiles) => l.getLast?.getD u.published) ((VerifiableInference.Links.links_snoc ..).trans (List.append_nil _))).trans last⟩
      cases move
      · obtain ⟨_, m₀, rfl⟩ := mem_map_run m₁; obtain ⟨y, m, rfl⟩ := mem_map_run m₀
        refine ⟨Keyed.Proof.lies_snoc j _ nofun ?_, (congrArg (fun l : List (List ProofFiles) => l.getLast?.getD u.published) (VerifiableInference.Links.links_snoc ..)).trans (congrArg (Option.getD · u.published) List.getLast?_concat)⟩
        have made := Yard.made (Y := B.real admits) ⟨fun _ => trivial, fun _ => trivial⟩ m
        rintro _ ⟨⟩ _ ⟨⟩; dsimp only; rw [made.2.1.2, made.2.2.2]; exact ⟨Committed.release_mark _ _ fun _ _ c => by cases c <;> rfl, Committed.release_mark _ _ fun _ _ c => by cases c <;> rfl⟩
      obtain ⟨_, m₀, rfl⟩ := mem_map_run m₁; obtain ⟨t, -, w⟩ := mem_bind m₀; obtain ⟨f, z, rfl⟩ := mem_map_run w; rw [Ride.run_step, PMF.mem_support_pure_iff] at z; subst z
      refine ⟨Keyed.Proof.lies_snoc j _ ?_ nofun, (congrArg (fun l : List (List ProofFiles) => l.getLast?.getD u.published) ((VerifiableInference.Links.links_snoc ..).trans (List.append_nil _))).trans last⟩
      rintro _ _ _ ⟨⟩; rw [last]; refine ⟨_, rfl, ?_⟩; simp only [Kits.proveOn, Kits.writeOn, evaluate_bind, evaluate_pure]; rfl)
    (fun u ⟨turns, now, bitChecks⟩ n ask _ j s m₁ => by
      replace m₁ : s ∈ (RandomizedOracleAlgorithm.run h ((batchAt turns n).elim _ _)).support := m₁
      cases e : batchAt turns n <;> rw [e] at m₁
      · obtain rfl := Proof.mem_done m₁; exact j
      obtain ⟨_, m₀, rfl⟩ := mem_map_run m₁; obtain rfl := Proof.mem_done m₀; exact j) view seen
  exact j.1
include r firm in
/-- **All sites that join serve**, on one commitment to the weights and one for each safeguard. -/
theorem Hands.serves (hands : B.Hands) (lends : B.Lends) (met : ∀ i m l, adm i m l → (B.C i).Met (B.mix i (x.1, x.2 _)) m l) (L : B.Site → PairLinks) (first : ∀ i, (B.C i).Mode) (blank : ∀ i, (B.C i).Secrets) {b' q a} :
    HoldsInEveryRun ((B.real admits).service x) ⟨(B.real admits).taking adm, b', q, a⟩ fun h v => let Y := B.real admits; (Y.JoinsWithin v ∧ Y.Fits (Y.members v.batches)) ∧ ∃ (id : Commitment) (ids : B.Guard → Commitment),
      ∀ shown ∈ v.batches, ∀ z ∈ Y.joining shown, let own := Y.own v z.1 z.2; ((SearchesFind h → (B.C z.1).Shows (L z.1) (first z.1) (blank z.1) (fun _ => True) (2 ^ 26) (B.mix z.1 (x.1, x.2 _)) (B.budget z.1) h own) ∧ Keyed.Lies own) ∧
        z.2.1 = id ∧ z.2.2.map (·.safeguardCommitment) = [ids (B.ward z.1)] := fun run h v seen => by
  obtain ⟨a, μ, late, d, each⟩ := Yard.holds_joined (Y := B.real admits) (x := x) (adm := adm) (P := fun i μ ν h v => (Yard.Drawn h ((B.real admits).model.part false) μ ∧ Yard.Drawn h (((B.real admits).guard (B.ward i)).part false) ν →
      (SearchesFind h → (B.C i).Shows (L i) (first i) (blank i) (fun _ => True) (2 ^ 26) (B.mix i (x.1, x.2 _)) (B.budget i) h v) ∧ v.commitment = (B.real admits).model.id h x.1 μ ∧ v.published.map (·.safeguardCommitment) = [((B.real admits).guard (B.ward i)).id h (x.2 _) ν]) ∧ Keyed.Lies v) (fun i μ ν _ _ => (hands.shows (μ := μ) (ν := ν) r firm lends (met i) (L i) (first i) (blank i) (fun _ => True) (2 ^ 26)).both lies) run h v seen
  refine ⟨a, (B.real admits).model.id h x.1 μ, fun k => (late k).elim default (((B.real admits).guard k).id h (x.2 k)), fun s m z u => ?_⟩
  obtain ⟨ν, n, d', k, l⟩ := each s m z u; obtain ⟨k₁, k₂, k₃⟩ := k ⟨d, d'⟩
  exact ⟨⟨k₁, l⟩, k₂, k₃.trans (by dsimp only; erw [show late (B.ward z.1) = some ν from n]; rfl)⟩
end Camp
end KL
