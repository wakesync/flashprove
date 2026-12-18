-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OnceTie.lean: on a file under all seals, the one-time programs run as the verifier under their keys. -/
import KL.OnceKlv
import KL.OnceFile
import KL.OnceForm
import KL.PathsTie
namespace KL.Klv
open KL.File KL.Hash KL.Act KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Function
open Quick.Run (L L_toByteArray)
open scoped NNRat
/-- Files that no step reads don't count. -/
theorem tied_reading {T : Papers} {log I} {h : Half} {l A} {read : ℕ → Bool} (e : ∀ b, ∀ i ∈ (trim (h.need l b) (pick A b).ops).2.ids.toList, read i) :
    tied T log I { h with data := h.data.filter (read ·.1) } l A = tied T log I h l A := by
  funext o
  have : let n := (trim (h.need l (Iop.isSecond o)) (pick A (Iop.isSecond o)).ops).2; start T.kinds I n h.part (h.data.filter (read ·.1)) = start T.kinds I n h.part h.data := by
    funext rows z ans
    simp only [start]
    rw [List.map_congr_left fun q m => by simp only [Data.rep, lookup_filter (f := read) (e _ _ (Std.HashSet.mem_toList.2 (List.mem_filter.1 m).2))]; rfl]
    rfl
  unfold tied; dsimp only [Half.need, Half.ends] at this ⊢; rw [← this]; rfl
theorem slim_need (h : Half) : h.slim.need = h.need := by obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> funext l b <;> cases l <;> cases b <;> rfl
theorem tied_slim {T V : Papers} (e : V.kinds = T.kinds) (log) (I : Index) (h : Half) (root l A) : tied V log { labels := I.labels, made := I.made } { h.slim with root } l A = tied T log I h l A := by
  funext o
  obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> unfold tied <;> cases Iop.isSecond o <;> cases l <;> rw [e] <;> rfl
/-- Any steps run as the verifier's. -/
theorem tied_ops {T : Papers} {S : System p128} {I h} (e : Fits T S I h) {l A o ops} (same : trim (h.need l (Iop.isSecond o)) (pick A (Iop.isSecond o)).ops = trim (h.need l (Iop.isSecond o)) ops) (sane : ops.sane) (log) :
    (tied T log I h l A o).rounds = .query [dom] [0] false fun found => let leaf := found.flatten.flatten
      (ops.verifier S.toGround (fun σ _ => S.index (S.tie l (Iop.isSecond o)) σ) (S.seen false S.onceData (samplePoints p128 ((leaf.drop 32).take 32)) (readLeaf [1, S.rows - 1] (leaf.drop 64))) 0).dress
        (layout (pick A (Iop.isSecond o)).works.toArray fun _ => (.salted 3 false, false)) 0 0 0 := by
  obtain ⟨pt, gen, e⟩ := e
  simp only [Half.need, Half.ends] at same
  simp only [tied, Q.rounds, List.map_map, comp_def, L_toByteArray, List.map_id', same]
  refine congrArg _ (funext fun found => ?_)
  have (x : Bytes) : readLeaf [1] x = samplePoints p128 x := clip_congr fun l hl => by rcases hl with _ | ⟨_, _ | _⟩; simp [flat]
  simp only [e.1, e.2.1, e.2.2.1, ← this, ← e.2.2.2.1]
  refine rounds_ops (makes _ gen) _ _ _ (fun s σ ρ g => ?_) sane _ _ 0 (pointed_ok S pt gen I _ e.1 e.2.2.2.2 ..)
  rw [g.1 _ (by simp [add_ids]), g.1 _ (by simp [add_ids])]; rfl
theorem half_sealed {h h' : Half} {A B link stamp x} (near : h.part.near = some x) (s : h.sealed A link stamp = some (h', B)) : let sealed := stamp.drop 64
    h.fit A ∧ stamp.take 64 = sealId h.indexFrame sealed ++ (sealed.drop 32).take 32 ∧ (∀ b, h.keyed x.2.n x.1 sealed A b = some (pick B b)) ∧
    h' = { h with bound := h.bound ++ stamp.take 64, root := some (x.2.n, x.1, sealed.take 32), data := h.data.filter ((Std.HashSet.ofList (h.reads B link)).contains ·.1) } := by
  simp only [Half.sealed, near, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at s
  obtain ⟨y, a, u, b, v, rfl, rfl⟩ := s
  refine ⟨y.1, y.2, fun second => ?_, rfl⟩
  cases second; exact u
  split at v; swap; exact v
  rename_i z; cases v; refine Eq.trans ?_ u
  simp only [Half.keyed, pick, z.1, ite_self, Half.need, Half.ends, Half.tries, Tries.at, Option.isNone_iff_eq_none.1 z.2, Option.getD_none, Bool.false_eq_true, if_false]
variable {T V : Papers} {S : System p128} {I : Index} {h h' : Half} {A link B : Ahead × Ahead} {stamp : Bytes} {x} (e : Fits T S I h) (kinds : V.kinds = T.kinds)
  (a : ∀ b, S.aheadTie false b = .ok (pick A b)) (a' : ∀ b, S.aheadTie true b = .ok (pick link b)) (near : h.part.near = some x)
  (s : h.slim.sealed (h.cut false A) (h.cut true link) stamp = some (h', B)) (log : Bool)
theorem cut_ops (near : h.part.near = some x) (b) : (pick (h.cut false A) b).ops = (pick A b).ops ∧ (pick (h.cut false A) b).works = (pick A b).works := by
  cases b <;> simp only [Half.cut, near, pick, cut, Option.isSome_some, and_self, if_true, Bool.false_eq_true, if_false]
include e kinds a a' near s
/-- **Proof and link are those of the key.** -/
theorem once_sealed (string o) : let R := S.tagged (stamp.take 64); let J : Index := { labels := I.labels, made := I.made }
    R.onceRounds (stamp.drop 64) o = (once V log J h' B o).rounds ∧ R.scheme.rounds R.schemeLayout true string o = (tied V log J h' true (h.cut true link) o).rounds := by
  intro R J
  obtain ⟨-, -, keyed, rfl⟩ := half_sealed (h := h.slim) near s
  let g : Half := { h with bound := h.bound ++ stamp.take 64 }
  have e' : Fits T R I g := ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2.1, congrArg (· ++ _) e.2.2.2.2.2.2⟩
  have drop l C (m : ∀ b, ∀ i ∈ (trim (h.slim.need l b) (pick C b).ops).2.ids.toList, i ∈ h.slim.reads B (h.cut true link)) :=
    tied_reading (T := V) (log := log) (I := J) (h := { g.slim with root := some (x.2.n, x.1, (stamp.drop 64).take 32) }) (l := l) (A := C)
      (read := (Std.HashSet.ofList (h.slim.reads B (h.cut true link))).contains) fun b i k => by simpa using m b i k
  have part b i (k : i ∈ (trim (h.slim.need false b) (pick B b).ops).2.ids.toList ∨ i ∈ (trim (h.slim.need true b) (pick (h.cut true link) b).ops).2.ids.toList) : i ∈ h.slim.reads B (h.cut true link) :=
    List.mem_flatMap.2 ⟨b, by cases b <;> simp, List.mem_append.2 k⟩
  refine ⟨?_, (tied_eq e' (l := true) a' log o).trans (congrArg (fun q : Bytes → Q ℕ Bytes => (q o).rounds) ?_)⟩; swap
  · refine Eq.trans ?_ (drop true _ fun b i k => part b i (.inr k)).symm
    exact ((tied_cut log (S := T.thin) (S' := V) kinds I g true link).trans (congrFun₂ (tied_light ..) ..)).symm
  rw [once, apply_ite Q.rounds, System.onceRounds]; refine if_congr .rfl ?_ rfl
  refine Eq.trans ?_ (congrArg (fun q : Bytes → Q ℕ Bytes => (q o).rounds) ((drop false _ fun b i k => part b i (.inl k)).trans (tied_slim kinds log I g ..)).symm)
  obtain ⟨ops, k, u⟩ := Option.map_eq_some_iff.1 (keyed (Iop.isSecond o))
  have t := (Programs.aheadTie_ok (a (Iop.isSecond o))).2
  rw [(cut_ops near _).1, t.ops] at k
  have size : R.onceSizes = (x.2.n, x.2.len, x.1) := by rw [Programs.onceSizes, show R.once.near = _ from e.2.2.1 ▸ near]; rfl
  refine Eq.trans ?_ (tied_ops e' (ops := ops) (by rw [← u, slim_need]; exact trim_left ..) (Public.keyed_sane k (opsOf_sane ..)) log).symm
  refine congrArg _ (funext fun found => ?_)
  rw [System.onceFrom, size]; erw [k]
  simp only [Option.elim_some, ← u, cut, (cut_ops near _).2, t.works, Act.layout, getD_list]; rfl
omit e kinds a a' near s
theorem half_shape {h h' : Half} {A B link stamp} (s : h.sealed A link stamp = some (h', B)) : ∃ bound root data, h' = { h with bound, root, data } := by
  cases near : h.part.near
  · simp only [Half.sealed, near, Option.some.injEq, Prod.mk.injEq] at s; exact ⟨_, _, _, s.1.symm⟩
  · exact ⟨_, _, _, (half_sealed near s).2.2.2⟩
variable {M : Meaning} {round total : ℚ≥0} {R : Ready} {k : Kept} {sealed : Bytes}
theorem all_some {k₀ : Kept} (s : k₀.sealedAll sealed = some k) : sealed.length = k₀.stampStart true + k₀.papers.guard.stampLength ∧ ∃ k₁ ∈ k₀.sealed (sealed.take k₀.ownLength), (k₁.unfed ∧ k₁.apart) ∧
    ∃ x ∈ k₁.papers.model.sealed k₁.model k₁.link (k₀.stamp false sealed), ∃ y ∈ k₁.papers.guard.sealed k₁.guard k₁.guardLink (k₀.stamp true sealed),
      k = { k₁ with papers := { k₁.papers with model := x.1, guard := y.1 }, model := x.2, guard := y.2 } := by
  simp only [Kept.sealedAll, Kept.sealedOnce, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at s
  obtain ⟨l, k₁, a, u, x, b, y, c, rfl⟩ := s
  exact ⟨l, k₁, a, u, x, b, y, c, rfl⟩
/-- The files' layer reads these fields, and the first bytes. -/
structure Alike {W G} (a : Committed ℕ W) (b : Committed ℕ G) : Prop where
  (frame : a.frame = b.frame) (files : a.publicFiles = b.publicFiles) (label : a.label = b.label) (anchor : a.anchor = b.anchor) (copy : a.copy = b.copy) (copies : a.copies = b.copies)
  (index : a.indexLength = b.indexLength) (values : a.valuesLength = b.valuesLength) (sample : a.sampleLabel = b.sampleLabel) (sampleFrame : a.sampleFrame = b.sampleFrame)
  (name : a.sealName = b.sealName) (tree : a.sealTree = b.sealTree) (answer : a.answerLength = b.answerLength) (link : a.linked = b.linked)
theorem Alike.linked {W G} {a : Committed ℕ W} {b : Committed ℕ G} (e : Alike a b) (configuration) {H C label q q' c w x n more} :
    File.linked H C { a with configuration } label q q' c w x n more = File.linked H C { b with configuration } label q q' c w x n more := by
  cases a; cases b; obtain ⟨⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩ := e; rfl
/-- One stack: its files give the link that the program finds. -/
theorem half_heads {W} {part : Committed ℕ W} {label rounds guard string} {S₀ : System p128} {Q : List Bytes → System p128} (e : Fits T (Q string) I h) (kinds : V.kinds = T.kinds)
    (a : ∀ b, (Q string).aheadTie false b = .ok (pick A b)) (a' : ∀ b, (Q string).aheadTie true b = .ok (pick link b)) (s : h.slim.sealed (h.cut false A) (h.cut true link) stamp = some (h', B))
    (own : S₀.once.near = h.part.near ∧ S₀.bound = h.bound ∧ S₀.frame = h.frame) {tag} (named : h.part.near.isSome → tag = stamp.take 64) (c w later n)
    (plain : ((Check.at (hashBy true) (part.resolve ⟨label, rounds⟩ string c (L w) none (Option.map L later) none)).bind fun q => Check.at (hashBy true) (part.check string c q.1 (L n) q.2)) =
      File.linked (blake true) (Hash.drawn true) (h.committed guard) label (once T log I h A) (tied T log I h true link) c w later n)
    (same : Alike part (h.committed guard)) : let J : Index := { labels := I.labels, made := I.made }
    ((Check.at (hashBy true) (Once.resolve part ⟨label, rounds⟩ (if S₀.once.near.isSome then some (S₀.onceKey Q tag (stamp.drop 64)) else none) string c (L w) (Option.map L later))).bind fun q =>
      Check.at (hashBy true) (part.check string c q.1 (L n) q.2)) =
      File.linked (blake true) (Hash.drawn true) (h'.committed guard) label (once V log J h' B) (tied V log J h' true (h.cut true link)) c w later n h'.roots := by
  intro J
  rw [own.1]
  cases near : h.part.near
  · simp only [Half.sealed, show h.slim.part.near = none from near, Option.some.injEq, Prod.mk.injEq] at s
    obtain ⟨rfl, rfl⟩ := s
    rw [tied_cut log (S := T.thin) (S' := V) kinds, tied_light, once_cut log (S := T.thin) (S' := V) kinds, once_light]
    exact plain
  have k := once_sealed e kinds a a' near s log string
  rw [named (by rw [near]; rfl)]
  obtain ⟨-, -, -, rfl⟩ := half_sealed (h := h.slim) near s
  refine (File.under_eq (C := Hash.drawn true) (blake_eq true) (coin_eq true) (S₀.onceKey Q (stamp.take 64) (stamp.drop 64)) part ⟨label, rounds⟩ (fun o => (k o).1) (fun o => (k o).2) c w later n).trans ?_
  simp only [System.onceKey, Programs.onceSizes, own, near, Once.tagged]
  exact same.linked _
end KL.Klv
