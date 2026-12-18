-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- What sets owe one another, from tests on their first rooms. -/
import Direct.KinForms
import Direct.Roster
import Proofs.Closed.Headline
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll
/-- All that fixes the one-time programs of a secret. -/
def Inputs.once (x : Inputs) (g : Bool) : Except String (Frame × Text × Choices × Choices) := x.texts.map fun T =>
  bif g then (T.guardFrame, T.guardProof, x.choices "guard", x.choices "guard-link") else (T.modelFrame, T.modelProof, x.choices "ranges", x.choices "link")
theorem Inputs.side {x : Inputs} {passes K} (e : key x passes = .ok K) (g) : (x.once g >>= fun q => do
    pure (q.1.committed (← q.2.1.expandChecked q.2.2.1 passes) (← (linkText q.1).expandChecked q.2.2.2 passes))) = .ok (K.side g) := by
  obtain ⟨_, t, e⟩ := except_ok e; obtain ⟨_, -, e⟩ := except_ok e; obtain ⟨_, a, e⟩ := except_ok e; obtain ⟨_, b, e⟩ := except_ok e; obtain ⟨_, c, e⟩ := except_ok e; obtain ⟨_, d, ⟨⟩⟩ := except_ok e
  cases g <;> simp only [once, t, Except.map, bind, Except.bind, cond, a, b, c, d] <;> rfl
/-- A class's weights are alone of their kind. -/
def Inputs.bare (x : Inputs) (g : Bool) : Bool := g || !x.lineup matches .menu ..
def Inputs.Same (x y : Inputs) (g : Bool) : Prop := ∀ q ∈ (x.once g).toOption, ∀ q' ∈ (y.once g).toOption, q = q'
def Frame.sizes (f : Frame) : List ℕ := [f.n, f.length, f.randomness, f.cards * f.rows.sum]
def Inputs.Sized (x : Inputs) (g : Bool) (l : List ℕ) : Prop := ∀ q ∈ (x.once g).toOption, q.1.sizes = l
/-- Both rooms name and lay the secret alike. -/
structure Room.Names (r r' : Room) (g : Bool) : Prop where
  texts : let parts t := (Dsl.modelText t, bif g then Dsl.guardText t else "", (Dsl.readKey t).toOption.elim "" (Dsl.commitmentText ·.2.1)); parts r.text = parts r'.text
  reading : ∀ C a t x, r.setup.reading g C a t 1 r.inputs.terms.toManner x = r'.setup.reading g C a t 1 r'.inputs.terms.toManner x
namespace Suite
variable (s : Suite) (r : Room) (files : ℕ → ByteArray)
/-- The first key is that of the room; programs and rule of a secret are, if it has such a rule. -/
def Laid (rule : Bool → Option (Blocks.Rows → Prop)) : Prop := let v := s.first; ∃ K, key r.inputs (Program.compiles files) = .ok K ∧
  ((v.labels.label = (r.labels files K.listing).label ∧ v.labels.files = files) ∧ v.layout = r.setup ∧ v.key.terms = r.inputs.terms ∧ s.text 0 = r.text) ∧ ∀ g, let C := K.side g
    s.sizes g = (C.code C.symbols, C.rows + C.spare, C.tails, matrixStrings, 0) ∧ ∀ R ∈ rule g, v.key.side g = C ∧ v.picks.once g = (fun _ => {}) ∧
      v.asides.once g = ⟨[C.commit.dataLaw files ⊤], secretRule [(C.code C.symbols).len - C.tails - 1, C.rows + C.spare - 1] R, .opened⟩
variable {s r files} {s' : Suite} {r' : Room} {rule rule' g} (h : s.Laid r files rule) (h' : s'.Laid r' files rule')
include h h'
theorem Laid.shares (e : r.inputs.Same r'.inputs g) (some : (rule g).isSome ∧ (rule' g).isSome) : s.first.Twin s'.first g ∧ (rule g = rule' g → s.first.Shares s'.first g) := by
  obtain ⟨K, k, ⟨a, -⟩, b⟩ := h; obtain ⟨K', k', ⟨a', -⟩, b'⟩ := h'
  obtain ⟨R, u⟩ := Option.isSome_iff_exists.1 some.1; obtain ⟨R', u'⟩ := Option.isSome_iff_exists.1 some.2; obtain ⟨x, y, z⟩ := (b g).2 R u; obtain ⟨x', y', z'⟩ := (b' g).2 R' u'
  have c : K.side g = K'.side g := by
    obtain ⟨_, p, q⟩ := except_ok (Inputs.side k g); obtain ⟨_, p', q'⟩ := except_ok (Inputs.side k' g)
    cases e _ (congrArg _ p) _ (congrArg _ p'); exact Except.ok.inj (q.symm.trans q')
  have t : s.first.Twin s'.first g := ⟨x.trans (c.trans x'.symm), y.trans y'.symm, a.2.trans a'.2.symm⟩
  exact ⟨t, fun e => ⟨t, by cases u.symm.trans (e.trans u'); rw [z, z', c]⟩⟩
omit h' in
attribute [local irreducible] Says.digest Says.made Room.setup hexDigest in
theorem Laid.names {files'} (h' : s'.Laid r' files' rule') {l} (e : r.inputs.Sized g l ∧ r'.inputs.Sized g l) : s.sizes g = s'.sizes g ∧ (r.Names r' g → let v := s.first; let v' := s'.first; v.labels.label g = v'.labels.label g ∧
    Statements.commitmentForm v.files.schedules g = Statements.commitmentForm v'.files.schedules g ∧ Statements.writtenForm v.files.toFiles g = Statements.writtenForm v'.files.toFiles g) := by
  obtain ⟨K, k, ⟨a, l, m, -⟩, b⟩ := h; obtain ⟨K', k', ⟨a', l', m', -⟩, b'⟩ := h'
  obtain ⟨q, x, y⟩ := except_ok (Inputs.side k g); obtain ⟨_, -, y⟩ := except_ok y; obtain ⟨_, -, y⟩ := except_ok y; replace y := (Except.ok.inj y).symm
  obtain ⟨q', x', y'⟩ := except_ok (Inputs.side k' g); obtain ⟨_, -, y'⟩ := except_ok y'; obtain ⟨_, -, y'⟩ := except_ok y'; replace y' := (Except.ok.inj y').symm
  replace e := (e.1 _ (congrArg _ x)).trans (e.2 _ (congrArg _ x')).symm; simp only [Frame.sizes, List.cons.injEq] at e
  have z : s.sizes g = s'.sizes g := by simp only [(b g).1, (b' g).1, y, y', Frame.committed, Committed.code, e]
  refine ⟨z, fun n => ?_⟩
  have label : s.first.labels.label g = s'.first.labels.label g := by
    have t := n.texts; have : r.laidAs (K.listing.side g) g = r'.laidAs (K'.listing.side g) g := by
      rw [show ∀ K : Key, K.listing.side g = K.side g from fun _ => rfl, show ∀ K : Key, K.listing.side g = K.side g from fun _ => rfl, y, y']; simp only [Room.laidAs, n.reading, Frame.committed, Committed.code, e]
    simp only [Prod.mk.injEq] at t; rw [a.1, a'.1]; unfold Room.labels; dsimp only; rw [this, t.1, t.2.2]; cases g <;> simp only [cond_false, cond_true] at t ⊢; rw [t.2.1]
  exact ⟨label, (forms z label).imp_right (· (by rw [l, l', m, m']; exact n.reading))⟩
end Suite
/-- A set's literals: its number, its mark, and by secret the sizes, a number for the programs and one for the rule. -/
structure Card where
  (seat : ℕ) (mark : List UInt8) (sizes : Bool → List ℕ) (program rule : Bool → ℕ)
/-- **The test on two sets.** -/
def Card.beside (c c' : Card) (r r' : Room) (g : Bool) : Bool :=
  (c.mark = c'.mark → c.sizes g = c'.sizes g ∧ (r.number g = r'.number g → c.rule g = c'.rule g ∧ r.file g = r'.file g)) ∧
  (r.file g = r'.file g → c.program g = c'.program g) ∧ r.file g ≠ r'.file (!g)
theorem Suite.kindred_of {ι : Type} {s : ι → Suite} {room : ∀ n, Fin ((s n).last + 1) → Room} {files} {rule : ι → _} (card : ι → Card) (b : ∀ n, Fin ((s n).last + 1) → ByteArray)
    (laid : ∀ n, (s n).Quiet ∧ (s n).Laid (room n 0) files (rule n) ∧ ∀ i, (room n i).Apart ∧ let v := (s n).variant i; v.labels = (room n i).labels files v.key)
    (each : ∀ n, (s n).mark = (card n).mark ∧ ∀ g, (room n 0).inputs.Sized g ((card n).sizes g))
    (same : ∀ n n' g, n = n' ∨ ((card n).program g = (card n').program g → (room n 0).inputs.Same (room n' 0).inputs g ∧ (rule n g).isSome ∧ (rule n' g).isSome) ∧
      ((card n).rule g = (card n').rule g → rule n g = rule n' g))
    (test : ∀ n n', (∀ g, (card n).beside (card n') (room n 0) (room n' 0) g ∧ ∀ j, (room n 0).file g ≠ (room n' j).inputs.batchFile) ∧
      ∀ i j, (room n i).inputs.batchFile = (room n' j).inputs.batchFile → (s n).variant i = (s n').variant j) :
    Proofs.Closed.Kindred fun n => ((s n).papered (b n)).toClosed := by
  choose quiet laid apart is using laid
  refine kindred s b quiet (fun n n' g => ?_) fun ⟨n, i⟩ ⟨n', j⟩ => ?_
  · obtain ⟨y, z, u⟩ := of_decide_eq_true ((test n n').1 g).1; have a := apart n 0; have a' := apart n'
    have k (e : (room n 0).file g = (room n' 0).file g) : (s n).first.Twin (s n').first g ∧ ((card n).rule g = (card n').rule g → (s n).first.Shares (s n').first g) := by
      obtain rfl | ⟨p, q⟩ := same n n' g; · exact ⟨⟨rfl, rfl, rfl⟩, fun _ => ⟨⟨rfl, rfl, rfl⟩, rfl⟩⟩
      exact ((laid n).shares (laid n') (p (z e)).1 (p (z e)).2).imp_right (· <| q ·)
    constructor <;> simp only [first, is, each]
    exacts [Room.length_proof.trans Room.length_proof.symm, fun e => ⟨congrArg (fun x => (x.1, x.2.1)) ((laid n).names (laid n') ⟨(each _).2 g, (y e).1 ▸ (each _).2 g⟩).1, fun f =>
      have := (y e).2 (Room.proof_inj a (a' 0) f); ⟨(k this.2).2 this.1, by rw [Room.indexLabel_eq, Room.indexLabel_eq, this.2, (k this.2).1.1]⟩⟩,
      fun e => (k (Room.index_inj a (a' 0) e)).1, ⟨(u <| Room.index_inj a (a' 0) ·), fun j e => ((test n n').1 g).2 j (Room.index_batch a (a' j) e)⟩]
  · simp only [is]; exact ⟨Room.length_batch.trans Room.length_batch.symm, ((test n n').2 i j <| Room.batch_inj (apart ..) (apart ..) ·)⟩
namespace Roster.Built
variable {S : Roster} {files} (b : S.Built files)
def rule (g : Bool) : Option (Blocks.Rows → Prop) := if (S.room 0).inputs.bare g then some (if g then (b.meaning 0).Shaped else (b.meaning 0).Format) else none
theorem opened (i) : ∃ K, key (S.room i).inputs (Program.compiles files) = .ok K ∧ let J := b.key i; (J.terms, J.spans) = (K.terms, K.spans) ∧ ∀ g,
    { J.side g with commit := (K.side g).commit } = K.side g ∧ ((S.room i).inputs.bare g → J.side g = K.side g) := by
  have := b.expands i; rw [Room.key] at this; revert this; generalize b.key i = J; cases key _ _ <;> rintro ⟨⟩
  first | exact ⟨_, rfl, rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩ | (refine ⟨_, rfl, ?_⟩; unfold Room.shown Inputs.bare; split <;> exact ⟨rfl, Bool.rec ⟨rfl, by simp [*] <;> rfl⟩ ⟨rfl, fun _ => rfl⟩⟩)
theorem quiet (indexed : ∀ g, ((b.key 0).side g).commit.index.isSome) : b.suite.Quiet := ⟨(b.formed 0).1.tidy.undrawn, indexed⟩
theorem laid : b.suite.Laid (S.room 0) files b.rule ∧ ∀ i, (S.room i).Apart ∧ let v := b.suite.variant i; v.labels = (S.room i).labels files v.key := by
  obtain ⟨K, k, e, side⟩ := b.opened 0; obtain ⟨_, o⟩ := key_opened k; have f := (b.formed 0).1
  have (g : Bool) : (S.room 0).laidAs ((b.key 0).side g) g = (S.room 0).laidAs (K.listing.side g) g := by
    rw [show K.listing.side g = _ from (side g).1.symm]; simp only [Room.laidAs, Committed.code]
  refine ⟨⟨K, k, ⟨⟨show ((S.room 0).labels files (b.key 0)).label = _ by simp only [Room.labels, this], rfl⟩, rfl, (congrArg (·.1) e).trans (congrArg (·.terms) o.is), rfl⟩, fun g => ⟨?_, fun R u => ?_⟩⟩, fun i => ⟨(S.apart i).1, rfl⟩⟩
  · rw [← (side g).1, ← f.listed.2.2]; exact congrArg (_, _, _, _, ·) f.spans.1
  · obtain ⟨v, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 u; rw [← (side g).2 v]; cases g <;> exact ⟨rfl, rfl, rfl⟩
theorem numbered : b.suite.Numbered S.most S.places := have c := b.counts 0
  ⟨(b.formed 0).1.budget, ((b.served 0).2 _ (.head _)).1.2.2.1.2.2, c.2.2, c.2.1 rfl, (le_max_right ..).trans c.1⟩
theorem bound : b.closed.bound = boundOf S.most S.places := b.numbered.bound _
/-- **What is extracted** doesn't depend on the files. -/
theorem uniform {files'} (b' : S.Built files') (slots : (b.key 0).slots = (b'.key 0).slots) :
    b.closed.tensors = b'.closed.tensors ∧ Set.range b.closed.protocol.weights = Set.range b'.closed.protocol.weights := by
  have n g := b.laid.1.names (g := g) b'.laid.1 (l := ((S.room 0).inputs.once g).toOption.elim [] (·.1.sizes)) (by constructor <;> intro q e <;> rw [e] <;> rfl)
  have m g := ((n g).2 ⟨rfl, fun _ _ _ _ => rfl⟩).2
  refine ⟨funext fun g => Proofs.Closed.oneExtractor g (m g).1 (m g).2, ?_⟩
  let f (x : KL.Code × ℕ × ℕ × List (List UInt8 × ℕ) × ℕ) (R : Blocks.Rows → Prop) := Set.range fun y : {M : _root_.Matrix (Fin (x.2.1 - 0)) (Fin (x.1.len - x.2.2.1)) Statements.Scalar // R (Statements.arrayOf M)} =>
    Statements.tensorsOf ((S.room 0).setup.laid.headD []) (Statements.arrayOf y.1)
  refine congrArg₂ f (n false).1 (?_ : b.closed.V.IsWeights = b'.closed.V.IsWeights)
  have is (d : Described) : d.parsed.IsWeights = (d.variant 0).files.meaning.Format := by
    obtain ⟨_, e⟩ := List.length_eq_one_iff.1 d.one; have := Option.some_get d.modelled; conv_rhs at this => rw [Statements.constrainedModelOf, e]
    exact congrArg (·.IsWeights) (Option.some.inj this)
  obtain ⟨K, k, e, -⟩ := b.opened 0; obtain ⟨_, o⟩ := key_opened k; obtain ⟨K', k', e', -⟩ := b'.opened 0; obtain ⟨_, o'⟩ := key_opened k'
  let g (K : Key) := (K.terms, K.spans); have : g (b.key 0) = g (b'.key 0) := (e.trans (congrArg g o.is)).trans (e'.trans (congrArg g o'.is)).symm
  have p : pair (b.variant files 0).files.schedules (S.room 0).setup = pair (b'.variant files' 0).files.schedules (S.room 0).setup := by
    simp only [g, Prod.mk.injEq] at this; simp only [pair, pairAt, unshared, Bridge.reach, Parts.variant, Key.files, Key.papers, Key.thin, Key.papersBy, this, slots]
  refine (is b.suite.toDescribed).trans (.trans ?_ (is b'.suite.toDescribed).symm)
  let F (l : List Ends.Player) (X : Option Says.Further) (y : Blocks.Rows) := let L := (S.room 0).setup; let W := Bridge.Whole L.toLayout (l.map (·.branch)) y
    X.elim W fun X => W ∧ X.Fixed L (L.branch y) (L.at .weight y y)
  have := congrArg (F · S.further) p; revert this
  simp only [suite, Parts.variant, Final.PublicFiles.meaning, Key.files]; cases S.further <;> exact id
end Roster.Built
end Readable
