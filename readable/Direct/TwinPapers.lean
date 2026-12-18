-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A twin's key as a root of KL, and what it owes. -/
import Direct.Begun
import Direct.Labels
import KL.BondServe
import Protocol.Listed
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge KL.Bond List
/-- Each place of the weights is paired with the same place of the root. -/
def samePlaces (a b : ℕ) : Pairs := let l := [var ⟨a, 0⟩, var ⟨b, 1⟩]; [(l, l)]
/-- The terms read a matrix of this shape. -/
def readsInside (shape : List ℕ) (ts : List KL.Term) : Bool := ∀ t ∈ ts, ∀ f ∈ t.fs, f.1.ids = [] ∨ f.1 matches .leaf _ ∧ inShape f.2 shape
def liesIn (Y : Bridge.Layout) (shape : List ℕ) : Bool := readsInside shape Y.word ∧ ∀ E ∈ Y.only .weight, ∀ x ∈ E, x.groups.flatten.Nodup ∧ readsInside shape x.body
theorem terms_same {a b ts} (h : readsInside [a, b] ts) : terms (samePlaces a b) ts ts := by
  refine decide_eq_true (forall₂_same.2 fun t m => decide_eq_true ⟨rfl, rfl, forall₂_same.2 fun ⟨f, l⟩ n => (of_decide_eq_true h t m _ n).symm.imp (fun k => ⟨k.1, k.1, ?_⟩) (⟨·, rfl⟩)⟩)
  obtain ⟨_, u, _, v, e⟩ := In.two k.2
  obtain ⟨⟨c, x⟩, _, rfl, rfl, w⟩ := map_eq_cons_iff.1 e; obtain ⟨⟨d, y⟩, rfl, rfl⟩ := map_eq_singleton_iff.1 w
  simpa [paired, samePlaces, Bond.values, Bond.share, var, subBy, Aff.sub, Aff.same, Aff.val, Nat.mod_one, lookup_cons, show ((⟨b, 1⟩ : Var) == ⟨a, 0⟩) = false by simp] using And.intro u v
theorem apart_same {a b} : Bond.apart (samePlaces a b) [a, b] := by
  simp [Bond.apart, samePlaces, inShape, var, Aff.tells, steep, Aff.most, Aff.val, In.pair]

/-- The programs of the root and of the twin, and what they hash first. -/
structure Twinned where
  (symbols : ℕ) (root link batch : Program) (front ending proofLabel batchLabel : List UInt8)
namespace Twinned
variable (t : Twinned) (K : Key) (N : Labels) (H : Hiding) (A : Asides) (L : Bridge.Setup)
def key : Key :=
  { t, K with
    safeguard := { K.weights with symbols := t.symbols, copySymbols := t.symbols, commit := t.root, link := t.link }
    kinds := listedKinds, strings := [], slots := 1, spans := 1, verdicts := 1, scores := 0, hottest := 0
    terms := { question := 0, vocabulary := 3, rows := 1 } }
def labels : Labels :=
  { N with label g := bif g then t.front ++ t.ending else N.label false
           proofLabel g := bif g then t.proofLabel else N.proofLabel false, batchLabel := t.batchLabel, states := [], batchIndexLabel := [] }
def picks : Hiding := { once g := bif g then fun _ => {} else H.once false }
def pairs : Pairs := let C := K.weights; samePlaces (C.columns + C.tails - C.tails - 1) (C.rows + C.spare - 1)
/-- The root owes nothing, and the twin shows that both matrices are the same. -/
def asides : Asides :=
  ⟨fun g => bif g then ⟨[t.root.dataLaw N.files ⊤], {}, .opened⟩ else A.once false, ⟨[t.batch.dataLaw N.files ⊤], ⟨(pairs K).map stated, []⟩, .opened⟩, A.certs, [], []⟩
/-- What the prover may take for granted. -/
def vow : Props := ⟨(pairs K).map stated ++ [zero (leaf t.batch.told [])], []⟩
abbrev papers : Papers := (t.key K).papers (t.labels N) (picks H) (t.asides K N A)
/-- **The root**, laid as the weights are. -/
def rooted : Bond.Root := ⟨t.papers K N H A, ⟨[], [], []⟩, ⟨L.word, L.only .weight⟩⟩
/-- Root and twin read no public array. -/
structure Plain : Prop where
  data : t.root.data = [] ∧ t.batch.data = [] ∧ t.batch.drawn = []
  index : t.root.index = none ∧ t.batch.index = none ∧ K.weights.spare = 0
  own : t.batch.own.map (·.id) = (range' 1 9).map ownNumber ∧ t.batch.told = ownNumber 9
/-- The weights' tensors lie inside the matrix, and the root's label names them all. -/
structure Laid : Prop where
  laid : liesIn L.toLayout (K.slim N).model.shape ∧ (L.tidy.isEmpty ∨ L.lineup matches .menu ..)
  named : 16 ≤ t.front.length ∧ ¬"root: rows alone".toUTF8.toList <+: t.front
  framed : let C := (t.key K).safeguard; t.ending = hexDigest (L.reading false (C.code C.symbols) (C.rows + C.spare) C.tails 1 K.terms.toManner C.spare)
/-- **What a twin owes.** -/
structure Passes : Prop extends t.Plain K, t.Laid K N L, (t.key K).Runs (t.labels N) (picks H) (t.asides K N A) where
  certified : ∀ G : Ground HashCore.F128.p128, G.gen = listedKinds.gen _ → Certified G A.certs
  undrawn : (K.papers N H A).onceDrawn = []
  calls : (t.papers K N H A).pair.calls ≤ 2 ^ 48
  formless : ∀ R ∈ (A.once false).laws, .format ∉ R.gives.debts
variable {t K N H A L}
theorem Plain.unindexed (p : t.Plain K) : (t.papers K N H A).index = {} := by
  simp only [Key.papers, Key.thin, Key.papersBy, key, asides, Program.near, p.data, p.index]; rfl
theorem Plain.on (p : t.Plain K) : (t.rooted K N H A L).on (K.papers N H A) false = t.papers K N H A :=
  congrArg (fun spare => { t.papers K N H A with index.spare := spare }) p.index.2.2.symm
theorem lawful {P : Program} (none : P.data = []) {part data made} (e : part.tables = [] ∧ part.laws = [P.dataLaw N.files ⊤] ∧ part.door = .opened) : freeBy part data made :=
  Door.or_iff.2 (.inl ⟨e.2.2 ▸ Door.opened_lets.2 trivial, fun G D _ σ _ => by
    simp only [Part.book, e]; exact ⟨nofun, forall_mem_singleton.2 fun _ => Program.dataLaw_iff.2 ⟨default, trivial, none ▸ nofun⟩⟩⟩)
variable (r : t.Passes K N H A L)
include r
theorem Passes.whole : (t.rooted K N H A L).alone = false := decide_eq_false fun k => r.named.2 (prefix_of_prefix_length_le k (prefix_append ..) (.trans (by decide +kernel) r.named.1))
theorem Passes.fits : (t.rooted K N H A L).fits (K.papers N H A) L false := by
  obtain ⟨a, tidy⟩ := r.laid; obtain ⟨word, all⟩ := of_decide_eq_true a
  have each {P : List Entry → List Entry → Prop} (k : ∀ E ∈ L.laid, P E (E.filter (·.n.kind = .weight))) : Forall₂ P L.laid (L.only .weight) := forall₂_map_right_iff.2 (forall₂_same.2 k)
  refine decide_eq_true ⟨decide_eq_true ⟨?_, ?_⟩, each fun E m => decide_eq_true fun y n c => ?_, .inr (terms_same word)⟩
  · rw [Root.bytes, r.whole]
    have k {a y x} (e : y = hexDigest x) : (a ++ y).drop ((a ++ y).length - 64) = hexDigest x := (drop_left' (by rw [length_append, e, Says.length_hexDigest]; rfl)).trans e
    refine (k r.framed).trans (congrArg hexDigest ?_)
    simp only [Setup.reading, Layout.bytes, rooted, Layout.only, map_map, Function.comp_def, filter_filter, Bool.and_self, Bool.false_eq_true, if_false]; rfl
  · rw [r.whole]
    refine decide_eq_true ⟨each fun E _ => decide_eq_true fun x m c => ⟨x, mem_filter.2 ⟨m, decide_eq_true c⟩, rfl⟩, id, tidy.imp_left ?_⟩
    show (neat _).isEmpty → (neat ((L.laid.map _).headD [])).isEmpty; cases L.laid; exacts [id, fun k => isEmpty_iff.2 (sublist_nil.1 (isEmpty_iff.1 k ▸ filter_sublist.filterMap _))]
  · have : E.find? (·.n = y.n) = (E.filter (·.n.kind = .weight)).find? (·.n = y.n) := by
      rw [find?_filter]; congr; funext x; by_cases e : x.n = y.n <;> simp [e, c]
    rw [this]; cases e : find? _ _; · rfl
    have := all _ (mem_map_of_mem m) _ (mem_of_find?_eq_some e); exact decide_eq_true ⟨rfl, this.1, terms_same this.2⟩
/-- **The checks of klo.** -/
theorem Passes.ahead : (t.rooted K N H A L).ahead (K.papers N H A) L false () = some ((t.key K).ready (t.labels N) (picks H)) := by
  have plain : (t.rooted K N H A L).plain (K.papers N H A) false := decide_eq_true ⟨⟨r.calls, fun _ _ => nil_subset _⟩, ⟨lawful r.data.1 ⟨rfl, rfl, rfl⟩, lawful r.data.2.1 ⟨rfl, rfl, rfl⟩⟩,
    forall_mem_singleton.2 (forall_mem_singleton.2 ⟨.head _, ((of_decide_eq_true apart_same).2 _ (.head _)).1⟩), decide_eq_true ⟨r.formless, nofun⟩⟩
  have grants : grants (t.papers K N H A).thin := by
    have own : ∀ x ∈ t.batch.own, 2 ^ 24 + 16 ≤ x.id := forall_mem_map.1 (r.own.1 ▸ by decide)
    simp [Klv.grants, Klv.closed, granting, blank, Klv.unfed, Pair.unkeyed, Key.papers_thin, Key.thin, Key.papersBy, key, asides, Papers.pair, Papers.programs, Pair.config, Programs.cfg, Part.book, Program.near, Program.listed,
      Program.lists, Program.shapes, r.data, r.index, Index.words, Index.reads, Props.avoids, Program.dataLaw]
    exact ⟨fun x m => by have := own x m; simp only [indexNought, indexZ, indexErrors]; omega, ⟨nofun, fun _ m => nomatch oneOf_ids m⟩, show ∀ i ∈ [wts, guardWts], _ by decide⟩
  simp only [Root.ahead, before, told_eq, Task.spawn, Option.filter_eq_some_iff, Root.rest, r.on]
  exact ⟨⟨⟨r.prepared, decide_eq_true ⟨zero_le, rfl⟩⟩, Door.or_iff.2 (.inl ⟨Door.opened_lets.2 trivial, r.certified⟩)⟩, Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨plain, r.fits⟩, grants⟩⟩
omit r
/-- The plans pass, and promise no more than this. -/
theorem Plain.planned (p : t.Plain K) {X Z most} (h : honest (t.papers K N H A) (scrolls false X Z) ⟨[], [], []⟩ most) (root : Z.guard.1.promised.getD 0 {} = {})
    (twin : (Z.batch.1.promised.getD 0 {}).sub (t.vow K)) : (t.rooted K N H A L).planned (K.papers N H A) false X Z most := by
  have own : (t.papers K N H A).own = t.batch.own.map (·.id) := map_map
  refine Bool.and_eq_true_iff.2 ⟨p.on ▸ h, decide_eq_true ⟨⟨rfl, ?_, ?_⟩, Nat.one_pos, ?_, fun d u => ?_, apart_same⟩⟩
  · erw [own, p.own.1, show Papers.told _ = _ from p.own.2]; decide
  · erw [own, p.own.1, show Papers.told _ = _ from p.own.2]; rfl
  · erw [Plans.owed, root]; rfl
  · obtain rfl := Nat.lt_one_iff.1 u
    exact Bool.and_eq_true_iff.2 ⟨isEmpty_iff.2 (subset_nil.1 twin.2), all_eq_true.2 fun c m => decide_eq_true (.inr ((mem_append.1 m).elim .inl fun m => (mem_append.1 (twin.1 m)).imp_right mem_singleton.1))⟩
variable (t N) in
/-- The labels part from those of the key. -/
def apart : Bool := (t.batchLabel.length = 128 ∧ N.batchLabel.length = 128 ∧ t.batchLabel ≠ N.batchLabel) ∧
  (t.proofLabel.length = (N.proofLabel true).length ∧ t.proofLabel ≠ N.proofLabel true) ∧ ¬t.front <+: N.label true
theorem kinds_same {T : Papers} (none : T.onceDrawn = []) (a b) : drawnKinds a (movesOf T.model) = drawnKinds b (movesOf T.model) := map_congr_left fun k m => by
  obtain ⟨ms, x, y⟩ := mem_flatMap.1 (mem_eraseDups.1 m)
  exact absurd none (ne_nil_of_mem (mem_flatMap.2 ⟨_, mem_map.2 ⟨k, mem_eraseDups.2 (mem_flatMap.2 ⟨ms, .tail _ (mem_append_left _ x), y⟩), rfl⟩, .head _⟩))
theorem Plain.beside (p : t.Plain K) (a : t.apart N) (none : (K.papers N H A).onceDrawn = []) : (t.rooted K N H A L).beside (K.papers N H A) false (.replicate 11 0, [0]) := by
  obtain ⟨⟨a, b, c⟩, ⟨d, e⟩, f⟩ := of_decide_eq_true a
  have far {x y u v : List UInt8} (l : x.length = y.length) (n : x ≠ y) : ¬x ++ u <+: y ++ v ∧ ¬y ++ v <+: x ++ u :=
    ⟨fun ⟨_, k⟩ => n (append_inj_left (append_assoc .. ▸ k) l), fun ⟨_, k⟩ => n (append_inj_left (append_assoc .. ▸ k) l.symm).symm⟩
  refine decide_eq_true ⟨⟨rfl, ⟨nofun, ?_, by decide⟩, show (Ends.request _ _).Valid { question := 0, vocabulary := 3, rows := 1 } by decide +kernel⟩, ⟨a, decide_eq_true (by have := far (u := []) (v := []) (a.trans b.symm) c; rwa [append_nil, append_nil] at this)⟩,
    fun k => f ⟨_, k⟩, ⟨decide_eq_true (far d e), fun _ => decide_eq_true (append_nil (N.proofLabel true) ▸ far d e :)⟩, fun _ => ⟨p.unindexed, kinds_same none ..⟩⟩
  show 0 < ite ..; split <;> decide
/-- The form that a stamp asks. -/
theorem Plain.formedOnce (p : t.Plain K) (k : (K.kept N H).formedOnce) (named : N.indexLabel false ≠ []) : ((t.key K).kept (t.labels N) (picks H)).formedOnce := by
  have no : ¬(((t.key K).kept (t.labels N) (picks H)).half true).part.near.isSome := by show ¬t.root.near.isSome; simp [Program.near, p.index]
  refine decide_eq_true ⟨⟨decide_eq_true fun i _ (m : i ∈ t.batch.drawn.map _) => (by rw [p.data.2.2] at m; cases m), decide_eq_true ⟨fun a => (no (a true)).elim, Bool.forall_bool.2 ⟨fun a e => named ?_, (no · |>.elim)⟩⟩⟩, (of_decide_eq_true k).2.1, (no · |>.elim)⟩
  exact (if_pos (Option.isSome_map.symm.trans a)).symm.trans e
end Twinned
end Readable
