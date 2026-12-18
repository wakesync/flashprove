-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Direct.ClassLaid
import Lots.SurveyJobs
import Lots.ClassWords
/- The tests on a class's layout, on closed terms. -/
namespace Readable.Menu
open Model List Wording
open KL.Spec (Nm)
open KL.Lots (pick)
/-- Named values in pieces of 128, and a tree of them by a number of the name, with their places. -/
structure Named (β : Type) where
  (pieces : List (List (String × β))) (tree : KL.Lots.Tree (ℕ × ℕ × String × β))
def tag (s : String) : ℕ := KL.Lots.code ⟨.weight, 0, s⟩
namespace Named
variable {β : Type} (D : Named β)
def get (s : String) : Option β := ((D.tree.last (·.1) (tag s) none).filter (·.2.2.1 = s)).map (·.2.2.2)
variable [DecidableEq β]
def Fine : Prop := D.pieces.all (·.all fun q => D.get q.1 = some q.2) = true ∧ D.tree.all (fun x => KL.Lots.entryAt D.pieces x.2.1 = some x.2.2) = true
variable {D} (h : D.Fine) {s : String} {v : β}
include h
theorem Fine.mem : (s, v) ∈ D.pieces.flatten ↔ D.get s = some v := by
  refine ⟨fun m => let ⟨l, a, b⟩ := mem_flatten.1 m; of_decide_eq_true (all_eq_true.1 (all_eq_true.1 h.1 l a) _ b), fun e => ?_⟩
  obtain ⟨x, a, rfl⟩ := Option.map_eq_some_iff.1 e; obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 a; cases of_decide_eq_true b
  obtain ⟨l, c, d⟩ := Option.bind_eq_some_iff.1 (of_decide_eq_true (KL.Lots.Tree.all_mem h.2 x (KL.Lots.Tree.last_mem a)))
  exact mem_flatten.2 ⟨l, mem_of_getElem? c, mem_of_getElem? d⟩
theorem Fine.lookup : D.pieces.flatten.lookup s = D.get s := by
  cases e : D.pieces.flatten.lookup s; swap
  · obtain ⟨_, _, a, -⟩ := lookup_eq_some_iff.1 e; exact (h.mem.1 (a ▸ mem_append_right _ (.head _))).symm
  cases k : D.get s; exacts [rfl, by simpa using lookup_eq_none_iff.1 e _ (h.mem.2 k)]
end Named
def started (p : Parameters) : Transcript := { p with choices := {} }
section
variable [Outline]
def tagged [Hybrid.Bounds] (i : ℕ) : R (List (ℕ × Shape)) := return (← declared i).map fun x =>
  (if x.rows.isEmpty then 0 else max ((i + lag (x.name.drop s!"layer{i}/".length).toString) / 2) 1, x)
def grouped (shapes : List (ℕ × Shape)) : Shapes := (range ((layers + 5) / 2)).map fun k =>
  (if k = 0 then "small" else s!"tree{k / 10}{k % 10}", (shapes.filter (·.1 = k)).map (·.2))
theorem oracles_eq [Hybrid.Bounds] : oracles = ((range layers).flatMapM tagged >>= fun shapes => return (← endOracles) ++ grouped shapes) := rfl
end
def Each {α : Type} (f : ℕ → R α) (r : Relation) (s : Transcript) : ℕ → List α → Prop
  | _, [] => True | i, x :: l => f i r s = .ok (x, r) s ∧ Each f r s (i + 1) l
theorem Each.all {α : Type} {f : ℕ → R (List α)} {r s} : ∀ {i l}, Each f r s i l → (range' i l.length).flatMapM f r s = .ok (l.flatten, r) s
  | _, [], _ => rfl
  | _, _ :: _, h => by rw [length_cons, range'_succ, flatMapM_cons]; simp only [bind, StateT.bind, EStateM.bind, h.1, h.2.all]; rfl
def clean : Relation := {}
def layWith (p : Parameters) (name : String) (tensors : List (Tiled × ℕ)) : Tree :=
  let budget := (((p.tiles.lookup s!"rows/{name}").getD []).toChunks 2).map fun x => (x[0]!, x[1]!)
  let areas := areasOf name (2 ^ 28 / p.cards / 512) tensors 0 (budget ++ [(0, 0)])
  { tensors, areas, rows := ceilDiv (areas.map (·.rows)).sum p.cards }
def laidFrom (share : ℕ) (trees : List (String × Tree)) : List Tree × Kept :=
  let first (name : String) := 8 * ((trees.filter (·.1 < name)).map (·.2.rows)).sum
  (trees.map fun (name, T) => { T with first := first name }, layTensors 0 (first "words") 8 (2 ^ 28 / 8) 512 [(share / 512, 512, 8)])
def setsWith (two : List String) (Y : Shapes) : List (String × Values) := (Y.flatMap (·.2)).flatMap fun w =>
  (setsOf w.name w.bits (w.name ∈ two)).zipWith (fun (least, most) mark => (w.name ++ mark, { least, most })) ["", "^"]
def Alike {α : Type} [DecidableEq α] (l m : List α) : Prop := l.length.beq m.length = true ∧ (l.zip m).all (fun q => q.1 = q.2) = true
theorem Alike.eq {α : Type} [DecidableEq α] {l m : List α} (h : Alike l m) : l = m :=
  forall₂_eq_eq_eq ▸ forall₂_iff_zip.2 ⟨Nat.eq_of_beq_eq_true h.1, fun k => of_decide_eq_true (all_eq_true.1 h.2 _ k)⟩
deriving instance DecidableEq for KL.Lots.Live, KL.Lots.Yard
/-- What the text computes. -/
structure Known where
  (share row : ℕ) (words : Named (ℕ × ℕ)) (forms : List Paged) (tiles : List (String × List ℕ)) (told : List (List (String × ℕ × ℕ)))
  (shapes : Shapes) (trees : List Tree) (two : List String) (sets : Named Values) (books : Named (Nm × List ℕ × Bool)) (inner : List (String × String))
  (setsIn : List (List (String × Values))) (ruled : List (List KL.Lots.Rule)) (channels : Axes) (bounds : Hybrid.Bounds) (layers : List (List (ℕ × Shape)))
namespace Known
variable (X : Known) (C : KL.Lots.Site) (seats : KL.Lots.Tree (ℕ × ℕ)) (filed : List (List (KL.Bridge.Entry × ℕ × KL.Even.Cuts)))
def p : Parameters := { batchParameters 8 0 with share := X.share, words := X.words.pieces.flatten, forms := X.forms, tiles := X.tiles }
def w : Wording := ⟨fun s => ((X.words.get s).getD default).1, X.share, X.row⟩
def named : List (String × Tree) := X.shapes.zipWith (fun o T => (o.1, { T with first := 0 })) X.trees
def cuts : List (List (List Tiled)) := X.shapes.map (·.2.zipIdx.map (tiled X.p).uncurry)
def parts : List (List (List Tiled)) := X.trees.map fun T => (T.tensors.map (·.1)).splitBy (·.part == ·.part)
def has (q : String × ℕ) : Bool := (X.words.get q.1).any (·.2 = q.2)
def listed (n : Nm) : Bool := ((seats.last (·.1) (KL.Lots.code n) none).bind (pick filed ·.2)).any (·.1.n = n)
def word (q : String × ℕ × ℕ) : Bool := X.w.room q.1 q.2.2 ∧ (q.1.startsWith "pages" → q.1 ∈ X.forms.map (·.name))
def form (x : Paged) : Bool := (x.name.startsWith "pages" ∧ X.has (x.name, x.pages * x.bits * 2)) ∧
  ∀ y ∈ x.members, ∀ m ∈ y.2.masks, stays X.share m.1 (y.2.bounds.getD m.2 0 - 1)
def reading (i : ℕ) (q : String × Reading) : Bool := let z := X.w.reads ⟨.weight, i, q.1⟩ q.2; (C.sees z.1 && listed seats filed z.1.n) && z.2.all X.has
def shape (T : Tree) (y : Shape × ℕ) : Bool := let x := y.1; let A := x.rows ++ x.columns; (X.books.get x.name).any fun q =>
  piecesFit X.sets.get T y.2 A (setsOf x.name x.bits (x.name ∈ X.two)) &&
    ((C.sees (X.w.sight T y.2 q.1 (groupsOf q.2 A)) && listed seats filed q.1) && X.w.shapeFits T y.2 A q.2.1)
def each : List (Tree × Shape × ℕ) := (X.shapes.zip X.trees).flatMap fun q => q.1.2.zipIdx.map (q.2, ·)
def survey : KL.Lots.Survey := { X.w.survey X.sets.get X.p X.trees X.inner with
  rules := X.ruled.flatten ++ X.inner.map (fun q => .within (X.w.at ("mask/" ++ q.1)) (X.w.at ("mask/" ++ q.2))) ++
    X.trees.flatMap fun T => T.areas.flatMap (placeRules X.sets.get T) }
variable (K : Class) [KL.Menu.Depth] (S : KL.Lots.Survey)
structure Computed : Prop where
  given : (K.cards = 8 ∧ K.share = X.share ∧ X.share ≤ 2 ^ 25) ∧ (K.given.words, K.given.forms, K.given.tiles) = (X.p.words, X.forms, X.tiles)
  kind : let H := K.host; H.ints ∧ H.super ∧ H.wide = (K.chunks == 0) ∧ H.kinds = [] ∧ H.blocks = 64 ∧ K.terms.vocabulary = 2 ^ 18 ∧ !K.terms.clamps
  shapes : let s := started X.p; let M := K.outline X.channels; (streamChannels s, @Hybrid.bounds M K.depth s, @endOracles M s) =
    (.ok X.channels s, .ok X.bounds s, .ok (X.shapes.take 2) s) ∧ K.host.layers = X.layers.length ∧
    X.shapes.take 2 ++ @grouped M X.layers.flatten = X.shapes ∧ Each (@tagged M X.bounds) clean s 0 X.layers
  trees : (Alike X.cuts.flatten X.parts.flatten ∧ Alike (X.cuts.map length) (X.parts.map length)) ∧
    Alike (X.shapes.zipWith (fun q l => (q.1, layWith X.p q.1 l.flatten.zipIdx)) X.parts) X.named
  laid : let y := laidFrom X.share X.named; y.1 = X.trees ∧ y.2.first = X.row ∧ y.2.tensors[0]!.part = 0 ∧ y.2.tensors[0]!.first = 0 ∧ X.share ≤ y.2.parts[0]!.2
  lists : doubled X.trees = X.two ∧ (Alike (X.shapes.map (setsWith X.two [·])) X.setsIn ∧ X.setsIn.flatten = X.sets.pieces.flatten) ∧
    bookings K.host.layers = X.books.pieces.flatten ∧ K.inner = X.inner
  (told : tested X.p = X.told.flatten ∧ Alike (X.told.map (·.flatMap X.w.wordRules)) X.ruled) (fine : X.words.Fine ∧ X.sets.Fine ∧ X.books.Fine)
structure Tested : Prop where
  (words : X.words.pieces.all (·.all X.word) = true) (forms : X.forms.all X.form = true) (areas : X.trees.all (fun T => T.areas.all (X.w.areaFits T)) = true)
  inner : X.inner.all (fun q => X.w.room ("mask/" ++ q.1) 1 && X.w.room ("mask/" ++ q.2) 1) = true
  model : modelReadings.all (X.reading C seats filed 0) = true
  layers : (range KL.Menu.layers).all (fun i => (layerReadings s!"layer{i}").all (X.reading C seats filed (i + 1))) = true
  weights : X.each.all (fun q => X.shape C seats filed q.1 q.2) = true
  survey : let Z := X.survey; Z.row = S.row ∧ Z.masks = S.masks ∧ Alike Z.yards S.yards ∧ Z.books = S.books ∧ Z.rules = S.rules
variable {X C seats filed K S}
section
variable (c : X.Computed K)
include c
theorem Computed.given' : K.given = X.p := by
  obtain ⟨a, b⟩ := Prod.mk.inj c.given.2; obtain ⟨b, d⟩ := Prod.mk.inj b
  rw [p, ← c.given.1.2.1, ← b, ← d, ← show _ = X.words.pieces.flatten from a]; rfl
theorem Computed.shaped : K.shapes = .ok X.shapes := by
  obtain ⟨a, n, b, d⟩ := c.shapes; obtain ⟨a, e⟩ := Prod.mk.inj a; obtain ⟨e, f⟩ := Prod.mk.inj e; replace d := d.all; rw [← range_eq_range', ← n] at d
  have : @oracles (K.outline X.channels) X.bounds clean (started X.p) = .ok (X.shapes, clean) (started X.p) := by
    rw [← b, @oracles_eq (K.outline X.channels) X.bounds]
    simp only [show @Outline.layers (K.outline X.channels) = K.host.layers from rfl, d, bind, StateT.bind, EStateM.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, f]; rfl
  rw [Class.shapes, c.given.1.1, ← Class.given, c.given', show K.bounds.run _ = .ok (X.channels, X.bounds, X.shapes) (started X.p) by
    show K.bounds (started X.p) = _
    simp only [Class.bounds, bind, EStateM.bind, require, decide_eq_true c.kind, if_true, pure, EStateM.pure, a, e, StateT.run', Functor.map, EStateM.map, show @oracles (K.outline X.channels) X.bounds {} _ = _ from this]]
  rfl
theorem Computed.laid' : (K.laid X.shapes).2 = laidFrom X.share X.named := by rw [Class.laid, c.given.1.1, ← Class.given, c.given', ← c.trees.2.eq,
    ← eq_iff_flatten_eq.2 ⟨c.trees.1.1.eq, c.trees.1.2.eq⟩, cuts, zipWith_map_right, zipWith_self]; rfl
theorem Computed.framed : (K.laid X.shapes).1 = @frameOf (K.outline allChannels) (2 ^ 32) (2 ^ 28) ((laidFrom X.share X.named).2 :: X.trees.map (·.kept)) := by
  rw [← c.laid.1, ← c.laid']; rfl
end
/-- **The layout is the text's.** -/
theorem sited (c : X.Computed K) (t : X.Tested C seats filed S) {more} (f : KL.Lots.Filed prime C S filed.flatten more) (l : KL.Lots.Lined C S filed.flatten) :
    K.Sited X.shapes (filed.flatten.map (·.1) ++ more) := by
  have given := c.given'; have laid := c.laid'
  obtain ⟨⟨⟨-, sh, le⟩, -⟩, -, -, -, ⟨l1, l2, l3⟩, ⟨two, sets, books, inner⟩, told, fw, fs, fb⟩ := c
  have w : K.wording X.shapes = X.w := by rw [Class.wording, given, laid, l2, sh]; exact congrArg (Wording.mk · _ _) (funext fun _ => congrArg (fun o => (o.getD default).1) fw.lookup)
  have s : K.sets X.shapes = X.sets.get := funext fun _ => by rw [Class.sets, laid, l1, ← fs.lookup, ← sets.2, ← sets.1.eq, ← two, ← flatMap_def]; simp [setsBy, setsWith, flatMap_assoc]
  have v : K.survey X.shapes = S := by
    obtain ⟨a, b, c, d, e⟩ := t.survey; refine .trans ?_ (congr (congr (congr (congrArg₂ KL.Lots.Survey.mk a b) c.eq) d) e : X.survey = S)
    rw [Class.survey, w, s, given, laid, l1, inner, survey, ← told.2.eq, Wording.survey, told.1, ← flatMap_def, ← flatMap_id', flatMap_assoc]
  have has {q} (h : X.has q) : (q.1, X.w.first q.1, q.2) ∈ X.p.words := by
    obtain ⟨x, a, b⟩ := (Option.any_eq_true ..).1 h; exact fw.mem.2 (by simp [Known.w, a, ← of_decide_eq_true b])
  have listed {n} (h : listed seats filed n) : ∃ q ∈ filed.flatten, q.1.n = n := by
    obtain ⟨x, a, b⟩ := (Option.any_eq_true ..).1 h; obtain ⟨_, -, a⟩ := Option.bind_eq_some_iff.1 a; exact ⟨x, KL.Lots.picked a, of_decide_eq_true b⟩
  have read {i q} (h : X.reading C seats filed i q) : let z := X.w.reads ⟨.weight, i, q.1⟩ q.2
      (C.sees z.1 ∧ ∃ q ∈ filed.flatten, q.1.n = z.1.n) ∧ ∀ q ∈ z.2, (q.1, X.w.first q.1, q.2) ∈ X.p.words := by
    simp only [reading, Bool.and_eq_true, all_eq_true] at h; exact ⟨⟨h.1.1, listed h.1.2⟩, fun q m => has (h.2 q m)⟩
  refine ⟨C, _, more, rfl, ?_, by rwa [laid, sh], v ▸ f, v ▸ l, ?_, fun T j x ⟨i, o, a, b, c⟩ => ?_⟩ <;> rw [w]
  · rw [given, laid, l1, inner]
    refine ⟨⟨rfl, rfl, le⟩, funext fun _ => congrArg (fun o => (o.getD default).1) fw.lookup.symm, fun q m => ⟨fw.lookup.trans (fw.mem.1 m), ?_⟩,
      fun q m => Bool.and_eq_true_iff.1 (all_eq_true.1 t.inner q m), fun T m => all_eq_true.1 (all_eq_true.1 t.areas T m),
      fun x m => decide_eq_true ((of_decide_eq_true (all_eq_true.1 t.forms x m)).imp_left (.imp_right has))⟩
    obtain ⟨y, a, b⟩ := mem_flatten.1 m; exact of_decide_eq_true (all_eq_true.1 (all_eq_true.1 t.words y a) q b)
  · rw [given]; exact forall_mem_append.2 ⟨forall_mem_map.2 fun q m => read (all_eq_true.1 t.model q m),
      forall_mem_flatMap.2 fun i m => forall_mem_map.2 fun q k => read (all_eq_true.1 (all_eq_true.1 t.layers i m) q k)⟩
  rw [laid, l1] at b
  have := all_eq_true.1 t.weights (T, x, j) (mem_flatMap.2 ⟨(o, T), mem_of_getElem? (getElem?_zip_eq_some.2 ⟨a, b⟩), mem_map_of_mem (mem_zipIdx_iff_getElem?.2 c)⟩)
  simp only [shape, Option.any_eq_true, Bool.and_eq_true] at this; obtain ⟨q, g, h, ⟨u, z⟩, k⟩ := this
  rw [s, Class.setsFor, laid, l1, two, books]
  exact ⟨⟨h, mem_map_of_mem (f := (·.1)) (fb.mem.2 g)⟩, fun n cut m => by cases g.symm.trans (fb.mem.1 m); exact ⟨⟨u, listed z⟩, k⟩⟩
end Known
end Readable.Menu
namespace Consts
open Lean Readable Readable.Menu Ascii
local instance : ToExpr KL.Spec.Nm := ⟨fun n => mkApp3 (mkConst ``KL.Spec.Nm.mk) (toExpr n.kind) (toExpr n.layer) (toExpr n.key), mkConst ``KL.Spec.Nm⟩
deriving instance ToExpr for Stride
deriving instance ToExpr for Readable.Mask
deriving instance ToExpr for Readable.Axis
deriving instance ToExpr for Model.Shape
deriving instance ToExpr for Chunks
deriving instance ToExpr for Paged
deriving instance ToExpr for Readable.Tiled
deriving instance ToExpr for Area
deriving instance ToExpr for Readable.Tree
deriving instance ToExpr for Readable.Values
deriving instance ToExpr for Hybrid.Bounds
def listed {α : Type} [ToExpr α] (n : Lean.Name) (l : List α) : CoreM Expr := do
  define n (toTypeExpr (List α)) (listOf (toTypeExpr α) (← l.zipIdx.mapM fun (x, i) => do let m := n.appendAfter s!"_{i}"; quoted m x; pure (mkConst m))); pure (mkConst n)
def namedBy {β : Type} [ToExpr β] (n : Lean.Name) (l : List (String × β)) : CoreM (Named β × Expr) := do
  let a := (l.mapIdx fun i q => (tag q.1, i, q)).toArray.qsort (·.1 < ·.1); quotedTree (n.appendAfter "Tree") 200 a
  pure (⟨l.toChunks 128, planted a⟩, mkApp3 (mkConst ``Named.mk) (toTypeExpr β) (← listed n (l.toChunks 128)) (mkConst (n.appendAfter "Tree")))
/-- Defines known and survey. -/
def knownData (n : Lean.Name) (D : KL.Menu.Depth) (folder : System.FilePath) : CoreM Unit := do
  let K := onceOf D ⟨← wordLines folder⟩; let p := K.given
  let .ok (channels, B, Y) _ := K.bounds (started p) | throwError "shapes"
  let .ok (layers, _) _ := (List.range K.host.layers).mapM (@tagged (K.outline channels) B) clean (started p) | throwError "layers"
  let (trees, kept) := laidFrom p.share (Y.map fun (name, weights) => (name, layTree p name weights)); let two := doubled trees
  let k := n.str "Known"; let (words, a) ← namedBy (k.str "words") p.words; let (sets, b) ← namedBy (k.str "sets") (setsWith two Y)
  let (books, c) ← namedBy (k.str "books") (bookings K.host.layers); let told := (tested p).toChunks 256
  let X : Known := ⟨p.share, kept.first, words, p.forms, p.tiles, told, Y, trees, two, sets, books, K.inner, Y.map (setsWith two [·]), [], channels, B, layers⟩
  let X := { X with ruled := told.map (List.flatMap X.w.wordRules) }
  define (n.str "known") (mkConst ``Known) (mkAppN (mkConst ``Known.mk) #[toExpr X.share, toExpr X.row, a, ← listed (k.str "forms") X.forms, toExpr X.tiles,
    ← listed (k.str "told") told, ← listed (k.str "shapes") Y, ← listed (k.str "trees") trees, toExpr two, b, c, toExpr X.inner,
    ← listed (k.str "setsIn") X.setsIn, ← listed (k.str "ruled") X.ruled, toExpr channels, toExpr B, ← listed (k.str "layers") layers])
  surveyData n X.survey (folder / "places.txt") p.share
end Consts
