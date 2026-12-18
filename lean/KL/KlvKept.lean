-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlvKept.lean: what proofs need of the texts, kept after one check of them. -/
import KL.CardsThinPacked
import KL.PathsForm
namespace KL.Klv
open KL.File KL.Hash KL.Act HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat

/-- The steps that are left. -/
def left : Acts → Ops
  | .reject => .reject
  | .check bs => .check (bs.map (⟨[], ·.terms⟩))
  | .draw now counts _ made rest => .draw now counts made (left rest)
  | .send id shape _ rest => .send id shape (left rest)
  | .commit id n rows rest => .commit id n rows (left rest)
  | .query id f M t n r rest => .query id f M t n r (left rest)
  | .define id params b rest => .define id params b.terms (left rest)
  | .ghost id g _ rest => .ghost id g (left rest)
  | .routine id R rest => .routine id R (left rest)
  | .drop _ _ rest => left rest
  | .row id j xs rest => .define id [j] (Word.spell j xs 0) (left rest)
theorem trim_left (keep ops) : trim keep (left (trim keep ops).1) = trim keep ops := by
  induction ops with
  | reject => rfl
  | check cs => simp [trim, left, bodies, body, Function.comp_def]
  | define id ps ts rest ih =>
    simp only [trim]; split <;> rename_i h; swap; exact ih
    cases w : Word.asRow ps ts
    · simp only [Option.elim, left, trim, ih, h, if_true, show (body ts).terms = ts from rfl, w]
    · obtain ⟨rfl, rfl, -⟩ := Word.asRow_ok w; simp only [Option.elim, left, trim, ih, h, if_true, w]
  | ghost id g rest ih | routine id g rest ih => simp only [trim]; split <;> rename_i h; exacts [by simp only [left, trim, ih, h, if_true], ih]
  | _ => rename_i ih; simp only [trim, left]; rw [ih]; try simp only [List.filter_filter, Bool.and_self]
def slim (p : KL.Part) : KL.Part := { p with tables := [], laws := [], rules := [], door := .shut }
def Half.slim (h : Half) : Half := { h.light with part := Klv.slim h.part, root := none }
def Papers.slim (T : Papers) : Papers := { T with model := T.model.slim, guard := T.guard.slim, part := Klv.slim T.part, moves := ([], none), certs := [], index := { labels := T.index.labels, made := T.index.made } }
def cut (keep : Need) (checks : List Claim) (A : Ahead) : Ahead := ⟨left (trim keep A.ops).1, A.works, checks, A.worst, A.total⟩
def Half.ends (h : Half) (l b : Bool) : List ℕ := let t := (h.tries l).at b; [t.z, t.ans]
def Half.need (h : Half) (l b : Bool) : Need := Need.add {} (h.ends l b) []
/-- A one-time program with a public index keeps all its steps until it is sealed. -/
def Half.cut (h : Half) (l : Bool) (A : Ahead × Ahead) : Ahead × Ahead :=
  let f (b) := let B := Klv.cut (h.need l b) [] (pick A b); { B with ops := if h.part.near.isSome ∧ l = false then (pick A b).ops else B.ops }; (f false, f true)
/-- The root of its index, under a seal. -/
def Half.roots (h : Half) : List (ℕ × TreeShape × Bytes) := h.root.toList.map fun q => (indexWord, indexShape q.1 q.2.1, q.2.2)
structure Kept where
  papers : Papers
  (model link guard guardLink batch : Ahead × Ahead)
/-- A batch with a public index keeps all its steps until it is sealed. -/
def keptOf (T : Papers) (R : Ready) : Kept :=
  let f (A : Ahead) := let mine := A.checks.filter (!·.shared ((T.programs T.model).cfg true))
    let B := cut (Need.all {} (bodies mine)) mine A; { B with ops := if (T.part.data.lookup 16777216).isSome then A.ops else B.ops }
  ⟨T.slim, T.model.cut false (R.model false), T.model.cut true (R.model true), T.guard.cut false (R.guard false), T.guard.cut true (R.guard true), f R.batch.1, f R.batch.2⟩
def Kept.ready (k : Kept) : Ready := ⟨fun l => if l then k.link else k.model, fun l => if l then k.guardLink else k.guard, k.batch⟩
deriving instance DecidableEq for Rw, Step, Joined, Guest, Starred, Cross, Exact, Unfold, Third, Rule, Move, Cert, KL.Ahead, KL.Part, KL.Tie, Klv.Half, Run.MatKind, Klv.Papers, Klv.Kept

variable (k : Kept) (log : Bool) (c c' : Commitment) (f : Shared)
/-- What the one-time proofs and links give. -/
def Kept.heads (log : Bool) (c c' : Commitment) (f : Shared) (later : Option ByteArray × Option ByteArray) (k : Kept) (plain : Bool) : Option (Link ℕ × Link ℕ) := let T := k.papers
  let one (guard : Bool) (h : Half) (label : String) (A B : Ahead × Ahead) (c : Commitment) (w : ByteArray) (l : Option ByteArray) (n : ByteArray) := let I := if guard then T.index else {}
    if plain then File.link (blake true) (Hash.drawn true) (h.committed guard) (once T log I h A) c w n h.roots
    else File.linked (blake true) (Hash.drawn true) (h.committed guard) label (once T log I h A) (tied T log I h true B) c w l n h.roots
  (told "one-time proof" (one false T.model "link" k.model k.link c f.weights later.1 f.names)).bind fun x =>
    (told "the safeguard's" (one true T.guard "link2" k.guard k.guardLink c' f.guardWeights later.2 f.guardNames)).map (x, ·)
/-- **The programs on what is kept**: plain, with links, and with a layout. -/
def Kept.run [SlotsRead] (layout : Option ByteArray) (later : Option (Option ByteArray × Option ByteArray)) (all : List Client) (evidence : List ByteArray) : List Bool × Option (List (ℕ × ℕ)) :=
  let S := match layout with | none => { k.papers with spans := 1, room := #[] } | some b => k.papers.under b
  let found := if layout.all (k.papers.Fits ·) then (k.heads log c c' f (later.getD (none, none)) later.isNone).bind fun q =>
    told "batch" <| File.batch (blake true) (Hash.drawn true) S.describe q.1 q.2 (online S true log k.batch) f.batch else none
  (clients S true found all, readingsBy S found evidence)
theorem Kept.heads_plain (bare : k.papers.model.roots = [] ∧ k.papers.guard.roots = []) (d data spans room later) : let S := { k.papers with describe := d, data, spans, room }
    ((k.heads log c c' f (Option.getD later (none, none)) later.isNone).bind fun q => told "batch" <| File.batch (blake true) (Hash.drawn true) d q.1 q.2 (online S true log k.batch) f.batch) =
      match later with | none => checked S true log true k.ready c c' f | some l => checkedLinked S log true k.ready c c' f l := by
  cases later <;> simp only [Kept.heads, bare, checked, checkedLinked, told_eq, Option.isNone, if_true, if_false, Bool.false_eq_true, Option.bind_assoc, Option.bind_map, Function.comp_def, Option.getD] <;> rfl
variable {T S S' : Papers} {R : Ready}
theorem Half.cut_trim (h : Half) (l A b) : trim (h.need l b) (pick (h.cut l A) b).ops = trim (h.need l b) (pick A b).ops ∧ (pick (h.cut l A) b).works = (pick A b).works := by
  cases b <;> simp only [Half.cut, Klv.cut, pick, if_true, Bool.false_eq_true, if_false, and_true] <;> split <;> simp only [trim_left]
theorem tied_cut (e : S'.kinds = S.kinds) (I : Index) (h : Half) (l A) : tied S' log { labels := I.labels, made := I.made } h.slim l (h.cut l A) = tied S log I h.light l A := by
  funext o
  have k := h.cut_trim l A (Iop.isSecond o)
  obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> unfold tied <;> revert k <;> cases Iop.isSecond o <;> cases l <;> rw [e] <;> intro k <;>
    exact congrArg _ (funext fun _ => congrArg₂ (fun a w => rounds _ _ (List.toArray w) _ _ (Prod.fst a) (Half.pointed _ (start _ I (Prod.snd a) _ _ _ _ _)) 0 0) k.1 k.2)
theorem once_cut (e : S'.kinds = S.kinds) (I : Index) (h : Half) (A) : once S' log { labels := I.labels, made := I.made } h.slim (h.cut false A) = once S log I h.light A := by funext o; rw [once, once, tied_cut log e]
theorem online_cut (d data n room) : online { T.slim with describe := d, data, spans := n, room } true log (keptOf T R).batch = online { T.thin with describe := d, data, spans := n, room } true log R.batch := by
  funext o i i'
  unfold online; cases Iop.isSecond o <;> simp only [keptOf, cut, pick, if_true, Bool.false_eq_true, if_false] <;> split
  all_goals
    erw [List.filter_eq_self.2 fun _ h => (List.mem_filter.1 h).2]
    first | rfl | exact congrArg (fun a => rounds _ _ _ _ _ (Prod.fst a) (.set (.set (start _ T.index (Prod.snd a) T.part _ _ _ _) _ _) _ _) 0 0) (trim_left ..)
theorem checked_cut (d data n room) : let S' := { T.slim with describe := d, data, spans := n, room }; let S := { T.thin with describe := d, data, spans := n, room }
    checked S' true log true (keptOf T R).ready c c' f = checked S true log true R c c' f ∧ checkedLinked S' log true (keptOf T R).ready c c' f = checkedLinked S log true R c c' f := by
  intro S' S
  have a := once_cut log (S' := S') (S := S) rfl
  have b := tied_cut log (S' := S') (S := S) rfl
  have o : online S' true log (keptOf T R).ready.batch = online S true log R.batch := online_cut log d data n room
  have a1 : once S' log {} S'.model ((keptOf T R).ready.model false) = once S log {} S.model (R.model false) := a {} ..
  have a2 : once S' log S'.index S'.guard ((keptOf T R).ready.guard false) = once S log S.index S.guard (R.guard false) := a ..
  have b1 : tied S' log {} S'.model true ((keptOf T R).ready.model true) = tied S log {} S.model true (R.model true) := b {} ..
  have b2 : tied S' log S'.index S'.guard true ((keptOf T R).ready.guard true) = tied S log S.index S.guard true (R.guard true) := b ..
  refine ⟨?_, funext fun _ => ?_⟩ <;> simp only [checked, checkedLinked, o, a1, a2, b1, b2] <;> rfl
/-- **On what is kept, the programs answer as on the texts.** -/
theorem kept_eq [SlotsRead] (later all evidence) : let o (_ : Unit) := some R
    (keptOf T R).run log c c' f none none all evidence = plainOn T o log c c' f all evidence ∧ (keptOf T R).run log c c' f none (some later) all evidence = linkedOn T o log c c' f later all evidence ∧
    ∀ b, (keptOf T R).run log c c' f (some b) (some later) all evidence = packedOn T o log c c' b f later all evidence := by
  have k := (keptOf T R).heads_plain log c c' f ⟨rfl, rfl⟩
  simp only [plainOn, linkedOn, packedOn, Option.bind_some, Kept.run, Option.elim, Option.all, if_true]
  refine ⟨congrArg (fun x => (clients _ true x all, readingsBy _ x evidence)) ((k _ _ _ _ none).trans (checked_cut log c c' f ..).1),
    congrArg (fun x => (clients _ true x all, readingsBy _ x evidence)) ((k _ _ _ _ (some later)).trans (congrFun (checked_cut log c c' f ..).2 _)),
    fun b => congrArg (fun x => (clients _ true x all, readingsBy _ x evidence)) (if_congr decide_eq_true_iff ((k _ _ _ _ (some later)).trans (congrFun (checked_cut log c c' f ..).2 _)) rfl)⟩

variable (write : Kept → ByteArray) (read : ByteArray → Option Kept) (laid : Bridge.Setup) (once batch : List Bridge.Named)
/-- The file is given out only if the checks ahead pass and it reads back as what was kept. -/
def keepOn (T : Papers) (o : Option Ready) : Option ByteArray := o.bind fun R => let k := keptOf T R; let a := write k; if read a = some k then some a else none
/-- Those of KL/CardsThin or KL/CardsThinPacked. -/
def keepThin (T : Papers) (proofs : Run.Proofs) : Option ByteArray := let thin := T.thin
  keepOn write read thin (if T.lists = [] then Cards.Thin.ahead T proofs laid once batch () else Cards.Thin.Packed.ahead T proofs laid once batch ())
/-- The program on a file whose digest the verifier holds. A layout comes just if the texts read one. -/
def onKept [SlotsRead] (digest a : ByteArray) (layout : Option ByteArray) (later : Option ByteArray × Option ByteArray) (all : List Client) (evidence : List ByteArray) : List Bool × Option (List (ℕ × ℕ)) :=
  match (if L (blake false a) = L digest then read a else none).filter (·.papers.lists.isEmpty = layout.isNone) with
  | some k => k.run log c c' f layout (if layout = none ∧ later = (none, none) then none else some later) all evidence
  | none => (all.map fun _ => false, none)
theorem keptOf_thin : keptOf T.thin R = keptOf T R := by
  have (h : Half) : h.light.slim = h.slim ∧ h.light.cut = h.cut := by obtain ⟨_, _, _, _, _, ⟨_, _ | _⟩, _, _ | ⟨_, _ | _⟩⟩ := h <;> exact ⟨rfl, funext fun l => by cases l <;> rfl⟩
  simp only [keptOf, Papers.slim, Papers.thin, this]; rfl
theorem onKept_on [SlotsRead] {o : Unit → Option Ready} {a} (h : keepOn write read T.thin (o ()) = some a) (later all evidence) :
    (T.lists = [] → onKept log c c' f read (blake false a) a none (none, none) all evidence = plainOn T o log c c' f all evidence ∧
      (later ≠ (none, none) → onKept log c c' f read (blake false a) a none later all evidence = linkedOn T o log c c' f later all evidence)) ∧
    (T.lists ≠ [] → ∀ b, onKept log c c' f read (blake false a) a (some b) later all evidence = packedOn T o log c c' b f later all evidence) ∧
    ∀ a' layout, L (blake false a') ≠ L (blake false a) → onKept log c c' f read (blake false a) a' layout later all evidence = (all.map fun _ => false, none) := by
  simp only [keepOn, Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨R, h, r, rfl⟩ := h
  obtain rfl : o = fun _ => some R := funext fun _ => h
  have l : (keptOf T R).papers.lists = T.lists := rfl
  exact ⟨fun e => ⟨Eq.trans (by simp [onKept, r, l, e, Option.filter]) (kept_eq log c c' f later ..).1, fun g => Eq.trans (by simp [onKept, r, l, e, g, Option.filter]) (kept_eq log c c' f later ..).2.1⟩,
    fun e b => Eq.trans (by simp [onKept, r, l, e, Option.filter]) ((kept_eq log c c' f later ..).2.2 b), fun _ _ e => by simp [onKept, e]⟩
theorem onKept_thin [SlotsRead] {a proofs} (h : keepThin write read laid once batch T proofs = some a) (later all evidence) :
    (T.lists = [] → onKept log c c' f read (blake false a) a none (none, none) all evidence = Cards.Thin.verifier T proofs laid once batch log c c' f all evidence ∧
      (later ≠ (none, none) → onKept log c c' f read (blake false a) a none later all evidence = Cards.Thin.Linked.verifier T proofs laid once batch log c c' f later all evidence)) ∧
    (T.lists ≠ [] → ∀ b, onKept log c c' f read (blake false a) a (some b) later all evidence = Cards.Thin.Packed.verifier T proofs laid once batch log c c' b f later all evidence) ∧
    ∀ a' layout, L (blake false a') ≠ L (blake false a) → onKept log c c' f read (blake false a) a' layout later all evidence = (all.map fun _ => false, none) := by
  refine ⟨fun e => ?_, fun e b => ?_, (onKept_on log c c' f write read (o := fun _ => _) h ..).2.2⟩
  · exact (onKept_on log c c' f write read (by rwa [keepThin, if_pos e] at h) ..).1 e
  · exact (onKept_on log c c' f write read (by rwa [keepThin, if_neg e] at h) ..).2.1 e b
end KL.Klv
