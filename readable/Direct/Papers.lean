-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The text's key in the terms of KL: schedules without scripts, behind open doors. -/
import Top.Labels
import KL.Open
import KL.KlvKept
namespace Readable
open KL KL.Klv FlashProve VerifiableInference
/-- Leaves that the proof picks, with their shapes, behind all steps; and what tosses watch. -/
structure Hidden where
  last : List (ℕ × List ℕ) := []
  watch : Toss → List Fact := fun _ => []
def pickMoves (l : List (ℕ × List ℕ)) : List Move := l.map fun q => .ghost (.shaped q.1 q.2)
def Toss.move (t : Toss) (watch : List Fact) : Move := let r := t.risks.toList.sum
  .draw t.work (t.runs.toList.map (·.1)) t.made.toList (.charge r.num r.den :: watch)
def movesFrom (h : Hidden) : List Step → List Toss → List Move
  | [], _ | .draw :: _, [] => []
  | .draw :: l, t :: ts => t.move (h.watch t) :: movesFrom h l ts
  | .send id shape :: l, ts => .send id shape :: movesFrom h l ts
  | .commit id n rows _ :: l, ts => .commit id n rows :: movesFrom h l ts
  | .query id f M s i r :: l, ts => .query id f M ⟨s, 0⟩ ⟨i, 1⟩ ⟨r, 2⟩ :: movesFrom h l ts
  | .define id ps body :: l, ts => .define id ps body :: movesFrom h l ts
  | .ghost id (.such _ shape []) :: l, ts => .ghost (.shaped id shape) :: movesFrom h l ts
  | .ghost id g :: l, ts => .ghost (.is id g) :: movesFrom h l ts
namespace Program
variable (P : Program)
def moves (h : Hidden) : List Move := movesFrom h P.lines P.tosses ++ pickMoves h.last
def shapes : List (ℕ × List ℕ) := P.data.map fun q => (q.1, tops q.2.1)
def listed (files : ℕ → ByteArray) : Data := P.data.filterMap fun q => match q.2.2 with
  | .digit d low width => some (q.1, .digit (files d) low width) | .dense l => some (q.1, .dense l) | .pick l => some (q.1, .pick l) | _ => none
def lists : List (ℕ × Bool × Array ℕ) := P.data.filterMap fun q => match q.2.2 with | .first l => some (q.1, false, l) | .depth l => some (q.1, true, l) | _ => none
end Program
def Program.near (P : Program) : Option (ℕ × Code) := P.index.map fun q => ((indexSizes q.2).2, codeOf q.1 (indexSizes q.2).1 0)
/-- The leaf of a copy's rows, and the first of further hidden leaves. -/
abbrev copyRows : ℕ := 13
/-- What only proofs read of one program. -/
structure Aside where
  (laws : List Law := []) (rule : Props := {}) (door : Door := .shut)
namespace Committed
variable (C : Committed)
def program (linking : Bool) : Program := if linking then C.link else C.commit
/-- The copy's rows are fixed ahead of the toss of its points. -/
def hidden (linking : Bool) (more : Hidden) : Hidden := let z := (C.program linking).result.1; let rows := C.rows + C.spare; let at' (t : Toss) := t.made.any (·.1 = z)
  { more with watch t := if at' t then [.pinned copyRows copy z rows (C.code C.copySymbols), .outside copy z rows (C.code C.copySymbols)] else [] }
def tie (linking : Bool) (moves : List Move) : Tie := let r := (C.program linking).result; ⟨moves, copyRows, r.2, r.1⟩
def half (N : Labels) (guard : Bool) (a : Aside) (rules : List Props) (moves : Bool → List Move) : Half :=
  { code := C.code C.symbols, longer := C.code C.copySymbols, rows := C.rows + C.spare, tail := C.tails
    part := ⟨C.commit.shapes, [], [], a.laws, rules, C.commit.near, a.door⟩, data := C.commit.listed N.files
    ties := (C.tie false (moves false), none), links := some (C.tie true (moves true), none)
    frame := N.label guard, bound := N.proofLabel guard, indexFrame := if C.commit.index.isSome then N.indexLabel guard else [] }
end Committed
/-- Hidden leaves of the one-time programs (by secret, and whether a link) and of the batch. -/
structure Hiding where
  (once : Bool → Bool → Hidden := fun _ _ => {}) (batch : Hidden := {})
/-- All that only proofs read. far and granted are facts on what the fixed string makes. -/
structure Asides where
  (once : Bool → Aside) (batch : Aside) (certs : List Cert) (far granted : List Fact)
/-- What a key grants. -/
def keyFacts (x : ℕ × Code) : List Fact := [.outside indexErrors indexZ x.1 x.2, .isValue indexNought ⟨indexErrors, indexNought, indexZ, x.1, x.2⟩,
  nilFact indexNought (x.2.len - 1) (x.1 - 1), nilFact indexErrors (x.2.n - 1) (x.1 - 1)]
namespace Key
variable (K : Key) (N : Labels) (H : Hiding) (A : Asides)
def papersBy (half : Bool → Half) (a : Aside) (rules : List Props) (moves : List Move) (certs : List Cert) (index : Index) : Papers := let P := K.batch; let behind := K.terms.prompted.isSome
  { K with
    model := half false, guard := half true, classes := if P.index.isSome then 42 else 1, told := P.told, maskShape := tops P.mask, moves := (moves, none), certs, index
    part := ⟨P.near.elim [] (fun x => [(indexZ, [1]), (indexErrors, [x.2.n - 1, x.1 - 1]), (indexNought, [x.2.len - 1, x.1 - 1])]) ++ P.drawn.map (fun q => (q.1, q.2.2.shape)) ++ P.shapes,
      P.own.map fun x => (x.id, tops x.shape), [], a.laws, rules, none, a.door⟩
    data := P.listed N.files, cards := P.steps.filterMap fun | .commit _ _ _ rule => some rule | _ => none
    describe := N.batchLabel, states := N.states, indexFrame := N.batchIndexLabel
    spans := if behind then 0 else K.spans, lists := if behind then [(2 ^ 40, false, #[])] else P.lists }
/-- **Without moves.** -/
def thin : Papers := K.papersBy N (fun g => (K.side g).half N g (A.once g) [(A.once g).rule] fun _ => []) A.batch [A.batch.rule] [] A.certs
  { labels := K.strings, made := K.batch.drawn, far := A.far, granted := K.batch.near.elim [] keyFacts ++ A.granted, spare := K.safeguard.spare }
def onceSteps (g l : Bool) : List Move := ((K.side g).program l).moves ((K.side g).hidden l (H.once g l))
def onceGoal (g l : Bool) : Props := let S := (K.thin N A).pair.side g; Props.add ⟨[S.past copyRows, S.answered ((K.side g).tie l [])], []⟩ (if l then {} else (A.once g).rule)
def onceMoves (g l : Bool) : List Move := trusting (K.onceSteps H g l) (K.onceGoal N A g l) ((K.side g).program l).checks
def batchGoal : Props := let S := (K.thin N A).pair; Props.add ⟨[], [.good S.word 0 S.rows, .good S.other 0 S.guard.rows]⟩ A.batch.rule
def batchMoves : List Move := trusting (K.batch.moves H.batch) (K.batchGoal N A) K.batch.checks
/-- **The key's papers.** -/
def papers : Papers := let T := K.thin N A
  { T with model := K.weights.half N false (A.once false) [(A.once false).rule] (K.onceMoves N H A false), moves := (K.batchMoves N H A, none)
           guard := K.safeguard.half N true (A.once true) [(A.once true).rule] (K.onceMoves N H A true) }
/-- What a verifier reads of them. -/
def slim : Papers := K.papersBy N (fun g => (K.side g).half N g {} [] fun _ => []) {} [] [] [] { labels := K.strings, made := K.batch.drawn }
def ready : Ready := let S := (K.slim N).pair; let two (a : Ahead) := (a, a)
  let once g l := two (.read ((S.side g).cfg false) (K.onceSteps H g l) ((S.side g).start false).shown ((K.side g).program l).checks)
  ⟨once false, once true, two (.read S.config (K.batch.moves H.batch) S.begin.shown K.batch.checks)⟩
/-- **All that the executable verifier holds**, from the text alone. -/
def kept : Kept := keptOf (K.slim N) (K.ready N H)
theorem papers_thin : (K.papers N H A).thin = K.thin N A := rfl
theorem kept_eq : keptOf (K.papers N H A) (K.ready N H) = K.kept N H := rfl
end Key
end Readable
