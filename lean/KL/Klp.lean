-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Klp.lean: the program klp, which checks plans. -/
import KL.Main
import KL.KlpTop
import KL.FreeSigns
import KL.KindText
namespace KL.Klp
open KL.Parse KL.Main KL.Klv

structure Written where
  maskParams : List Var
  maskBody : List Term
  tails : List Hope
  cues : List (ℕ × Cue)
structure Book where
  (slots size : ℕ)
  promised : List Props
  view : View
  pin : Claim × List Step
  plans : List Written
set_option linter.unusedVariables false in
text_of Block How
/-- The length of a folded message carries 2 ^ 32 for each coefficient that its answers skip. -/
instance : Text How := ⟨fun s => match word s with
    | .ok k s' => if k = Parse.keyOf "foldAt" then (do let (w, n, z) ← Text.get; pure (.foldAt w (n % 2 ^ 32) z (n / 2 ^ 32)) : P How) s' else How.text.get { s' with pos := s.pos }
    | .error e s' => .error e s',
  fun | .foldAt w n z k => "foldAt " ++ put (w, n + 2 ^ 32 * k, z) | how => How.text.put how⟩
set_option linter.unusedVariables false in
text_of Back Why KL.Act Cue Item Solve TailCert Piece Tail Hope
/-- An answer (0, f, n) says that f has n more points, (1, f, k) that its answers skip k columns. -/
instance : Text View := ⟨do let (a, b, c, d, e) ← Text.get; let b : List (ℕ × ℕ × ℕ) := b; let mark (n : ℕ) := b.filterMap fun (q : ℕ × ℕ × ℕ) => if q.1 = n then some q.2 else none; pure ⟨a, b.filter (1 < ·.1), c, d, e, mark 0, mark 1⟩, fun v => put (v.items, v.answers ++ v.more.map (0, ·) ++ v.skips.map (1, ·), v.solve, v.maskCheck, v.maskWhy)⟩
/-- A tail with one toss needs no word before it, and one with two may have the earlier last. -/
def tail (two : Bool) : P Hope := do
  let (Y, U, K, D, pieces) ← Text.get; let toss : P (List Toss) := do let x : Option ℕ ← Text.get; let q ← Text.get; pure (x.toList.map (·, q))
  let late ← toss; let (p, o, rows, base, cert) ← Text.get
  pure (.sums ⟨Y, U, K, D, pieces, p, o, rows, base, cert, (← (if two then toss else pure [])) ++ late⟩)
instance : Text Hope := ⟨fun s => let i := skip s.a s.pos; (if byte s.a i < 97 then tail false else if byte s.a i = 115 then word *> tail true
  else if byte s.a i = 116 then word *> .sums <$> Text.get else Hope.text.get : P Hope) s, Hope.text.put⟩
set_option linter.unusedVariables false in
text_of Written Book Fill
def Written.draft (W : Written) : Draft := { W with cues := W.cues.flatMap fun q => List.replicate q.1 (.act (.next false 0)) ++ [q.2] }
def stuck (now : ℕ) (has : Claim → Bool) : Claim → List Step → ℕ → String
  | c, [], _ => s!"all steps apply and give {lines c}"
  | c, x :: xs, n => match x.ask now has [] c with
    | some c' => stuck now has c' xs (n + 1)
    | none => s!"step {n} doesn't apply{if x.uses.all has then "" else ", its claim isn't held"}: {put x}\n  to {lines c}"
def lacks (b : Brain) (mine : Bool) (P : Props) : String := put (⟨P.claims.filter (!b.knows mine ·), P.debts.filter fun d => !b.holds mine ⟨[], [d]⟩⟩ : Props)
def reason (J : Job) (b : Brain) (a : KL.Act) : String := if !b.timely J a then s!"a tail isn't timely or held: {((J.tails.filterMap (·.tail)).filter fun t => match a with | .hope d => t.debt = d | _ => false).map (lacks b false ·.form)}" else
  match a with
  | .own id how => s!"taken {b.has id}, ok {how.ok b.x.now J.slots J.size}, reads without a bound {(how.reads.filter (!b.dep.contains ·)).eraseDups}"
  | .next .. => s!"the move {b.left.head?.map put}, made {(b.left.head?.bind (·.takes)).map fun q => b.made[q.1]?.map (·.shape)}"
  | .know mine (.prove c why) => s!"unknown {(ids c.terms).filter (!b.has ·)}; " ++ stuck b.x.now (b.knows mine) c (why.flatMap atoms) 0
  | .know mine (.infer r) => ((r.apply J.cfg.book b.facts).map fun q => s!"lacks {lacks b mine q.1}").getD "the rule's own conditions fail"
  | .know mine (.back r) => ((r.apply (b.made[·]?) b.facts).map fun q => s!"lacks {lacks b mine q.1}").getD "the rule's own conditions fail"
  | .know _ (.rule P ps) => s!"owed {J.owed.holds P}, no witness {(P.ids.filter fun i => !J.base.contains i ∧ b.made[reidBy ps i]? ≠ some (.witness i)).eraseDups}, own {P.ids.filter (· ∈ J.cfg.own)}"
  | .know mine (.swap c like) => s!"lacks {lacks b mine ⟨c :: like.map fun q => same q.2.1 q.1 q.2.2, []⟩}"
  | _ => ""
/-- Where a true claim lasts being followed. -/
def lost (b : Brain) : KL.Act → Option String
  | .next false a => b.left.head?.bind fun m => match m, b.rests a m with
    | _, some (_, old, used) => if old.any (b.knows true) ∧ !(old ++ used).all (b.knows true) then some s!"lacks {lacks b true ⟨old ++ used, []⟩}" else none
    | .claim d i _, none => if (b.claim d i).any (b.knows true) then some s!"the round doesn't fit {b.made[a]?.map put}" else none
    | _, _ => none
  | _ => none
def follow (J : Job) (last : ℕ) : List Cue → ℕ → ℕ → ℕ → Brain → IO Unit
  | [], _, _, _, b => IO.println (clipped s!"moves left {b.left.length}, checks not held {put (b.x.checks.filter fun c => !b.knows (!c.shared J.cfg) c)}")
  | c :: cs, n, moves, told, b => do
    let a := c.at b.claim
    if n = last then IO.println (clipped s!"NO before move {moves}: {clipped (put a)}"); IO.println (clipped (reason J b a)); return
    let l := if told < 5 then lost b a else none
    if let some s := l then IO.println (clipped s!"lost at move {moves}: {s}")
    let some b := b.step J a | return
    follow J last cs (n + 1) (moves + if a matches .next .. then 1 else 0) (told + l.toList.length) b
def view (cfg : Config) (ms : List Move) (x : Swift) (v : View) (first : List ℕ) : IO Unit := do
  let mut K := Found.of ⟨first ++ v.items.filterMap fun | .value id => some id | _ => none, v.items.flatMap (Item.parts (v.answers ++ queried ms))⟩
  for y in v.solve do
    let some K' := K.step cfg ms x y | do
      IO.println (clipped s!"NO at {put y}")
      if let .check c why .. := y then IO.println (clipped s!"unknown {(ids c.terms).filter (!K.whole.contains ·)}; {stuck x.now (· ∈ x.checks) c (why.flatMap atoms) 0}")
      return
    K := K'
  IO.println s!"not solved {((x.shown.toList.filter (!K.whole.contains ·)).mergeSort (· ≤ ·)).take 20}; points over the tail {put (v.items.filter fun | .rows f _ _ T => v.reach f T < v.points (queried ms) f | _ => false)}"
/-- One program alone, with a reason for a no. -/
def alone (S : Programs) (cfg : Config) (batch second : Bool) (h : Mind) (B : Book) (first : List ℕ) (pin : Option ℕ) : IO Unit := do
  for (W, d) in B.plans.zipIdx do
    let t ← IO.monoMsNow; let D := W.draft
    let J := Job.of cfg (((S.part batch).rules.getD d {}).add (B.promised.getD d {})) D.maskParams D.maskBody B.slots B.size D.tails
    IO.println s!"plan {d}: tails not sane {((D.tails.filterMap (·.tail)).filter (!·.sane)).map (·.Y)}, hopes {D.raw.hopes.length}, 2^-{bits (tailErr D.tails)}"
    match Brain.run J D.cues 0 (.of h) with
    | .error n => follow J n D.cues 0 0 0 (.of h)
    | .ok b =>
      IO.println s!"runs, {← since t}; complete {yes (b.complete J)}; held {b.all.claims.size}, followed {b.flow.length}"
      unless b.complete J do follow J D.cues.length D.cues 0 0 0 (.of h)
      if let some told := pin then IO.println (clipped s!"pins {B.pin.1.pins told}: {stuck b.x.now (· ∈ b.x.checks) B.pin.1 (B.pin.2.flatMap atoms) 0}")
      if second then continue
      let bad := B.view.items.filter fun i => (b.look.cover S batch i).all fun c => c.1 < c.2
      IO.println s!"hides {yes (b.look.covered S batch B.view)}; not covered {(bad.take 10).map fun i => (put i, b.look.cover S batch i)}; wrong answers {(B.view.answers.filter fun q => !b.look.hides S batch ⟨[], [q], [], ([], []), [], B.view.more, B.view.skips⟩).take 10}"
      if d > 0 then continue
      view cfg h.left b.x B.view (first ++ drawn h.left)
      if batch then IO.println s!"mask {yes (B.view.maskedBySteps cfg b.x.ends S.maskShape)}; shut {yes (Plans.shutAt S ⟨fun _ => [], fun _ => [], [], [], B.view, B.view, B.slots, B.size, 0, 0, 0⟩ 3 b.x)}; {← since t}"
def book (file : String) : IO Book := do IO.ofExcept ((Parse.read Book (← Shell.read (file ++ ".plans"))).mapError (s!"{file}.plans: " ++ ·))
def Book.scroll (B : Book) : Scroll := { B with drafts := B.plans.map (·.draft) }
/-- The second attempt takes the first one's mask, and its own names of the parameters follow from that. -/
def remask (a b : Draft) : Draft := if a.maskParams = b.maskParams ∧ a.maskBody = b.maskBody then b else
  let h := equal (leaf mask a.maskParams) a.maskBody; let c := equal (leaf mask b.maskParams) b.maskBody; let n := 2 ^ 60; let ps := a.maskParams.zip (b.maskParams.map var)
  let back (t u : Term) : List Rw := let others := (t.bound.filter (· ∉ u.bound)).zip (u.bound.filter (· ∉ t.bound))
    ((t.bound.reverse.map fun v => (others.lookup v).getD v).foldl (fun (q : Term × List Rw) v => let x := ((Rw.apply q.1 (.rename v.name)).getD []).headD q.1
    let bound := v :: x.bound.dropLast; ({ x with bound }, q.2 ++ [.rename v.name, .order bound x.fs])) (t.inst ps n, [])).2
  let why := .use h ps n ⟨-1, [], []⟩ :: (h.terms.zip c.terms).zipIdx.flatMap fun ((t, u), i) => (back t u ++ [Rw.order u.bound u.fs]).map (Step.rw 0) ++ [.collect 0 (h.terms.length - 1 - i)]
  { b with maskParams := a.maskParams, maskBody := a.maskBody, cues := b.cues.flatMap fun q => if q matches .act (.know true .seal) then [q, .act (.know true (.prove c why))] else [q] }
/-- The texts, plans and certificates of a system with a safeguard. It prints a digest of the plans, which are in no pin. -/
def whole (file : String) (opt : String → Option String) : IO (Scrolls × Run.Proofs) := do
  for k in ["once", "gonce", "link", "glink"] do if (opt k).isNone then throw (.userError s!"{k}= is needed")
  let named := (some file :: ["again", "once", "once2", "gonce", "gonce2", "link", "link2", "glink", "glink2"].map opt).map (·.elim "" (· ++ ".plans")) ++ [file ++ ".fill"]
  let sums ← named.mapM fun f : String => do if ← System.FilePath.pathExists f then (⟨#[1]⟩ ++ Hash.blake false ·) <$> Shell.read f else pure ⟨#[0]⟩
  IO.println s!"digest of the plans {hex (Quick.Run.L (Hash.blake false (sums.foldl (· ++ ·) .empty)))}"
  let tries (a : Option String) (b : String) : IO (Tries Scroll) := do pure ((← book (a.getD "")).scroll, ← (opt b).mapM fun f => (·.scroll) <$> book f)
  let once ← tries (opt "once") "once2"; let guard ← tries (opt "gonce") "gonce2"
  let link (k : String) (t : Tries Scroll) : IO (Tries Scroll) := do
    let f (B : Scroll) := { B with drafts := t.1.drafts.map fun _ => let D := B.drafts.headD {}; { D with cues := .act (.next false 0) :: D.cues } }
    let u ← tries (opt k) (k ++ "2"); pure (f u.1, u.2.map f)
  let batch ← tries file "again"
  pure (⟨once, guard, (batch.1, batch.2.map fun B => { B with drafts := batch.1.drafts.zipWith remask B.drafts }), ← link "link" once, ← link "glink" guard, (← side (List Fill) (file ++ ".fill")).getD []⟩,
    ← proofsOf file opt)
def fills (S : Pair) (H : PairPlans) (F : List Fill) : IO Unit := for (f, d) in F.zipIdx do
  IO.println s!"fill {d}: {yes (f.passes S H)}"
  unless f.passes S H do
    let J := Job.of S.config {} [] [] H.slots H.size []; let h := { PairPlans.begin S true with left := [] }
    match Brain.run J f.cues 0 (.of h) with
    | .error n => follow J n f.cues 0 0 0 (.of h)
    | .ok b => IO.println (clipped s!"shape {b.made[f.rows]?.bind (·.shape)}, reads {(Props.ids ⟨f.knows, []⟩).filter (· ∉ guardWts :: S.index.reads)}, lacks {lacks b false ⟨same f.rows guardWts [⟨S.bare.headD 0, 0⟩, ⟨S.bare.getD 1 0, 1⟩] :: (f.held S).map (.reid (reidBy [(guardWts, f.rows)])), []⟩}")
def options (args : List String) (k : String) : Option String := (args.map fun s => let l := s.splitOn "="; (l[0]!, l.getD 1 "")).lookup k
def planning (args : List String) : IO UInt32 := do
  let file :: more := args | IO.println "klp FILE [second] | klp FILE whole once= gonce= link= glink= [once2= gonce2= link2= glink2= again= proofs= parts]"; return 2
  if "whole" ∈ more then
    let (X, proofs) ← whole file (options more); let (T, _) ← texts file (options more); let t ← IO.monoMsNow; let S := T.pair
    IO.println s!"a copy serves {X.serves S} batches at {Scrolls.opens S} places each; the words have room for {X.spare S / Scrolls.reads S} links at {Scrolls.reads S}"
    IO.println s!"drops 2^-{bits X.tails.count}, tails {yes (T.kinds.tailed proofs X.certs)}, sizes {[false, true].map fun g => ((X.plans S).side S g).sane (S.side g)}, moves {S.widest}, hashes {S.sizes.start} {S.sizes.batch}"
    let H := X.plans S; let side (g : Bool) (D : Bool → Bool → ℕ → Draft) b s d := if b then PairPlans.idle else D g s d
    IO.println s!"masks alike {(List.range S.batch.rules.length).map fun d => (X.online false d).raw.sameMask (X.online true d).raw}, hopes of second attempts {(List.range S.batch.rules.length).map fun d => (X.online true d).raw.hopes.length}, places {S.begin.oracles.map (asked (S.online false))}, one-time places {[false, true].map fun g => asked ((S.side g).offline false).moves given}"
    for d in List.range S.batch.rules.length do let (a, b) := ((X.online false d).raw, (X.online true d).raw); unless a.sameMask b do IO.println (clipped s!"mask {d}: {put a.maskBody} by {(ids a.maskBody).map (put <| a.randoms.lookup ·)}, second {put b.maskBody} by {(ids b.maskBody).map (put <| b.randoms.lookup ·)}")
    fills S H X.fills
    IO.println s!"signs {yes (X.signed S)}: leaves {X.signs S}, shown to square to 1: {squared (S.online false)}"
    (← IO.getStdout).flush
    if "parts" ∈ more then
      IO.println s!"one-time {[false, true].map fun g => [false, true].map fun b => (H.side S g).fast (S.side g) X.certs b (side g X.once b) fun _ => true}, all plans {yes (H.swift S X.certs X.once X.online 3)}, links {yes (H.linked S (X.links S) X.certs X.renewed.once)}"
      for second in [false, true] do for d in List.range S.batch.rules.length do
        let D := X.online second d; let h := PairPlans.begin S second; let J := Job.of S.config (H.owed S.toPrograms true d) D.maskParams D.maskBody H.slots H.size D.tails; let c := H.pin second
        let .ok b := Brain.run J D.cues 0 (.of h) | do IO.println s!"batch {second} {d}: doesn't run"; if let .error n := Brain.run J D.cues 0 (.of h) then follow J n D.cues 0 0 0 (.of h)
        IO.println s!"batch {second} {d}: fresh tails {D.tails.all (·.fresh X.certs h.ids)}, complete {b.complete J}, mask free of the verdict {decide (S.told ∉ ids D.maskBody)}, pin {c.1.pins S.told} {reduces b.x.now (b.x.checks.filter (!·.shared S.config)) c.1 c.2}, hides {b.look.covered S.toPrograms true H.view}, seen {H.seen S b.x}, mask {H.view.maskedBySteps S.config b.x.ends S.maskShape}, shut {H.shutAt S.toPrograms 3 b.x}"
    let said ← IO.lazyPure fun _ => honest T X proofs && honestLinks T X && (X.core S).fills S X.fills
    IO.println s!"{yes said}, {← since t}"; return if said then 0 else 1
  let B ← book file; let second := "second" ∈ more
  if ← System.FilePath.pathExists (file ++ ".tie") then
    let (F, t) ← tie file
    let S : Programs := { F with once := F.part, longer := F.longer, batch := ⟨[], [], [], [], [], none, .shut⟩, offline := fun _ => t, link := fun _ => t, online := fun _ => [] }
    alone S (S.cfg false) false second (Plans.start S false false) B ([dom, givenZ] ++ (S.lent false).map (·.1) ++ F.part.book.base) none
  else
    let (T, safe) ← texts file fun _ => none; let S := T.pair; let h := if safe then PairPlans.begin S false else Plans.start S.toPrograms true false
    let F := (← side (List Fill) (file ++ ".fill")).getD []; let P : Plans := ⟨fun _ => [], fun _ => [], [], B.promised, B.view, B.view, B.slots, B.size, 0, 0, 0⟩; let H := PairPlans.filled S ⟨P, P, fun _ => B.pin⟩ F
    let t : Tries Scroll := (B.scroll, none); let X : Scrolls := ⟨t, t, t, t, t, F⟩
    IO.println s!"signs {if X.signed S then "traced" else "not traced"}: leaves {X.signs S}, signs {squared (S.online false)}"
    fills S H F; let B := { B with promised := H.promised }
    alone S.toPrograms (if safe then S.config else S.cfg true) true second h B (h.z.shown ++ ((queried h.left).filter (·.2.1 ∈ h.z.oracles)).map (·.1)) (if safe then some S.told else none)
  return 0
def main : List String → IO UInt32 := Shell.start planning
end KL.Klp
