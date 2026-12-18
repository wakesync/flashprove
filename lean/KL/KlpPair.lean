-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlpPair.lean: the program klq: the check of KL/CardsThinHide, or for a spec= of card 14 KL/CardsToldHide; with veil=, also that of KL/CardsVeil; for the menu, that of KL/CardsMenu. -/
import KL.Main
import KL.KlpTop
import KL.TopHide
import KL.FreeSigns
import KL.Klp
import KL.JudgeTotal
import KL.CardsMenu
import KL.QuietTest
namespace KL.Klp
open KL.Main
/-- PairPlans.swift, with another order of work. -/
def swiftBy (every : ℕ → (Bool → ℕ → Bool) → Bool) (S : Pair) (H : PairPlans) (certs : List TailCert) (once : Bool → Bool → ℕ → Draft) (D : Bool → ℕ → Draft) (k : ℕ) : Bool :=
  abreast (fun _ => ∀ g, (H.side S g).swift (S.side g) certs (fun b s d => if b then PairPlans.idle else once g s d) fun _ => true) fun _ => (S.once.rules.length = S.batch.rules.length ∧
    (∀ f ∈ S.begin.oracles, asked (S.online false) f ≤ H.opens) ∧ S.verdicts ≤ 2 ^ 127 ∧ S.told ∈ S.batch.own.map (·.1)) ∧
  every S.batch.rules.length fun second d => (D second d).check S.config (D false d) second certs (H.owed S.toPrograms true d) H.slots H.size (PairPlans.begin S second) fun b =>
    let z := b.x.ends; let c := H.pin second
    (∀ i ∈ S.told :: S.index.made.map Prod.fst, i ∉ ids (D second d).maskBody) ∧ (c.1.pins S.told ∧ c.1.pending = [] ∧ (∀ k ∈ names c.1.terms, k.1 < z.now) ∧ reduces z.now (z.checks.filter (!·.shared S.config)) c.1 c.2) ∧
    (¬second → b.look.covered S.toPrograms true H.view ∧ (d = 0 → H.seen S b.x ∧ H.view.maskedBySteps S.config z S.maskShape ∧ H.shutAt S.toPrograms k b.x))
def branches (n : ℕ) (f : ℕ → Bool) : Bool := ((List.range n).map fun d => Task.spawn (fun _ => f d) .dedicated).all (·.get)
/-- One attempt after the other, or the first alone if the second is the same. -/
def inTurn (n : ℕ) (f : Bool → ℕ → Bool) : Bool := 0 < n && branches n (f false) && branches n (f true)
def firstOnly (D : ℕ → Draft) (n : ℕ) (f : Bool → ℕ → Bool) : Bool := 0 < n && branches n fun d => decide ((D d).raw.hopes = [] ∧ (D d).raw.sameMask (D d).raw) && f false d
theorem inTurn_eq : everyPlan = inTurn := by
  funext n f; rw [Bool.eq_iff_iff]; simp [everyPlan, inTurn, branches, Task.spawn, and_assoc]
theorem firstOnly_eq {S H certs once D k} (a : PairPlans.begin S true = PairPlans.begin S false) (b : D true = D false) (c : H.pin true = H.pin false) : swiftBy inTurn S H certs once D k = swiftBy (firstOnly (D false)) S H certs once D k := by
  simp only [swiftBy]; congr; funext _; congr 2; rw [eq_iff_iff]
  simp only [inTurn, firstOnly, branches, Task.spawn, List.all_map, List.all_eq_true, Function.comp_def, Bool.and_eq_true, decide_eq_true_eq, and_assoc, Draft.check, a, b, c, Option.any_eq_true]
  refine and_congr_right fun _ => ⟨fun ⟨x, y⟩ d m => ⟨((y d m).1 trivial).1, ((y d m).1 trivial).2, x d m⟩, fun h => ⟨fun d m => (h d m).2.2, fun d m => ?_⟩⟩
  obtain ⟨p, q, -, r, s, t, u, v⟩ := h d m
  exact ⟨fun _ => ⟨p, q⟩, r, s, t, u, v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, fun n => absurd trivial n⟩
def thrifty (T : Klv.Papers) (X : Klv.Scrolls) (proofs : Run.Proofs) (most : ℕ := 2 ^ 48) : Bool := let S := T.pair; let a := Task.spawn fun _ => T.kinds.tailed proofs X.certs && (X.plans S).unkeyed
  S.batch.door.or ((X.plans S).passes S ∧ (X.plans S).hopeful S X.certs X.tails ∧ (X.plans S).shut S 3) (swiftBy (if T.moves.2.isNone && X.batch.2.isNone then firstOnly (X.online false) else inTurn) S (X.plans S) X.certs X.once X.online 3) && a.get && Klv.efforts S X most && Klv.measured S X most
@[csimp] theorem honest_eq : @Klv.honest = @thrifty := by
  funext T X proofs most; unfold thrifty Klv.honest; dsimp only
  rw [show (X.plans T.pair).swift T.pair X.certs X.once X.online 3 = swiftBy everyPlan _ _ _ _ _ _ from rfl, inTurn_eq]
  split; swap; rfl
  rename_i both; obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.1 both; clear both
  obtain ⟨_, _, ⟨_, _ | _⟩, _⟩ := X; swap; cases h'
  rw [firstOnly_eq _ rfl rfl]
  have : T.pair.online true = T.pair.online false := by show T.moves.2.getD _ = _; rw [Option.isNone_iff_eq_none.1 h]; rfl
  simp only [PairPlans.begin, Plans.start, Plans.moves, this, if_true]
def planned (T proofs laid once batch X) (most : ℕ := 2 ^ 48) := abreast (fun _ => Klv.honest T X proofs most) fun _ => (Bridge.pairBack T laid (X.plans T.pair) once batch ++ Bridge.pairBlank T laid).isEmpty
def packed (T proofs laid once batch X) (most : ℕ := 2 ^ 48) := abreast (fun _ => Klv.honest T X proofs most) fun _ => (Bridge.sharedBack T laid (X.plans T.pair) once batch ++ Bridge.pairBlank T laid).isEmpty
@[csimp] theorem planned_eq : @Cards.planned = @planned := by funext; rw [planned, abreast_eq, Cards.planned]
@[csimp] theorem packed_eq : @Cards.Packed.planned = @packed := by funext; rw [packed, abreast_eq, Cards.Packed.planned]
def thin (back : Klv.Papers → Bridge.Setup → PairPlans → List Bridge.Named → List Bridge.Named → List String) (T proofs laid once batch) (X : Klv.Scrolls) (most : ℕ) (many : Bool) := abreast (fun _ => Klv.honest T X proofs most) fun _ =>
  ((X.core T.pair).fills T.pair X.fills && many) && (back T.unfed laid (X.core T.pair) once batch ++ Bridge.pairBlank T laid).isEmpty
def thinPlain (T proofs laid once batch X) (most : ℕ := 2 ^ 48) := thin Bridge.pairBack T proofs laid once batch X most (2 ^ 13 ≤ X.serves T.pair)
def thinPacked (T proofs laid once batch X) (most : ℕ := 2 ^ 48) := thin Bridge.sharedBack T proofs laid once batch X most (2 ^ 13 ≤ X.serves T.pair)
@[csimp] theorem thinPlain_eq : @Cards.Thin.planned = @thinPlain := by funext; rw [thinPlain, thin, abreast_eq, Cards.Thin.planned]
@[csimp] theorem thinPacked_eq : @Cards.Thin.Packed.planned = @thinPacked := by funext; rw [thinPacked, thin, abreast_eq, Cards.Thin.Packed.planned]
def told (F : Says.Further) (T laid once batch proofs X shared) (most : ℕ := 2 ^ 48) := thin (F.back shared) T proofs laid once batch X most (2 ^ 13 ≤ X.serves T.pair)
@[csimp] theorem told_eq : @Says.Further.planned = @told := by funext; rw [told, thin, abreast_eq, Says.Further.planned]
def judging (J : Says.Judging) (T laid once batch proofs X most) := thin J.back T proofs laid once batch X most (2 ^ 13 ≤ X.serves T.pair)
@[csimp] theorem judging_eq : @Says.Judging.planned = @judging := by funext; rw [judging, thin, abreast_eq, Says.Judging.planned]
variable (F : Option (Says.Further × String)) (T : Klv.Papers) (laid : Bridge.Setup) (proofs : Run.Proofs) (once batch : List Bridge.Named) (X : Klv.Scrolls)
/-- Some request fits. -/
def roomy : Bool := T.terms.added + 2 ≤ T.terms.upTo (min (if laid.lineup.lengthy then T.terms.rows else 1024) 1024)
/-- The check of cards 8 to 10, by the spec's text and the layout, with room for a link. -/
def served : Bool := let shared := !T.lists.isEmpty
  (if let some (F, _) := F then (F.planned T laid once batch proofs X shared ·) else if T.lists.isEmpty then (Cards.Thin.planned T proofs laid once batch X ·) else (Cards.Thin.Packed.planned T proofs laid once batch X ·)) (Klv.tier T.pair) && (Klv.honestLinks T X && (0 < X.spare T.pair / Klv.Scrolls.reads T.pair && roomy T laid))
/-- What cards 12 and 16 lack. -/
def veiled : List String := if F.all (·.1.fixes.idle) then (if laid.lineup matches .menu .. then Cards.estates else Bridge.pairOnto) T laid else ["fixes"]
/-- What card 15 lacks. -/
def shaped : Option (List String) := if laid.lineup matches .menu .. then some (Cards.shapeFaults T laid) else none
structure Report where
  said : Bool
  (faults veil : List String)
  shapes : Option (List String)
  (serves links most : ℕ)
  signs : Option (List ℕ)
  choices : Bool
  /-- Beside a sample no shapes are listed. -/
  narrowed : Bool := false
  /-- What the revealed bits read. -/
  reads : String := "the weights or other proofs"
def Report.yes (R : Report) : Bool := R.said && R.shapes.all (·.isEmpty) && R.veil.isEmpty && R.signs.isSome
variable (veil : Bool) (text : Option String) (tokens : String) (pin : ByteArray) (src : Sources)
def report : Report := let a := Task.spawn (prio := .dedicated) fun _ => if veil then veiled F T laid else []; let b := Task.spawn (prio := .dedicated) fun _ => shaped T laid
  let said := served F T laid proofs once batch X; let shared := !T.lists.isEmpty
  ⟨said, if said then [] else (if let some (F, _) := F then (F.back shared) else if shared then Bridge.sharedBack else Bridge.pairBack) T.unfed laid (X.core T.pair) once batch ++ Bridge.pairBlank T laid,
    a.get, b.get, X.serves T.pair, X.spare T.pair / Klv.Scrolls.reads T.pair, Klv.tier T.pair, X.signsRead T.pair, !laid.lineup.spread, (match laid.lineup with | .menu P _ => P.spec ≠ "" | _ => false), F.elim "the weights or other proofs" (·.1.reach T laid)⟩
def settings : Option (Option (Says.Further × String)) := if Entry.stated text T laid then some none else (Entry.further text tokens T laid).map some
/-- **klq.** -/
def checks : Option Report := pinned none (fun T laid => let laid := Bridge.laidBy laid; (settings T laid text tokens).map (report · T laid proofs once batch X veil)) pin src
/-- **Its yes is that of the cards' checks**, on the pinned texts, behind the check of the spec's text. -/
theorem checks_eq {R} (h : checks proofs once batch X veil text tokens pin src = some R) (y : R.yes) : Quick.Run.L (pinOf src) = Quick.Run.L pin ∧ ∃ T, papers src = .ok (T, true) ∧ let laid := Bridge.laidBy (laidOf src)
    ∃ F ∈ settings T laid text tokens, served F T laid proofs once batch X ∧ (veil → veiled F T laid = []) ∧ ∀ l ∈ shaped T laid, l = [] := by
  obtain e | ⟨p, T, r, e⟩ := pinned_eq none (fun T laid => let laid := Bridge.laidBy laid; (settings T laid text tokens).map (report · T laid proofs once batch X veil)) pin src; · rw [checks, e] at h; cases h
  rw [checks, e] at h; refine ⟨p, T, r, ?_⟩; dsimp only at h ⊢; generalize Bridge.laidBy (laidOf src) = laid at h ⊢
  obtain ⟨F, m, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Report.yes, report, Task.spawn, Bool.and_eq_true, List.isEmpty_iff, Option.all_eq_true] at y
  exact ⟨F, m, y.1.1.1, fun v => by simpa only [v, if_true] using y.1.2, y.1.1.2⟩
/-- **klq** on a judge's texts. -/
def judged (text : String) : Option Report := pinned none (fun T laid => let laid := Bridge.laidBy laid; let J := Says.Judging.ofText text; let links := X.spare T.pair / Klv.Scrolls.reads T.pair
  let said := J.planned T laid once batch proofs X (Klv.tier T.pair) && (Klv.honestLinks T X && (0 < links && Entry.Judge.Room (Entry.Judge.within T.terms text) J.length none [T.terms.start.getD 0, 0]))
  some ⟨said, if said then [] else J.back T.unfed laid (X.core T.pair) once batch ++ Bridge.pairBlank T laid, [], none, X.serves T.pair, links, Klv.tier T.pair, X.signsRead T.pair, false, false, "the weights or other proofs"⟩) pin src
/-- **klq shapes=**: what cards 15 and 16 lack for a list of shapes. -/
def listed (list : String) : Option (List String) := pinned none (fun T laid => let laid := Bridge.laidBy laid; if laid.lineup matches .menu .. then some (Cards.shapeFaults T laid list ++ Cards.estates T laid list) else none) pin src
def asking (args : List String) : IO UInt32 := do
  let (words, [file]) := parted args | IO.println "klq: the check behind completeness and zero knowledge. It reads the prover's plans, which lie beside the schedules.

  klq TEXT pin= TEXTS [spec= files=] [veil=1]
  klq TEXT pin= TEXTS shapes=FILE

TEXT and TEXTS as in klv; veil=1 adds the check that all tensors in the format can be committed (for a class: those at its usual shapes); shapes= makes that check alone, for a class and the shapes of a list.
Exit: 0 YES; 1 NO; 3 NO ANSWER (a wrong call, a missing file, want of memory)."; return 3
  let l ← Shell.keyed (["pin", "spec", "files", "veil", "shapes"] ++ textKeys) words; let opt := (l.lookup ·)
  let (text, tokens) ← statementOf opt; let (pin, src) ← pinnedTexts file opt
  if let some f := opt "shapes" then
    let a ← Shell.text f
    if (a.splitOn "\n").countP (· ≠ "") < 2 then Shell.refuse "a list has two shapes or more"
    let some l ← IO.lazyPure fun _ => listed pin src a | Shell.refuse "the texts can't be read, or aren't a class's"
    IO.println s!"cards 15 and 16 for {(a.splitOn "\n").countP (· ≠ "")} shapes, list {String.fromUTF8! (Bridge.hexDigest a.toUTF8.toList).toByteArray}: {yes l.isEmpty} {l.take 20}"; return if l.isEmpty then 0 else 1
  let (X, proofs) ← whole file opt; let (once, batch) := (← namedOnce opt, ← named file); let t ← IO.monoMsNow
  let judge := text.filter fun a => 0 < (Says.Judging.ofText a).length
  if judge.isSome ∧ (opt "veil").isSome then Shell.wrong "veil= has no place beside a judge"
  let some R ← IO.lazyPure fun _ => (if let some a := judge then judged proofs once batch X pin src a else checks proofs once batch X (opt "veil").isSome text tokens pin src) | Shell.refuse s!"the texts can't be read, or aren't for {Entry.label text}"
  if judge.isSome then IO.println "a judge's texts" else if (listedIn src).1 ≠ 2 ^ 42 - 1 then IO.println "unlisted scores: honest replies there get no proof"
  for fault in R.faults.take 50 do IO.println fault
  if R.narrowed then IO.println "cards 15 and 16 name no shapes beside a sample; shapes= checks a list"
  if let some l := R.shapes.filter fun l => ¬R.narrowed ∨ l ≠ [] then IO.println s!"card 15{if (opt "spec").isSome ∧ (opt "veil").isNone then " (says nothing if the spec fixes parts: veil=1 tells)" else ""}: {yes l.isEmpty} {l.take 20}"
  if (opt "veil").isSome then IO.println s!"card {if R.narrowed then "16, the format's reach alone" else if R.shapes.isSome then "16" else if R.choices then "12" else "12, all tensors alone (kinds of layers aren't hidden)"}: {yes R.yes} {R.veil.take 20}"
  if R.yes then IO.println s!"revealed bits read {if (text.bind (Dsl.readKey · |>.toOption)).any (·.1.outerBits ≠ []) then "the weights or other proofs" else R.reads}"
  IO.println s!"any signs (anySigns): {if R.signs = some [] then "none" else yes R.signs.isSome}, at the leaves {R.signs.getD []}"
  IO.println s!"batches a copy {R.serves}, links {R.links}, hashes a batch up to 2^{R.most.log2}: {yes R.yes}, {← since t}"; return if R.yes then 0 else 1
def pair : List String → IO UInt32 := Shell.start asking
end KL.Klp
