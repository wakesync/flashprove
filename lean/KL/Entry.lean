-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Entry.lean: what klv does between reading its files and printing: the clients' words, the choice of a card's program, the notes of kept files, and the client's bar. -/
import Language.Formed
import KL.KeptText
import KL.Counted
import KL.Reading
import KL.CardsToldMore
import KL.CardsMenu
import KL.CardsListed
import KL.CardsBare
import KL.FirstBytes
namespace KL.Entry
open KL.Klv KL.Main KL.Hash KL.Ends FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)

/-! ## Clients -/
/-- A line of the client's own file. -/
structure Own where
  (number temperature : ℕ) (seed : ByteArray) (prompt reply : List ℕ)
  /-- For the reading (KL/Reading): the client's limit, how the reply ends, and whether the program is too long for the bars. -/
  limit : Option ℕ := none
  ending : String := "finished"
  (cut probe : Bool := false)
  beyond : Option ℕ := none
  /-- The scores among which the prover's is sought, a bit for each class. -/
  listed : ℕ := 2 ^ 42 - 1
/-- How a reply ends, by the tokens that end one and those that close a channel; "" is an ending that no honest reply has. -/
def ending (reply stops closed : List ℕ) : String := match reply.getLast? with
  | none => ""
  | some last => let rest := reply.dropLast
    if rest.any (fun x => x ∈ stops ∨ x ∈ closed) ∨ last ∈ closed ∧ rest ≠ [] then "" else if last ∈ stops then "finished" else if last ∈ closed then "closed" else "cut at length"
theorem ending_finished {reply stops closed} (h : ending reply stops closed = "finished") : (∃ last ∈ reply.getLast?, last ∈ stops) ∧ ∀ x ∈ reply.dropLast, x ∉ stops := by
  unfold ending at h; split at h; · exact absurd h (by decide)
  dsimp only at h; split_ifs at h with a b c
  exacts [absurd h (by decide), ⟨⟨_, ‹_›, b⟩, fun x m s => a (.inl (List.any_eq_true.2 ⟨x, m, by simp [s]⟩))⟩, absurd h (by decide), absurd h (by decide)]
/-- A line of the prover's: G, K, E and the receipt, the revealed bits and their opening. -/
structure Sent where
  (number G K E : ℕ) (receipt : ByteArray) (bits : ℕ) (opening : ByteArray)
def Own.words (o : Own) : List ℕ := (List.range 8).map fun i => FlashProve.Compiler.number (((L o.seed).drop (4 * i)).take 4)
def Own.prompts (o : Own) : List (List ℕ) := ((List.range 42).filter o.listed.testBit).map (· :: o.words ++ o.temperature :: o.prompt)
/-- A request without a line, or with a score that is no listed class, has no prompt and is refused. -/
def client (sent : List Sent) (o : Own) : Client := match sent.find? (·.number = o.number) with
  | some s => ((o.prompts.find? fun words => let r := request words o.reply; r.G = s.G ∧ r.K = s.K ∧ r.E = s.E).getD [], o.reply, s.receipt)
  | none => ([], o.reply, .empty)
/-- **Only the class and the receipt come from the prover.** -/
theorem client_own (sent o) : (client sent o).2.1 = o.reply ∧ ((client sent o).1 = [] ∨ ∃ c < 42, (client sent o).1 = c :: o.words ++ o.temperature :: o.prompt) := by
  unfold client; split; swap; exact ⟨rfl, .inl rfl⟩
  refine ⟨rfl, ?_⟩; dsimp only
  cases h : o.prompts.find? _; exact .inl rfl
  obtain ⟨c, m, e⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h); exact .inr ⟨c, List.mem_range.1 (List.mem_filter.1 m).1, e.symm⟩
/-- What a reply that passes has met (spec/ENDS.md, section 3). -/
def Bar (r : Request) : Prop := r.G = 0 ∨ r.G / 4 ≤ 16 * (r.replyLength + 128) ∧ (64 ≤ r.replyLength ∨ r.G / 4 ≤ 24 * r.replyLength)
/-- **Under the bar, a true score means clipped gaps of at most 3/16 nat a token in the mean**; so the highest class doesn't pass. -/
theorem Bar.mean {r gap} (h : Bar r) (s : r.ScoredBy gap) : ∑ t ∈ r.judged, min (gap t) Request.clip ≤ 192 * r.replyLength + 3 ∧ (0 < r.replyLength → r.G < r.replyLength * Request.clip) := by
  have : r.G ≤ 192 * r.replyLength + 3 := by unfold Bar at h; omega
  exact ⟨s.1.trans (by exact_mod_cast this), fun _ => by unfold Request.clip; omega⟩
abbrev Said := List Bool × Option (List (ℕ × ℕ))
variable (all : List Client) (evidence : List ByteArray)
def no : Said := (all.map fun _ => false, none)
/-- The rule sees a score only behind a yes, and it is the one that was checked. -/
def seen (o : Own) (x : Client) (yes : Bool) : Reading.Request := let r := request x.1 x.2.1
  ⟨o.prompt, x.2.1, number (L o.seed), o.temperature, o.limit, o.ending, o.cut, o.beyond, false, o.probe, if yes then some (r.G, r.K, r.E) else none⟩
def seenAll (own : List Own) (said : List Bool) : List Reading.Request := (own.zip (all.zip said)).map fun q => seen q.1 q.2.1 q.2.2
theorem seen_bar {o x y} (h : (Reading.reply (seen o x y)).2) : y ∧ Bar (request x.1 x.2.1) := by
  obtain ⟨g, k, e, s, n, h⟩ := Reading.reply_passes h
  cases y; cases s
  obtain rfl : (request x.1 x.2.1).G = g := congrArg Prod.fst (Option.some.inj s)
  have m : (seen o x true).reply.length = (request x.1 x.2.1).replyLength := by simp [seen, request, Request.replyLength, Request.length]
  rw [m] at h; refine ⟨rfl, h.imp_right fun ⟨a, b⟩ => ⟨?_, by omega⟩⟩
  generalize request x.1 x.2.1 = r at a ⊢; unfold Request.G Request.clip at a ⊢
  have : r.scoreClass % 7 < 7 := Nat.mod_lt _ (by decide)
  generalize r.scoreClass % 7 = c at *; interval_cases c <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] at a ⊢ <;> omega
/-- Over several batches. -/
def worst (codes : List UInt32) : UInt32 := if codes.isEmpty || codes.contains 1 then 1 else if codes.all (· == 0) then 0 else 2
theorem worst_eq (codes) : (worst codes ≠ 1 → codes ≠ [] ∧ 1 ∉ codes) ∧ (worst codes = 0 → ∀ c ∈ codes, c = 0) :=
  ⟨fun h => by unfold worst at h; split at h; exact absurd rfl h; simp_all, fun h => by unfold worst at h; split_ifs at h with _ k; cases h; simpa using k; cases h⟩

/-! ## On the texts -/
/-- The check of the batch's text. It is needed if a frame or the program names one, and speaks of texts with an index. -/
def stated (text : Option String) (T : Papers) (L : Bridge.Setup) : Bool := match text with
  | none => (∀ x ∈ [T.model.frame, T.guard.frame], ¬", states ".toUTF8.toList <:+: x) ∧ T.terms.test = {} ∧ T.terms.pool ≤ 2 ∧ T.states = []
  | some a => (T.index ≠ {} ∧ ∀ P ∈ Bridge.pair T L, Says.stock P.ends) ∧ (Says.states T L a ∨ Says.Menu.states T L a)
/-- The settings of card 14, if the text is well formed and passes its check. -/
def further (text : Option String) (tokens : String) (T : Papers) (L : Bridge.Setup) : Option (Says.Further × String) :=
  text.bind fun a => let X := Says.Further.ofText T L a tokens; if ((T.index ≠ {} ∧ X.echoed T L a tokens) ∧ (X.said T L a).WellFormed) ∧ X.takes T L a then some (X, a) else none
/-- The statement that a text is read as, and the text of its part on the safeguard. -/
def spoken (a tokens : String) (T : Papers) (L : Bridge.Setup) : StatementLanguage.Statement :=
  if stated (some a) T L then if Says.states T L a then Says.stated T L a else Says.Menu.stated T L a else (Says.Further.ofText T L a tokens).said T L a
def part (a tokens : String) (T : Papers) (L : Bridge.Setup) : String := Says.printed (Says.guardPart (spoken a tokens T L))
/-- The batch's program names the text, and the safeguard's frame its part. -/
theorem keyed {a tokens T L} (h : stated (some a) T L ∨ (further (some a) tokens T L).isSome) : a = Says.printed (spoken a tokens T L) ∧ Says.Keyed T (spoken a tokens T L) := by
  unfold spoken; split_ifs with x y
  · exact ⟨(of_decide_eq_true y).1.1, (of_decide_eq_true y).1.2.1⟩
  · have k := of_decide_eq_true (Bool.and_eq_true_iff.1 ((of_decide_eq_true x).2.resolve_left y)).1; exact ⟨k.1, k.2.1⟩
  replace h := h.resolve_left x; simp only [further, Option.bind_some, Option.isSome_ite] at h
  replace h := h.2; unfold Says.Further.takes at h; unfold Says.Further.said; split_ifs at h ⊢ <;> exact ⟨(of_decide_eq_true h).1.1, (of_decide_eq_true h).1.2.1⟩
/-- The weights' frame names its part on the model. -/
theorem weighed {a tokens T L} (h : stated (some a) T L ∨ (further (some a) tokens T L).isSome) : Says.Names (Says.modelFrame T L) (Says.modelPart (spoken a tokens T L)) := by
  have menu (m : L.lineup matches .menu ..) : Says.modelFrame T L = Says.Menu.bare T := rfl
  unfold spoken; split_ifs with x y
  · exact (of_decide_eq_true y).1.2.2.1
  · have k := Bool.and_eq_true_iff.1 ((of_decide_eq_true x).2.resolve_left y)
    rw [menu (by have := k.2; revert this; unfold Says.Menu.suits; cases L.lineup <;> simp)]; exact (of_decide_eq_true k.1).2.2.1
  replace h := h.resolve_left x; simp only [further, Option.bind_some, Option.isSome_ite] at h
  replace h := h.2; unfold Says.Further.takes at h; unfold Says.Further.said; split_ifs at h ⊢ with m
  exacts [menu m ▸ (of_decide_eq_true h).1.2.2.1, (of_decide_eq_true h).1.2.2.1]
variable (pin : ByteArray) (src : Sources) (proofs : Run.Proofs) (once batch : List Bridge.Named) (text : Option String) (tokens : String)
variable (log : Bool) (c c' : Commitment) (f : Shared) (layout : Option ByteArray) (later : Option ByteArray × Option ByteArray)
/-- The program of cards 1 to 13, by the layout and the links. Texts without an index take the same road; klv pair takes none. -/
def program [SlotsRead] (T : Papers) (L : Bridge.Setup) : Said := match layout with
  | none => if later = (none, none) then Cards.Thin.verifier T proofs L once batch log c c' f all evidence
      else Cards.Thin.Linked.verifier T proofs L once batch log c c' f later all evidence
  | some b => Cards.Thin.Packed.verifier T proofs L once batch log c c' b f later all evidence
/-- That of card 14. -/
def program' [SlotsRead] (T : Papers) (L : Bridge.Setup) (X : Says.Further) (a : String) : Said := match layout with
  | none => if later = (none, none) then X.verifier T L once batch a proofs log c c' f all evidence else X.linked T L once batch a proofs log c c' f later all evidence
  | some b => X.packed T L once batch a proofs log c c' b f later all evidence
/-- Places come just with texts for shared slots. -/
def onPapers [SlotsRead] (T : Papers) (L : Bridge.Setup) : Said := if T.lists.isEmpty ≠ layout.isNone then no all else if stated text T L then program all evidence proofs once batch log c c' f layout later T L
  else (further text tokens T L).elim (no all) fun q => program' all evidence proofs once batch log c c' f layout later T L q.1 q.2
/-- What the texts set, for the reader: the line-up and the switches. A frame's words aren't read. -/
def settings (T : Papers) (L : Bridge.Setup) : String := let M := T.terms
  s!"{L.title}, question {M.question}, marked {M.marked}, pool {M.pool}, heats {M.heats}, members {M.members}, first clear {M.strict}, anchors {M.anchored}, clamps {M.clamps}, scores {" ".intercalate (((List.range 42).filter T.scores.testBit).map toString)}, temperature to {T.hottest}{if M.test = {} then "" else ", " ++ Parse.put M.test}"
/-- Heats are refused. Both closed lists: each check matrix at its line's error, and a class's shapes with the lines that narrow its format; and the index's digest in its frame. -/
def listed (T : Papers) (L : Bridge.Setup) : Bool := dbgTrace s!"line-up {settings T L}" fun _ => (told "no heats, and some score" ((some ()).filter fun _ => T.terms.heats = 0 ∧ T.scores ≠ 0)).isSome && (told "lines of matrices" ((some ()).filter fun _ => Listed.listed T proofs)).isSome && (told "index as named" ((some ()).filter fun _ => Bridge.indexTied T)).isSome &&
  (let l := Bridge.beside (fun _ => Cards.shapeFaults T L) fun _ => Cards.estates T L; dbgTrace s!"lines on the weights: {l.length} faults {l.take 20}" fun _ => l.isEmpty)
/-- Each proof hashes the digest of its program's files first (7c). -/
def hashed (T : Papers) : Bool := (told "programs as hashed" ((some ()).filter fun _ => Bridge.firstTied src T)).isSome
/-- **The check of a batch on the texts**, without tie and seals. -/
def onTexts [SlotsRead] : Said := pinned (no all) (fun T laid => let L := Bridge.laidBy laid; if listed proofs T L ∧ hashed src T then onPapers all evidence proofs once batch text tokens log c c' f layout later T L else no all) pin src
/-- The answer is that of a card's program, on the pinned texts, behind the check of the statement. -/
def Carded [SlotsRead] (s : Said) : Prop := L (pinOf src) = L pin ∧ ∃ T, papers src = .ok (T, true) ∧ let L := Bridge.laidBy (laidOf src); (listed proofs T L ∧ hashed src T) ∧ T.lists.isEmpty = layout.isNone ∧
  (stated text T L ∧ s = program all evidence proofs once batch log c c' f layout later T L ∨
  ∃ a ∈ text, let X := Says.Further.ofText T L a tokens; ((T.index ≠ {} ∧ X.echoed T L a tokens) ∧ (X.said T L a).WellFormed) ∧ X.takes T L a ∧ s = program' all evidence proofs once batch log c c' f layout later T L X a)
theorem further_some {text tokens T L q} (h : further text tokens T L = some q) : q.2 ∈ text ∧ q.1 = Says.Further.ofText T L q.2 tokens ∧ ((T.index ≠ {} ∧ q.1.echoed T L q.2 tokens) ∧ (q.1.said T L q.2).WellFormed) ∧ q.1.takes T L q.2 := by
  simp only [further, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨a, m, k, rfl⟩ := h; exact ⟨m, rfl, k⟩
theorem onTexts_eq [SlotsRead] : let s := onTexts all evidence pin src proofs once batch text tokens log c c' f layout later
    s = no all ∨ Carded all evidence pin src proofs once batch text tokens log c c' f layout later s := by
  intro s
  obtain h | ⟨p, T, r, h⟩ := pinned_eq (no all) (fun T laid => let L := Bridge.laidBy laid; if listed proofs T L ∧ hashed src T then onPapers all evidence proofs once batch text tokens log c c' f layout later T L else no all) pin src; exact .inl h
  replace h : s = _ := h; clear_value s; subst h; unfold Carded; rw [or_iff_not_imp_left]; refine fun n => ⟨p, T, r, ?_⟩
  generalize Bridge.laidBy (laidOf src) = L at n ⊢; dsimp only at n ⊢
  by_cases z : listed proofs T L ∧ hashed src T; swap; exact absurd (if_neg z) n
  rw [if_pos z] at n ⊢; refine ⟨z, ?_⟩; unfold onPapers at n ⊢
  by_cases x : T.lists.isEmpty ≠ layout.isNone; exact absurd (if_pos x) n
  rw [if_neg x] at n ⊢; refine ⟨not_not.1 x, ?_⟩
  by_cases y : stated text T L; exact .inl ⟨y, if_pos y⟩
  rw [if_neg y] at n ⊢
  cases e : further text tokens T L <;> rw [e] at n; exact absurd rfl n
  obtain ⟨m, x, i, k⟩ := further_some e; exact .inr ⟨_, m, x ▸ i, x ▸ k, x ▸ rfl⟩

/-! ## On kept and held files -/
def noteOf (a : ByteArray) (parts : ℕ := 35) : String := (String.fromUTF8? (a.extract ((cutUp a parts 0).getLastD (0, 0)).2 a.size)).getD ""
def label : Option String → String | none => "no statement" | some a => "states " ++ .ofList ((Says.digest a.toUTF8.toList).map (·.toChar))
/-- The digest of the spec in a key's text, which all its keys share. -/
def wholeOf (text : String) : String := ((Dsl.readKey text >>= (·.1.digest)).toOption).getD "none"
def wholeIn (note : String) : Option String := ((note.splitOn ", ").filter (·.startsWith "whole ")).getLast?.map (·.drop 6 |>.toString)
def checked (note : String) : String := (note.splitOn ", ").getD 2 ""
/-- In hundredths of a bit, rounded down. -/
def inBits (q : ℚ≥0) : String := let k := (q.den ^ 100 / q.num ^ 100).log2; s!"2^-{k / 100}.{k / 10 % 10}{k % 10}"
def noted (note : String) (k : Kept) : ByteArray := writeKept k ++ s!"{note}, a check errs by {inBits (k.credited + if (k.papers.part.data.lookup 16777216).isSome then 65 / 2 ^ 132 else 0)}{if k.credited ≤ 15 / 2 ^ 124 then ", within the count for 2^-120" else ""}".toUTF8
variable (build : String)
def keepPapers (head : String) (T : Papers) (laid : Bridge.Setup) : Option ByteArray :=
  let note := s!"{head}{settings T laid}, whole {text.elim "none" wholeOf}{if text.any fun a => (Dsl.readKey a).toOption.any (·.1.judges ≠ []) then ", judged" else ""}"
  if stated text T laid then keepThin (noted note) readKept laid once batch T proofs
  else (further text tokens T laid).bind fun q => q.1.keep T laid once batch q.2 proofs (noted (note ++ ", card 14")) readKept
/-- **Keep, without the tie to the spec**; klv keep is keepSpecified (KL/EntrySpec). The note behind the file names the text that was checked. -/
def keep : Option ByteArray := (pinned none (fun T laid => let L' := Bridge.laidBy laid; if listed proofs T L' ∧ hashed src T then keepPapers proofs once batch text tokens s!"build {build}, pin {hex (L pin)}, {label text}, line-up " T L' else none) pin src).filter
  fun a => checked (noteOf a) = label text
@[noinline] def behind (t : Task Bool) (a : Option ByteArray) : Option ByteArray := if t.get then a else none
def keepAbreast : Option ByteArray := (pinned none (fun T laid => let L' := Bridge.laidBy laid; if hashed src T then behind (.spawn (prio := .dedicated) fun _ => listed proofs T L')
  (keepPapers proofs once batch text tokens s!"build {build}, pin {hex (L pin)}, {label text}, line-up " T L') else none) pin src).filter fun a => checked (noteOf a) = label text
attribute [local irreducible] listed hashed keepPapers pinned in
@[csimp] theorem keep_eq : @keep = @keepAbreast := by
  have (a b : Bool) (c : Option ByteArray) : (if a ∧ b then c else none) = if b then behind ⟨a⟩ c else none := by cases a <;> cases b <;> rfl
  funext pin src _ _ _ _ _ _; exact congrArg (Option.filter _) (congrArg (pinned none · pin src) (funext₂ fun _ _ => this ..))
/-- The file is this build's, and kept with this text, if one is given. -/
def fits (note : String) : Bool := note.startsWith s!"build {build}," ∧ (checked note = label text ∨ text = none)
variable (digest a : ByteArray)
def opening : Option (Kept × Option (Link ℕ × Link ℕ)) := if fits text build (noteOf a) then opened log c c' f readKept digest a later else none
/-- **klv pair with hold=.** -/
def holding : Option ByteArray := let note := noteOf a; (hold c c' (writeThin · ++ note.toUTF8) readThin (opening text log c c' f later build digest a)).filter (noteOf · 3 = note)
def held : Option Thin := if fits text build (noteOf a 3) then unheld c c' readThin digest a else none
theorem label_inj {a b : String} (h : label (some a) = label (some b)) : Says.digest a.toUTF8.toList = Says.digest b.toUTF8.toList := by
  simp only [label, String.append_right_inj, String.ofList_inj] at h
  exact List.map_injective_iff.2 (fun x y e => UInt8.toUInt32_inj.1 (congrArg Char.val e)) h
theorem other_layout [SlotsRead] {write read T o a} (h : keepOn write read T o = some a) (e : T.lists.isEmpty ≠ layout.isNone) : onKept log c c' f read (blake false a) a layout later all evidence = no all := by
  simp only [keepOn, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨R, -, r, rfl⟩ := h
  simp [onKept, r, Option.filter, show (keptOf T R).papers.lists = T.lists from rfl, e, no]
variable {build pin src proofs once batch text tokens a}
attribute [local irreducible] keepOn onKept Klv.opened hold unheld noteOf label checked onTexts blake readKept readThin writeThin writeKept
theorem kept_papers [SlotsRead] {head T L} (h : keepPapers proofs once batch text tokens head T L = some a) : let s := onKept log c c' f readKept (blake false a) a layout later all evidence
    s = no all ∨ s = onPapers all evidence proofs once batch text tokens log c c' f layout later T L := by
  unfold keepPapers at h; unfold onPapers; extract_lets note at h; clear_value note; dsimp only
  by_cases e : T.lists.isEmpty = layout.isNone
  · right; rw [if_neg (not_not.2 e)]; split at h
    · rw [if_pos ‹_›]; unfold program
      have := onKept_thin log c c' f _ _ _ once batch h later all evidence
      cases layout; swap; exact this.2.1 (by simpa using e) _
      dsimp only; split <;> rename_i g; exacts [g ▸ (this.1 (by simpa using e)).1, (this.1 (by simpa using e)).2 g]
    · rw [if_neg ‹_›]; obtain ⟨q, m, h⟩ := Option.bind_eq_some_iff.1 h; rw [m]; unfold Says.Further.keep at h; unfold program'
      have := onKept_on log c c' f _ _ (o := fun _ => _) h later all evidence
      cases layout
      · replace e : T.lists = [] := by simpa using e
        rw [show T.thin.lists = [] from e] at this; dsimp only [Option.elim]; split <;> rename_i g; exacts [g ▸ (this.1 e).1, (this.1 e).2 g]
      · replace e : T.lists ≠ [] := by simpa using e
        rw [List.isEmpty_eq_false_iff.2 (show T.thin.lists ≠ [] from e)] at this; exact this.2.1 e _
  · left; split at h
    · unfold keepThin at h; exact other_layout all evidence log c c' f layout later (T := T.thin) h e
    · obtain ⟨q, -, h⟩ := Option.bind_eq_some_iff.1 h; unfold Says.Further.keep at h; exact other_layout all evidence log c c' f layout later (T := T.thin) h e
theorem kept_texts [SlotsRead] (h : keep pin src proofs once batch text tokens build = some a) : checked (noteOf a) = label text ∧ let s := onKept log c c' f readKept (blake false a) a layout later all evidence
    s = no all ∨ s = onTexts all evidence pin src proofs once batch text tokens log c c' f layout later := by
  obtain ⟨h, n⟩ := Option.filter_eq_some_iff.1 h; refine ⟨of_decide_eq_true n, ?_⟩
  unfold onTexts; unfold pinned at h ⊢; generalize pinOf src = d at h ⊢; generalize papers src = x at h ⊢
  by_cases p : L d = L pin; swap; · rw [if_neg p] at h; cases h
  rw [if_pos p] at h ⊢
  rcases x with _ | ⟨T, _ | _⟩; cases h; cases h
  obtain ⟨z, h⟩ := Option.ite_none_right_eq_some.1 h
  exact (kept_papers all evidence log c c' f layout later h).imp_right (·.trans (if_pos z).symm)
/-- **Behind one's own keep, and hold, a yes is that of onTexts with the text that keep checked**, and a text given again has its label. -/
theorem kept_eq [SlotsRead] (h : keep pin src proofs once batch text tokens build = some a) (text' proof) :
    let good (s : Said) := s = no all ∨ s = onTexts all evidence pin src proofs once batch text tokens log c c' { f with batch := proof } layout later
    let same (t : Option String) := t = none ∨ label t = label text
    (let s := onOpened log (opening text' log c c' f later build (blake false a) a) proof layout all evidence; good s ∧ (s ≠ no all → same text')) ∧
    ∀ b ∈ holding text' log c c' f later build (blake false a) a, ∀ text'', let s := onHeld log (held text'' c c' build (blake false b) b) proof layout all evidence; good s ∧ (s ≠ no all → same text'') := by
  intro good same
  have k := kept_texts all evidence log c c' { f with batch := proof } layout later h
  have fit (t) (y : fits t build (noteOf a)) : same t := by
    unfold fits at y; exact (of_decide_eq_true y).2.symm.imp id fun e => e.symm.trans k.1
  have first : good (onOpened log (opening text' log c c' f later build (blake false a) a) proof layout all evidence) := by
    unfold opening; split; exacts [by rw [onOpened_eq]; exact k.2, .inl rfl]
  refine ⟨⟨first, fun s => fit _ (by_contra fun n => s (by rw [opening, if_neg n]; rfl))⟩, fun b m t => ?_⟩
  obtain ⟨m, n⟩ := Option.filter_eq_some_iff.1 m; replace n := of_decide_eq_true n
  refine ⟨?_, fun s => fit _ (by_contra fun y => s (by rw [held, n, if_neg y]; rfl))⟩
  unfold held; split; swap; exact .inl rfl
  have e := (onThin_eq log c c' _ _ m proof layout all evidence).1
  unfold onThin at e; rw [e]; exact first
end KL.Entry
