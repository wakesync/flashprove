-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/CardsJudge.lean: card 23, a judge's program (spec/ENDS.md, section 11), for ten bits in whole slots. -/
import KL.JudgeRules
import KL.CardsTold
namespace KL.Says
open KL.Klv KL.Bridge KL.Ends Spec _root_.KL.Even
open StatementLanguage hiding Model Meaning Term
/-- The length of the committed prompt, the names of the two bits, the longest input, the question's length, the expected token and the start token. -/
structure Judging where
  (length : ℕ) (answer last : String) (most question clear : ℕ) (start : Option ℕ)
namespace Judging
variable (J : Judging) (T : Papers) (L : Setup) (once batch : List Bridge.Named) (whole : String)
/-- The safeguard's one-time program is that of a classifier with this prompt. -/
abbrev up : Papers := { T with terms.prompted := some J.length }
def plain : Further := { names := [(J.answer, 1)], last := J.last, shown := [J.answer], policy := none, fixes := {}, expressions := [], tokens := "", top := T.terms.bits - 1
                         steps := ⟨.empty, 0, rawLength (L.only .guard) / 128, [], [], T.terms.anchored, T.terms.test.patterns, 1⟩ }
def laid (claim : Request → Prop) (P : Player) : Branch := Judge.onto P.ends J.length claim (kept L (unshared T L) P.branch)
def branches (claim : Request → Prop) : List Branch := (pair T L).map fun P => (J.plain T L).tell P (J.laid T L claim P)
def meaning (claim : Request → Prop) : Meaning :=
  ⟨(pairMeaning T L).Format, ((J.plain T L).meaning (J.up T) L).Shaped, fun w p r => L.branch w < (pair T L).length ∧ claim (request p r), IsRight L.toLayout (J.branches T L fun _ => True)⟩
def told : Hints × Hints := let a : Given := ⟨T.model.part, Bridge.listed T.model.data, once⟩; let b : Given := ⟨T.part, Bridge.listed T.data, batch⟩; let bs := J.branches T L fun _ => True
  let named := ((namings T L (unshared T L)).map (Judge.named J.length)).zip bs
  (((hints a [] (named.map fun (N, b) => (N, b.onceData, [], b.once, b.rules))).1.shared a [] (bs.map ([], ·.once))),
    ((hints b T.terms.keys (named.map fun (N, b) => (N, b.data, b.tabs, b.rules, b.once))).1.shared b T.terms.keys (bs.map fun b => (b.tabs, b.rules))))
def guardSide : List String := let X := J.plain T L; let T := J.up T; let hint := Further.rawHint T L once
  need (∀ P ∈ pairAt T L oneSlot, X.toFacts.ok P.ends (Further.cut T L) ∧ X.marked T L = X.spots P.ends (Further.cut T L)) (fun _ => "sizes") ++ sideFaults T L once ++
    T.part.door.spares True (guardFaults guide { files T L with layout := Further.widened L } (X.showing T L) 3 (fun d => hint d (X.showing T L).data ((X.showing T L).each d)) ++
      Filed.side T (Further.widened L) (hint 0 (X.rawData T L) (X.raw T L)) X.filed.1 (X.rawData T L) (X.raw T L))
def JudgeDebts : Prop := Debts (T.guarded (J.meaning T L fun _ => True))
theorem judgeDebts_thin : J.JudgeDebts T.thin L ↔ J.JudgeDebts T L := Iff.rfl
def allFaults : List String := let h := J.told T L once batch
  flatSizes (Further.full T) L ++ need ((L.lineup matches .ten _ ∧ L.laid.length = 1 ∧ (T.verdicts = 4 ∧ T.terms.shut = 0) ∧ J.answer ≠ J.last) ∧ ∀ P ∈ pair T L, Judge.ok P.ends J.length ∧ (J.plain T L).toTelling.ok P.ends (J.laid T L (fun _ => True) P)) (fun _ => "the judge's sizes") ++
    T.part.door.spares (J.JudgeDebts T.thin L ∧ T.model.part.rules.length ≤ 1) (faults guide (flatFiles T L) T.terms (J.branches T L fun _ => True) h.1 h.2 {}) ++ J.guardSide T L once
/-- The request that a judge takes for a text: room for the prompt stands ahead of its tokens. -/
def asked (words : List ℕ) : List ℕ := Behind.joined (Judge.room T.terms.start J.length) words
/-- The requests that the honest judge proves: at the class that says nothing, with room for the prompt. -/
def Asks (r : Request) : Prop := r.scoreClass = 20 ∧ r.Valid T.terms ∧ J.length < r.promptLength ∧ r.text.take J.length = Judge.room T.terms.start J.length
/-- **What a verdict says**: its lower bit is the answer's, and its upper the piece's, in the whole verdict on the text behind the committed prompt. -/
def Tells (w s : List ℕ → ZMod HashCore.F128.p128) (words reply : List ℕ) (verdict : ℕ) : Prop := ∃ P ∈ (pair T L)[L.branch w]?, let g := L.at .guard w s
  ∃ all, P.branch.IsRight (L.at .weight w w) g (Behind.joined (Judge.prompt P.ends J.length g) words) reply all ∧ verdict = (all.testBit 1).toNat + 2 * (all.testBit (T.terms.bits - 1)).toNat
variable {J T L once batch whole}
theorem meaning_eq (c) : J.meaning T L c = Bridge.meaning L.toLayout (J.branches T L c) (J.meaning T L c).Shaped := by
  have kept_format (b) : (kept L (unshared T L) b).Format = b.Format := by unfold kept; split <;> rfl
  unfold meaning pairMeaning Bridge.meaning Whole Format Branched claim IsRight branches
  refine congr (congr (congr (congrArg _ ?_) rfl) ?_) ?_ <;> ext w <;> cases e : (pair T L)[L.branch w]? <;> simp [e, Further.tell, Telling.on, laid, Judge.onto, Judge.sense, kept_format]
  exacts [fun h => absurd (List.getElem?_eq_none_iff.1 e) h.not_ge, fun _ => (List.getElem?_eq_some_iff.1 e).1]
theorem unfiled : (∀ q ∈ (J.plain T L).filed.1, q.2.1 ∈ T.guard.part.book.base) ∧ Gives (T.guard.data.leaves T.guard.part) (J.plain T L).filed.1 (J.plain T L).filed.2 := ⟨nofun, nofun, nofun⟩
theorem place_lt {S : Model} (h : S.flags = T.terms.bits) (x) : (J.plain T L).place x < wide S := Nat.lt_of_le_of_lt (min_le_right ..) (by have : 0 < T.terms.bits := Nat.succ_pos _; simp only [plain, wide]; omega)
theorem debts (c : J.allFaults T L once batch = []) : let S := T.guarded (J.meaning T L fun _ => True); S.Settled ∧ S.Forces := by
  by_cases shut : T.part.door.lets True; · exact (judgeDebts_thin J T L).1 ((Door.spares_open shut).1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).2).1
  simp only [allFaults, guardSide, sideFaults, Door.spares_shut shut, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨⟨flat, ⟨ten, -, ⟨four, free⟩, -⟩, ks⟩, c⟩, ⟨each, side⟩, more, rows⟩ := c; obtain ⟨⟨n, z, ok⟩, maps, forced⟩ := flat_facts _ L flat; replace maps := maps shut
  let N := J.meaning T L fun _ => True; let Gr := (Klv.pairOf T L).toGround
  have g (σ : Leaves (ZMod HashCore.F128.p128)) k R m h : N.Shaped (σ wts) := And.intro (guards_forced (Gr := { Gr with Format := N.Shaped }) (X := files (J.up T) L) rfl prime_eq (pub_leaves _ _) (guarding_owes side.1) side.2.2 σ k R m h) <| And.intro
    (guards_forced (p := HashCore.F128.p128) (X := { files (J.up T) L with layout := Further.widened L }) (g := (J.plain T L).showing (J.up T) L) rfl prime_eq (pub_leaves _ _) ⟨fun _ _ _ => trivial, fun d _ W D h P m => have k := List.mem_of_getElem? m; have o := side.1 _ (List.mem_map_of_mem k)
      Facts.holds o.1 o.2 (each P k).1 (by rw [← (each P k).2]; exact D) (by simpa only [Further.showing, Option.mem_def.1 m, Option.elim] using h), fun _ _ => .none fun _ _ _ _ _ => ⟨nofun, nofun, nofun⟩⟩ more σ k R m h) <| And.intro
    (fun _ _ _ => nofun) (Filed.passes rows unfiled σ k R m h)
  rw [meaning_eq]
  refine soundWith (h := (Klv.pairOf T L).prime) (Gr := Gr) (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩) (E := fun _ => (flatMaps T L).map Maps.Pick.datum) c (pub_leaves _ _)
    (fun _ => ⟨pub_leaves _ _, maps⟩) (pub_leaves _ _) (List.forall_mem_map.2 fun P m => ?_) (fun _ => And.left) (whole_forced side.2.1) g
  obtain ⟨k, u⟩ := ks P m; obtain ⟨x, y, -⟩ := z.2.1 P m
  rw [pair, pairAt, Setup.members, Lineup.plain_members (by revert ten; cases L.lineup <;> rintro ⟨⟩; rfl)] at m; obtain ⟨D, j, rfl⟩ := List.mem_map.1 m
  obtain ⟨f, -, all⟩ := forced D j; have lim := flat_limited T L z.1 ok D j; erw [Model.worked_eq (.inl ((congrArg (·.shut) x).trans free))] at f lim
  have h := pair_owes _ L flat (x := fun _ => T.describe) (y := fun _ => T.data.leaves T.part) D j
  rw [show (Further.full T).terms = _ from x.symm, show (Further.full T).slots = _ from n.symm, ← y] at h
  replace h := Judge.owes (claim := fun _ => True) k f lim (by unfold kept; split <;> rfl) all h fun _ _ => trivial
  rw [← Further.wide_of k.1.2.2.2 rfl] at h
  have := Telling.owes (P := fun _ => True) (Q := fun _ => True) (n := T.verdicts) u (place_lt (J := J) (L := L) (Nat.pow_right_injective le_rfl y))
    ⟨fun W a b _ => h.format W a b, h.one, fun _ _ _ _ _ a b c d e f _ => h.claim _ _ _ _ _ a b c d e f, fun _ _ _ _ _ _ _ a b c d e f g i j k l _ => h.right _ _ _ _ _ _ _ a b c d e f g i j k l⟩ ⟨(one_mul _).symm, by rw [four]; decide⟩
    (fun _ => ⟨fun k => let ⟨q, k, e⟩ := List.mem_map.1 k; absurd (e ▸ (maps.1 q k).1 :) nofun, by simp [Request.own]⟩) (by simp [k.1.2.2.2])
  erw [show _ = T.terms from x, show _ * _ = T.slots from n] at this
  exact ⟨fun W a b => this.format W a b trivial, this.one, fun _ _ _ _ _ a b c d e f => this.claim _ _ _ _ _ a b c d e f trivial, fun _ _ _ _ _ _ _ a b c d e f g i j k l => this.right _ _ _ _ _ _ _ a b c d e f g i j k l trivial⟩
theorem unfed_meaning (c) : J.meaning T.unfed L c = J.meaning T L c := by unfold meaning; rw [← Further.unfed_meaning (T := J.up T)]; rfl
theorem blind (c : indexed T L) (claim) : (T.guarded (J.meaning T L claim)).Blind := fun rows k =>
  ⟨(Further.blind (X := J.plain T L) (T := J.up T) c rows k).1, (Bridge.blind c (S := T.guarded { J.meaning T L claim with Shaped := Bridge.guards T L }) rfl rfl (fun _ => rfl) rows k).2⟩
theorem prompted (ten : L.lineup matches .ten _ ∧ L.laid.length = 1) {c} {s : List ℕ → ZMod HashCore.F128.p128} (h : (J.meaning T L c).Shaped s) (d) : ∀ P ∈ (pair T L)[d]?, Judge.Prompted P.ends J.length (tensors .guard (L.laid.getD d []) s) := by
  have := Further.prompt_fits (T := J.up T) (L := L) (X := J.plain T L) (s := s); revert this h ten; unfold pair pairAt Setup.members; cases L.lineup <;> rintro ⟨⟨⟩, one⟩ h this
  rcases d with _ | _ <;> rintro _ ⟨⟩; exact this one.ge h.2.1 0 _ rfl _ rfl
theorem tells (k : J.allFaults T L once batch = []) {c w s words reply v} (sh : (J.meaning T L c).Shaped s) (h : (J.meaning T L c).IsRight w s (J.asked T words) reply v) (ten : 10 < words.length) :
    (request (J.asked T words) reply).Valid T.terms ∧ J.Tells T L w s words reply v := by
  simp only [allFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at k; obtain ⟨⟨⟨flat, ⟨a, b, -, ne⟩, -⟩, -⟩, -⟩ := k
  obtain ⟨_, m', h⟩ := h; obtain ⟨P, m, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m'); obtain ⟨V, all, r, rfl⟩ := h
  have x : P.ends.toTerms = T.terms := ((flat_facts _ L flat).1.2.1.2.1 P (List.mem_of_getElem? m)).1
  refine ⟨x ▸ V, P, m, all, ?_, ?_⟩
  · have := r (prompted ⟨a, b⟩ sh _ P m) words ten (by rw [x]; rfl); revert this; unfold kept; split <;> exact id
  have : 1 ≤ T.terms.bits - 1 := by unfold Manner.bits; omega
  simp [Telling.bits, plain, number, Further.place, Further.all, Policy.holds, List.lookup, beq_false_of_ne ne.symm, this]

/-! ## The statement -/
variable (J T L whole)
def guards (E : Model) : Safeguards := { question := some ⟨E.question, none⟩, detectors := [(J.answer, .classifier none J.length E.clear none), (J.last, .piece)] }
def numbers (E : Model) (g : Tensors) : SafeguardNumbers (ℕ → ℤ) ℚ := { guardNumbers E g with detector k := { (guardNumbers E g).detector k with prompt := fun j => (E.number g (3 + E.question + j)).toNat } }
/-- The rule on scores has no levels. -/
def statement : Statement := let Z := T.terms
  { stated T L whole with safeguards := (pair T L).head?.elim .any (J.guards ·.ends |>.toTerm), decoding := .scored ⟨Z.vocabulary, Z.rows - Z.question - J.length, Z.start, 0, 0, 0, [], [], 0, 0⟩, clientLearns := (learnt T L).erase .ownScores ++ [.ownBits] }
/-- What the safeguard's frame hashes: the one block of the key's text. -/
@[irreducible] def part (text : String) : String := Dsl.tagged (Dsl.readKey text >>= fun x => match x.1.blocks with | [block] => block.text | _ => .error "")
/-- The rules have the block's numbers. The batch's program names the whole text, and the frames the block and the model. -/
def Named : Prop := (T.terms.question = J.question ∧ J.most ≤ T.terms.rows ∧ (∀ P ∈ pair T L, P.ends.clear = J.clear) ∧ T.terms.start = J.start) ∧ (T.states = digest whole.toUTF8.toList ∧ Last T.guard.frame (part whole)) ∧ Last (modelFrame T L) (Dsl.modelText whole) ∧ tied T L
instance : Decidable (J.Named T L whole) := inferInstanceAs (Decidable (_ ∧ _))
def states : Bool := J.Named T L whole ∧ suits T L whole ∧ (T.terms.rows ≤ rows T L ∧ J.answer ≠ J.last ∧ T.terms.start.getD 0 < T.terms.vocabulary ∧ T.terms.rows = rows T L) ∧ ∀ P ∈ pair T L, (J.guards P.ends).toTerm = (J.statement T L whole).safeguards ∧ P.ends.many = 1 ∧ P.ends.flags = T.terms.bits ∧ P.ends.question = T.terms.question ∧ P.ends.added = T.terms.added
/-- The weights hold a program that the text admits, and the verdict has the bits of the text's detectors on this text. -/
def Judged (w s : List ℕ → ZMod HashCore.F128.p128) (words reply : List ℕ) (verdict : ℕ) : Prop := let S := J.statement T L whole; let r := request words reply
  J.Named T L whole ∧ ∃ P ∈ (pair T L)[L.branch w]?, ∃ read ∈ (programs T L whole)[L.branch w]?, let (a, N) := read (L.at .weight w w)
    (S.format.kind = N.kind ∧ S.Admits N.supports ⟨a, J.guards P.ends, none⟩ ∧ (T.terms.rows ≤ rows T L ∧ rows T L ≤ a.context) ∧ N.Lawful a (rows T L) ∧ Barred (N.meaning a) (rows T L)) ∧
    ∃ bits ∈ (J.guards P.ends).bits (N.meaning a) (numbers P.ends (L.at .guard w s)) (r.text.take r.promptLength) (r.text.drop r.promptLength) r.piece, verdict = number (bits.map (·.2))
variable {J T L whole}
theorem card (h : J.states T L whole) (free : T.terms.shut = 0) {w s words reply v} (F : (pairMeaning T L).Format w) (ten : 10 < words.length) (V : (request (J.asked T words) reply).Valid T.terms) (k : J.Tells T L w s words reply v) : J.Judged T L whole w s words reply v := by
  obtain ⟨named, h, ⟨few, ne, -⟩, each⟩ := of_decide_eq_true h; obtain ⟨⟨⟨_, m, F⟩, _⟩, _⟩ := F; obtain ⟨P, e, all, right, rfl⟩ := k
  obtain rfl := Option.mem_unique m (List.getElem?_map.trans (congrArg _ e))
  obtain ⟨i, rfl⟩ := List.getElem?_eq_some_iff.1 e; have j := (reads h).length_eq ▸ i
  obtain ⟨d, ⟨⟩, ⟨c, -⟩, ⟨⟨y, x₁, x₂, -⟩, x₃, -, x₄⟩, k, z, -, v⟩ := (reads h).get i j _ F; obtain ⟨p₁, one, fl, qu, ad⟩ := each _ (List.getElem_mem i)
  have up : T.terms.upTo (rows T L) = rows T L := if_pos free
  erw [ad, (of_decide_eq_true h).1.2.2.2.1, up] at k z
  have q0 := (of_decide_eq_true h).1.2.2.1; have len := V.2.2.2.2.2.1; have pos := V.2.1
  simp only [asked, Judge.joined_eq ten.le, Request.length, List.length_append, if_neg q0, Judge.room, List.length_cons, List.length_replicate] at len pos
  have cool := Model.hearing_cool (S := (pair T L)[L.branch w].ends) (r := request (Behind.joined (Judge.prompt (pair T L)[L.branch w].ends J.length (L.at .guard w s)) words) reply) (by have := V.2.2.1; rw [asked, Judge.joined_eq ten.le] at this; rw [Judge.joined_eq ten.le]; exact this)
  have told := v _ _ _ _ right ⟨by simp only [Judge.joined_eq ten.le, Request.length, List.length_append]; omega, by
    simp only [Judge.joined_eq ten.le, Request.length, List.length_append, Judge.prompt, List.length_map, List.length_range]; erw [qu, ((of_decide_eq_true h).2.1 _ (List.getElem_mem i)).2.2.2.2]; omega⟩
  erw [cool] at told; obtain ⟨bits, b, rfl⟩ := told ((of_decide_eq_true h).2.1 _ (List.getElem_mem i)).2.2.2.1
  refine ⟨named, _, e, _, List.getElem?_eq_getElem j, ⟨c, ⟨⟨y, x₁, x₂, ?_⟩, ?_, by simp [statement, stated, Policy.rules], x₄⟩, ⟨few, z⟩, k⟩, ?_⟩
  · rw [← p₁]; simp [guards, Term.listOf_eq, Detector.toTerm]
  · obtain ⟨x₃, -⟩ := (Rule.allHold_append ..).1 x₃; obtain ⟨b, x₃⟩ := (Rule.allHold_append ..).1 x₃
    exact (Rule.allHold_append ..).2 ⟨(Rule.allHold_append ..).2 ⟨b, by simp [Safeguards.rules, Safeguards.names, guards, Detector.rules, ne]⟩, by simp [Policy.rules]⟩
  rw [Further.bits_eq rfl] at b; obtain ⟨k, ⟨⟩⟩ := Option.ite_none_left_eq_some.1 b
  simp only [List.get_eq_getElem, List.take_append_drop] at k ⊢; generalize (pair T L)[L.branch w].ends = E at *
  have f : 4 ≤ E.flags ∧ ¬E.polls 1 ∧ ¬E.polls (E.flags - 1) := by unfold Model.polls Model.flags Model.upper; omega
  have tx : (request (Behind.joined (Judge.prompt E J.length (L.at .guard w s)) words) reply).text = Judge.prompt E J.length (L.at .guard w s) ++ (request words reply).text := by rw [Judge.joined_eq ten.le]
  rw [tx, not_or, List.append_assoc] at k
  refine ⟨_, Option.ite_none_left_eq_some.2 ⟨not_or.2 ⟨by rw [List.take_append_drop, ← List.length_eq_zero_iff]; omega, fun y => k.2 (y.trans_le (by rw [List.take_append_drop]; exact (List.sublist_append_right ..).length_le))⟩, rfl⟩, ?_⟩
  rw [Further.number_bit, Further.number_bit, ← fl, List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range, detector, f, one, if_true, if_false, show ¬E.flags - 1 = 1 by omega, show ¬E.flags - 1 = 1 + 1 by omega, Detector.bit, guards, List.zipIdx, List.map, number, List.foldr, List.take_append_drop, tx, Option.all_some]
  erw [decide_eq_false k.2]; rw [Judge.joined_eq ten.le, List.append_assoc]; rfl
def of (x : String × Dsl.Judge) : Judging := ⟨x.2.prompt_length, x.1, "Piece", x.2.max_input, x.2.question_length, x.2.expect, x.2.start_token⟩
/-- The Judge in the text of a block. -/
@[irreducible] def found (part : String) : Option (String × Dsl.Judge) := (Dsl.readBlock (part.drop 7).toString).toOption.bind (·.judge)
/-- The settings in a key's text; the length is 0 if it isn't a judge's. -/
def ofText (text : String) : Judging := (found (part text)).elim ⟨0, "", "", 0, 0, 0, none⟩ of
open Cards Cards.Thin FlashProve FlashProve.Compiler VerifiableInference
variable (J T L once batch whole) (proofs : Run.Proofs)
def ahead (_ : Unit) : Option Ready := let few := fit T L && J.states T L whole; let light := T.thin
  before T (1 / 2 ^ 128) perCheck proofs fun _ => few && ((J.allFaults light.unfed L once batch).isEmpty && grants light)
variable {J T L once batch whole proofs}
theorem parts (yes : (J.ahead T L once batch whole proofs ()).isSome) : fit T L ∧ J.states T L whole ∧ J.allFaults T.unfed L once batch = [] := by
  obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes; have r := (before_ok h).2.2.2.2; simp only [Bool.and_eq_true, List.isEmpty_iff] at r; exact ⟨r.1.1, r.1.2, r.2.1⟩
theorem checked (yes : (J.ahead T L once batch whole proofs ()).isSome) : (T.guarded (J.meaning T L fun _ => True)).Vouched (1 / 2 ^ 128) perCheck ∧ T.pair.calls ≤ 2 ^ 48 ∧ T.slots < 2 ^ 32 := by
  obtain ⟨few, -, r⟩ := parts yes; obtain ⟨R, h⟩ := Option.isSome_iff_exists.1 yes; obtain ⟨⟨a, b⟩, ⟨c, d⟩, -⟩ := vouched (J.meaning T L fun _ => True) h
  have g := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2).2).2; have i := (of_decide_eq_true few).2.2; replace r := debts r; rw [unfed_meaning] at r
  have e := Guarded.debts_at (S := T.guarded (J.meaning T L fun _ => True)) r (fun q m => ⟨(unfed_leaves q m).1, fun _ => ((unfed_leaves q m).2 _).trans rfl⟩) (fun q m => (unfed_leaves q m).imp_right (· _)) (of_decide_eq_true i).1.1
      (fun R m => ⟨(of_decide_eq_true i).2.1 R m, _, List.mem_map_of_mem m, List.filter_subset_self _, List.Subset.refl _⟩) (of_decide_eq_true (of_decide_eq_true a).2.2.2.1.2).2.2.2.2.2.1.2
  exact ⟨⟨a, b, fun s => (e s).1, fun s => (e s).2, c, fun m => ⟨fun _ => grants_ok T g rfl _ _ (blank_plain _ _), d m⟩, blind i _⟩, (of_decide_eq_true few).1, (of_decide_eq_true a).2.1⟩
end Judging
end KL.Says
