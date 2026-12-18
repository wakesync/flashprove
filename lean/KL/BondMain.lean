-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondMain.lean: the program klo, which checks a bond or a twin (KL/FinalRoots). -/
import KL.Main
import KL.BondGroup
import KL.KlpRooms
import KL.FinalRoots
import KL.FinalEntry
import KL.BondCircle
namespace KL.Bond
open KL.Main KL.Klv KL.Bridge KL.Parse KL.Hash KL.Shell Spec FlashProve VerifiableInference
open Quick.Run (L)
/-- The bond's texts hold the root's layout in the role laid. -/
def rootOf (B : Papers) (laid : ByteArray) (proofs : Run.Proofs) : Root := ⟨B, proofs, (Parse.read Layout laid).toOption.getD ⟨[], []⟩⟩
variable (guard log : Bool) (text : Option String) (tokens : String) (proofs : Run.Proofs) (root own : Commitment) (x : Cards.Rooted.Files) (pin pin' : ByteArray) (src src' : Sources)
/-- The statement of the plan's spec, or none, if that passes its check. -/
def statement (T : Papers) (Y : Setup) : Option (Option StatementLanguage.Statement) :=
  if Entry.stated text T Y then some (text.map fun a => if Says.states T Y a then Says.stated T Y a else Says.Menu.stated T Y a) else (Entry.further text tokens T Y).map fun q => some (q.1.statement T Y q.2)
/-- A safeguard's root names no text. -/
def Speaks (R : Root) (_ : Option StatementLanguage.Statement) : Prop := guard → ¬", states ".toUTF8.toList <:+: R.papers.model.frame
instance decides (R S) : Decidable (Speaks guard R S) := by unfold Speaks; infer_instance
/-- The root's proofs and the batch hash their programs first. The plan's programs draw the plan's kinds; a bond names the plan's index, and a twin has none. -/
def hashed (T : Papers) (R : Root) : Bool := let P := { R.on T guard with indexFrame := if guard then T.indexFrame else R.papers.indexFrame }; let own := Bridge.movesOf (if guard then T.guard else T.model)
  (tiedAt src' P (!guard).toNat && tiedAt src' P 2) &&
  decide (((R.half guard).bound.length = 192 ∧ P.describe.length = 128) ∧ copyCodes src' = (some (P.pair.codeAt true), some (P.pair.guard.codeAt true)) ∧
    drawnKinds P.kinds own = drawnKinds T.kinds own ∧ (guard = false → R.papers.index = {}))
def farPlain (Y : Setup) : Bool := match Y.lineup with | .menu P D => P.far → Menu.plain (Menu.families D) | _ => true
/-- The pinned texts of plan and bond, behind klv's test that the plan's proofs hash their programs, and the checks that stand beside the cards. -/
def onTexts {β : Type} (no : β) (go : Papers → Setup → Root → β) : β := pinned no (fun T laid => if Entry.hashed src T && farPlain (laidBy laid) then pinned no (fun B l => let Y := laidBy laid; let R := rootOf B l.1 proofs
  (statement text tokens T Y).elim no fun q => if Speaks guard R q ∧ Listed.listed (R.on T guard) proofs ∧ hashed guard src' T R then go T Y R else no) pin' src' else no) pin src
/-- The plan's proofs hash their programs first. -/
theorem onTexts_hashed {β : Type} (no : β) (go) : onTexts guard text tokens proofs pin pin' src src' no go = no ∨ ∃ T, papers src = .ok (T, true) ∧ (Entry.hashed src T && farPlain (laidBy (laidOf src))) := by
  unfold onTexts
  obtain e | ⟨-, T, b, e⟩ := pinned_eq no _ pin src <;> rw [e]; · exact .inl rfl
  split; exacts [.inr ⟨T, b, ‹_›⟩, .inl rfl]
theorem onTexts_eq {β : Type} (no : β) (go) : let a := onTexts guard text tokens proofs pin pin' src src' no go
    a = no ∨ L (pinOf src) = L pin ∧ L (pinOf src') = L pin' ∧ ∃ T B, papers src = .ok (T, true) ∧ papers src' = .ok (B, true) ∧ let Y := laidBy (laidOf src); let R := rootOf B (laidOf src').1 proofs
      ∃ q ∈ statement text tokens T Y, (Speaks guard R q ∧ Listed.listed (R.on T guard) proofs ∧ hashed guard src' T R) ∧ a = go T Y R := by
  intro a; unfold a onTexts
  obtain e | ⟨u, T, b, e⟩ := pinned_eq no _ pin src <;> rw [e]; · exact .inl rfl
  split; swap; · exact .inl rfl
  obtain e | ⟨c, B, d, e⟩ := pinned_eq no _ pin' src' <;> rw [e]; · exact .inl rfl
  dsimp only
  cases s : statement text tokens T (laidBy (laidOf src)); · exact .inl rfl
  rw [Option.elim_some]; split; swap; · exact .inl rfl
  exact .inr ⟨u, c, T, B, b, d, _, s, ‹_›, rfl⟩
/-- What a yes leaves open. -/
def limit (R : Root) (Y : Setup) : String := if !guard && R.alone then if R.whole Y then "ROWS ALONE: all tensors are the same, but no function is named" else s!"ROWS ALONE: no function is named, and nothing is said of the branch or of {(Y.laid.zipWith (fun E E' => E.countP (!covers .weight [·] E')) R.layout.laid).sum} tensors" else ""
/-- **The programs**: on the texts; what keeps the checks of the texts; and on what is kept. -/
def check : Bool × String := onTexts guard text tokens proofs pin pin' src src' (false, "") fun T Y R => (Cards.Rooted.verifier T Y (some R) guard log root own x, limit guard R Y)
def keep (note : String) : Option ByteArray := onTexts guard text tokens proofs pin pin' src src' none fun T Y R => keepOn (writeKept · ++ (note ++ limit guard R Y).toUTF8) readKept (R.on T guard).thin (R.ahead T Y guard ())
def zeroRequest : List Token × List Token := (List.replicate 11 0, [0])
/-- The line of a bond or twin whose plans pass, and that of a plan or room. -/
def lined (Z : Scrolls) : Option Twin := onTexts guard text tokens proofs pin pin' src src' none fun T Y R =>
  if (R.ahead T Y guard ()).isSome && (R.planned T guard Z Z (tier (R.on T guard).pair) && R.beside T guard zeroRequest) then some (twinOf (L pin) guard T R (scrolls guard Z Z)) else none
def standing (X : Scrolls) : Option Stand := pinned none (fun T laid => let Y := laidBy laid; if Entry.hashed src T then some (standOf (L pin) T X (Entry.stated text T Y || (Entry.further text tokens T Y).any (·.1.fixes.idle))) else none) pin src
def plans (Z : Scrolls) : Bool := (lined guard text tokens proofs pin pin' src src' Z).isSome
def onKept (digest a : ByteArray) : Bool := (if L (blake false a) = L digest then readKept a else none).any fun k => let c := order guard (root, own); let said := k.run log c.1 c.2 x.shared none (some x.later) [x.client] x.evidence
  said.1.headD false && (said.2.bind (·.lookup (Compiler.number (((L x.client.2.2).drop 1).take 4)))).isSome
/-- **On the texts of a setup** the answer is no, or that of the check in KL/FinalRoots. Without klv's yes on the pin there is no setup, and klv says no to all. -/
theorem check_eq (setup : Final.Setup) (read : setup.Read pin src text tokens) : let a := check guard log text tokens proofs root own x pin pin' src src'
    a.1 = false ∨ L (pinOf src') = L pin' ∧ ∃ B, papers src' = .ok (B, true) ∧ let R := rootOf B (laidOf src').1 proofs
      a = ((Final.compares setup (some R) guard root own (x.given guard root own)).evaluate blake2b, limit guard R setup.layout) ∧
      ∃ q ∈ statement text tokens setup.schedules setup.layout, Speaks guard R q ∧ Listed.listed (R.on setup.schedules guard) proofs ∧ hashed guard src' setup.schedules R := by
  obtain e | ⟨-, c, T, B, b, d, q, m, k, e⟩ := onTexts_eq guard text tokens proofs pin pin' src src' (false, "") fun T Y R => (Cards.Rooted.verifier T Y (some R) guard log root own x, limit guard R Y)
  · exact .inl (congrArg (·.1) e)
  cases read.read.1.symm.trans b; rw [read.read.2] at m e
  exact .inr ⟨c, B, d, e.trans (congrArg (·, _) (Final.compares_eq ..)), q, m, k⟩
/-- **The printed limit**: so many batches a copy of the plan serves beside this bond or twin (KL/FinalRideRoom). -/
def batchesBeside (T : Papers) (X : Scrolls) (R : Root) : ℕ := Scrolls.opens T.pair * X.serves T.pair / max (Scrolls.opens T.pair) (Scrolls.opens (R.on T guard).pair) - 2
theorem lined_gives (setup : Final.Setup) (read : setup.Read pin src text tokens) {X Z line} (yes : lined guard text tokens proofs pin pin' src src' Z = some line) (same : scrolls guard X Z = scrolls guard Z Z) :
    ∃ B, papers src' = .ok (B, true) ∧ let R := rootOf B (laidOf src').1 proofs; line = twinOf (L pin) guard setup.schedules R (scrolls guard X Z) ∧
      (R.ahead setup.schedules setup.layout guard ()).isSome ∧ R.planned setup.schedules guard X Z (tier (R.on setup.schedules guard).pair) ∧ R.beside setup.schedules guard zeroRequest := by
  obtain e | ⟨-, -, T, B, b, d, _, -, -, e⟩ := onTexts_eq guard text tokens proofs pin pin' src src' none fun T Y R =>
    if (R.ahead T Y guard ()).isSome && (R.planned T guard Z Z (tier (R.on T guard).pair) && R.beside T guard zeroRequest) then some (twinOf (L pin) guard T R (scrolls guard Z Z)) else none
  · cases yes.symm.trans e
  cases read.read.1.symm.trans b; rw [read.read.2] at e
  obtain ⟨u, v⟩ := Option.ite_none_right_eq_some.1 (e.symm.trans yes)
  exact ⟨B, d, same ▸ (Option.some.inj v).symm, by simpa only [Root.planned, same] using (Bool.and_eq_true_iff.1 u).imp_right Bool.and_eq_true_iff.1⟩
/-- **A yes to the plans** gives the premises of rootsBind and bondsServeAndHide, and a Tied, for a provider with these plans of the shared stack. -/
theorem plans_give (setup : Final.Setup) (read : setup.Read pin src text tokens) {X Z} (yes : plans guard text tokens proofs pin pin' src src' Z) (same : scrolls guard X Z = scrolls guard Z Z) :
    ∃ B, papers src' = .ok (B, true) ∧ let R := rootOf B (laidOf src').1 proofs
      (R.ahead setup.schedules setup.layout guard ()).isSome ∧ R.planned setup.schedules guard X Z (tier (R.on setup.schedules guard).pair) ∧ R.beside setup.schedules guard zeroRequest :=
  let ⟨_, e⟩ := Option.isSome_iff_exists.1 yes; (lined_gives guard text tokens proofs pin pin' src src' setup read e same).imp fun _ => And.imp_right And.right
/-- **Behind one's own keep**, the program answers as on the texts. -/
theorem onKept_eq {note a} (h : keep guard text tokens proofs pin pin' src src' note = some a) : onKept guard log root own x (blake false a) a = (check guard log text tokens proofs root own x pin pin' src src').1 := by
  unfold keep at h; unfold check onTexts at *
  obtain e | ⟨u, T, b, e⟩ := pinned_eq none _ pin src <;> rw [e] at h; · cases h
  split at h; swap; · cases h
  rename_i y
  obtain e | ⟨c, B, d, e⟩ := pinned_eq none _ pin' src' <;> rw [e] at h; · cases h
  simp only [pinned, u, c, b, d, y, if_true] at h ⊢
  cases s : statement text tokens T (laidBy (laidOf src)) <;> rw [s] at h; · cases h
  rw [Option.elim_some] at h ⊢; split at h; swap; · cases h
  rw [if_pos ‹_›]
  simp only [keepOn, Option.bind_eq_some_iff, keptOf_thin, Option.ite_none_right_eq_some, Option.some.injEq] at h
  obtain ⟨K, h, r, rfl⟩ := h
  simp only [onKept, if_true, r, Option.any_some, (kept_eq ..).2.1, Cards.Rooted.verifier, Option.elim_some, Root.verifier, show Root.ahead _ _ _ _ = fun _ => some K from funext fun _ => h]
/-! ## Exit codes of a twin -/
def farNoted (note : String) : Bool := (note.splitOn ", ")[2]? = some "far"
/-- 0 under a root that names the frame of the weights, 2 for rows alone. -/
def exit (said named : Bool) : UInt32 := if !said then 1 else if named then 0 else 2
/-- **klo keep**: as keep, in the form that klo seal asks, and the note tells the ending and the kind of root. -/
def keepTold (note : String) : Option ByteArray := onTexts false text tokens proofs pin pin' src src' none fun T Y R =>
  (keepOn (writeKept · ++ (note ++ limit false R Y).toUTF8) readKept (R.on T false).thin (R.ahead T Y false ())).filter fun a => farNoted (Entry.noteOf a) = Y.lineup.afar ∧ (Entry.noteOf a).endsWith ". " = !R.alone ∧ (onceTied R.papers.guard ∧ R.papers.guard.part.near = none ∧ (readKept a).any (·.formedOnce)) ∧ onceTied T.model
theorem keepTold_eq {note a} (h : keepTold text tokens proofs pin pin' src src' note = some a) : keep false text tokens proofs pin pin' src src' note = some a ∧
    ∃ B, papers src' = .ok (B, true) ∧ farNoted (Entry.noteOf a) = Entry.farIn src ∧ (Entry.noteOf a).endsWith ". " = !(rootOf B (laidOf src').1 proofs).alone ∧ onceTied B.guard ∧ B.guard.part.near = none ∧ (readKept a).any (·.formedOnce) := by
  unfold keepTold at h
  obtain e | ⟨T', b', y⟩ := onTexts_hashed false text tokens proofs pin pin' src src' none _; · rw [e] at h; cases h
  obtain e | ⟨u, c, T, B, b, d, q, s, k, e⟩ := onTexts_eq false text tokens proofs pin pin' src src' none _ <;> rw [e] at h; · cases h
  cases b.symm.trans b'
  obtain ⟨h, n⟩ := Option.filter_eq_some_iff.1 h
  refine ⟨.trans ?_ h, B, d, (of_decide_eq_true n).imp_right (.imp_right (·.1))⟩
  simp only [keep, onTexts, pinned, u, c, b, d, y, if_true, show _ = some q from s, Option.elim_some, if_pos k]
/-- **klo seal**: the kept file under the stamp (tag and seal) of the weights' one-time program. The note stays. -/
def sealing (digest a stamp : ByteArray) : Option ByteArray := (if L (blake false a) = L digest then readKept a else none).bind fun k => let T := k.papers
  (if stamp.size = T.model.stampLength then told "form" (k.sealedOnce (L stamp) []) else none).bind fun k' =>
    if (told "seal" ((some ()).filter fun _ => Entry.stampPasses T.kinds T.model k.model stamp)).isSome then
      let b := writeKept k' ++ (Entry.noteOf a).toUTF8; if readKept b = some k' ∧ Entry.noteOf b = Entry.noteOf a then some b else none else none
/-- Keep and seal, in one call. -/
def keptSealed (note : String) (stamp : ByteArray) : Option ByteArray := (keepTold text tokens proofs pin pin' src src' note).bind fun a => sealing (blake false a) a stamp
theorem limit_eq (R Y) : limit false R Y = "" ↔ ¬R.alone := by
  unfold limit; cases R.alone; · simp
  simp only [Bool.not_false, Bool.and_self, if_true, not_true, iff_false]; split; · decide
  exact fun e => absurd (String.append_eq_empty_iff.1 e).2 (by decide)
/-- Untrusted: terms that read none of these runs of rows, at the rows that are left. -/
def without (gaps : List (ℕ × ℕ)) (ts : List Term) : Option (List Term) := ts.mapM fun t => ({ t with fs := · }) <$> t.fs.mapM fun
  | (.leaf i, [a, b]) => if gaps.any fun g => g.1 ≤ b.most ∧ b.c < g.1 + g.2 then none else some (.leaf i, [a, { b with c := b.c - ((gaps.filter (·.1 < b.c)).map (·.2)).sum }])
  | f => some f
def usage : String := "klo: checks by a twin that an ID of weights has the rows of a root. Options are words KEY=VALUE; -v tells more. KIND is twin, and BOND its schedule.

  klo keep KIND PLAN BOND KEPT pin= b.pin= TEXTS        check the texts once, write KEPT, print its digest
  klo seal KEPT SEAL OUT kept=                          check the seal of the index of the weights' one-time program, write OUT with it and without the tapes
  klo kept OUT kept= root= own= FILES                   check a twin
  klo KIND PLAN BOND pin= b.pin= root= own= TEXTS FILES [oseal=]    check all at once; the seal lies beside once= unless named
  klo plans KIND PLAN BOND pin= b.pin= TEXTS [line=]    check the honest prover's plans, which lie beside the schedules; write the bond's line
  klo seat PLAN OUT pin= TEXTS                          write the line of a plan or room that klq or klr passes
  klo circle LINE .. room:LINE .. I:J:LINE ..           plans under common roots: members from 0 (a kit by the room on roster's first line), further rooms, bonds of member I on root J
  klo group LINE .. room:LINE .. I:J:LINE ..            the same for twins alone, with the count of batches a copy that the service keeps; exit 2 unless all lay their weights alike and fix no part, which first rooms need
  Tools, with no theorem; the yes of ahead, and of kept on a toy, is exit 4; pin, toy and root only print or write:
  klo pin KIND BOND TEXTS                               print the pin of the bond's texts
  klo ahead KIND PLAN BOND TEXTS                        print the checks of the texts, one by one
  klo toy KIND PLAN BOND KEPT TEXTS                     keep a toy, at any error; kept then says TOY
  klo root model|rows LAID OUT n len e slack skip rows tail [question 0 manner heats members | without=FIRST:COUNT,..]   write the root's layout, print its digest

  PLAN    the batch's schedule, as for klv
  TEXTS   the plan's, as for klv, with spec= files=; and b.laid= (from klo root), b.proofs=, b.gonce= b.glink=
  FILES   weights= names= gweights= gnames= [linked= glinked=] in the order of the bond's stacks, batch= receipts= (one line, with its request and opening; bits must be there and aren't compared)
  root= is the ID that was told, own= the plan's. A yes counts beside klv's yes on the same pin=, under the same seals; twin and root have no index.
  Hiding beside roots: a copy serves at most the batches that plans prints.
  circle and group check the lines that they are given: name all rooms and bonds, and each root by one number. par=FILE,.. (one a member) also tests the number of proofs in the parameters.
  For rooms the limit is the one printed for the room on the first line of klr roster.
  A twin's root lists all tensors and names the frame of the weights, unless its frame says «rows alone».

Exit: 0 YES; 2 YES for rows alone; 1 NO; 3 NO ANSWER; 4 a tool's yes."
section
variable [Main.Built]
/-- A line serves only the build that wrote it. -/
def lineIn (α : Type) [Text α] (a : String) : Option α := (a.dropPrefix? s!"klo {Main.Built.sum}\n").bind fun x => (Parse.read α x.toString.toUTF8).toOption
def lineFrom (α : Type) [Text α] (file : String) : IO α := do (lineIn α (← Shell.text file)).elim (wrong s!"{file} isn't such a line of this build") pure
def lineOut {α : Type} [Text α] [DecidableEq α] (out : String) (x : α) : IO Unit := do
  let a := s!"klo {Main.Built.sum}\n{put x}\n"; if lineIn α a ≠ some x then wrong "the line doesn't read back"
  Shell.fresh out; write out a.toUTF8
def run (args : List String) : IO UInt32 := do
  let (words, plain) := (args.filter (· ≠ "-v")).partition (·.contains '='); let t ← IO.monoMsNow
  if "bond" ∈ plain.take 2 ∨ plain.take 2 = ["root", "guard"] then wrong "a safeguard has no root"
  if let "root" :: kind :: file :: out :: more := plain then
    let (U, l) := readSetup (← read file); let Y := laidAt U l; let n (i) (d := 0) := (more[i]?.bind String.toNat?).getD d; let C : Code := ⟨n 0, n 1, n 2, n 3, n 4⟩
    let gaps := (words.flatMap fun w => ((w.drop 8).toString.splitOn ",").map fun s => (s.splitOn ":").map (·.toNat?.getD 0)).map fun l => (l.headD 0, l.getD 1 0)
    let X : Layout := ⟨(without gaps Y.word).getD [], (Y.only .weight).map (·.filterMap fun x => if gaps ≠ [] ∧ x.n.key ∈ ["unused", "tidy"] then none else (without gaps x.body).map ({ x with body := · }))⟩
    write out (put X).toUTF8
    IO.println s!"tensors by branch {X.laid.map (·.length)}\n{String.fromUTF8! (hexDigest (if kind = "rows" then X.bytes .weight C (n 5) (n 6) X.laid.length else
      Y.reading false C (n 5) (n 6) (l.foldl (max · <| ·.branch + 1) 0) ⟨n 7 23, n 9 % 2 = 1, n 10, n 11, n 9 / 2 % 4, n 9 / 8 % 2 = 1, n 9 / 16 % 2 = 1, n 9 / 32 % 2 = 1, Ends.lengthOf (n 9 / 64 % 1024), .ofWord (n 9 / 2 ^ 16), none⟩ 0)).toByteArray}"
    return 0
  let stamp (a : Option ByteArray) (frame : Compiler.Bytes) := a.elim .empty (stamped frame)
  let indexLine (a : ByteArray) := s!"oindex {((Entry.firstPart a).bind (·.model.sealedAs)).elim "none" Main.hex}"
  if let ["seal", file, sealed, out] := plain then
    let l ← keyed ["kept"] words; let (d, a, s) := (← digest (l.lookup ·) "kept", ← read file, ← read sealed true (2 ^ 20)); Shell.fresh out
    unless ["", "TOY "].any fun toy => (Entry.noteOf a).startsWith s!"{toy}twin, build {Main.Built.sum}," do wrong s!"{file} isn't a kept file of this build"
    unless L (blake false a) = L d do wrong s!"{file} has another digest"
    let frame := (Entry.firstPart a).elim [] (·.model.indexFrame); if frame.isEmpty then wrong s!"{file} waits for no seal"
    let x := stamp s frame; IO.println s!"oindex {Main.hex (L (x.extract 0 32))}"
    let some b ← IO.lazyPure fun _ => sealing d a x | IO.println "NO"; return 1
    return ← written out b t
  let l ← keyed (["oseal", "pin", "b.pin", "root", "own", "kept", "spec", "files", "line", "par"] ++ textKeys ++ textKeys.map ("b." ++ ·) ++ ["batch", "receipts"] ++ onceKeys) words; let opt := (l.lookup ·)
  let theirs (k : String) := opt ("b." ++ k) <|> if k ∈ programs ∧ !k.startsWith "g" then opt k else none
  let id (k : String) : IO Commitment := do let n := Compiler.number (L (← digest opt k)); pure (n.testBit ·)
  let files : IO Cards.Rooted.Files := do
    let [.ok o] := (← Main.theirs (← needed opt "receipts")).map (json · >>= Main.own) | Shell.refuse "there must be one receipt, with its request"
    let x := Entry.asked (← sentOf opt) o; pure ⟨← sharedOf opt, ← laterOf opt, x.client, [x.opening]⟩
  if let a :: b :: _ := plain then unless a ∈ ["kept", "seat", "circle", "group", "twin"] ∨ b = "twin" do wrong usage
  match plain with
  | ["pin", _, file] => IO.println (Main.hex (L (pinOf (← sources file theirs)))); return 0
  | ["ahead", _, plan, file] =>
    let (src, src') := (← sources plan opt, ← sources file theirs)
    let (T, _) ← IO.ofExcept (papers src); let (B, _) ← IO.ofExcept (papers src'); let Y := laidBy (laidOf src); let R := rootOf B (laidOf src').1 (← proofsOf file theirs); let S := R.on T false
    IO.println s!"{R.pairs.length} pairs; plain {yes (R.plain T false)}: root {free (R.half false).part}, batch {free S.part}, plan {formless T.model.part false}"
    for (E, E') in Y.laid.zip R.layout.laid do
      IO.println s!"{E'.length} tensors; not carried {((E'.filter fun y => !carries R.pairs .weight E [y]).map fun y => (y.n.layer, y.n.key)).take 9}; left out {(E.filter fun x => !covers .weight [x] E').map fun x => (x.n.layer, x.n.key)}"
    let ends (h : Half) (a : List UInt8) := h.frame.drop (h.frame.length - 64) == hexDigest a
    IO.println s!"frames: plan {tied T Y}, root {ends R.papers.guard (R.bytes T Y)}; index: sizes {S.pair.indexed}, risk {decide (S.pair.risk ≤ strung)}, data {S.agreed}, grants {grants S.thin}"
    let (text, tokens) ← statementOf opt
    IO.println s!"spec {(statement text tokens T Y).map fun q => decide (Speaks false R q)}, lines of matrices {Listed.listed S R.proofs}, programs as hashed {hashed false src' T R}, the plan's {Bridge.firstTied src T}"
    IO.println s!"line-up {Y.title}; frame, tensors and word {yes (R.fits T Y false)}, whole {yes (R.whole Y)}, {← since t}"
    let all := (R.ahead T Y false ()).isSome && Bridge.firstTied src T; IO.println s!"all {yes all}, {← since t}"; return if all then 4 else 1
  | ["plans", _, plan, file] =>
    let (src, src') := (← sources plan opt, ← sources file theirs); let (Z, proofs) ← Klp.whole file theirs
    let (T, _) ← IO.ofExcept (papers src); let R := rootOf (← IO.ofExcept (papers src')).1 (laidOf src').1 proofs; let S := (R.on T false).pair; let (text, tokens) ← statementOf opt
    let line := lined false text tokens proofs (← digest opt "pin") (← digest opt "b.pin") src src' Z; let said := line.isSome
    unless said do IO.println s!"beside the batches {yes (R.beside T false zeroRequest)}, plans alone {yes (Klv.honest (R.on T false) (scrolls false Z Z) proofs (tier S))}, places apart {apart (R.pairs.map .swap) R.papers.guard.shape}"
    let (X, _) ← Klp.whole file fun k => if k ∈ programs then opt k else theirs k
    if let (some x, some out) := (line, opt "line") then lineOut out x
    IO.println s!"plans {yes said}, bonds a copy {(scrolls false Z Z).serves S}, batches a copy beside it {batchesBeside false T X R}, first bytes {Main.hex (L (blake false R.papers.describe.toByteArray))}, {← since t}"; return if said then 0 else 1
  | ["seat", plan, out] =>
    let (pin, src) ← pinnedTexts plan opt; let (X, _) ← Klp.whole (← needed opt "once") fun k => if k = "again" then none else opt k
    let (text, tokens) ← statementOf opt; plainly src
    let some x := standing text tokens pin src X | Shell.refuse "the texts don't pass"
    lineOut out x; IO.println s!"batches a copy {x.seat.serves} at {x.seat.opens} places, no fixed part {yes x.loose}, {← since t}"; return 0
  | "circle" :: more | "group" :: more =>
    let seats (f : List String → Option String) := (more.filterMap (f <| ·.splitOn ":")).mapM (lineFrom Stand)
    let (members, rooms) := (← seats fun | [a] => a | _ => none, (← seats fun | ["room", a] => a | _ => none).map (·.seat))
    let twins ← (more.filterMap fun w => match w.splitOn ":" with | [i, j, a] => do pure (← i.toNat?, ← j.toNat?, a) | _ => none).mapM fun (i, j, a) => do pure (i, j, (← lineFrom Twin a).shut)
    let bonds := straps twins; let whole := plain.head? = some "group"
    unless members.length + rooms.length + bonds.length = more.length ∧ bonds ≠ [] do wrong usage
    for (x, i) in members.zipIdx do IO.println s!"member {i}, pin {Main.hex x.seat.pin}, batches a copy {batchesOf bonds i x.seat}{if whole then s!", of which the service takes {served twins i x}; no fixed part {yes x.loose}" else ""}"
    for (i, j, b) in bonds do IO.println s!"{if b.guard then "bond" else "twin"} of member {i} on root {j}: {placesOf bonds (·.2.1 = j)} places of {b.places * b.serves}"
    let want ← ((opt "par").elim [] (·.splitOn ",")).mapM fun f => do (Klp.Rooms.wanted (← Shell.text f)).elim (wrong s!"{f} has no parameters") (pure ·.1)
    unless want = [] ∨ want.length = members.length do wrong "par= takes one file a member"
    let roomy := (members.zipIdx.zip want).all fun ((x, i), n) => within x.seat.serves (if whole then served twins i x else batchesOf bonds i x.seat) n
    unless want = [] do IO.println s!"each copy serves the proofs of its parameters: {yes roomy}"
    let said := roomy && if whole then group members rooms twins else circle (members.map (·.seat)) rooms bonds; let flat := ¬whole ∨ level members twins
    IO.println s!"{yes said}{if whole then s!", level {yes flat}" else ""}"; return if said then if flat then 0 else 2 else 1
  | ["keep", _, plan, file, out] =>
    let (text, tokens) ← statementOf opt; Shell.fresh out
    let src ← sources plan opt
    let some a := (if (src "once.keyed").isSome then keepTold else (keptSealed · · · · · · · · .empty)) text tokens (← proofsOf file theirs) (← digest opt "pin") (← digest opt "b.pin") src (← sources file theirs)
      s!"twin, build {Main.Built.sum}, {if Entry.farIn src then "far, " else ""}pins {← needed opt "pin"} {← needed opt "b.pin"}, no spec of its own. " | Shell.refuse "klo ahead tells which check fails"
    written out a t
  | ["toy", _, plan, file, out] =>
    Shell.fresh out
    let S := (rootOf (← IO.ofExcept (papers (← sources file theirs))).1 .empty ⟨[], [], []⟩).on (← IO.ofExcept (papers (← sources plan opt))).1 false
    let some a := keepOn (writeKept · ++ s!"TOY twin, build {Main.Built.sum}, ".toUTF8) readKept S.thin (prepared S true (2 ^ 64) (2 ^ 64)) | Shell.refuse "the kernel refuses the schedules"
    written out a t
  | ["kept", file] =>
    discard (keyed (["kept", "root", "own", "batch", "receipts"] ++ onceKeys) words)
    let a ← read file; let note := Entry.noteOf a; let toy := if note.startsWith "TOY " then "TOY " else ""
    unless note.startsWith s!"{toy}twin, build {Main.Built.sum}," do wrong s!"{file} isn't a kept file of this build"
    unless L (blake false a) = L (← digest opt "kept") do wrong s!"{file} has another digest"
    if Entry.waitsAll a then wrong s!"{file} needs its seal: klo seal"
    IO.println (indexLine a)
    let said := onKept false ("-v" ∈ args) (← id "root") (← id "own") (← files) (← digest opt "kept") a
    IO.println s!"{note}\n{if Main.fromText note then "its programs are said to be from the text, which no keep checks\n" else ""}{toy}{yes said}, {← since t}"; return if said ∧ toy ≠ "" then 4 else exit said (note.endsWith ". ")
  | [kind, plan, file] =>
    unless kind = "twin" do wrong usage
    let (text, tokens) ← statementOf opt; let src ← sources plan opt; let far := Entry.farIn src
    let s ← sealAt (opt "oseal") (opt "once"); let (root, own, x) := (← id "root", ← id "own", ← files)
    if s.isSome ≠ (src "once.keyed").isSome then wrong (if s.isSome then "oseal= has no place here: the program has no index" else "the weights' one-time program has an index: oseal= is needed")
    let y := stamp s (keyedIn (src "once.keyed")).2; IO.println s!"oindex {if s.isSome then Main.hex (L (y.extract 0 32)) else "none"}"
    let some a := keptSealed text tokens (← proofsOf file theirs) (← digest opt "pin") (← digest opt "b.pin") src (← sources file theirs) s!"twin, build {Main.Built.sum}, {if far then "far, " else ""}on the texts, no spec of its own. " y
      | IO.println s!"NO, {← since t}"; return 1
    let said := onKept false ("-v" ∈ args) root own x (blake false a) a; let note := Entry.noteOf a
    IO.println s!"{note}\n{yes said}, {← since t}"; return exit said (note.endsWith ". ")
  | _ => IO.println usage; return 3
end
def built : Main.Built := ⟨checksum% run⟩
def main : List String → IO UInt32 := start (@run built)
end KL.Bond
