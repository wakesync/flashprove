-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Tools.lean: the program klt, tools for those who plan and prove. No theorem speaks of its answers. -/
import KL.Main
import KL.TapeMain
namespace KL.Main
open KL.Run KL.File KL.Hash KL.Act KL.Klv KL.Parse HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped NNRat

def idOf (h : Half) (given : Option String) (w : ByteArray) : Bytes := given.elim (hashL (blake true) (tagged 7 (h.frame ++ L (w.extract 2 34)))) fun s => L (unhex s)
/-- Not proved: the head of a weights file, taken on trust. -/
def trustedLink (h : Half) (guard : Bool) (id : Bytes) (w n : ByteArray) : Link ℕ := let hash := hashL (blake true); let head := L (w.extract 0 (98 + 32 * h.rows)); let n := L (n.extract 0 36)
  let c := (h.committed guard).copy
  if w.isEmpty then ⟨[], [], ([], [])⟩ else ⟨id ++ hash (tagged 9 head) ++ hash (tagged 9 n), [(c.1, c.2, n.drop 4)], (head.drop 66, [])⟩
def tell (said : List Bool) : String := s!"clients: {said.count true} pass, {said.count false} fail {(said.zipIdx.filter (!·.1)).map (·.2)} (a test, no theorem)"
def passes (b : Bool) : String := if b then "passes" else "fails"
/-- Without the client's own file, the prover's lines are taken for it. A toy without a safeguard has no bits. -/
def anyClients (opt : String → Option String) : IO (List Asked) := do
  let lines ← (← theirs (opt "receipts")).mapM fun l => IO.ofExcept do
    let j ← json l; pure (if (j.getObjValD "opening").isNull then (j.setObjVal! "opening" "").setObjVal! "bits" (0 : ℕ) else j)
  if (opt "requests").isSome then pure ((← ownOf opt).map (Entry.asked (lines.filterMap (sent · |>.toOption)))) else lines.mapM fun j => IO.ofExcept do
    let j := j.setObjVal! "number" (0 : ℕ); pure (Entry.asked [← sent j] (← own j))
def verify (whole log : Bool) (file : String) (opt : String → Option String) : IO UInt32 := do
  let (T, safe) ← texts file opt
  let bytes := bytesAt opt
  let (f, asked) := (← sharedOf opt, ← anyClients opt); let all := asked.map (·.client)
  let shown := ((asked.filter (!·.opening.isEmpty)).map (·.veiled)) ++ (← veiledOf opt); let evidence := if T.index = {} ∧ whole then [] else shown.map (·.opening)
  let right (read : Option (List (ℕ × ℕ))) : Bool := evidence.isEmpty ∨ read = some (shown.map fun x => (x.slot, x.bits))
  let sealed ← if T.open then some <$> Shell.read ((opt "seal").getD (file ++ ".seal")) else pure none
  let under (k : Kept) (s : ByteArray) := (told "form" (k.sealed (L s))).filter fun _ => (told "seal" ((some ()).filter fun _ => Seal.check T.kinds T.index T.part T.data (Public.front k.batch.1.ops) T.indexFrame s)).isSome
  let seals ← onceSeals opt; let stamp (guard : Bool) := bif guard then seals.2.elim .empty (stamped T.guard.indexFrame) else seals.1.elim .empty (stamped T.model.indexFrame)
  let underAll (k : Kept) (s : ByteArray) := let all := s ++ stamp false ++ stamp true; (told "form" (k.sealedAll (L all))).filter fun _ => Entry.sealsPass k all
  if whole then
    let t ← IO.monoMsNow; let bits (k : String) (d : ℤ) := ((opt k).bind (·.toInt?)).getD d
    let (id, id') := (idOf T.model (opt "id") f.weights, idOf T.guard (opt "gid") f.guardWeights)
    let proofs ← proofsOf file opt
    let (round, total) : ℚ≥0 × ℚ≥0 := (1 / 2 ^ bits "round" 128, 1 / 2 ^ bits "total" 119)
    IO.println s!"ID {hex id}{if safe then s!", safeguard {hex id'}" else ""}; a round 2^-{bits "round" 128}, all 2^-{bits "total" 119}, the string 2^-{bits "string" 122}, list {(opt "list").getD "closed"}, hash queries {T.pair.asks}"
    let go ← do
        let later ← laterOf opt
        let packed ← bytes "packed"
        let o (_ : Unit) := let thin := T.thin; before T round total proofs (fun _ => if opt "list" = some "open" then granting thin else grants thin) (1 / 2 ^ bits "string" 122)
        let indexed : Bool := T.index ≠ {}
        pure (letI : SlotsRead := ⟨false⟩; if let some s := sealed then fun log c c' f => let packed := if packed.isEmpty then none else some packed
            onSealed log (((o ()).bind fun R => underAll (keptOf T R) s).map fun k => (k, k.heads log c c' f later (packed.isNone ∧ later = (none, none)))) f.batch packed
          else if indexed then fun log c c' f => if !packed.isEmpty then packedOn T o log c c' packed f later else if later = (none, none) then plainOn T o log c c' f else linkedOn T o log c c' f later
          else if !packed.isEmpty then fun log c c' f => programPacked T round total proofs (fun _ => true) log c c' packed f later else if later = (none, none) then program T safe round total proofs fun _ => true else fun log c c' f => programLinked T round total proofs (fun _ => true) log c c' f later)
    let (said, told) ← IO.lazyPure fun _ => go log ((number id).testBit ·) ((number id').testBit ·) f all evidence
    IO.println s!"{tell said}\nbits: {told}\n{← since t}"
    return if said.all (·) ∧ right told ∧ ¬ (said.isEmpty ∧ evidence.isEmpty) then 0 else 1
  let packed ← bytes "packed"
  unless packed.isEmpty ∨ T.Fits packed do IO.println "NO: the layout"; return 1
  let bare := T; let T := T.under packed
  let one (guard : Bool) (h : Half) (k id : String) (w n : ByteArray) : IO (Option (Link ℕ)) := do
    let id := idOf h (opt id) w
    if (opt k).isNone then IO.println s!"ID {hex id}: head taken on trust"; return trustedLink h guard id w n
    let some (taken, A) ← checkOnce (T.once safe guard) | return none
    let t ← IO.monoMsNow
    let s := stamp guard; let h := if h.part.near.isNone then { h with bound := h.bound ++ L (s.extract 0 64) } else h  -- A link hashes the tag alone.
    let some (h, B) ← IO.lazyPure fun _ => (told "form" (h.sealed (A, A) (A, A) (L s))).filter fun _ => Entry.stampPasses T.kinds h (A, A) s | IO.println s!"NO: the seal of {k}="; return none
    let a ← IO.lazyPure fun _ => let part := h.committed guard; link (blake true) (Hash.drawn true) (if w.get! 0 = 1 then { part with label := if guard then "link2" else "link" } else part) (tied T log (if guard then T.index else {}) h false B) ((number id).testBit ·) w n h.roots
    IO.println s!"ID {hex id}: one-time proof {passes a.isSome}, {← since t}"; return a.filter fun _ => taken
  let some a ← one false T.model "once" "id" f.weights f.names | return 1
  let some b ← if safe then one true T.guard "gonce" "gid" f.guardWeights f.guardNames else pure (some noLink) | return 1
  let some (taken, A) ← checkBatch T safe | return 1
  let t ← IO.monoMsNow
  let A' := { A with checks := A.checks.filter (!·.shared ((T.programs T.model).cfg true)) }
  let some (T, A, b) ← IO.lazyPure fun _ => sealed.elim (some (T, A, b)) fun s => (under ⟨bare, (A, A), (A, A), (A, A), (A, A), A', A'⟩ s).map fun k => (k.papers.under packed, k.batch.1, (k.papers.rooted (a, b)).2) | IO.println "NO: the seal"; return 1
  if sealed.isSome then IO.println s!"seal: passes, {← since t}"
  let found ← IO.lazyPure fun _ => batch (blake true) (Hash.drawn true) T.describe a b (online T safe log (A, A)) f.batch
  IO.println s!"batch: {passes found.isSome}, {← since t}"
  let t ← IO.monoMsNow
  let said ← IO.lazyPure fun _ => clients T true found all
  IO.println s!"{← since t}, {tell said}"
  let read ← IO.lazyPure fun _ => @readingsBy T ⟨false⟩ found evidence
  unless evidence.isEmpty do IO.println s!"{← since t}, bits: {read}"
  return if taken ∧ found.isSome ∧ said.all id ∧ right read then 0 else 1

/-- For the clock: the rounds on made-up messages. -/
partial def dry {α : Type} (n : ℕ) (trees : List (ℕ × ℕ)) : Q ℕ α → IO Unit := let c := Hash.drawn true (blake true (toString n).toUTF8); fun
  | .accept _ | .reject => pure ()
  | .message k rest => dry (n + 1) trees (rest (((c (k / 32 + 1)).bytes 0 (k / 32 + 1)).extract 0 k))
  | .oracle name shape rest => dry n ((name, shape.leafLength) :: trees) rest
  | .draw k rest => dry (n + 1) trees (rest (c k))
  | .query names places rest => let k := (trees.lookup names.head!).getD 0 / 32 + 1; dry (n + 1) trees (rest [places.map fun _ => (c k).bytes 0 k])
  | .work _ rest => dry n trees rest
def tools (args : List String) : IO UInt32 := do
  let (words, plain) := parted args
  if let "pair" :: file :: more := plain then
    let code ← pairing args more words file true; return if code = 1 ∨ words.any (·.startsWith "hold=") then code else 4 + code / 2
  if let ["judge", file] := plain then
    let code ← judging ("-v" ∈ args) file words true; return if code = 1 ∨ words.any (·.startsWith "hold=") then code else 4
  if let ["commit", file] := plain then return ← committed ("-v" ∈ args) file words true
  if let ["seal", file, sealed, out] := plain then return ← sealingFile file sealed out words true
  if plain.head? ∈ [some "split", some "join"] then return ← parting plain words true
  let opts := (["weights", "names", "batch", "receipts"].zip (plain.drop 2)) ++ (← Shell.keyed (["id", "gid", "pin", "spec", "files", "round", "total", "string", "list"] ++ sealKeys ++ textKeys ++ batchKeys ++ onceKeys) words)
  match plain with
  | ["check", file] =>
    if ← System.FilePath.pathExists (file ++ ".tie") then
      let (F, t) ← tie file
      return if (← checkOnce { F with once := F.part, longer := F.longer, batch := ⟨[], [], [], [], [], none, .shut⟩, offline := fun _ => t, link := fun _ => t, online := fun _ => [] }).any (·.1) then 0 else 1
    let (T, safe) ← texts file (opts.lookup ·)
    return if (← checkBatch T safe).any (·.1) then 0 else 1
  | ["dry", file] =>
    if ← System.FilePath.pathExists (file ++ ".tie") then
      let (T, _) ← texts file (([("once", file)] : List _).lookup ·)
      let some (_, A) ← checkOnce (T.once true false) | return 1
      let t ← IO.monoMsNow
      let (h, B) := (T.model.sealed (A, A) (A, A) (L (stamped T.model.indexFrame ⟨.replicate 100000 7⟩))).getD (T.model, A, A)
      dry 0 ([(given, 16 * h.rows), (dom, 64 + 32 * h.rows)] ++ h.roots.map fun q => (q.1, q.2.1.leafLength)) (once T ("-v" ∈ args) T.index h B [])
      IO.println s!"dry run {← since t}"; return 0
    let (T, safe) ← texts file (opts.lookup ·)
    let some (_, A) ← checkBatch T safe | return 1
    let t ← IO.monoMsNow; let index := List.replicate 100000 7; let A' := { A with checks := A.checks.filter (!·.shared ((T.programs T.model).cfg true)) }
    let (T, A) := ((Kept.mk T (A, A) (A, A) (A, A) (A, A) (A', A')).sealed index).elim (T, A) fun k => (k.papers, k.batch.1)
    dry 0 ([(given, 16 * T.model.rows), (guardWord, 16 * T.guard.rows)] ++ T.root.map fun q => (q.1, q.2.1.leafLength)) (online T safe ("-v" ∈ args) (A, A) [] index index)
    IO.println s!"dry run {← since t}"; return 0
  | ["ahead", file] =>
    let tell (s : String) : IO Unit := do IO.println s; (← IO.getStdout).flush
    let opt := (opts.lookup ·); let src ← sources file opt; let (T, _) ← IO.ofExcept (papers src); let laid := Bridge.laidBy (laidOf src); let t ← IO.monoMsNow
    let (proofs, once, batch, light, kinds, certs) := (← proofsOf file opt, ← namedOnce opt, ← named file, T.thin.unfed, T.kinds, T.certs)
    let (framed, few) : Bool × Bool := (Bridge.tied T laid, T.pair.calls ≤ 2 ^ 48); let thin := if T.lists = [] then none else some T.thin.unfed
    let index := [Bridge.indexed T laid, T.pair.indexed, T.pair.risk ≤ strung, T.agreed, grants T.thin]; tell s!"index: apart, sizes, risk, data, grants {index.map passes}"
    let (text, tokens) ← statementOf opt; let stated := Entry.stated text T laid; let told := if stated then none else Entry.further text tokens T laid
    let judge := (text.map fun a => (Says.Judging.ofText a, a)).filter (0 < ·.1.length); let stated := stated || told.isSome || judge.any fun J => J.1.states T laid J.2 && Entry.Judge.fit J.2 T laid; tell s!"{Entry.label text} {passes stated}{if told.isSome then ", card 14" else ""}"
    if let some a := text.filter fun _ => !stated then
      let X := Says.Further.ofText T laid a tokens; let S := X.said T laid a; let G := Says.guardPart S; let M := (Dsl.meant a).getD default
      tell s!"text: read, safeguards, batch, rule, flags, learned, shown {([(Dsl.meant a).isSome, M.safeguards = S.safeguards, M.batch = S.batch, M.decoding = S.decoding, (M.policy, M.flags) = (S.policy, S.flags), M.clientLearns = S.clientLearns, M.bitsShown = S.bitsShown] : List Bool).map passes}"
      tell s!"named by batch, model, blocks; blocks read alone, echoed, well formed, line-up suits {([decide (T.states = Says.digest a.toUTF8.toList), Says.Names T.model.frame (Says.modelPart S), Says.Last T.guard.frame (Says.printed G), Says.Legible G, X.echoed T laid a tokens, S.WellFormed, Says.suits T laid a || Says.Menu.suits T laid] : List Bool).map passes}"
      tell s!"text {repr (M.batch, M.decoding, M.clientLearns, M.bitsShown)}\nfiles {repr (S.batch, S.decoding, S.clientLearns, S.bitsShown)}"
    let lists ← IO.lazyPure fun _ => [Entry.listed proofs T laid, Bridge.indexTied T, Entry.hashed src T]; tell s!"closed lists, index as named, first bytes {lists.map passes}, {← since t}"
    tell s!"frames {passes framed}, hash queries 2^{T.pair.asks.log2}"
    let a ← IO.asTask do let y ← IO.lazyPure fun _ => kinds.certified proofs certs; tell s!"check matrices {passes y}, {← since t}"; pure y
    let b ← IO.asTask do let y ← IO.lazyPure fun _ => if let some J := judge then (let l := J.1.allFaults light laid once batch; dbgTrace ("\n".intercalate l) fun _ => l.isEmpty) else (told <|> (text.filter fun _ => !stated).map fun a => (Says.Further.ofText T laid a tokens, a)).elim (thin.elim (pairCheck light laid once batch) (Cards.Packed.agrees once batch · laid)) (fun X _ => let l := X.1.faultsBy light laid once batch thin.isSome; dbgTrace ("\n".intercalate l) fun _ => l.isEmpty) (); tell s!"the pair's rules {passes y}, {← since t}"; pure y
    let R ← IO.lazyPure fun _ => (prepared T true (1 / 2 ^ 128) perCheck).isSome
    tell s!"kernel and count {passes R}, {← since t}"
    return if (← IO.ofExcept a.get) ∧ (← IO.ofExcept b.get) ∧ R ∧ stated ∧ lists.all (·) ∧ framed ∧ few ∧ index.all (·) then 0 else 1
  | ["keep", file, out] =>
    let opt := (opts.lookup ·); let t ← IO.monoMsNow; Shell.fresh out; let src ← sources file opt; let (T, _) ← IO.ofExcept (papers src)
    let note := s!"build TOY {← mark}, pin {hex (L (pinOf src))}, {Entry.label (← statementOf opt).1}, line-up none"
    let some a ← IO.lazyPure fun _ => keepOn (writeKept · ++ note.toUTF8) readKept T.thin (prepared T true (2 ^ 64) (2 ^ 64)) | IO.println "NO"; return 1
    written out a t
  | ["index", file] => let (T, _) ← IO.ofExcept (papers (← sources file (opts.lookup ·))); IO.println (String.fromUTF8! (Bridge.hexDigest (Bridge.indexBytes T)).toByteArray); return 0
  | ["index"] =>
    let opt := (opts.lookup ·)
    let some file := opt "once" <|> opt "gonce" | throw (IO.userError "once= or gonce= is needed")
    let F := (← IO.ofExcept (Parse.read Sheet (← Shell.read file))); let F := (F, (⟨F.moves, 0, 0, 0⟩ : Tie))
    let tapes ← (F.1.given.filterMap fun q => match q.2 with | .digit d .. => some d | _ => none).eraseDups.mapM fun d => do
      let some f := opt s!"tape{d}" | throw (IO.userError s!"the program reads tape{d}=")
      pure (d, ← Shell.read f)
    IO.println (String.fromUTF8! (Bridge.hexDigest (Bridge.onceBytes (half (tapes.lookup · |>.getD .empty) (bare F.1.code F.1.rows F.1.tail [] none) F none none none))).toByteArray); return 0
  | "bound" :: file =>
    let opt := (opts.lookup ·); let part := if file ≠ [] then 2 else if (opt "once").isSome then 0 else 1
    let all ← (Bridge.rolesOf part).filterMapM fun r => do
      let l := r.splitOn "."
      let some f := (if l[0]! = "batch" then file.head? else opt l[0]!) | return none
      let f := ".".intercalate (f :: l.tail)
      if l[0]! = "batch" ∧ l.tail ≠ [] ∧ !(← System.FilePath.pathExists f) then return none
      return some (r, ← Shell.read f)
    let sheets ← (all.filter fun q => ¬ q.1.contains '.').mapM fun q => IO.ofExcept (Parse.read Sheet q.2)
    let read := (sheets.head?.elim [] (·.given)).filterMap fun q => match q.2 with | .digit d .. => some d | _ => none
    let tapes ← if opts.any (·.1.startsWith "tape") then read.eraseDups.mapM fun d => do
      let some f := opt s!"tape{d}" | throw (IO.userError s!"the program reads tape{d}=")
      pure (d, ← Shell.read f) else pure []
    let keyed ← (file.head? <|> opt "once" <|> opt "gonce").elim (pure []) fun f => do
      let there ← System.FilePath.pathExists (f ++ ".keyed")
      let k := keyedIn (← (if there then some <$> Shell.read (f ++ ".keyed") else pure none)); pure (if part = 2 then [k.1, k.2] else [k.2].filter (· ≠ []))
    IO.println (String.fromUTF8! (Bridge.hexDigest (Bridge.firstBytes (all.lookup ·) part (sheets.flatMap (·.kinds)) (sheets.map (·.moves)) (read.filterMap (tapes.lookup ·)) keyed)).toByteArray); return 0
  | "tape" :: rest => tapeMain rest
  | ["pin", file] => IO.println (hex (L (pinOf (← sources file (opts.lookup ·))))); return 0
  | "run" :: file :: _ => verify true ("-v" ∈ args) file (opts.lookup ·)
  | "verify" :: file :: _ => verify false ("-v" ∈ args) file (opts.lookup ·)
  | _ => IO.println "klt: tools. A yes here is a test, not a verification; that is klv's. TEXT, TEXTS, PROOFS and BATCH as in klv.

  klt pin TEXT TEXTS                    print the digest of the texts (worth something only for one's own plan)
  klt ahead TEXT TEXTS [spec= files=]     klv's checks of the texts, one by one
  klt index TEXT tape0= ..              print the digest of the index, for its frame; in place of TEXT, once= or gonce=
  klt bound TEXT [again=] tape0= ..     print the digest that the batch's proof hashes first (with TEXT.keyed); in place of TEXT,
            once= [link=], or gonce= [glink=], for the one-time proofs; only tapes that are read count
  klt tape TEXT FOLDER [check] [boxes]  write the tapes; boxes: fewer gates for programs with a map of 2^15 rows or more
  klt check TEXT                        run one schedule through the kernel, with a reason for a no
  klt verify TEXT PROOFS BATCH          the same, then the seals (seal= oseal= gseal=, or beside the schedules) and the proofs; without once= the weights' head is taken on trust
  klt run TEXT TEXTS PROOFS BATCH       all checks but the function's; round= total= string= list=open loosen them
  klt keep TEXT KEPT TEXTS              for toys: keep behind the kernel alone, at any error, for no function; klv refuses the file
  klt pair|commit|seal|split|join|judge ..       klv's own steps on such files; answers begin with TOY, and 0 and 2 become 4 and 5
  klt dry TEXT                          time the rounds on made-up messages"; return 3
def tool : List String → IO UInt32 := Shell.start tools
end KL.Main
