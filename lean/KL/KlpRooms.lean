-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KlpRooms.lean: the program klr: klq for several programs (rooms) on one pair of commitments. Each room gives a line, and the roster compares the lines; model and keys compare commit files. -/
import KL.KlpPair
import KL.CardsRooms
namespace KL.Klp.Rooms
open KL.Main KL.Klv KL.Bridge KL.Cards.Rooms KL.File KL.Parse KL.Hash
open Quick.Run (L)
deriving instance DecidableEq for Bridge.Entry, Layout, Hull, Says.Facts, Says.Telling, Says.Fix.Row, Says.Fix.Fixes, Says.Filed, Says.Further
section
open StatementLanguage
local instance : Text String := ⟨do pure ((String.fromUTF8? (← Text.get)).getD ""), (put ·.toUTF8)⟩
instance : Text ℚ := ⟨do pure (mkRat (← int) (← nat)), fun q => put (q.num, q.den)⟩
instance : Text Decimal := ⟨do let (a, b, c) ← Text.get; pure (if h : _ then ⟨a, b, c, h⟩ else default), fun x => put (x.negative, x.mantissa, x.exponent)⟩
text_of Constant StatementLanguage.Factor Pairing RotaryScaling Column Position QueryFactor Anchor Regex Policy StatementLanguage.Tap Pooling Comparison LinearProbe StatementLanguage.Side StatementLanguage.Language Detector Says.Facts Says.Telling Says.Fix.Row Says.Fix.Fixes Says.Filed Says.Further
end
/-- What all rooms share. -/
structure Ground extends Hull where
  certs : List Cert
  function : List UInt8
  manner : Ends.Manner
  further : Option Says.Further
deriving DecidableEq
text_of Hull Ground
def onTapes (G : Ground) (f : ByteArray → ByteArray) : Ground := let g (D : Data) : Data := D.map fun q => match q.2 with | .digit a low width => (q.1, .digit (f a) low width) | _ => q
  { G with model.data := g G.model.data, model.part.door := .shut, guard.data := g G.guard.data, guard.part.door := .shut, further := G.further.map fun F => { F with steps.file := f F.steps.file } }
def Ground.moving (G : Ground) (moves : List Move) : Ground := { G with model.ties.1.moves := moves }
def slices (l : List Move) : List (List Move) := let n := l.length / 512 + 1; (List.range 512).map fun i => (l.drop (i * n)).take n
/-- The text, 24 tapes and the moves on the weights in 512 slices, each behind its length. -/
def write (G : Ground) : ByteArray := let tapes := ((G.model.data ++ G.guard.data).filterMap fun q => match q.2 with | .digit a .. => some a | _ => none).eraseDups
  let moves := (slices G.model.ties.1.moves).map fun l => Task.spawn fun _ => (put l).toUTF8
  let parts := (put (onTapes (G.moving []) fun a => ⟨#[(tapes.idxOf a).toUInt8]⟩)).toUTF8 :: tapes.rightpad 24 .empty ++ moves.map (·.get)
  parts.foldl (fun a t => a ++ (FlashProve.Compiler.littleEndian 8 t.size).toByteArray ++ t) (.emptyWithCapacity ((parts.map (·.size + 8)).sum + 256))
def head (a : ByteArray) : Option Ground := do
  let p :: l := cutUp a 25 0 | none
  let tapes := l.map fun q => a.extract q.1 q.2
  pure (onTapes (← (Parse.read Ground (a.extract p.1 p.2)).toOption) fun x => tapes.getD (x.get! 0).toNat .empty)
def slice (a : ByteArray) (q : ℕ × ℕ) : Option (List Move) := (Parse.read (List Move) (a.extract q.1 q.2)).toOption
def read (a : ByteArray) : Option Ground := (head a).bind fun G => (((cutUp a 537 0).drop 25).mapM (slice a)).map (G.moving ·.flatten)
/-- The bytes read back. Slices are read apart first, which saves memory. -/
def back (a : ByteArray) (G : Ground) : Bool := let l := (cutUp a 537 0).drop 25; let s := slices G.model.ties.1.moves
  (decide (head a = some (G.moving []) ∧ l.length = s.length ∧ s.flatten = G.model.ties.1.moves) && ((l.zip s).map fun q => Task.spawn fun _ => decide (slice a q.1 = some q.2)).all (·.get)) || read a = some G
theorem back_iff {a G} : back a G ↔ read a = some G := by
  refine ⟨fun h => (Bool.or_eq_true_iff.1 h).elim (fun h => ?_) of_decide_eq_true, fun h => Bool.or_eq_true_iff.2 (.inr (decide_eq_true h))⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true, Function.comp_def, Task.spawn] at h
  obtain ⟨⟨x, y, z⟩, h⟩ := h
  have all {l s} (y : List.length l = List.length s) (h : ∀ q ∈ l.zip s, slice a q.1 = some q.2) : l.mapM (slice a) = some s := by
    induction l generalizing s with
    | nil => cases s; exacts [rfl, nomatch y]
    | cons q l ih => cases s; · cases y
                     rw [List.mapM_cons, h _ (.head _), ih (Nat.succ.inj y) fun q m => h q (.tail _ m)]; rfl
  rw [read, x, all y h, Option.bind_some, Option.map_some, z]; rfl
variable (T : Papers) (laid : Setup) (F : Option Says.Further)
def ground : Ground := ⟨⟨T.model, T.guard, laid.toLayout, T.common, T.onceKinds⟩, T.onceCerts, (if laid.lineup.lengthy then [0] else []) ++ laid.lineup.bytes, T.terms.toManner, F⟩
/-- Its digest, if its bytes read back. -/
@[noinline] def named : Option (List UInt8) := let G := ground T laid F; let a := write G; if read a = some G then some (L (blake false a)) else none
@[noinline] def namedApart : Option (List UInt8) := let G := ground T laid F; let a := write G; if back a G then some (L (blake false a)) else none
@[csimp] theorem named_eq : @named = @namedApart := by funext; simp only [named, namedApart, back_iff]
/-- What kits on one master of a safeguard share, and its digest. Short and long bf16 may share one, and so may keys that hand clients their bits and keys that don't. -/
def second : Ground := { ground T laid F with model := T.guard, index := T.index.onWord, kinds := [], certs := [], function := laid.lineup.framed.bytes, further := F.map ({ · with fixes := {}, tells := false }) }
@[noinline] def namedSecond : Option (List UInt8) := let G := second T laid F; let a := write G; if read a = some G then some (L (blake false a)) else none
/-- The honest prover draws tapes of one size in all rooms. -/
def wide (X : Scrolls) : Scrolls := { X with batch := ({ X.batch.1 with slots := 2 ^ 32, size := 2 ^ 40 }, X.batch.2) }
def passes (T : Papers) (proofs : Run.Proofs) (laid : Setup) (once batch : List Named) (X : Scrolls) (most : ℕ) (shared first : Bool) (further : Option Says.Further) : Bool := let U := T.unfed; let P := X.core T.pair
  T.model.part.rules.length = 1 ∧ (if let some F := further then (if first then decide (honest T X proofs most ∧ P.fills T.pair X.fills ∧ ¬shared ∧ F.hushBack U laid P once batch = []) else F.planned T laid once batch proofs X shared most) else decide <| if first then honest T X proofs most ∧ P.fills T.pair X.fills ∧ ¬shared ∧ hushBack U laid P once batch = []
    else (if shared then Cards.Thin.Packed.planned T proofs laid once batch X most else Cards.Thin.planned T proofs laid once batch X most : Bool) : Bool)
def draft (most : ℕ) (G : Hull) (k : Cards.Rooms.Kit) : Option (Bool × List ℕ × ℕ × List Claim) := let T := k.within G; let H := k.plans.plans T.pair
  if passes T k.proofs (k.set G) k.once k.batch k.plans most (!T.lists.isEmpty) k.first k.further then some (k.first, [H.slots, H.size, H.guard.slots, H.guard.size], H.opens, (k.plans.fills.getD 0 {}).knows.filter (· ∉ G.index.here.claims)) else none
@[csimp] theorem draft_eq : @drafted = @draft := rfl
/-- A master's form; at how many places the one-time proof and a link open it; whether the proof shows no more of it than these and its answer; and whether its program has an index. -/
structure Stack where
  form : (Code × ℕ × ℕ × List UInt8) × Index
  (once link : ℕ)
  (only indexed : Bool)
deriving DecidableEq
text_of Stack
def stack (X : Option Scrolls) (guard : Bool) : Stack := let h := bif guard then T.guard else T.model; let S := T.pair.side guard
  ⟨((h.code, h.rows, h.tail, h.frame), bif guard then T.index.onWord else {}), KL.asked (S.offline false).moves given, KL.asked (S.link false).moves given, X.any fun X => ∀ q ∈ (bif guard then X.guard else X.model).1.view.answers, q.2.1 = given → q.1 = givenAns, h.part.near.isSome⟩
/-- What kits on one copy of the weights share beside its form: the first bytes of its one-time proof and the ending. -/
def copyOf : List UInt8 × Bool × Says.Fix.Fixes := (T.model.bound, laid.lineup.afar, F.elim {} (·.fixes))
def specIn (text : Option String) : Option String := text.bind (Dsl.readKey · >>= (·.1.digest) |>.toOption)
structure Line where
  (pin ground describe : List UInt8)
  terms : Ends.Terms
  (serves links : ℕ)
  /-- None if the plans weren't checked. -/
  plans : Option (Bool × List ℕ × ℕ × List Claim)
  signs : Option (List ℕ)
  (model guard : Stack)
  second : Option (List UInt8)
  copy : List UInt8 × Bool × Says.Fix.Fixes
  /-- The digest of the spec, without parameters. -/
  told : Option String
  /-- The rows of the longest request. -/
  length : ℕ
deriving DecidableEq
text_of Line
variable (proofs : Run.Proofs) (once batch : List Named) (plans : Option Scrolls) (first : Bool) (text : Option String) (tokens : String) (pin : ByteArray) (src : Sources)
/-- **klr room.** With plans, also the checks for links and the checks of card 12 (klv has already made the checks of a class, cards 15 and 16), and room for a link and a request. -/
def room : Option Line := pinned none (fun T laid => let laid := laidBy laid; (settings T laid text tokens).bind fun F => let F := F.map (·.1); (named T laid F).bind fun g => match plans.map wide with
  | none => some ⟨L pin, g, T.describe, T.terms, 0, 0, none, none, stack T none false, stack T none true, none, copyOf T laid F, specIn text, T.terms.upTo (Says.rows T laid)⟩
  | some X => if honestLinks T X ∧ (laid.lineup matches .menu .. ∨ pairOnto T laid = []) ∧ 0 < X.spare T.pair / Scrolls.reads T.pair ∧ Klp.roomy T laid then (drafted (2 ^ 51) (ground T laid F).toHull ⟨T, proofs, laid.lineup, once, batch, X, first, F⟩).map
    (⟨L pin, g, T.describe, T.terms, X.serves T.pair, X.spare T.pair / Scrolls.reads T.pair, some ·, X.signsRead T.pair, stack T X false, stack T X true, namedSecond T laid F, copyOf T laid F, specIn text, T.terms.upTo (Says.rows T laid)⟩) else none) pin src
/-- **klr roster**: the rooms are alike; their plans fit and pass the check on signs, and on each one's terms there is one total room and at most one first. -/
def alike (l : List Line) : Bool := l.length ≤ 32 ∧ ((l.map (·.describe)).Nodup ∧ ∀ x ∈ l, ∀ y ∈ l, x.describe <+: y.describe → x.describe = y.describe) ∧ ∀ x ∈ l.head?, ∀ y ∈ l, y.ground = x.ground ∧ y.told = x.told
def fit (l : List Line) : Bool := l.all (fun x => x.plans.isSome ∧ (∃ y ∈ l, y.terms = x.terms ∧ y.plans.map (·.1) = some false) ∧ ∀ y ∈ l, y.terms = x.terms ∧ y.plans.map (·.1) = x.plans.map (·.1) → y.describe = x.describe) && (fitting (l.filterMap (·.plans)) && l.all (·.signs.isSome))
/-- **Their yes**, on the pinned texts, short of a collision. -/
theorem roster_eq {n} {T : Fin (n + 1) → Papers} {laid : _ → Setup} {proofs : _ → Run.Proofs} {once batch : _ → List Named} {plans : _ → Option Scrolls} {first : _ → Bool} {text : _ → Option String} {tokens : _ → String} {F : _ → Option Says.Further} {pin : _ → ByteArray} {src : _ → Sources} {l : _ → Line}
    (texts : ∀ i, papers (src i) = .ok (T i, true) ∧ laidBy (laidOf (src i)) = laid i) (told : ∀ i, ∀ x ∈ settings (T i) (laid i) (text i) (tokens i), x.map (·.1) = F i) (runs : ∀ i, room (proofs i) (once i) (batch i) (plans i) (first i) (text i) (tokens i) (pin i) (src i) = some (l i)) (yes : alike (List.ofFn l))
    (apart : let a i := write (ground (T i) (laid i) (F i)); ∀ i, L (blake false (a i)) = L (blake false (a 0)) → a i = a 0) :
    (n < 32 ∧ (∀ i j, (T i).describe <+: (T j).describe → i = j) ∧ ∀ i, ground (T i) (laid i) (F i) = ground (T 0) (laid 0) (F 0)) ∧ (fit (List.ofFn l) → ∃ X : _ → Scrolls, (∀ i, (plans i).map wide = some (X i)) ∧
      Planned (ground (T 0) (laid 0) (F 0)).toHull (fun i => ⟨T i, proofs i, (laid i).lineup, once i, batch i, X i, first i, F i⟩) (2 ^ 51) ∧ (∀ i, (l i).signs.isSome) ∧ (∀ i, (∃ j, ¬first j ∧ (T j).terms = (T i).terms) ∧ ∀ j, (T j).terms = (T i).terms → first j = first i → j = i) ∧
      ∀ i, honestLinks (T i) (X i) ∧ ((laid i).lineup matches .menu .. ∨ pairOnto (T i) (laid i) = []) ∧ (l i).serves = (X i).serves (T i).pair ∧ (l i).links = (X i).spare (T i).pair / Scrolls.reads (T i).pair ∧ (l i).signs = (X i).signsRead (T i).pair ∧ 0 < (l i).links ∧ Klp.roomy (T i) (laid i)) := by
  have each (i) : (named (T i) (laid i) (F i) = some (l i).ground ∧ (l i).describe = (T i).describe ∧ (l i).terms = (T i).terms) ∧ ∀ d ∈ (l i).plans, ∃ X ∈ (plans i).map wide, drafted (2 ^ 51) (ground (T i) (laid i) (F i)).toHull ⟨T i, proofs i, (laid i).lineup, once i, batch i, X, first i, F i⟩ = some d ∧
      honestLinks (T i) X ∧ ((laid i).lineup matches .menu .. ∨ pairOnto (T i) (laid i) = []) ∧ (l i).serves = X.serves (T i).pair ∧ (l i).links = X.spare (T i).pair / Scrolls.reads (T i).pair ∧ (l i).signs = X.signsRead (T i).pair ∧ 0 < (l i).links ∧ Klp.roomy (T i) (laid i) := by
    have := runs i; generalize l i = x at this ⊢
    simp only [room, pinned, (texts i).1, (texts i).2, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at this
    obtain ⟨-, y, z, g, a, b⟩ := this; rw [told i y z] at a b; generalize (plans i).map wide = Y at b ⊢; cases Y
    · cases b; exact ⟨⟨a, rfl, rfl⟩, nofun⟩
    obtain ⟨c, b⟩ := Option.ite_none_right_eq_some.1 b; obtain ⟨d, e, rfl⟩ := Option.map_eq_some_iff.1 b
    exact ⟨⟨a, rfl, rfl⟩, fun _ m => ⟨_, rfl, e.trans m, c.1, c.2.1, rfl, rfl, rfl, c.2.2⟩⟩
  obtain ⟨few, ⟨nodup, free⟩, same⟩ := of_decide_eq_true yes; replace same := same (l 0) (by simp [List.ofFn_succ])
  replace same (i) : ground (T i) (laid i) (F i) = ground (T 0) (laid 0) (F 0) := by
    have k j := Option.ite_none_right_eq_some.1 (each j).1.1
    exact Option.some.inj ((k i).1.symm.trans ((congrArg read (apart i ((Option.some.inj (k i).2).trans ((same _ (List.mem_ofFn.2 ⟨i, rfl⟩)).1.trans (Option.some.inj (k 0).2).symm)))).trans (k 0).1))
  simp only [List.map_ofFn, List.nodup_ofFn, Function.comp_def, List.forall_mem_ofFn_iff, fun i => (each i).1.2.1] at nodup free
  refine ⟨⟨by simpa using few, fun i j h => nodup (free i j h), same⟩, fun y => ?_⟩
  obtain ⟨all, fits⟩ := Bool.and_eq_true_iff.1 y; obtain ⟨fits, signs⟩ := Bool.and_eq_true_iff.1 fits
  replace all i := of_decide_eq_true (List.all_eq_true.1 all _ (List.mem_ofFn.2 ⟨i, rfl⟩))
  choose d m using fun i => Option.isSome_iff_exists.1 (all i).1
  choose X a b c using fun i => (each i).2 _ (m i)
  refine ⟨X, a, ⟨d, fun i => same i ▸ b i, ?_⟩, fun i => List.all_eq_true.1 signs _ (List.mem_ofFn.2 ⟨i, rfl⟩), fun i => ?_, c⟩; swap
  · have kind j : (l j).plans.map (·.1) = some (first j) := by rw [m j, ← Option.some.inj (Option.ite_none_right_eq_some.1 (b j)).2]; rfl
    obtain ⟨⟨_, u, v, w⟩, one⟩ := (all i).2; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 u
    refine ⟨⟨j, Bool.eq_false_iff.1 (Option.some.inj ((kind j).symm.trans w)), (each j).1.2.2.symm.trans (v.trans (each i).1.2.2)⟩, fun k x y => nodup ?_⟩
    exact (each k).1.2.1.symm.trans ((one _ (List.mem_ofFn.2 ⟨k, rfl⟩) ⟨(each k).1.2.2.trans (x.trans (each i).1.2.2.symm), by rw [kind, kind, y]⟩).trans (each i).1.2.1)
  rwa [List.ofFn_eq_map, List.filterMap_map, show _ ∘ l = some ∘ d from funext m, List.filterMap_eq_map, ← List.ofFn_eq_map] at fits
/-- **All rooms of a roster name one digest of a spec, or none does.** -/
theorem roster_told {n} {proofs : Fin (n + 1) → Run.Proofs} {once batch : _ → List Named} {plans : _ → Option Scrolls} {first : _ → Bool} {text : _ → Option String} {tokens : _ → String} {pin : _ → ByteArray} {src : _ → Sources} {l : _ → Line}
    (runs : ∀ i, room (proofs i) (once i) (batch i) (plans i) (first i) (text i) (tokens i) (pin i) (src i) = some (l i)) (yes : alike (List.ofFn l)) (i) : specIn (text i) = specIn (text 0) := by
  have each i : (l i).told = specIn (text i) := by
    have run := runs i; generalize l i = x at run ⊢
    obtain e | ⟨-, T, -, e⟩ := pinned_eq _ _ (pin i) (src i) <;> rw [room, e] at run; · cases run
    simp only [Option.bind_eq_some_iff] at run
    obtain ⟨_, -, _, -, run⟩ := run; generalize (plans i).map wide = Y at run; cases Y
    · cases run; rfl
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 run).2; rfl
  rw [← each, ← each]; exact ((of_decide_eq_true yes).2.2 (l 0) (by simp [List.ofFn_succ]) _ (List.mem_ofFn.2 ⟨i, rfl⟩)).2
def Line.side (x : Line) (guard : Bool) : Stack := bif guard then x.guard else x.model
/-- All kits stand on the weights' master; safeguards with one frame have one master. -/
def Line.shares (x y : Line) (guard : Bool) : Bool := guard → x.guard.form.1.2.2.2 = y.guard.form.1.2.2.2
def spent (l : List (Line × ℕ)) (x : Line) (guard : Bool) : ℕ := (l.map fun y => if x.shares y.1 guard then (y.1.side guard).once + y.2 * (y.1.side guard).link else 0).sum + 2
/-- **klr beside**, on the first line of each kit and its number of links: kits on one master give it one form, and its tail covers all that they open. -/
def beside (l : List (Line × ℕ)) : Bool := (l.map (·.2 + 1)).sum ≤ 2 ^ 16 ∧ ∀ x ∈ l, x.2 ≤ min x.1.links (2 ^ 15) ∧ ∀ guard, let s := x.1.side guard
  s.only ∧ spent l x.1 guard ≤ s.form.1.1.reach s.form.1.2.2.1 ∧ ∀ y ∈ l, x.1.shares y.1 guard → (y.1.side guard).form = s.form
/-- Kits on one master of a safeguard read it alike, and ask the same of its further rows, which no public data enters. -/
def common (l : List Line) : Bool := ∀ x ∈ l.zipIdx, ∀ y ∈ l.zipIdx, x.2 ≠ y.2 → x.1.shares y.1 true →
  (x.1.second.isSome ∧ x.1.second = y.1.second) ∧ x.1.guard.form.2.reads = [] ∧ x.1.plans.map (·.2.2.2) = y.1.plans.map (·.2.2.2)
theorem room_second {T laid x X F} (texts : papers src = .ok (T, true) ∧ laidBy (laidOf src) = laid) (told : ∀ y ∈ settings T laid text tokens, y.map (·.1) = F) (run : room proofs once batch plans first text tokens pin src = some x) (planned : plans.map wide = some X) :
    x.second = namedSecond T laid F ∧ x.plans.map (·.2.2.2) = some ((X.fills.getD 0 {}).knows.filter (· ∉ T.index.here.claims)) := by
  simp only [room, pinned, texts.1, texts.2, planned, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at run
  obtain ⟨-, y, z, _, -, -, _, d, rfl⟩ := run; rw [told y z] at d ⊢
  rw [← Option.some.inj (Option.ite_none_right_eq_some.1 d).2]; exact ⟨rfl, rfl⟩
/-- **klr beside frames=any**: the same where the weights' frames may differ. Kits with one frame count as on one master, and all safeguards count as if beside the first kit's weights. -/
def besideAny (l : List (Line × ℕ)) : Bool := (∀ h ∈ l.head?, beside (l.map fun x => ({ x.1 with model := { h.1.model with once := 0, link := 0 } }, x.2))) ∧
  ∀ x ∈ l, beside (l.filter (·.1.model.form.1.2.2.2 = x.1.model.form.1.2.2.2))
theorem room_side {T laid x X} (texts : papers src = .ok (T, true) ∧ laidBy (laidOf src) = laid) (run : room proofs once batch plans first text tokens pin src = some x) (planned : plans.map wide = some X) :
    (∀ guard, x.side guard = stack T X guard) ∧ x.serves = X.serves T.pair ∧ x.links = X.spare T.pair / Scrolls.reads T.pair := by
  simp only [room, pinned, texts.1, texts.2, planned, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at run
  obtain ⟨-, _, -, _, -, -, _, -, rfl⟩ := run; exact ⟨fun | false | true => rfl, rfl, rfl⟩
/-- On each side all commit programs have an index, or none has. -/
def indexedAlike (l : List Line) : Bool := ∀ x ∈ l, ∀ y ∈ l, x.model.indexed = y.model.indexed ∧ x.guard.indexed = y.guard.indexed
theorem room_indexed {T laid x} (texts : papers src = .ok (T, true) ∧ laidBy (laidOf src) = laid) (run : room proofs once batch plans first text tokens pin src = some x) : x.model.indexed = T.model.part.near.isSome ∧ x.guard.indexed = T.guard.part.near.isSome := by
  simp only [room, pinned, texts.1, texts.2, Option.ite_none_right_eq_some, Option.bind_eq_some_iff] at run
  obtain ⟨-, _, -, _, -, run⟩ := run; generalize plans.map wide = Y at run; cases Y
  · cases run; exact ⟨rfl, rfl⟩
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 run).2; exact ⟨rfl, rfl⟩
def Line.opens (x : Line) : ℕ := x.plans.elim 0 (·.2.2.1)
def Line.reads (x : Line) : ℕ := max x.model.link x.guard.link
/-- **klr copy**, on the first line of each kit: the kits can stand on one copy of the weights, every copy has room for the batches of all kits, and every master for the links. -/
def oneCopy (l : List Line) (batches links : ℕ) : Bool := l.length ≤ 16 ∧ ∀ x ∈ l, (x.guard.form.2.reads = [] ∧ batches ≤ min x.serves (2 ^ 16) ∧ links ≤ min x.links (2 ^ 15)) ∧
  ∀ y ∈ l, (y.copy = x.copy ∧ y.model.form = x.model.form) ∧ y.opens * batches ≤ x.opens * x.serves ∧ links * y.reads ≤ x.links * x.reads
/-- **klr model**: the lines take one proof of the weights. -/
def oneModel (l : List Line) : Bool := ∀ x ∈ l, ∀ y ∈ l, y.copy = x.copy ∧ y.model.form = x.model.form
/-- A commit text without the layout's digest. It names block, parameters of the commitment and generator. -/
def Stack.title (s : Stack) : List UInt8 := let x := s.form.1.2.2.2; x.take (x.length - 64)
/-- **klr keys**: all lines name one generator, and lines with one such text have the same commit files. -/
def oneKey (l : List Line) : Bool := ∀ x ∈ l, ∀ y ∈ l, Says.generator x.model.form.1.2.2.2 = Says.generator y.model.form.1.2.2.2 ∧ (x.model.title = y.model.title → x.copy.1 = y.copy.1 ∧ x.model.form = y.model.form) ∧ (x.guard.title = y.guard.title → x.second.isSome ∧ x.second = y.second)
/-- The number of proofs on a copy, which may be less beside a twin, and the lengths of the keys. -/
def wanted (parameters : String) : Option (ℕ × List ℕ) := (Dsl.readProtocol parameters).toOption.map fun fields => let P : Dsl.Value := .node "protocol" fields; let most := ((P.field "commitment").field "proofs").number
  (if (P.field "linked").isWord "none" then most else min (P.field "linked").number most, (P.field "keys").items.map (·.field "length" |>.number))
/-- **klr roster with par=**: a copy serves that many proofs, there is a spec, and each key has a length of its own, with a total program. -/
def covers (l : List Line) (want : ℕ × List ℕ) : Bool := (1 ≤ want.1 ∧ ∀ x ∈ l.head?, want.1 ≤ min x.serves (2 ^ 22) ∧ x.told.isSome ∧ want.2.Nodup) ∧ ∀ n ∈ want.2, ∃ x ∈ l, x.length = n ∧ x.plans.map (·.1) = some false
section
variable [Main.Built]
/-- A line serves only the build that wrote it. -/
def build : String := s!"klr {Main.Built.sum}\n"
def readLine (a : String) : Option Line := (a.dropPrefix? build).bind fun x => (Parse.read Line x.toString.toUTF8).toOption
def sorted (files : List String) : IO (List Line) := do
  let key (x : Line) := x.plans.elim (0, 0) fun q => (if q.1 then 0 else q.2.2.1 + 1, q.2.2.2.length)
  return (← files.mapM fun f => do (readLine (← Shell.text f)).elim (Shell.wrong s!"{f} isn't a line of this build") pure).mergeSort fun x y => (key y).1 < (key x).1 ∨ (key y).1 = (key x).1 ∧ (key y).2 ≤ (key x).2
def shutSaid (Z : Ends.Terms) : String := if Z.shut = 0 then "" else s!", row {Z.shut} shut"
def asking (args : List String) : IO UInt32 := do
  match args.partition (·.contains '=') with
  | (words, ["room", file, out]) =>
    let l ← Shell.keyed (["pin", "plans", "first", "spec", "files", "veil"] ++ textKeys) words; let opt := (l.lookup ·); Shell.fresh out
    if (opt "plans").any (· ≠ "0") ∨ (opt "first").any (· ≠ "1") then Shell.wrong "the words are plans=0 and first=1"
    let (text, tokens) ← statementOf opt; let (pin, src) ← pinnedTexts file opt; let t ← IO.monoMsNow
    let (X, proofs) ← if opt "plans" = some "0" then do pure (none, ← proofsOf file opt) else (·.map some id) <$> whole file opt
    let (once, batch) := (← namedOnce opt, ← Main.named file); if X.isNone then plainly src
    let some x ← IO.lazyPure fun _ => room proofs once batch X (opt "first").isSome text tokens pin src | Shell.refuse "the spec or the plans don't pass (klq with veil=1 tells why)"
    let a := build ++ put x ++ "\n"; if readLine a ≠ some x then Shell.wrong "the line doesn't read back"
    if (listedIn src).1 ≠ 2 ^ 42 - 1 then IO.println "unlisted scores: honest replies there get no proof"
    Shell.write out a.toUTF8; IO.println s!"{x.terms.rows} rows, shared part {Main.hex x.ground}{shutSaid x.terms}, commit indexes {yes x.model.indexed} and {yes x.guard.indexed}, {if X.isNone then "plans not checked" else s!"any signs {if x.signs = some [] then "none" else yes x.signs.isSome}, links {x.links}, plans: YES"}, {← since t}"; return 0
  | (words, "roster" :: files) =>
    let want ← ((← Shell.keyed ["par"] words).lookup "par").mapM fun f => do (wanted (← Shell.text f)).elim (Shell.wrong s!"{f} has no parameters") pure
    let l ← sorted files
    let some x := l.head? | Shell.wrong "no rooms"
    for y in l do IO.println s!"pin {Main.hex y.pin}, {y.terms.rows} rows, shared part {(Main.hex y.ground).take 8}{shutSaid y.terms}{y.plans.elim "" fun q => s!", {if q.1 then "first" else "total"}, reads {q.2.2.1} places, sizes {q.2.1}, takes {q.2.2.2.length} claims"}"
    let planned := l.any (·.plans.isSome)
    IO.println s!"spec {x.told.getD "none"} (it counts beside klv keep's yes on each pin)\n{l.length} rooms alike: {yes (alike l)}\n{if planned then s!"any signs (Rooms.anySigns): {if l.all (·.signs = some []) then "none" else yes (l.all (·.signs.isSome))}, at the leaves {l.map (·.signs.getD [])}\nbatches a copy {x.serves}, links {x.links}, plans fit: {yes (fit l)}" else "plans not checked: soundness only"}"
    for w in want do IO.println s!"{w.1} proofs a copy, a spec and a total program for each of {w.2}: {yes (covers l w)}"
    return if alike l ∧ (planned → fit l) ∧ want.all (covers l) then 0 else 1
  | (words, "beside" :: files) =>
    let opt := ((← Shell.keyed ["links", "frames", "safeguards"] words).lookup ·); let any := opt "frames" = some "any"; let beside := if any then besideAny else beside
    if (opt "frames").isSome ∧ ¬any then Shell.wrong "the word is frames=any"
    let own := opt "safeguards" = some "own"
    if (opt "safeguards").isSome ∧ ¬own then Shell.wrong "the word is safeguards=own"
    let kits ← (files.splitOn "+").mapM sorted
    let some heads := kits.mapM (·.head?) | Shell.wrong "a kit has no rooms"
    let most := (List.range 16).foldr (fun i n => if beside (heads.map (·, n + 2 ^ i)) then n + 2 ^ i else n) 0
    let some links := (opt "links").elim (some (heads.map fun _ => most)) fun s => (s.splitOn ",").mapM (·.toNat?) | Shell.wrong "links= takes numbers with commas"
    if links.length ≠ heads.length then Shell.wrong "links= takes one number a kit"
    let l := heads.zip links; let all := kits.all (fun k => alike k && fit k) && beside l && (own || common heads) && indexedAlike heads
    for (k, x, n) in kits.zip l do IO.println s!"{k.length} rooms from pin {Main.hex x.pin}: roster {yes (alike k && fit k)}, links {n}, batches a copy {min x.serves (2 ^ 15)}, places of the masters {spent l x false} of {x.model.form.1.1.reach x.model.form.1.2.2.1} and {spent l x true} of {x.guard.form.1.1.reach x.guard.form.1.2.2.1}"
    IO.println s!"safeguards with one frame are read alike: {yes (common heads)}{if own then " (not asked: each kit has a master of its own)" else ""}"
    IO.println s!"on each side all commit programs have an index or none has: {yes (indexedAlike heads)}"
    IO.println s!"{l.length} kits on {if any then "a master of the weights a frame" else "one master of the weights"}, {(links.map (· + 1)).sum} copies: {yes all}"
    return if all then 0 else 1
  | ([], "model" :: files) =>
    let all := oneModel (← sorted files); IO.println s!"{files.length} lines have the same commit files for the weights: {yes all}"; return if all ∧ files ≠ [] then 0 else 1
  | ([], "keys" :: files) =>
    let l ← sorted files
    for (x, i) in l.zipIdx do for y in l.take i do unless oneKey [x, y] do IO.println s!"pins {Main.hex x.pin} and {Main.hex y.pin} have other generators, or other commit files under one text, or a line has no plans"
    IO.println s!"{l.length} lines, {(l.map (·.model.title)).eraseDups.length} and {(l.map (·.guard.title)).eraseDups.length} commit texts, one commit key each: {yes (oneKey l)}"; return if oneKey l ∧ files ≠ [] then 0 else 1
  | (words, "copy" :: files) =>
    let opt := ((← Shell.keyed ["batches", "links"] words).lookup ·)
    let kits ← (files.splitOn "+").mapM sorted
    let some heads := kits.mapM (·.head?) | Shell.wrong "a kit has no rooms"
    let most (ok : ℕ → Bool) := (List.range 17).foldr (fun i n => if ok (n + 2 ^ i) then n + 2 ^ i else n) 0
    let (some batches, some links) := ((opt "batches").elim (some (most (oneCopy heads · 0))) (·.toNat?), (opt "links").elim (some (most (oneCopy heads 0))) (·.toNat?)) | Shell.wrong "batches= and links= take a number"
    let all := kits.all (fun k => alike k && fit k) && oneCopy heads batches links && 0 < batches && indexedAlike heads
    for (k, x) in kits.zip heads do IO.println s!"{k.length} rooms from pin {Main.hex x.pin}: roster {yes (alike k && fit k)}, the first kit's proof of the weights {yes (heads.head?.all fun y => y.copy = x.copy ∧ y.model.form = x.model.form)}, safeguard reads no string {yes (x.guard.form.2.reads = [])}, a batch reads {x.opens} places, a link {x.reads}"
    IO.println s!"on each side all commit programs have an index or none has: {yes (indexedAlike heads)}"
    IO.println s!"{(kits.map (·.length)).sum} rooms in all (the single theorem under keys takes 32)"
    IO.println s!"{kits.length} safeguards on one copy of the weights, {batches} batches of all kits a copy, {links} links of all copies at once: {yes all}"
    return if all then 0 else 1
  | _ => IO.println "klr: the check that several programs (rooms) stand on one pair of commitments. It runs once for a kit; klv keeps each room and checks proofs.

  klr room TEXT OUT pin= TEXTS [spec= files=] [first=1] [plans=0]    check one room and its plans as klq does, and write its line
  klr roster LINE .. [par=]                           compare one's own lines; with par= also that they serve its proofs and keys
  klr keys LINE ..                                    check lines of any keys: one block and one set of the commitment's parameters have one commit key
  klr beside LINE .. + LINE .. [links=N,..]           check kits on one master of the weights, each within its number of links (else the most that all may have); name all kits that share a master of either kind; safeguards=own if no two share a safeguard's
  klr beside .. frames=any                            the same with a master for each frame of the weights; the printed places count all kits
  klr copy LINE .. + LINE .. [batches=N] [links=N]    check up to 16 kits on one copy of the weights, each with a safeguard and its master of its own, within these numbers (else the most)
  klr model LINE ..                                   check that the lines have the same commit files for the weights, and nothing else

TEXT and TEXTS as in klv; first=1 marks a program that may fail on a valid batch; plans=0 leaves completeness and zero knowledge unchecked. veil=1 changes nothing: with plans klr makes that check, and for a class klv keep does.
Exit: 0 YES, to what was checked; 1 NO; 3 NO ANSWER."; return 3
end
def main : List String → IO UInt32 := Shell.start (@asking ⟨checksum% asking⟩)
end KL.Klp.Rooms
