-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BondKlv.lean: a bond or a twin is a batch on a root and one of a plan's stacks. Its texts, its checks, and what a yes gives. -/
import KL.CardsThin
import KL.BondRows
import KL.BondGame
namespace KL.Bond
open KL.Klv KL.Bridge KL.Hash Spec HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference
open Quick.Run (L)
open scoped ENNReal NNRat
abbrev Rows := List ℕ → ZMod p128
def _root_.KL.Klv.Half.shape (h : Half) : List ℕ := [h.code.len - h.tail - 1, h.rows - 1]
/-- **The rows under an ID**, whatever they hold. Frame, code, rows and tail alone are read. -/
noncomputable def rowsOf (h : Half) : Reader Rows := (h.committed false).extractor fun o => some <| clip h.shape fun l =>
  valueF Word.point (oracleLeaf h.code.n h.rows o.tail) (readLeaf [1, h.rows - 1] ((o.headD []).drop 32)) (samplePoints p128 ((o.headD []).take 32)) h.rows h.code ((h.tail + l.headD 0) :: l.tail)
theorem rows_stable (h h' : Half) : Stable (rowsOf h) (rowsOf h') Compiler.collisionError := stable _ _ _ _ trivial trivial
/-- What an extractor finds is a part of these rows. -/
def Reads {W : Type} (e : Reader W) (value : W → Rows) (h : Half) (shape : List ℕ) : Prop := ∀ c l, ∀ w ∈ e c l, ∃ x ∈ rowsOf h c l, value w = clip shape x
theorem reads (T : Papers) (M U proof) : Reads ((T.guarded M).weightsOf U proof) (·.1) T.model T.model.shape ∧ Reads ((T.guarded M).bareOf U proof) (·.1) T.guard T.pair.bare := by
  constructor <;> intro c l w m
  · obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 m; obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 b
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨y, a, rfl⟩, (clip_clip _ _).symm⟩
  · obtain ⟨y, a, b⟩ := Option.bind_eq_some_iff.1 (show Option.bind (preimage l _) _ = _ from m); obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 b
    exact ⟨_, Option.bind_eq_some_iff.2 ⟨y, a, rfl⟩, rfl⟩
theorem rows_clip {h : Half} {c l x} (m : x ∈ rowsOf h c l) : clip h.shape x = x := by
  obtain ⟨_, -, ⟨⟩⟩ := Option.bind_eq_some_iff.1 m; exact clip_clip _ _

/-- The texts of a bond (for the safeguard) or a twin (for the weights), the proofs of their matrices, and the root's layout. -/
structure Root where
  papers : Papers
  proofs : Run.Proofs
  layout : Layout
variable (R : Root) (T : Papers) (Y : Setup) (guard : Bool)
/-- A bond reads the root and the plan's second stack, a twin the plan's weights and the root. -/
def Root.on : Papers := if guard then { R.papers with guard := T.guard, kinds := T.kinds, indexFrame := T.indexFrame, index := { T.index with far := R.papers.index.far, granted := R.papers.index.granted, picks := [], owners := [] } }
  else { R.papers with model := T.model, index := { R.papers.index with carried := [], spare := 0 } }
def Root.half : Half := if guard then R.papers.model else R.papers.guard
def Root.pairs : Pairs := pairsOf (R.papers.part.rules.headD {})
def Root.meant (F F' : Rows → Prop) : Meaning := ⟨F, F', fun _ _ _ => True, fun w s _ _ _ => Equal R.pairs w (clip (R.on T guard).pair.bare s)⟩
/-- The rules of this one-time program force the format. -/
def Forcing (h : Half) (G : Ground p128) : Prop := ∀ σ : Leaves (ZMod p128), (∀ i ∈ h.part.book.base, σ i = h.data.leaves h.part i) → ∀ K ∈ h.part.rules, K.Holds G σ 0 0 → G.Format (σ wts)
/-- The rows are in every format that it forces. -/
def forced (h : Half) (w : Rows) : Prop := ∀ G : Ground p128, G.pt = Word.point → Forcing h G → G.Format w
abbrev Root.meaning : Meaning := R.meant T guard (if guard then fun _ => True else forced T.model) fun _ => True
/-- The plan's texts and layout with the root in the place of the safeguard. -/
def Root.texts : Papers := { T with guard := R.papers.model, index := {} }
def Root.laid : Setup := { Y with laid := Y.laid.zipWith (fun E E' => E.filter (·.n.kind ≠ .guard) ++ E'.filter (·.n.kind = .guard)) R.layout.laid }
/-- The same for the weights. -/
def Root.named : Papers := let h := R.papers.guard; { T with model := { T.model with code := h.code, rows := h.rows, tail := h.tail, frame := h.frame } }
def Root.read : Setup := { Y with word := R.layout.word, laid := Y.laid.zipWith (fun E E' => E.filter (·.n.kind ≠ .weight) ++ E'.filter (·.n.kind = .weight)) R.layout.laid }
/-- By its frame the weights' root names no function, and may leave tensors out. -/
def Root.alone : Bool := "root: rows alone".toUTF8.toList <+: R.papers.guard.frame
/-- All that the reading of the weights' root rests on. -/
def Root.bytes : List UInt8 := let h := R.papers.guard
  if R.alone then R.layout.bytes .weight h.code h.rows h.tail R.layout.laid.length else Setup.reading ⟨R.layout, Y.lineup⟩ false h.code h.rows h.tail T.model.part.rules.length T.terms.toManner 0
/-- The root lists all tensors, and the word if there is one. -/
def Root.whole : Bool := List.Forall₂ (covers .weight · ·) Y.laid R.layout.laid ∧ (R.layout.word = [] → Y.word = []) ∧ (R.layout.tidy.isEmpty ∨ Y.lineup matches .menu ..)
def Root.framed : Bool := let frame := R.papers.guard.frame
  frame.drop (frame.length - 64) = hexDigest (R.bytes T Y) ∧ if R.alone then ∀ E ∈ R.layout.only .weight, E ≠ [] else R.whole Y
/-- The frame ends in the layout's digest, and the pairs carry the plan's tensors to the root's: all of the safeguard's, and those of the weights that the root names. -/
def Root.fits : Bool := if guard then (tied (R.texts T) (R.laid Y) ∧ rawSizes (Y.only .guard) = rawSizes (R.layout.only .guard)) ∧ List.Forall₂ (fun E E' => carries (R.pairs.map .swap) .guard E E' ∧ covers .guard E E') Y.laid R.layout.laid
  else R.framed T Y ∧ List.Forall₂ (carries R.pairs .weight · ·) Y.laid R.layout.laid ∧ (R.layout.word = [] ∨ terms R.pairs Y.word R.layout.word)
/-- No tables, and only laws that say p = 0. -/
def free (part : KL.Part) : Bool := part.tables.isEmpty ∧ ∀ K ∈ part.laws, K.gives.debts = [] ∧ ∀ c ∈ K.gives.claims, c.pending = [] ∧ ∀ t ∈ c.terms, t.coef % prime = 0
/-- **What a text owes for a root or its batch**: the laws hold on any ground, whatever the string makes. -/
def Lawful (part : KL.Part) (data : Klv.Data) (made : List ℕ) : Prop := ∀ (G : Ground p128) D, (∀ i ∉ made, D i = data.leaves part i) → part.book.OneSetting G D
def freeBy (part : KL.Part) (data : Klv.Data) (made : List ℕ) : Bool := part.door.or (Lawful part data made) (free part)
/-- No law gives the format, and a safeguard's tables and laws don't rest on it. -/
def formless (part : KL.Part) (guard : Bool) : Bool := (∀ K ∈ part.laws, .format ∉ K.gives.debts) ∧ (guard → (∀ t ∈ part.tables, .format ∉ t.rests.debts) ∧ ∀ K ∈ part.laws, .format ∉ K.needs.debts)
/-- Root and batch owe nothing, and every rule of the batch states the pairs. -/
def Root.plain : Bool := let B := R.on T guard
  (B.pair.calls ≤ 2 ^ 48 ∧ ∀ K ∈ B.guard.part.rules, B.index.carried ⊆ K.claims) ∧ (freeBy (R.half guard).part (R.half guard).data (B.index.made.map (·.1)) ∧ freeBy B.part B.data (B.index.made.map (·.1))) ∧ (∀ K ∈ B.part.rules, ∀ q ∈ R.pairs, stated q ∈ K.claims ∧ inShape q.2 B.pair.bare) ∧
  formless (if guard then T.guard else T.model).part guard
def Root.rest (_ : Unit) : Bool := (R.plain T guard && R.fits T Y guard) && grants (R.on T guard).thin
def Root.ahead (_ : Unit) : Option Ready := before (R.on T guard) (1 / 2 ^ 128) perCheck R.proofs (R.rest T Y guard)
/-- The two IDs in the order of the stacks. -/
def order (c : Ids) : Ids := if guard then c else c.swap
/-- **The program**: one client's receipt passes, and the reports give a verdict at its slot. -/
def Root.verifier (log : Bool) (root own : Commitment) (f : Shared) (later : Option ByteArray × Option ByteArray) (x : Client) (evidence : List ByteArray) : Bool :=
  let c := order guard (root, own); let said := linkedOn (R.on T guard) (R.ahead T Y guard) log c.1 c.2 f later [x] evidence
  said.1.headD false && (said.2.bind (·.lookup (number (((L x.2.2).drop 1).take 4)))).isSome
abbrev Given := List Token × List Token × (ProofFiles × LinkFiles) × List Bytes
variable (U : ServiceTypes) (proof : U.Package → ProofFiles)
noncomputable abbrev Root.bitCheck := relinkedBitCheck (R.on T guard) (1 / 2 ^ 128) perCheck R.proofs (R.rest T Y guard) (R.meaning T guard) U proof
noncomputable def Root.check (root own : Commitment) (x : Given) : Test := passes (R.bitCheck T Y guard U proof) (order guard (root, own)) x
theorem passes_eq (B : Papers) (proofs rest M log c c' f later) (x : Client) (evidence : List ByteArray) : let said := linkedOn B (fun _ => before B (1 / 2 ^ 128) perCheck proofs rest) log c c' f later [x] evidence
    (said.1.headD false && (said.2.bind (·.lookup (number (((L x.2.2).drop 1).take 4)))).isSome) = (passes (relinkedBitCheck B (1 / 2 ^ 128) perCheck proofs rest M U proof) (c, c')
      (x.1, x.2.1, (f.files c' x.2.2, later.1.map L, later.2.map L), evidence.map L)).evaluate blake2b := by
  intro said
  have : let A := relinkedBitCheck B (1 / 2 ^ 128) perCheck proofs rest M U proof; let links := (later.1.map L, later.2.map L)
      said.1 = [x].map (fun x => (A.check (c, c') x.1 x.2.1 (f.files c' x.2.2, links)).evaluate blake2b) ∧
      (fun slot => said.2.bind (·.lookup slot)) = (A.read (c, c') (A.shared (f.files c' x.2.2, links)) (evidence.map L)).evaluate blake2b := by
    simp only [said, linkedOn, show B.light = Papers.thin { B with spans := 1, room := #[] } from rfl, linked_light, BitCheck.underRule, Hash.under]
    cases h : before B (1 / 2 ^ 128) perCheck proofs rest with
    | none => exact ⟨List.map_map, rfl⟩
    | some K =>
      obtain ⟨a, b⟩ := relinked_eq U proof (T := { B with spans := 1, room := #[] }) (M := M) one_span log true c c' f (before_ok h).1 later
      exact ⟨List.map_map.trans (List.map_congr_left fun x _ => ((check_linked _ _ _ _ _ _ _ rfl).trans (congrArg Option.isSome (a x))).symm),
        ((read_linked ..).trans (congrArg (fun v slot => Option.bind v (·.lookup slot)) (b evidence .empty))).symm⟩
  simp only [passes, through_evaluate_bind]
  rw [← this.2, this.1]; rfl
theorem Root.answers (log root own f later x evidence) : R.verifier T Y guard log root own f later x evidence =
    (R.check T Y guard U proof root own (x.1, x.2.1, (f.files (order guard (root, own)).2 x.2.2, later.1.map L, later.2.map L), evidence.map L)).evaluate blake2b :=
  passes_eq U proof _ _ _ _ log _ _ f later x evidence

/-! ## Soundness -/
/-- What the plan's one-time programs owe has been shown, whatever the string makes, for a forced format that takes F. -/
def Owed (F : Rows → Prop) : Prop := ∃ G G' : Ground p128, ((G.pt = Word.point ∧ G'.pt = Word.point) ∧ Forcing T.model G ∧ ∀ w, F w → G.Format w) ∧ T.model.part.book.OneSetting G (T.model.data.leaves T.model.part) ∧ T.unfed.guard.part.book.OneSetting G' (T.guard.data.leaves T.unfed.guard.part)
theorem owed_of {M} (h : (T.unfed.guarded M).Settled ∧ (T.unfed.guarded M).Forces) : Owed T M.Format := ⟨_, _, ⟨⟨rfl, rfl⟩, h.2.1.1, fun _ => id⟩, h.1.1.1, h.1.2.1⟩
theorem owed_packed {M} (h : (T.unfed.packed M).Settled ∧ (T.unfed.packed M).Forces) : Owed T M.Format := ⟨_, _, ⟨⟨rfl, rfl⟩, h.2.1.1, fun _ => id⟩, h.1.1.1, h.1.2.1⟩
theorem holds_under {P : Props} {G G' : Ground p128} {σ} (h : P.Holds G σ 0 0) (pt : G.pt = G'.pt) (f : .format ∈ P.debts → G.Format (σ wts) → G'.Format (σ wts)) : P.Holds G' σ 0 0 := by
  cases G; cases G'; cases pt; exact ⟨h.1, fun x n => by have := h.2 x n; cases x <;> first | exact this | exact f n this⟩
theorem setting_free {part : KL.Part} (h : free part) (G : Ground p128) (D) : part.book.OneSetting G D := fun _ _ => by
  obtain ⟨a, b⟩ := of_decide_eq_true h
  refine ⟨by simp [Part.book, List.isEmpty_iff.1 a], fun K m _ => ⟨fun c n _ _ _ _ => ?_, (b K m).1 ▸ nofun⟩⟩
  rw [((b K m).2 c n).1]
  refine List.sum_eq_zero (List.forall_mem_map.2 fun t k => mul_eq_zero_of_left ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 ?_) _)
  exact prime_eq ▸ Int.dvd_of_emod_eq_zero (((b K m).2 c n).2 t k)
theorem freeBy_ok {part data made} (h : freeBy part data made) : Lawful part data made := Door.or_ok h fun h G D _ => setting_free h G D
theorem setting_loose {part part' : KL.Part} {G G' : Ground p128} {D D'} (h : part'.book.OneSetting G D) {guard} (k : formless part guard) (le : guard = false → ∀ w, G'.Format w → G.Format w) (same : part'.tables = part.tables ∧ part'.laws = part.laws) (pt : G.pt = G'.pt)
    (base : ∀ i ∈ part'.book.base, i ∈ part.book.base ∧ D' i = D i) : part.book.OneSetting G' D' := fun σ e => by
  obtain ⟨a, b⟩ := h σ fun i m => (e i (base i m).1).trans (base i m).2
  obtain ⟨c, d⟩ := of_decide_eq_true k
  have up {P : Props} (r : P.Holds G' σ 0 0) (n : guard → .format ∉ P.debts) := holds_under r pt.symm fun m => by cases guard; exacts [le rfl _, absurd m (n rfl)]
  have down {P : Props} (r : P.Holds G σ 0 0) (n : .format ∉ P.debts) := holds_under r pt (absurd · n)
  cases G; cases G'; cases pt
  rw [Part.book, ← same.1, ← same.2] at *
  exact ⟨fun t m r => a t m (up r fun g => (d g).1 t m), fun K m r => down (b K m (up r fun g => (d g).2 K m)) (c K m)⟩
theorem gated {W S : Type} {ok A} {e : Reader W} {e' : Reader S} {right} (h : ok = true → ∃ a ≤ 2 ^ 49, VerdictsSound A e e' right (Errors.compiled ⟨up (1 / 2 ^ 128), up perCheck, up strung⟩ a)) :
    VerdictsSound ((gateBitCheck ok A).underRule endRule) e e' right (Cards.Thin.wider · 1) := by
  cases ok
  · have s : VerdictsSound (gateBitCheck false A) e e' right 0 := gate_verdicts fun h => nomatch h
    exact fun a b c d e f g => (s.underRule endRule_rare a b c d e f g).trans Cards.Thin.none_wider
  · obtain ⟨_, le, s⟩ := h rfl; exact fun a b c d e f g => (s.underRule endRule_rare a b c d e f g).trans (Cards.Thin.one_wider le)
variable {R T Y guard F₀} (owed : Owed T F₀)
include owed
/-- All but the formats. That of a twin's weights is the plan's, or the forced one. -/
theorem Root.settled (yes : (R.ahead T Y guard ()).isSome) (F F') (le : guard = false → ∀ w, F w → F₀ w ∨ forced T.model w := by exact fun e w h => .inl (by simpa [e] using h)) : let S := (R.on T guard).guarded (R.meant T guard F F')
    (S.passes ∧ (S.bounded (1 / 2 ^ 128) perCheck ∧ S.risk ≤ strung) ∧ { S with index := {} }.Grounded ∧ S.Granted) ∧
    (∀ s, (S.at s).Settled ∧ (S.at s).Rights ∧ ∀ σ : Leaves (ZMod p128), (∀ i ∈ S.guard.once.book.base, σ i = (S.at s).guardData i) → ∀ K ∈ S.guard.once.rules, (∀ c ∈ K.claims, c.Holds σ 0 0) → S.Carries (S.at s).guardData (σ wts)) ∧
    S.calls ≤ 2 ^ 48 ∧ R.fits T Y guard := by
  obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 yes
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, -⟩ := Klv.vouched (R.meant T guard F F') h
  obtain ⟨r, g⟩ := Bool.and_eq_true_iff.1 (before_ok h).2.2.2.2
  obtain ⟨r, fits⟩ := Bool.and_eq_true_iff.1 r
  obtain ⟨⟨few, shown⟩, ⟨root, batch⟩, rules, form⟩ := of_decide_eq_true r
  obtain ⟨G, G', ⟨pt, force, takes⟩, x, y⟩ := owed
  refine ⟨⟨a, b, c, fun m => ⟨fun _ => grants_ok _ g rfl _ _ (blank_plain _ _), d m⟩⟩, fun s => ⟨⟨⟨?_, fun _ => freeBy_ok batch _ _ fun _ => make_old⟩, ?_, nofun⟩, ?_, fun σ k K m r c n => (c.holds_congr fun i j => ?_).2 (r c (shown K m n))⟩, few, fits⟩
  · cases guard
    exacts [setting_loose x form (fun e w h => (le e w h).elim (takes w) (· G pt.1 force)) ⟨rfl, rfl⟩ pt.1 fun _ m => ⟨m, rfl⟩, freeBy_ok root _ _ fun _ _ => rfl]
  · cases guard; · exact freeBy_ok root _ _ fun _ => make_old
    refine setting_loose y form nofun ⟨rfl, rfl⟩ pt.2 (List.forall_mem_map.2 fun q m => ⟨List.mem_map_of_mem (unfed_leaves q m).1.1, ?_⟩)
    exact (make_old (unfed_leaves q m).1.2).trans ((unfed_leaves q m).2 _).symm
  · rintro _ _ _ _ _ _ σ _ - - - - - - - - ⟨K, m, k⟩ -
    exact equal_of k (rules K m)
  · by_cases q : i = wts; · simp [q]
    rw [Function.update_of_ne q]
    exact (k i ((of_decide_eq_true (of_decide_eq_true a).2.2.2.1.2).2.2.2.2.2.1.2 (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨c, n, j⟩, decide_eq_true q⟩))).symm
theorem Root.vouched (yes : (R.ahead T Y guard ()).isSome) : ((R.on T guard).guarded (R.meaning T guard)).Vouched (1 / 2 ^ 128) perCheck ∧ (R.on T guard).pair.calls ≤ 2 ^ 48 ∧ R.fits T Y guard :=
  let ⟨⟨a, b, c, d⟩, e, f⟩ := Root.settled owed yes (if guard then fun _ => True else forced T.model) (fun _ => True) fun e w h => .inr (by simpa [e] using h)
  ⟨⟨a, b, fun s => (e s).1, fun s => ⟨⟨fun σ k K m r => by cases guard; exacts [fun G pt f => f σ k K m (holds_under r pt.symm fun _ u => u G pt f), trivial], fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩, ⟨fun σ k K m r => ⟨trivial, (e s).2.2 σ k K m r.1⟩, nofun⟩, (e s).2.1⟩, c, d,
    fun _ _ => ⟨.rfl, fun _ w => funext₃ fun _ _ _ => congrArg (Equal R.pairs w) (clip_clip _ _)⟩⟩, f⟩
theorem Root.sound : let S := (R.on T guard).guarded (R.meaning T guard); VerdictsSound (R.bitCheck T Y guard U proof) (S.weightsOf U proof) (S.bareOf U proof)
    (fun w s _ _ _ => R.fits T Y guard ∧ Equal R.pairs w.1 (clip (R.on T guard).pair.bare s.1)) (Cards.Thin.wider · 1) := by
  refine gated fun yes => ?_
  obtain ⟨k, few, fits⟩ := Root.vouched owed yes
  simp only [fits, true_and]
  exact ⟨_, show (R.on T guard).pair.calls + 69 ≤ _ by omega, k.linkedVerdicts U proof () false⟩
omit owed
variable (R T Y) in
/-- **The safeguards are the same**: all tensors of all branches. -/
def Root.Guards (y s : Rows) : Prop := (tied (R.texts T) (R.laid Y) ∧ rawSizes (Y.only .guard) = rawSizes (R.layout.only .guard)) ∧ Y.laid.length = R.layout.laid.length ∧ ∀ d, tensors .guard (Y.laid.getD d []) s = tensors .guard (R.layout.laid.getD d []) y
variable (R T Y) in
/-- **The weights are the same** in all tensors that the root names, and in the branch if it names the word. -/
def Root.Weighs (x w : Rows) : Prop := R.framed T Y ∧
  (∀ d, Agree w x .weight (Y.laid.getD d []) (R.layout.laid.getD d [])) ∧ (R.layout.word ≠ [] → Y.branch w = R.layout.branch x)
theorem each {α : Type} {r : List α → List α → Prop} {l l'} (h : List.Forall₂ r l l') (z : r [] []) (d : ℕ) : r (l.getD d []) (l'.getD d []) := by
  induction h generalizing d; exact z
  rename_i a _ ih; cases d; exacts [a, ih _]
include owed
theorem Root.twin {W : Type} {e : Reader W} {value} (k : Reads e value T.model T.model.shape) : Holds (R.check T Y false U proof) (rowsOf R.papers.guard) e (fun x w => R.Weighs T Y x (value w)) (Cards.Thin.wider · 1) := by
  refine holds_of (Root.sound (guard := false) U proof owed) .swap fun c l x a y b ⟨fits, eq⟩ s m => ?_
  obtain ⟨u, a, e⟩ := (reads (R.on T false) _ U proof).1 _ _ x a; obtain ⟨v, b, e'⟩ := (reads (R.on T false) _ U proof).2 _ _ y b; obtain ⟨u', m, e''⟩ := k _ _ s m
  obtain rfl : u = u' := Option.some.inj (a.symm.trans m)
  obtain ⟨t, all, word⟩ := of_decide_eq_true fits
  replace eq : Equal R.pairs (value s) v := (congrArg₂ (Equal R.pairs) (e.trans e''.symm) (((congrArg _ e').trans (clip_clip _ _)).trans (rows_clip b))).mp eq
  exact ⟨v, b, t, fun d => carries_ok eq (each all rfl d), fun n => congrArg ZMod.val (terms_ok eq (word.resolve_left n) ok_zero)⟩
end KL.Bond
