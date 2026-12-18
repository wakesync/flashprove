-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The ends of a class pay what they owe the schedule, given how tensors move between their tokens and the layers'. -/
import Direct.MenuEndsSteps
import Direct.MenuZone
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu List
variable [Setting] [Booked]
theorem Declared.append {H K P R R' post : Known} {keys keys' all i tabs l l'} (h : Declared K keys i R tabs P l) (s : ∀ x, H x → K x)
    (h' : Declared (fun x => H x ∧ P x) keys' i R' tabs post l') (k : (∀ a ∈ keys, a ∉ keys') ∧ keys ++ keys' ⊆ all := by decide +kernel) :
    Declared H all i (fun x => R x ∧ R' x) tabs post (l ++ l') :=
  let ⟨a, _, ⟨n, c⟩, t⟩ := h; let ⟨a', _, ⟨n', c'⟩, t'⟩ := h'
  ⟨forall_mem_append.2 ⟨a, a'⟩, _, ⟨nodup_append.2 ⟨n, n', fun u m _ m' e => k.1 _ (c u m).2.2 (e ▸ (c' _ m').2.2)⟩, forall_mem_append.2
    ⟨fun u m => (c u m).imp_right (.imp_right fun z => k.2 (mem_append_left _ z)),
      fun u m => (c' u m).imp_right (.imp_right fun z => k.2 (mem_append_right _ z))⟩⟩, t.append s (fun _ => id) t'⟩
theorem Declared.mono {H K R R' post post' : Known} {keys i tabs l} (h : Declared K keys i R tabs post l) (s : ∀ x, H x → K x)
    (r : ∀ x, H x → (R x ↔ R' x)) (p : ∀ x, H x → post x → post' x) : Declared H keys i R' tabs post' l :=
  let ⟨a, _, n, t⟩ := h; have t := t.mono s .rfl r fun _ => id; ⟨a, _, n, t.1, fun x m => p x m.1 (t.2 x m)⟩
theorem Declared.know' {H K R post post' : Known} {keys i tabs l} (h : Declared K keys i R tabs post l) (s : ∀ x, H x → K x)
    (p : ∀ x, H x → post x → post' x) : Declared H keys i R tabs post' l := h.mono s (fun _ _ => .rfl) p
theorem Declared.nil {H post : Known} {keys i tabs} (h : ∀ x, H x → post x) : Declared H keys i (fun _ => True) tabs post [] :=
  ⟨nofun, [], ⟨.nil, nofun⟩, .nil h⟩
theorem Past.bind {α β ids} {m : RV α} {k : α → RV β} {Q R} (h : Past ids m Q) (g : ∀ y l, Q y l → Does (k y) fun z l' => R z (l ++ l')) :
    Past ids (m >>= k) R := fun r n s i => (h r n s i).bind fun y n' _ ⟨l, a, q⟩ =>
  (g _ l q y.2 n' fun w z => s w (a.weights z)).mono fun _ _ _ ⟨_, b, p⟩ => ⟨_, a.append b, p⟩
theorem Does.unmannered [Outline] (h : ¬Mannered) {Q R} : Does (markRows.V Q) R := by
  unfold markRows.V; exact .require fun p => (h ⟨Nat.pos_of_mul_pos_right (of_decide_eq_true p).1, (of_decide_eq_true p).2⟩).elim

variable [M : Outline] {B : Batch} [K : Classy B]
/-- The ends' outline, with its own slots and spans. -/
@[reducible] def reseated (slots spans : ℕ) (spanAxes : Axes) : Outline := { unbounded with slots, spans, spanAxes }
abbrev nearOutline : Outline := reseated M.slots M.spans M.spanAxes
/-- The embedding's lines in a class. -/
class Worded' : Prop where
  lines : M.embeddingLines = cutLines (2 ^ 18) M.cards 11
variable [W : Worded'] {ns nw : ℕ} {ax : Axes}
instance : @Lined (reseated ns nw ax) :=
  have e : ∃ b p e, M.embeddingLines = [axis "v_part" M.cards, axis "v_block" b, axis "v_piece" p, axis "v_entry" e, Model.lane] := ⟨_, _, _, W.lines⟩
  @Lined.mk (reseated ns nw ax) M.embeddingLines (Names.wider (A := Readable.bare M.channels)) e
    (by obtain ⟨_, _, _, e⟩ := e; rw [e]; exact .wider) (let ⟨_, _, _, e⟩ := e; ⟨_, _, _, _, e, rfl⟩)
abbrev inputByte : Axis := boundedOf "head_byte" 3
omit W in
include K in
theorem broad_inputs [b : Limit "head_byte" 3] : (Fitted channels ∧ Broad' channels) ∧ Fitted (inputByte :: channels) ∧ Broad' (inputByte :: channels) := by
  have w := K.wide.fits; have := b.fits
  simp only [K.channels, channelTail, Fitted, Broad', forall_mem_cons, boundedOf, axis]; simp [*]
instance : Names (Readable.bare (inputByte :: channels)) inputNames := inferInstanceAs (Names _ ("head_byte" :: _))
local notation "𝕆" => reseated ns nw ax
variable (E : Menu.Ends.V) (S : Ends.Model) [X : @EndsFit (reseated ns nw ax) S] (H : Known)
/-- The probe's share and caps at the ends' tokens. -/
def ProbedAt (i : ℕ) (y : Atom.V) (capped : Spec.Ex) (x : Both) : Prop :=
  (∀ w live : Atom.V, w.axes = guardLines ++ Model.probe :: Readable.bare channels → Named x ⟨.guard, 0, "safeguard/words"⟩ [guardLines, Model.probe :: Readable.bare channels] w → ShowsOn live (channels.take 1) (fun _ => 1) →
    Is x ([(S.which, [Model.probe])] ++ rowDict (M := 𝕆) S) (E.there (Tensor.summed.V (y * (Tensor.fix.V w guardLines i * live)) channels))
      ((Spec.Ex.sum S.channel (S.stored (S.body.probedName i) [.on [S.channel]] * Ends.Model.words (.num i) (.on [S.which, S.channel]))).val x.W)) ∧
  ∀ caps, Tallies B x caps (capped.val x.W) → Is x (Seats.dict (M := 𝕆) S.toBatch) (E.there (Tensor.named.V caps "caps" tokens false))
    ((S.body.cappedEx S.toBatch i).val x.W)
/-- **How tensors move** between the ends' tokens and the layers'. -/
structure Moves (source : Nm) (back there refusal : Known) (view : ℕ → Known) (capped : ℕ → Spec.Ex) : Prop where
  back : ∀ y, Bordered y (tokens (M := 𝕆) ++ channels) → Does (StateT.lift (E.storedBack y)) fun z => Declared (fun x => H x ∧
    NamedOn x embedded (rowGroups (M := 𝕆) S ++ [Readable.bare channels]) (tokens (M := 𝕆) ++ channels) y) ["dealt/embedded"] 0 back []
      (NamedOn · source (Seats.groups B ++ [Readable.bare channels]) (tokens ++ channels) z)
  there : let C := inputByte :: channels; ∀ y, Bordered y (tokens ++ C) → Does (StateT.lift (E.storedThere y)) fun z => Declared (fun x => H x ∧
    NamedOn x ⟨.cell, layers, "head/input"⟩ (Seats.groups B ++ [Readable.bare C]) (tokens ++ C) y) ["head/spread"] 0 there []
      (NamedOn · S.body.outName (rowGroups (M := 𝕆) S ++ [Readable.bare C]) (tokens (M := 𝕆) ++ C) z)
  refused : ∀ t, Coded t tokens → let g := Seats.groups B ++ [Readable.bare channels]
    Tells (fun x => H x ∧ Spread x ⟨.cell, 0, "stream"⟩ g t ∧ Unlit x ⟨.cell, 0, "stream"⟩ g t) (refusals E t) [] refusal [] fun _ => True
  view : ∀ i ≤ layers, ∀ y : Atom.V, Bordered y (tokens ++ channels) → Past y.reads (pure ()) fun _ => Declared (fun x => H x ∧
    NamedOn x ⟨.cell, i, "stream/x"⟩ (Seats.groups B ++ [Readable.bare channels]) (tokens ++ channels) y) ["view/x"] i (view i) []
      (ProbedAt (B := B) (ns := ns) (nw := nw) (ax := ax) E S i y (capped i))
/-- What the steps hand on. -/
def ending (source : Nm) (back there refusal : Known) (view : ℕ → Known) : Ending := let C := inputByte :: channels
  { S, source, back, there, refusal, view, few := fewAxis S
    fit Y := 0 < S.patterns ∧ Y.found.length = 2 ∧ Y.fromLater = none, marked Y := Y.Is (M := 𝕆) S
    kept w := Bordered w.1 (embeddingLines ++ C) ∧ ShowsOn w.2 (channels.take 1) fun _ => 1
    held w x := NamedOn x ⟨.weight, 0, "head/lines"⟩ [embeddingLines, Readable.bare C] (embeddingLines ++ C) w.1
    sums t := Fields t (sumsFields (M := 𝕆)) true, summed i t x := Spread x (Ends.Model.cell "safeguard/sums" i) (rowGroups (M := 𝕆) S ++ [[Model.probe]]) t
    heads Y z x := Heads (M := 𝕆) S Y z.next z.chosen z.logit x ∧
      Is x (rowDict (M := 𝕆) S) z.allClear ((S.closing * (1 - S.beaten)).val x.W) }
/-- The ends' weights have their names. -/
structure EndsBooked : Prop where
  embedding : Booked.on "embedding/lines" ⟨.weight, 0, "embedding/lines"⟩ [Readable.bare ownedLines, Readable.bare channels] (ownedLines ++ channels)
  head : let A := inputByte :: channels
    Booked.on "head/lines" ⟨.weight, 0, "head/lines"⟩ [Readable.bare embeddingLines, Readable.bare A] (embeddingLines ++ A)
  unused : Booked.on "head/unused" ⟨.weight, 0, "head/unused"⟩ [Readable.bare embeddingLines] embeddingLines
variable {S H} [Y : @Mannered (reseated ns nw ax)] [Z : @Topped (reseated ns nw ax) _ S] [Γ : Gained S] [@Guarded _ (reseated ns nw ax)] [Limit "head_byte" 3]
theorem ended_of {there storedThere storedBack pieces refused turns Q L G T source back forth refusal view capped}
    (inputs : S.inputs = 3 * 8192) (book : EndsBooked) (seated : Seated (M := 𝕆) S Q L) (plain : M.terms.prompted = none)
    (base : ∀ x, H x → Rowed S L x.W ∧ (x.W ⟨.weight, 0, "model/gain"⟩ [0] : F) = wordOf "model/gain" 0)
    (cut : turns = Model.turns (M := 𝕆) S.atOnce S.fewer)
    (score : ∀ {x : Both} {j o}, H x → j < S.turns → Scored (M := 𝕆) S j Q.rows o x → G o ∧ (T o x.θ x.own ↔ ∀ z ∈ S.telling j, x.Zero z))
    (reveal : ∀ {x : Both} {number}, H x → Is x (rowDict (M := 𝕆) S) number (shownAt (M := 𝕆) S x.W) →
      let o : Output.V := ⟨"reveal", 0, slot (M := 𝕆), [], [("verdict", 0, Q.telling * Tensor.fix.V number ((position (M := 𝕆)).diff Q.apart) 0)]⟩
      G o ∧ (T o x.θ x.own ↔ S.unveilRule.Hold x.W)) :
    let E : Menu.Ends.V := ⟨𝕆, turns, there, storedThere, storedBack, pieces, refused⟩
    Moves (B := B) (ns := ns) (nw := nw) (ax := ax) E S H source back forth refusal view capped →
    Ended E Q B (ending (ns := ns) (nw := nw) (ax := ax) S source back forth refusal view) H G T inputByte capped := by
  intro E moves
  obtain ⟨c, c'⟩ := broad_inputs (B := B)
  have bV : Bare embeddingLines := Names.bare (A := headAxes (M := 𝕆)); have bU : Bare ownedLines := Names.bare (A := ownedLines (M := 𝕆))
  obtain ⟨bE, bH, bL⟩ := book; rw [bU.unmasked.bare] at bE; rw [bV.unmasked.bare] at bH bL
  have wide {U C} (u : Bare U) (c : Broad' C) : Broad' (U ++ C) := forall_mem_append.2 ⟨fun a m => .inr (u a m).2, c⟩
  have : Stands S.input (Readable.bare (inputByte :: channels)) 45 := ⟨rfl, by
    rw [show Readable.bare (inputByte :: channels) = axis "head_byte" 3 :: Readable.bare channels from rfl, volume_cons, volume_channels]; exact inputs.symm⟩
  refine ⟨Does.mono (Does.markRows (M := 𝕆) seated plain) fun _ _ h => ⟨h.1.2, .of h.2.1 (h.2.2.mono (fun x a => (base x a).1) .rfl (fun _ _ => .rfl) fun _ => id)⟩,
    fun U _ => ?_, moves.refused, fun i le w y caps before k b s => ?_, fun U w y t f k b s => ?_, ?_, fun j lt U z real f r => ?_,
    Γ.ticks, X.probes, fun _ => rules_parts (M := 𝕆) (E := S)⟩
  · refine .one .weight' fun head ⟨n, g, _, _, o⟩ => .made (showsOn_marking ⟨c.1.sub (take_subset ..), fun v m => ?_⟩) fun live s =>
      .one .weight' fun w ⟨n', g', _, _, o'⟩ => Does.bind (Proves.linesOn (M := 𝕆) (E := S) "token0" "token1" "token2" "token3" (@LinedUp.embedding 𝕆 _ S) embedded
        ⟨.weight, 0, "embedding/lines"⟩ (v := S.channel) (o' _ _ _ bE).1 c (Dict.valid (digitDict _ _ ++ ([(S.channel, (𝕆).channels)] ++ _))))
        fun y l ⟨b, C, t⟩ => (moves.back y b).bind fun z l' d => .pure ⟨⟨(o _ _ _ bH).1, s.of fun _ _ _ => by simp⟩, ?_⟩
    · exact ((Names.bare (A := Readable.bare channels)) _ (mem_bare (take_subset _ _ m))).1
    · have t := Tells.weightOn (n := ⟨.weight, 0, "head/lines"⟩) g (by rw [n]; exact bH) (wide bV c'.2) (o _ _ _ bH) (.weightOn (n := ⟨.weight, 0, "embedding/lines"⟩) g' (by rw [n']; exact bE) (wide bU c.2) (o' _ _ _ bE)
        (H := fun x => (H x ∧ U.Is (M := 𝕆) S x) ∧ _) (post := fun x => _ ∧ _) ⟨(t.mono (fun x a => ⟨Marked.V.Is.hot (M := 𝕆) a.1.1.2, a.2⟩) .rfl (fun _ _ => .rfl) fun _ => id).1,
          fun x a => ⟨a.1.1.2, t.2 x ⟨⟨Marked.V.Is.hot (M := 𝕆) a.1.1.1.2, a.1.2⟩, a.2⟩⟩⟩)
      rw [append_nil]
      exact ((Declared.of (c := []) (own := ["embedded"]) (keys := ["embedded"]) (l := .weight head :: .weight w :: l) C t).append (fun _ => id)
        (d.know' (fun x a => ⟨a.1.1, a.2.2⟩) fun x a p => ⟨a.2.1, p⟩)).mono (fun _ => id) (fun _ _ => .rfl) fun _ _ => id
  · refine (moves.view i le y b).bind (k := fun _ => Menu.probe.V E w.2 i y caps before) fun _ l d => ?_
    refine .one .weight fun words ⟨name, g, ax⟩ => (Does.sums (M := 𝕆) (E := S) s).mono fun t l' ⟨⟨f, _⟩, C, h⟩ => ⟨f, ?_⟩
    have bW : Booked.has words.name ⟨.guard, 0, "safeguard/words"⟩ [guardLines, Model.probe :: Readable.bare channels] := name ▸ Guarded.words (M := 𝕆)
    exact (d.append (keys' := ["safeguard/sums"]) (fun x a => ⟨a.1.1, a.2.1⟩) (.of (c := []) (own := ["safeguard/sums"]) (l := .weight words :: l') C (.weight g bW
      (h.mono (fun x a => ⟨a.1.2.1 _ _ ((ax _ _ (name ▸ bW)).trans (by simp)) a.2 k.2, a.1.2.2 _ a.1.1.2.2.1, a.1.1.2.2.2⟩) .rfl (fun _ _ => .rfl) fun _ => id)))).mono
        (fun _ => id) (fun _ _ => and_comm) fun _ _ => id
  · refine (moves.there y b).bind fun input l d => Does.mono (Proves.headingOn (M := 𝕆) seated plain f k.1 c' s bL) fun z l' ⟨_, C, t⟩ => ?_
    exact (d.append (keys' := headingKeys.tail) (fun x a => ⟨a.1.1, a.2.1⟩) ((Declared.of C t).know'
      (fun x a => ⟨⟨(base x a.1.1.1).1, (base x a.1.1.1).2, a.1.1.2.1⟩, a.1.1.2.2, a.2, a.1.2.2⟩)
      fun x a ⟨p, _, e, n⟩ => ⟨p, by rw [Heading.reveal, e]; exact reveal a.1.1.1 n⟩)).mono (fun _ => id) (fun _ _ => .rfl) fun _ _ => id
  · obtain ⟨_, some, -⟩ := Ends.Model.turn_of (S := S) X.head.2.2 (Z.slots.1 ▸ Z.slots.2)
    exact ⟨Nat.zero_lt_of_lt some, cut.trans (turns_fewer (M := 𝕆) (by simp [show (𝕆).terms.prompted = none from plain])), bV⟩
  · have early : ¬clientSlots (M := 𝕆) ≤ S.first j := by
      have := Ends.Model.first_lt (S := S) (Z.slots.1 ▸ Z.slots.2) X.head.2.2 lt; have := Ends.Model.first_le (S := S) (j := j + 1) lt; have := Z.slots.1
      rw [show clientSlots (M := 𝕆) = (𝕆).slots from if_neg (by rw [show (𝕆).terms.prompted = none from plain]; simp), ← this]; omega
    rw [← Γ.width, ← Γ.low]
    refine (Does.judge (M := 𝕆) (E := S) lt).mono fun y l ⟨⟨C, _⟩, one, t⟩ => (Declared.of C (t.mono (fun _ => id) .rfl (fun _ _ => .rfl) fun _ m =>
      headTabs_eq (M := 𝕆) (E := S) ▸ mem_singleton.1 m ▸ mem_map_of_mem (mem_range.2 lt))).mono
      (fun x a => ⟨a.2.1, a.2.2, is_there (M := 𝕆) (p := fun _ => true) r (base x a.1).1.data fun _ l => by simp [Γ.all, l]⟩) (fun _ _ => and_iff_left (absurd · early)) fun x a p => ?_
    rw [if_neg early] at one; obtain ⟨o, e⟩ := length_eq_one_iff.1 one
    simpa [e, ending] using score a.1 lt (p o (by simp [e]))
end Readable.Direct
