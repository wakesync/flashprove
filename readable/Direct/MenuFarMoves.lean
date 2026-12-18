-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tensors move between the ends and the layers as KL.Reach.spread has it. -/
import Direct.MenuFarSeat
import Direct.MenuEndsOf
import Direct.MenuStreams
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace Readable.Direct
open KL KL.Spec Model Readable.Menu Function
open KL.Reach (Deal room)
open KL.Reach.Deal (cardOf slotOf chunk)
variable [Setting] [M : Outline] [K : Classy room] [D : Deal] [ok : Fact Deal.ok] {a : Tensor.V} {map : Atom.V} {θ : Tabs F} {η ξ : Place}
include K ok
omit K ok D M in
theorem _root_.Readable.Direct.Tells.moved [Booked] {H post : Known} {tabs E n gs T C y} (V : Dict.Valid E) (st : Stores y (T ++ C) a)
    (laid : Covers gs (Readable.bare (T ++ C))) (u : Unmasked T) (big : Broad' C) (z : Spec.Ex) (s : ∀ x, H x → Off x a (¬Alive C ·) ∧
      ∀ η e, Match E η e → (z.val x.W e : F) = x.W n (gs.map (index · η)) - a.val x.θ η)
    (h : ∀ x, (H x ∧ x.Zero z) ∧ NamedOn x n gs (T ++ C) y → post x) : Tells H [.kept y n gs] [n] (·.Zero z) tabs post :=
  have iff x (k : H x) : Called x n gs y ↔ x.Zero z := V.forall_iff fun η e m => by
    rw [((st.2 _ _ (.self (s x k).1.1)).2 η m.range).trans (ind_mul fun d => (s x k).1.2 η m.range (mt (alive_behind u big).2 d)), ← cast_zero, (s x k).2 η e m, sub_eq_zero, eq_comm]
  (Tells.cons (v := .kept y n gs) (show Covers gs y.axes from st.1.1.1 ▸ laid) (fun x k => (Off.stores (x := x) st (s x k).1.1).1) (fun x k _ => (and_iff_left fun _ _ _ => trivial).trans (iff x k))
    (fun x k _ c => ⟨⟨k, (iff x k).1 c⟩, c, st.1, .stores st (s x k).1.1⟩) (.nil h) nofun).mono (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id
local notation "𝕆" => reseated Far.request.size Far.own.size [Far.own]
theorem tokens_far : tokens = [card, slot, span, Model.pos] ∧ tokens (M := 𝕆) = [card, wholeSlot, Far.own, Model.pos] := ⟨by rw [tokens, K.position], rfl⟩
variable {S : Ends.Model} [X : @EndsFit 𝕆 S] [T : @OnCards 𝕆 S X] {x : Both} {E : Dict} {e : Env} {C : Axes} {y : Atom.V} {n : Nm}
theorem groups_whole : (Seats.groups (M := 𝕆) S.toBatch).map (index · η) = [0, η wholeSlot, 32 * (32 * D.n * η card + η Far.own) + η Model.pos] := by
  rw [X.grouped, T.cardAxes, T.rowAxes, show card (M := 𝕆) :: position (M := 𝕆) = [card, Far.own, Model.pos] from rfl]
  simp [index, seat_sizes, show Model.pos.size = 32 from rfl]; ring
omit X T in
theorem groups_room : (Seats.groups room).map (index · η) = [η card, η slot, 32 * η span + η Model.pos] := by
  show List.map _ [_, _, position] = _; rw [K.position]; simp [index, show Model.pos.size = 32 from rfl]
theorem Match.whole (m : Match (Seats.dict (M := 𝕆) S.toBatch) η e) : e S.toBatch.card = 0 ∧ e S.toBatch.slot = η wholeSlot ∧
    e S.toBatch.span = 32 * D.n * η card + η Far.own ∧ e Spec.pos = η Model.pos := by
  have := (X.spells η e m).trans groups_whole; have : _ ≤ 31 := m.ok Spec.pos; have : _ < 32 := m.range Model.pos (by decide)
  simp [Batch.token] at *; omega
omit X T in
theorem at_layers : let σ := 32 * D.n * η card + η Far.own; toLayers η card = cardOf (η wholeSlot) (σ / 256) ∧ toLayers η slot = slotOf (σ / 256) ∧
    toLayers η span = σ % 256 ∧ ∀ v ∉ [card, slot, span], toLayers η v = η v := by
  have n := seat_apart; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at n; simp +contextual [toLayers, n]
omit X T in
theorem at_ends : let σ := 256 * chunk (η card) (η slot) + η span; toEnds η card = σ / (32 * D.n) ∧ toEnds η wholeSlot = Deal.request (η card) ∧
    toEnds η Far.own = σ % (32 * D.n) ∧ ∀ v ∉ [card, wholeSlot, Far.own], toEnds η v = η v := by
  have n := seat_apart; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at n; simp +contextual [toEnds, n, Ne.symm n.2.2.2.1.2.1]
/-- Axes that no move touches. -/
def Unmoved (C : Axes) : Prop := ∀ v ∈ Model.pos :: C, v ∉ [card, slot, span] ∧ v ∉ [card, wholeSlot, Far.own] ∧ v ∉ [seatCard, Far.request]
omit X T K ok in
theorem Unmoved.of (C) {l} [Names C l] (h : (("pos" :: l ++ ["card", "slot", "span", "request_span", "seat_card", "request"]).map stem).Nodup := by decide +kernel) :
    Unmoved C := fun v m => by
  have := Names.disjoint (Model.pos :: C) [card, slot, span, Far.own, seatCard, Far.request] h v m
  have := Names.disjoint (Model.pos :: C) [card, wholeSlot, span, Far.own, seatCard, Far.request] h v m; simp_all
omit X T in
theorem NamedOn.moving {g A} (h : NamedOn x n g (A ++ C) y) (u : Unmasked A) (c : Unmoved (Readable.bare C)) (q : ∀ v ∈ A, v ∉ [seatCard, Far.request]) :
    (∀ v m, (y : Tensor.V).Bears v m → v ∈ Readable.bare C) ∧ ∀ v ∈ y.axes, v ∉ [seatCard, Far.request] :=
  ⟨fun _ _ k => let ⟨w, i, e⟩ := h.bounded.bears.1 k; e.1 ▸ mem_bare ((List.mem_append.1 i).resolve_left fun j => by simpa [u w j] using e.2), by
    rw [h.bounded.1.1, bare_append, u.bare]; exact List.forall_mem_append.2 ⟨q, fun v m => (c v (.tail _ m)).2.2⟩⟩
variable (h : Deals map) (hB : Reach.whole S.toBatch ∧ Reach.dealOf S.toBatch = D) (w : Based (Reach.seating S.toBatch) x.W) (c : Unmoved (Readable.bare C)) (big : Broad' C)
include h hB w c big
theorem Deals.moved {v k} (named : NamedOn x n (Seats.groups room ++ [Readable.bare C]) (tokens ++ C) y) (name : 4 ≤ v.name ∧ v.name < 200) :
    Off x (spreadBy map y) (¬Alive C ·) ∧ ∀ η e, Match ((v, Readable.bare C) :: Seats.dict (M := 𝕆) S.toBatch) η e → ((Reach.moved S.toBatch k n v).val x.W e : F) =
      x.W k ((Seats.groups (M := 𝕆) S.toBatch ++ [Readable.bare C]).map (index · η)) - (spreadBy map y).val x.θ η := by
  have t : Unmasked tokens := Names.bare.unmasked
  obtain ⟨p, q⟩ := named.moving t c (Names.disjoint _ _)
  have V := (h.spread (θ := x.θ) named.off.1 (fun v m k => (c v (.tail _ (p v m k))).1) q).1
  have same η v (m : v ∈ Model.pos :: Readable.bare C) := (at_layers (η := η)).2.2.2 v (c v m).1
  refine ⟨⟨V.1, fun η r d => (V.2 η r).trans (named.off.2 _ (range_toLayers r) fun l => d ((alive_congr fun v m => same η v (.tail _ m)).1 ((alive_behind t big).1 l)))⟩,
    fun η e m => ?_⟩
  obtain ⟨a, b, d, f⟩ := (m.mono (List.subset_cons_self ..)).whole; have r := (Reach.row_lt hB.1 m.ok).2
  rw [(V.2 η m.range).trans (named.called _ (range_toLayers m.range)), Reach.val_moved hB.1 w m.ok _ _ name, hB.2, r.1, r.2]
  simp only [List.map_append, groups_whole, groups_room, at_layers, List.map_cons, same η _ (.head _), index_congr fun v m => same η v (.tail _ m),
    a, b, d, f, Nemotron.row, m.get (.head _), Int.cast_sub]; rfl
theorem Deals.back (named : NamedOn x embedded (Seats.groups (M := 𝕆) S.toBatch ++ [Readable.bare C]) (tokens (M := 𝕆) ++ C) y) {v} (name : 4 ≤ v.name ∧ v.name < 200) :
    Off x (dealtBy map y) (¬Alive C ·) ∧ ∀ η e, Match ((v, Readable.bare C) :: Seats.dict room) η e → ((Reach.dealtOut S.toBatch v).val x.W e : F) =
      x.W Reach.dealtName ((Seats.groups room ++ [Readable.bare C]).map (index · η)) - (dealtBy map y).val x.θ η := by
  have t : Unmasked (tokens (M := 𝕆)) := (Names.bare (A := [card, wholeSlot, Far.own, Model.pos])).unmasked
  obtain ⟨p, q⟩ := named.moving t c (Names.disjoint [card, wholeSlot, Far.own, Model.pos] _)
  have V := h.dealt (θ := x.θ) named.off.1 (fun v m k => (c v (.tail _ (p v m k))).2.1) q
  have same η v (m : v ∈ Model.pos :: Readable.bare C) := (at_ends (η := η)).2.2.2 v (c v m).2.1
  refine ⟨⟨V.1, fun η r d => (V.2 η r).trans (named.off.2 _ (range_toEnds r) fun l => d ((alive_congr fun v m => same η v (.tail _ m)).1 ((alive_behind t big).1 l)))⟩,
    fun η e m => ?_⟩
  have g {u a} (i : (u, [a]) ∈ tokDict room) : e u = η a := by simpa using m.get (.tail _ i)
  rw [(V.2 η m.range).trans (named.called _ (range_toEnds m.range)), Reach.val_dealt hB.1 w m.ok name, hB.2]
  simp only [List.map_append, groups_whole, groups_room, at_ends, List.map_cons, same η _ (.head _), index_congr fun v m => same η v (.tail _ m), Nat.div_add_mod,
    Reach.clock, Deal.time, Nemotron.row, m.get (.head _), Int.cast_sub, g (u := room.card) (a := card) (by simp), g (u := room.slot) (a := slot) (by simp),
    g (u := room.span) (a := span) (by simp), g (u := Spec.pos) (a := Model.pos) (by simp), mul_add, ← mul_assoc, add_assoc]; rfl
omit hB w c big in
theorem Deals.is {f G g} (k : Is x G a f) (q : ∀ v ∈ a.axes, v ∉ [seatCard, Far.request]) (s : ∀ η e, Match E η e → ∃ u, Match G (toLayers η) u ∧ (f u : F) = g e) :
    Is x E (spreadBy map a) g :=
  have V := h.spread (θ := x.θ) k.1.1 (fun v m b => (k.1.plain v m b).elim) q
  ⟨⟨V.1.1, fun v m b => k.1.plain v m (V.2 v m b)⟩, fun η e m => let ⟨u, i, j⟩ := s η e m; (V.1.2 η m.range).trans ((k.2 _ u i).trans j)⟩
omit h hB w c big X T in
theorem match_room (r : InRange η) (o : Ok e) (s : e room.slot = η slot ∧ e room.card = η card ∧ e room.span = η span ∧ e Spec.pos = η Model.pos) :
    Match (Seats.dict room) η e := ⟨r, o, fun q m => ⟨by revert q; simpa [show Seats.dict room = tokDict room from rfl] using s, (Dict.valid _).size q m⟩⟩
omit c big in
theorem Deals.caps {z : Spec.Ex} (k : Tallies room x a (z.val x.W)) : Is x (Seats.dict (M := 𝕆) S.toBatch) (spreadBy map (Tensor.named.V a "caps" tokens false))
    ((Reach.spreadOut S.toBatch (z.to Reach.aside)).val x.W) := by
  have t : Unmasked tokens := Names.bare.unmasked; have s := seat_sizes
  have p : Proper (Readable.bare tokens) := t.bare.symm ▸ ⟨Names.nodup _, Names.bare, by simp [tokens_far.1, s, show Model.pos.size = 32 from rfl]⟩
  refine h.is ((k.1.named p t.fitted (fun v m _ => t.bare.symm ▸ k.2.1 m) fun _ _ _ b => (t.bounds b).elim).1.is (fun _ _ => ⟨trivial, fun _ _ => trivial⟩)
    fun _ _ b => t.bounds ((bears_named p).1 b)) (Names.disjoint (Readable.bare tokens) _) fun η e m => ?_
  obtain ⟨i, top, a, b, d, f⟩ := Reach.aside_is; obtain ⟨-, u₁, u₂, u₃⟩ := m.whole
  refine ⟨Reach.there S.toBatch e ∘ Reach.aside, match_room (range_toLayers m.range) (fun v => top v ▸ Reach.there_ok hB.1 m.ok _) ?_,
    by rw [Reach.val_spread hB.1 w m.ok, Reach.val_to i top]⟩
  simp only [comp, a, b, d, f, Reach.there]; rw [hB.2]
  simp [show ∀ v : Var, v.name ≠ 3 → Spec.pos ≠ v from fun _ k e => k (e ▸ rfl), u₁, u₂, u₃, at_layers, at_layers.2.2.2 _ ((Unmoved.of [] :) _ (.head _)).1]
omit h c big T in
theorem moved_at {k ρ r j} (z : x.Zero (Reach.moved S.toBatch k n KL.Menu.channel)) (lt : D.n * ρ < 16 ∧ r < 8192 * D.n ∧ j < 8192) :
    x.W k [0, ρ, r, j] = x.W n [cardOf ρ (r / 8192), slotOf (r / 8192), r % 8192, j] := by
  obtain ⟨-, -, -, a, b⟩ := id hB.1; have d : S.toBatch.spans / 256 = D.n := congrArg (@Deal.n ·) hB.2
  let u : Env := update (update (update (update 0 S.toBatch.slot ρ) S.toBatch.span (r / 32)) Spec.pos (r % 32)) KL.Menu.channel j
  have o : Ok u := (((ok_zero.update (show _ ≤ _ - 1 by rw [d] at b; rcases ok.1 with k | k | k | k <;> simp only [k] at * <;> omega)).update
    (show _ ≤ _ - 1 by omega)).update (show _ ≤ 31 by omega)).update (show _ ≤ 8191 by omega)
  have := z u o; rw [Reach.val_moved hB.1 w o _ _ (by decide), hB.2] at this
  simpa [u, Nemotron.row, Nat.div_add_mod, update_apply, Batch.card, Batch.slot, Batch.span, Spec.pos, KL.Menu.channel] using eq_of_small' this (x.small ..) (x.small ..)
omit hB w c big X T K ok in
theorem Deals.reads (p : Model.pos ∈ y.axes) : Tensor.reads.V (spreadBy map y) ⊆ y.reads := fun i k => by
  have ne {a : Tensor.V} {v c} (m : v ∈ a.axes) : Tensor.number?.V a ≠ some c := fun e => by simp [axes_of_number e] at m
  unfold spreadBy at k
  obtain ⟨_, _, _, ⟨-, c⟩ | ⟨-, c⟩, -⟩ | e := mul_cases map (Tensor.rename.V y [card] [seatCard])
  · exact (ne ((mem_rename Names.bare Names.bare).2 ⟨_, p, rfl⟩) c).elim
  · exact (ne (v := card) (h.2.1 ▸ .head _ : card ∈ map.axes) c).elim
  rw [e] at k
  simp [mem_reads, united, Tensor.rename.V, Tensor.summed.V, TermOf.renamed.V, TermOf.times.V, TermOf.spread.V, TermOf.confined.V, h.1, or_and_right, exists_or] at k
  exact k.resolve_right fun ⟨_, _, j⟩ => nomatch j
omit h hB w c big
variable [Booked] [KL.Menu.Depth] [Orderly] [Worded'] [@Mannered 𝕆] [@Guarded _ 𝕆] {H : Known}
omit X T ok D in
theorem Tells.refusal (words : ∀ x, H x → PlainWording x) {t} (c : Coded t tokens) : let g := Seats.groups room ++ [Readable.bare channels]
    Tells (fun x => H x ∧ Spread x ⟨.cell, 0, "stream"⟩ g t ∧ Unlit x ⟨.cell, 0, "stream"⟩ g t) [.ruled (Tensor.on.V (Tensor.summed.V (Tensor.plane.V
      (Grid.field.V t "code") 0) channels - 2 ^ 20) (kindView "start" "wide" "family").tokens)] []
      (·.Zero (KL.Menu.word 0 "mask/wide/family" * (.sum KL.Menu.channel ((KL.Menu.stream room 0).plane 0) - Ints.pow2 20))) [] fun _ => True := by
  let Z := Zone.everywhere.and (Up "start" "wide" "family")
  have : Kinded Z (kindView "start" "wide" "family") := kinded_view (and_iff_right trivial)
  have sp : Z.Spans (Seats.dict room) _ := List.append_nil (View.tokens _) ▸ spans_tokens (m := kindView "start" "wide" "family") (A := []) fun _ => .inr fun _ => trivial
  have V := Dict.valid (Seats.dict room); have tok : Unmasked tokens := Names.bare.unmasked; have w : 0 + 1 ≤ t.table.width := c.width ▸ by decide
  have live η : t.live η ↔ Alive channels η := by rw [Grid.V.live, c.sized, alive_append, and_iff_right tok.alive]
  rw [show Grid.field.V t "code" = t.run 0 14 from c.field _, plane_run (first := 0) (n := 14) c.width.ge (by decide)]
  refine (Tells.ruled (Z := Z) V (φ := fun x => (Spec.Ex.sum KL.Menu.channel ((KL.Menu.stream room 0).plane 0) - Ints.pow2 20).val x.W)
    (fun x k => ⟨⟨(inferInstance : Z.Marks _).sized.1.1, sp.among fun u m _ => ?_⟩, ?_, ?_⟩) (.nil fun _ _ => trivial)).mono
    (fun _ => id) .rfl (fun _ _ => and_iff_left trivial) fun _ => id
  · have := Inner.tokens (Z := Z) (m := kindView "start" "wide" "family") ▸ mem_bare m
    rw [mem_sub, summed_bare, mem_summed Names.bare, axes_run, c.axes]; exact .inl ⟨List.mem_append_left _ this, Names.disjoint tokens _ (by decide +kernel) _ this⟩
  · have r := k.2.2.run (Z := .everywhere) k.2.1 c.fair spells_stream w; have all η e m := r.2 η e m ⟨trivial, fun _ _ => trivial⟩
    have off η s d := (Off.run (x := x) c.fair w).2 η s (mt (live η).1 d)
    refine (((Confined.is [(KL.Menu.channel, Readable.bare channels)] ⟨⟨r.1, fun v m b => ?_, fun η e m _ => all η e m⟩, off, fun η e m d => (all η e m).symm.trans (off η m.range d)⟩
      (Dict.valid _) (by simp [Dict.axes])).sub Is.ofNat.pow).congr fun _ _ _ => by simp [summed, Ints.pow2, KL.Menu.stream]).on.1
    obtain ⟨u, i, e⟩ := c.sized ▸ (bears_form c.fair.axes).1 b; exact ⟨u, (List.mem_append.1 i).resolve_left fun j => by simpa [tok u j] using e.2, e⟩
  · have val e : (KL.Menu.word 0 "mask/wide/family").val x.W e = _ := (words x k.1).owner (family := "wide") (by simp) e
    refine ⟨fun h e o => ?_, fun h η e m u => by have := h e m.ok; rwa [Ex.val_mul, val, if_pos u.1.2, one_mul] at this⟩
    obtain ⟨η, m⟩ := V.place o; rw [Ex.val_mul, val]; split; exacts [(h η e m ⟨⟨trivial, ‹_›⟩, fun _ _ => trivial⟩).mul_left _, by simp]
/-- **The moves of the far ends.** -/
theorem makes_farEnds [Fact Sane] {capped : ℕ → Spec.Ex} (hB : Reach.whole S.toBatch ∧ Reach.dealOf S.toBatch = D)
    (names : S.body.outName = Reach.spreadName ∧ S.body.probedName = Reach.viewName)
    (base : ∀ x, H x → Based (Reach.seating S.toBatch) x.W ∧ PlainWording x ∧ ∀ i ≤ layers, ∀ e, Ok e →
      (Reach.spreadOut S.toBatch ((capped i).to Reach.aside)).val x.W e = (S.body.cappedEx S.toBatch i).val x.W e) :
    Makes Far.ends.V fun E => (∃ there storedThere storedBack pieces refused,
      E = ⟨𝕆, Model.turns (M := 𝕆) Far.request.size, there, storedThere, storedBack, pieces, refused⟩) ∧
      Moves (B := room) (ns := Far.request.size) (nw := Far.own.size) (ax := [Far.own]) E S H Reach.dealtName
        (·.Zero (Reach.dealtOut S.toBatch KL.Menu.channel)) (·.Zero (Reach.moved S.toBatch Reach.spreadName ⟨.cell, layers, "head/input"⟩ KL.Menu.inputs))
        (·.Zero (KL.Menu.word 0 "mask/wide/family" * (.sum KL.Menu.channel ((KL.Menu.stream room 0).plane 0) - Ints.pow2 20)))
        (fun i => (·.Zero (Reach.moved S.toBatch (Reach.viewName i) ⟨.cell, i, "stream/x"⟩ KL.Menu.channel))) capped := by
  obtain ⟨c, c'⟩ := broad_inputs (B := room); have s := seat_sizes
  have t : Unmasked tokens := Names.bare.unmasked; have t' : Unmasked (tokens (M := 𝕆)) := (Names.bare (A := [card, wholeSlot, Far.own, Model.pos])).unmasked
  have cover {C y} (b : Bordered y (tokens (M := 𝕆) ++ C)) : Covers (rowGroups (M := 𝕆) S ++ [Readable.bare C]) (Readable.bare (tokens (M := 𝕆) ++ C)) := by
    have p := b.1.2.1; rw [bare_append, t'.bare] at p ⊢
    exact covers_row (M := 𝕆) p .rfl (by simpa using Covers.all (gs := [_]) (by simpa using (List.nodup_append.1 p).2.1))
  refine makes_deals.bind fun map h => makes_view.bind fun m ⟨e, _⟩ => .pure ⟨⟨_, _, _, _, _, rfl⟩, fun y b => ?_, fun y b => ?_,
    fun t k => e ▸ Tells.refusal (fun x a => (base x a).2.1) k, fun i le y b r n _ old => .pure ?_⟩
  · dsimp only; rw [b.2.1, List.drop_left' (i := 4) rfl]
    refine Does.mono (.storedOn Reach.dealtName (Seats.groups room ++ [Readable.bare channels]) (fitted_append.2 ⟨t.fitted, c.1⟩)) ?_
    rintro z _ ⟨rfl, st⟩
    refine .of (c := []) (own := ["dealt/embedded"]) rfl (.moved (Dict.valid ((KL.Menu.channel, Readable.bare channels) :: Seats.dict room)) st (covers_tok st.1.1.2.1 (by simp [bare_append, t.bare])) t c.2 _
      (fun x a => h.back hB (base x a.1).1 (.of _) c.2 a.2 (by decide)) fun _ => And.right)
  · dsimp only; rw [b.2.1, List.drop_left' (by rw [tokens_far.1]; rfl), names.1]
    have : Stands KL.Menu.inputs (Readable.bare (inputByte :: channels)) 32 := ⟨rfl, by
      rw [show Readable.bare (inputByte :: channels) = axis "head_byte" 3 :: Readable.bare channels from rfl, volume_cons, volume_channels]; rfl⟩
    refine Does.mono (.storedOn Reach.spreadName (rowGroups (M := 𝕆) S ++ [Readable.bare (inputByte :: channels)]) (fitted_append.2 ⟨t'.fitted, c'.1⟩)) ?_
    rintro z _ ⟨rfl, st⟩
    refine .of (c := []) (own := ["head/spread"]) rfl (.moved (Dict.valid ((KL.Menu.inputs, Readable.bare (inputByte :: channels)) :: Seats.dict (M := 𝕆) S.toBatch)) st (cover st.1) t' c'.2 _
      (fun x a => h.moved hB (base x a.1).1 (.of _) c'.2 a.2 (by decide)) fun _ => And.right)
  have ax : y.axes = [card, slot, span, Model.pos] ++ Readable.bare channels := by rw [b.1.1, bare_append, t.bare, tokens_far.1]
  have u : Unmoved (Readable.bare channels) := .of _
  have p : Proper (Readable.bare (tokens (M := 𝕆) ++ channels)) := by
    rw [bare_append, t'.bare, tokens_far.2]
    refine ⟨Names.nodup _, Names.bare, List.forall_mem_append.2 ⟨?_, fun v m => b.1.2.2.2 v (bare_append ▸ List.mem_append_right _ m)⟩⟩
    have := h.2.proper.2.2; simp_all [show Model.pos.size = 32 from rfl]
  let z := Tensor.named.V (spreadBy map y) "view" (tokens (M := 𝕆) ++ channels) false
  have st : Stores z (tokens (M := 𝕆) ++ channels) (spreadBy map y) := ⟨⟨⟨rfl, p⟩, masked_bare, by simp [z, Tensor.named.V, Atom.laid.V, Atom.V.Numbers]⟩,
    fun _ _ k => k.named p (fitted_append.2 ⟨t'.fitted, c.1⟩) fun v m _ => by
      obtain ⟨v, j, rfl⟩ := (mem_rename Names.bare Names.bare).1 m
      obtain ⟨m, off⟩ := (mem_summed Names.bare).1 j
      rw [bare_append, t'.bare, tokens_far.2]
      by_cases q : v = Far.request; · simp [q, newName]
      rw [newName_off (by simp [q])]
      obtain m | m := mem_mul.1 m; · rw [show (map : Tensor.V).axes = _ from h.2.1] at m; simp at m off ⊢; tauto
      obtain ⟨v, j', rfl⟩ := (mem_rename Names.bare Names.bare).1 m
      by_cases q : v = card; · simp [q, newName] at off
      rw [newName_off (by simp [q])] at off ⊢; rw [show (y : Tensor.V).axes = _ from ax] at j'; simp at j' off ⊢; tauto⟩
  refine ⟨[.kept z (Reach.viewName i) (rowGroups (M := 𝕆) S ++ [Readable.bare channels])], .cons le_rfl ⟨⟨p, fun j k => old j (h.reads (by simp [ax]) k)⟩, rfl⟩ (.nil le_rfl), .of (c := []) (own := ["view/x"]) rfl
    (.moved (Dict.valid ((KL.Menu.channel, Readable.bare channels) :: Seats.dict (M := 𝕆) S.toBatch)) st (cover st.1) t' c.2 _
      (fun x a => h.moved hB (base x a.1).1 u c.2 a.2 (by decide)) fun x a => ⟨fun w live wa k l => ?_,
      fun _ k => (h.caps hB (base x a.1.1.1).1 k).congr fun _ e m => (base x a.1.1.1).2.2 i le e m.ok⟩)⟩
  have : Stands S.channel (Readable.bare channels) 45 := ⟨rfl, X.channels.trans (by simp [Ends.Model.channels])⟩
  have _ : Stands S.which [Model.probe] 193 := let _ := 𝕆; inferInstance
  let G : Dict := (S.which, [Model.probe]) :: Seats.dict room
  refine h.is (Is.share (M := 𝕆) (E := S) (D := G) rfl le k l (a.1.1.2.entire (ixs := Nemotron.tok room [S.channel])
    (spells_with [(S.channel, Readable.bare channels)] rfl (List.cons_subset_cons _ (List.subset_cons_self ..))) t c.2) (.head _) (Dict.valid ((S.channel, Readable.bare channels) :: (S.which, [Model.probe]) :: Seats.dict room))) ?_ fun η e m => ?_
  · intro v m; rw [summed_bare, mem_summed Names.bare, mem_mul, mem_mul, mem_fix'] at m
    refine Names.disjoint (tokens ++ guardLines ++ Model.probe :: Readable.bare channels) _ (by decide +kernel) v ?_
    obtain m | m | m := m.1
    · rw [show (y : Tensor.V).axes = _ from ax, ← tokens_far.1] at m; simp at m ⊢; tauto
    · rw [List.append_assoc, ← wa]; exact List.mem_append_right _ m.1
    · rw [show (live : Tensor.V).axes = _ from l.1.1.1.1] at m; exact List.mem_append_right _ (.tail _ ((List.take_sublist ..).map _ |>.subset m))
  have g := (spells_row (M := 𝕆) (E := S) (D := [(S.which, [Model.probe])]) .nil η e m).trans ((congrArg _ (List.append_nil _)).trans groups_whole)
  have v := seat_range m.range; have i := seat_in ⟨v.1.1, v.2.2⟩; have o : η Model.pos < 32 := m.range _ (by decide)
  simp only [vals_cons, vals_nil, Ix.val_one, List.cons.injEq] at g
  let ξ := toLayers η; have range := range_toLayers m.range; have v' := seat_range range; have same := (at_layers (η := η)).2.2.2
  let ε := update (update (update (update e room.card (ξ card)) room.slot (ξ slot)) room.span (ξ span)) Spec.pos (η Model.pos)
  have fine : Ok ε := (((m.ok.update (Nat.le_of_lt_succ v'.1.1)).update (Nat.le_of_lt_succ v'.1.2.2.1)).update (Nat.le_of_lt_succ v'.1.2.2.2)).update (Nat.le_of_lt_succ o)
  refine ⟨ε, ⟨range, fine, List.forall_mem_cons.2 ⟨⟨?_, (m.same _ (.head _)).2⟩, (match_room range fine ?_).same⟩⟩, ?_⟩
  · rw [index_one, same _ ((Unmoved.of [Model.probe] :) _ (by simp)).1]; simpa [ε, update_apply, Batch.card, Batch.slot, Batch.span, Spec.pos] using m.get (.head _)
  · simp [ε, ξ, Batch.card, Batch.slot, Batch.span, Spec.pos, same _ (u _ (.head _)).1]
  rw [names.2, Ex.val_sum]; refine congrArg _ (Finset.sum_congr rfl fun j k => ?_)
  have lt : j < 8192 := volume_channels ▸ this.size ▸ Finset.mem_range.1 k
  have := moved_at (ρ := η wholeSlot) (r := 32 * (32 * D.n * η card + η Far.own) + η Model.pos) hB (base x a.1.1.1).1 a.1.2 ⟨v.2.2.1, by omega, lt⟩
  rw [show ∀ s, (32 * s + η Model.pos) / 8192 = s / 256 by omega, show ∀ s, (32 * s + η Model.pos) % 8192 = 32 * (s % 256) + η Model.pos by omega] at this
  simp [ε, ξ, Batch.card, Batch.slot, Batch.span, Spec.pos, Nemotron.row, at_layers, ← this]
  exact .inl (by rw [g.1, g.2.1, g.2.2.1])
end Readable.Direct
