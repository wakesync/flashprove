-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The norm between the layers of a class. -/
import Direct.MenuNormParts
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron
open KL.Menu (channel)
variable [Setting] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (i : ℕ)
variable (Z : Zone) (K : Masks) [Usual K] (x : Site.V) [Kinded Z x.m] [Z.Marks channels] {H : Known}
/-- The norm, without the stream's bits and x. -/
def closingOf (N : Ints.Norm) (key : String) : Rules := let R := N.outer B i key
  { R with zero := R.zero.eraseIdx (if N.floored then 12 else 10), bits := R.bits.take 3 }
/-- **The norm between layers.** -/
theorem Does.outerNormOn (N : Ints.Norm) (key : String) {a into} (eps : WordAt i x "outer_eps" H) (gain : WordAt i x "gain" H)
    (floor : N.floored → WordAt i x "outer_floor" H) (ok : N.name = "outer" ∧ N.top ≤ 14 ∧ 0 < N.root ∧ 0 < N.top ∧ 0 < N.m) (C : Coded into.table tokens) :
    Does (Site.outerNorm.V x a N into) fun r l => ((∀ v ∈ l, v.Inside) ∧ ∃ ts c, r.1 = { into with tables := ts, capsLater := c }) ∧
      Tells (fun y => (H y ∧ Fit' K Z y (onChannels B) ∧ Feeds B i Z key a y) ∧ into.Core B i y) l (KL.Sized.closingKeys.map (cellKey i))
        (Dimmed K · (closingOf B i (fullWidth N) key)) [K.tab ((fullWidth N).rest B i key)] fun y =>
          NamedOn y (cellKey i "carry") (Seats.groups B) (x.m.tokens ++ []) r.2.1 ∧ Capped B into r.1 0 (K.switch * N.capped B i) y := by
  obtain ⟨name, top, root, low, some⟩ := ok
  refine (normWordsOn B i Z K x (H := H) N key (name ▸ eps) (name ▸ floor) root).bind fun (s, d) l ⟨⟨k, F⟩, words⟩ => .one .zeroProduct fun _ _ =>
    .made gain fun g hg => .one .ruled fun _ _ => .one (.siteTable Z x (cellKey i "stream/rest") (byChannel B) (by rw [S.channels]; exact ⟨nofun, rfl⟩)) fun t ⟨T, _⟩ => ?_
  dsimp only at words F ⊢
  have u := F.width; have v := C.width; have w := T.width; simp at u v w
  fields [F.field, C.field, T.field]; runs; simp only [zero_add, Nat.sub_zero, min_eq_left (Nat.sub_le 14 N.top), Nat.sub_sub_self top]
  refine (Does.clampOn (first := N.shift + N.top) (n := N.excess) (by fields [T.field]) (by omega)).bind fun y j ⟨E, _, past⟩ =>
    .one .own fun _ _ => .one .ruled fun _ _ => .one (.siteStore Z x (cellKey i "carry") (Seats.groups B ++ [])) fun carry st => .pure ⟨⟨?_, _, _, rfl⟩, ?_⟩
  · simp only [List.forall_mem_append, List.forall_mem_cons]; exact ⟨k, trivial, trivial, trivial, E.inside, by simp [Event.Inside]⟩
  let D := onChannels B; have sub : Seats.dict B ⊆ D := List.subset_cons_self ..
  have V := Dict.valid (Seats.dict B); have U := Dict.valid D; let R := (fullWidth N).rest B i key
  have eight : K.find Ints.eight = none := Usual.lacks.find; have X : Exactly K (Seats.dict B) (varsOf (tok B [])) := Usual.exact K []
  have Y : Exactly K D (varsOf (tok B [channel])) := Usual.exact K [(channel, _)]
  have p : Z.Spans (Seats.dict B) _ := spans_kind (A := []) [] .nil F.sized; have q : Z.Spans D _ := spans_kind [(channel, _)] (by simp [Dict.axes]) T.sized
  have width : t.table.width = R.width := by simp [R, Norm.rest, tab]; omega
  have code y (h : into.Core B i y) : SitsOn Z y D into.table ((fullWidth N).stream B i) := C.sits B h.code.1 (fun _ => id) (lights_wide Z (.head _))
  let c := N.scale B i; let f := N.m + 2 * N.root; let o := R.cell; let e := (fullWidth N).stream B i
  let z₀ := Ints.wordOf i "words/gain" * N.divisor B i + pow2 31 - c.number f 32 - pow2 32 * (c.number (f + 32) 24 + c.number (f + 56) N.spill)
  let z₁ := N.times B i * held i key (tok B [channel]) - (o.number 0 N.shift + pow2 N.shift * (pow2 (14 - N.top) * (o.number N.shift N.top +
    Ints.beyond o (N.shift + N.top) N.excess) - pow2 13 - 4)) - pow2 N.shift * e.number 0 (14 - N.top)
  let z₂ := o.number N.shift N.top - e.number (14 - N.top) N.top
  have zero : R.own.zero = clampRules o N.shift N.top (N.shift + N.top) N.excess ++ [z₁] := rfl
  have free : (N.divisor B i).free ⊆ varsOf (tok B []) := by unfold Norm.divisor Norm.short; split <;> freed [Norm.roots]
  have exact : Exactly K D z₁.free := Y.congr (by freed [z₁, o, e, R, Norm.rest, tab, Norm.times, Norm.scale, Norm.stream, Ints.beyond, show (fullWidth N).channel = channel from rfl])
  have own w (h : Feeds B i Z key a w) (c : into.Core B i w) (hs : SitsOn Z w (Seats.dict B) s (N.scale B i)) (ht : SitsOn Z w D t R.cell) :
      Zoned Z w D (s.run 0 N.m * a - (t.run 0 N.shift + 2 ^ N.shift * (2 ^ (14 - N.top) * (t.run N.shift N.top + y) - middle.V 14)) -
        Tensor.scaled.V (2 ^ N.shift) (into.table.run 0 (14 - N.top))) ((K.sums z₁).val w.W) := by
    have := h.1; have := code w c; have := hs.mono sub; have := past _ _ _ _ ht; have := Zoned.centre (Z := Z) (y := w) (D := D) (b := 14)
    agree_on [z₁, o, e, Norm.times, Ints.beyond]
  have fit w (h : Fit' K Z w D) := h.mono sub
  refine (Tells.append words (fun _ => And.left) (List.nil_subset _) <| .entries V (c := c) (.product (z := fun c => c.number (f + 56) N.spill *
      (pow2 24 - 1 - c.number (f + 32) 24)) fun Z w D c hs => ?_) p (List.forall_mem_singleton.2 (.mul (by simp) (Touches.number (by omega)).right.2.2.right.2.1)) X
      (fun w h => ⟨fit w h.1.1.2.1, h.2.1⟩) <|
    .ruleK V z₀ ⟨by loose, X.congr (by revert free; freed [z₀, c, Norm.scale])⟩ p ?_ <|
    .sited Z [(channel, _)] U (by simp [Dict.axes]) T ⟨width, by simp [R, Norm.rest, tab]⟩ (by simp [Dict.vars]) (fun _ h => h.1.1.2.1)
      (.entries U E q entry_clamp Y (fun _ h => ⟨h.1.1.1.2.1, h.2.2⟩) <|
        .ownK U z₁ ⟨by loose, exact⟩ T.fair q (fun w h => ⟨h.1.1.1.2.1, (own w h.1.1.1.2.2 h.1.1.2 h.1.2.1 h.2.2).1⟩) <|
        .ruleK U z₂ ⟨by loose, Y.congr (by freed [z₂, o, e, R, Norm.rest, tab, Norm.stream, low, show (fullWidth N).channel = channel from rfl])⟩ q ?_ <|
        .stored Z (on := []) (K := K) [] V .nil (c.number (f + 32) 24) st ⟨Usual.stored i "carry" (by decide), by freed [c, Norm.scale, Dict.vars, List.map]⟩ ?_ (.nil ?_))
      fun _ => .masked (q := R) (.head _) U T.fair q ⟨rfl, width.symm⟩ (spells_channels B) ?_ ?_).mono (fun _ => id) ?_ (fun w _ => ?_) fun _ => id
  · exact ⟨_, _, .run hs (by omega), (Zoned.ofNat.pow.sub .ofNat).sub (.run hs (by omega)), fun _ => by simp [f, pow2, -mul_eq_mul_left_iff]; ring_nf⟩
  · rintro w ⟨⟨⟨h, k, -⟩, -⟩, _, hd⟩; have := (hg w h).on (Z := Z).mono (List.nil_subset (Seats.dict B))
    refine ⟨fit w k, by wears, ?_⟩
    have : K.sums (N.divisor B i) = N.divisor B i := by unfold Norm.divisor Norm.short; split <;> simp
    agree_on [z₀, c, f, Ints.wordOf, Masks.masked_none eight, this]
  · rintro w ⟨⟨⟨⟨-, k, -⟩, c⟩, -⟩, -, _⟩; have := code w c
    exact ⟨k, by wears, by agree_on [z₂, o, e, R, Norm.rest, tab, Ints.cell, Dict.vars, show (fullWidth N).channel = channel from rfl]⟩
  · rintro w ⟨⟨⟨⟨-, k, -⟩, -⟩, _, -⟩, -⟩; exact ⟨fit w k, Zoned.eqs (by agree_on [c, f])⟩
  · rintro w ⟨⟨⟨⟨⟨-, k, -⟩, -⟩, hs, -⟩, -⟩, h⟩
    refine ⟨by simpa using h, fun g => ⟨by simp, fun ⟨c, on, un⟩ => ?_⟩⟩
    generalize e : N.m + (N.root + (N.root + (32 + 24))) = n
    let L := (List.range N.spill).map fun j => s.run (n + j) 1
    have all : Zoned Z w (Seats.dict B) (added.V L) ((N.capped B i).val w.W) :=
      (Zoned.added fun j m => .ofPlane hs (by simp at m; omega)).congr fun _ _ _ _ => by simp [Norm.capped, sum_map_range, ← e]; ring_nf
    have off : Off w (added.V L) fun _ => ¬Z.up := Off.added
      (List.forall_mem_map.2 fun j m => (Off.run F.fair (by simp at m; omega)).mono fun η r o l => o ((p.live F.fair r).1 l).1)
    have := c.add' ((all.1.inside (Y := Zone.everywhere.and Z.up) fun h => ⟨h.2, fun v m _ _ _ => tokens_free Z x.m v (tok_axes.subset m) _⟩).switched off k.switch)
      ⟨un, fun c m => ?_⟩
    · refine ⟨this.1, fun v m => (mem_add.1 m).elim (on ·) fun m => ?_, this.2⟩
      obtain ⟨_, m, u⟩ := mem_added.1 m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; simpa [Readable.bare] using (F.axes' Z).subset u
    · obtain e | e := eq_or_ne L []; · rw [e] at m; cases m; rfl
      obtain ⟨_, u⟩ := (formOn_added (t := s) (List.forall_mem_map.2 fun _ _ => .run)).2 e; rw [number?_form u] at m; cases m
  · rw [zero]; simp only [List.forall_mem_cons, List.forall_mem_append]
    exact ⟨Y.sub fun _ => id, fun z m => Y.sub (entry_clamp z m).planar.free, exact.sub fun _ => id, nofun⟩
  · rintro w ⟨⟨⟨⟨-, f, h⟩, c⟩, hs, -⟩, given⟩; refine ⟨f, fun _ η e m j o => ?_⟩
    have ht := Spread.on (given _ (.head _)) T.fair (spells_channels B) q.1
    simp only [List.forall_mem_cons, List.forall_mem_append] at o
    refine at_iff.2 ⟨?_, List.forall_mem_singleton.2 (width ▸ (ht.bits_at m j).1 (o.1 rfl) :), nofun⟩
    rw [zero]; simp only [List.forall_mem_map, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨fun z u => (entry_clamp z u).planar.sums K |>.symm ▸ E.own ht m j o.2.1 z u, ((own w h c hs ht).1.zero_at m j).1 (o.2.2.1 rfl)⟩
  · rw [name]; rfl
  · have : closingOf B i (fullWidth N) key = .all [(fullWidth N).words B i key (56 + N.spill), ⟨R.own.zero, [(o, R.width)], []⟩, { zero :=
        [c.number (f + 56) N.spill * (pow2 24 - 1 - c.number (f + 32) 24), z₀, held i "carry" (tok B []) - c.number (f + 32) 24, z₂] }] := by
      unfold closingOf; cases b : N.floored <;> simp [Norm.outer, Norm.words, Rules.all, b, o, R, Norm.rest, tab, clampRules] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    rw [this, masked_all, zero]
    simp only [masked_iff (R := ⟨_, [_], _⟩), masked_iff (R := ⟨_, [], _⟩), List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, List.map, List.sum_cons, List.sum_nil,
      show 32 + (24 + (N.spill + 0)) = 56 + N.spill by omega]
    exact ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, ⟨⟨e, f⟩, d⟩, b, c, h, g⟩, fun ⟨a, ⟨⟨e, f⟩, d⟩, b, c, h, g⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩
end Readable.Direct
