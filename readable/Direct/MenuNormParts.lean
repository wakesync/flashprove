-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The parts of the norms of the families ints and wide (KL.Ints.Norm under masks). -/
import Direct.MenuSite
import KL.BroadBody
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron
open KL.Menu (channel)
variable [Setting] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (i : ℕ)
abbrev cellKey (key : String) : Nm := ⟨.cell, i, key⟩
abbrev byChannel : List Axes := Seats.groups B ++ [Readable.bare channels]
abbrev byByte (b : Axis) : List Axes := Seats.groups B ++ [[b], Readable.bare channels]
/-- The site's word under key is that of layer i. -/
def WordAt (x : Site.V) (key : String) (H : Known) : Prop :=
  Makes (Site.word.V x key []) fun a => ∀ y, H y → Is y [] a ((Ints.wordOf i ("words/" ++ key)).val y.W)
def lastEx : Spec.Ex := Ints.weight 0 "live/last" (each [channel])
/-- The marks of constant channels, if the family has them. -/
def Lasts (x : Site.V) (y : Both) : Prop := ∀ a ∈ x.last, Tensor.reads.V a = [] ∧ ∀ Z D, Z.Lights D (Bounds' channels) →
  (channel, Readable.bare channels) ∈ D → Zoned Z y D a (lastEx.val y.W)
/-- The two bytes, with those of the constant. -/
def bytesOf (last : Bool) (forms : Spec.Ex) : Spec.Ex :=
  if last then (1 - lastEx) * forms + lastEx * (is Ints.two 0 * 48 + is Ints.two 1 * 64) else forms
def codedAt (table : String) (first : ℕ) : Spec.Ex := codeFine.rule Ints.two (cell i table (tok B [channel])) first
/-- On all channels of the class. -/
abbrev fullWidth (N : Ints.Norm) : Ints.Norm := { N with width := 8192 }
/-- A norm's input in the zone. -/
def Feeds (Z : Zone) (key : String) (V : Tensor.V) (y : Both) : Prop :=
  Zoned Z y (onChannels B) V ((held i key (tok B [channel])).val y.W) ∧ Dark Z y V (Readable.bare channels)
variable (Z : Zone) (K : Masks) [Usual K] (x : Site.V) [Kinded Z x.m] [Z.Marks channels] {H : Known}
theorem spells_channels : Spells (onChannels B) (tok B [channel]) (byChannel B) := spells_with [(channel, _)] rfl fun _ => id
theorem spells_tokens : Spells (Seats.dict B) (tok B []) (Seats.groups B) := List.append_nil (Seats.groups B) ▸ spells_with [] rfl fun _ => id
omit B in
theorem lights_channels {B} [Classy B] (m : Menu.View) [Inner Z m] {D : Dict} (k : (channel, Readable.bare channels) ∈ D) : Z.Lights D (Bounds' (m.tokens ++ channels)) :=
  lights_tokens fun _ u => .inl (List.mem_flatMap.2 ⟨_, k, u⟩)
omit [Kinded Z x.m] [Z.Marks channels] in
theorem tokens_free {B} [Classy B] (m : Menu.View) [h : Inner Z m] : ∀ u ∈ tokens, ∀ i, Z.live u i := have := h.toKindZone; KindZone.all _
omit B [Kinded Z x.m] in
theorem lights_wide {D : Dict} (k : (channel, Readable.bare channels) ∈ D) : Z.Lights D (Bounds' channels) :=
  Zone.lights fun _ u => .inl (List.mem_flatMap.2 ⟨_, k, u⟩)
theorem Coded.sits {Z : Zone} {t y n D} (C : Coded t tokens) (h : Spread y n (byChannel B) t) (s : onChannels B ⊆ D) (l : Z.Lights D (Bounds' channels)) :
    SitsOn Z y D t ⟨n, tok B [channel]⟩ := h.on C.fair ((spells_channels B).mono s) <| C.sized ▸ l.mono (fun _ => id) fun v m ⟨w, a, b⟩ =>
  (List.mem_append.1 a).elim (fun a => ((Names.bare (A := tokens)).unmasked.bounds ⟨w, a, b⟩).elim) (⟨w, ·, b⟩)
omit S M in
theorem Zoned.centre {Z y D b} : Zoned Z y D (middle.V b) fun _ => 2 ^ (b - 1) + 4 := Zoned.ofNat.pow.add .ofNat
omit S M in
theorem Zoned.eqs {Z y D a f} (h : Zoned Z y D a f) : Eqs Z y D a f := h.1
open Lean.Parser.Tactic in
macro "freed" "[" l:simpLemma,* "]" : tactic => `(tactic| ((free_simp [$l,*]) <;> tauto))
theorem Feeds.named {n} {a : Atom.V} {y} (m : Menu.View) [Inner Z m] (h : NamedOn y (cellKey i n) (byChannel B) (m.tokens ++ channels) a) :
    Feeds B i Z n a y := ⟨h.on (spells_channels B) (lights_channels Z m (.head _)), h.off.dark fun _ u => .inl (bare_append ▸ List.mem_append_right _ u)⟩
omit S M in
theorem mem_added {l : List Tensor.V} {v} : v ∈ (added.V l).axes ↔ ∃ a ∈ l, v ∈ a.axes := by
  have (s : Tensor.V) : v ∈ (l.foldl (· + ·) s).axes ↔ v ∈ s.axes ∨ ∃ a ∈ l, v ∈ a.axes := by
    induction l generalizing s <;> simp [mem_add, or_assoc, *]
  exact (this 0).trans (or_iff_right List.not_mem_nil)
omit S M in
theorem makes_every {α β} {l : List α} {f : α → V β} {R} (h : ∀ a ∈ l, Makes (f a) (R a)) : Makes (l.mapM f) (List.Forall₂ R l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind fun _ p => (ih fun b m => h b (.tail _ m)).bind fun _ q => .pure (.cons p q)
omit S M in
theorem makes_flattened {α β γ} {l : List α} {f : α → V (List β)} {g : α → List γ} {R} (h : ∀ a ∈ l, Makes (f a) (List.Forall₂ R (g a))) :
    Makes (l.flatMapM f) (List.Forall₂ R (l.flatMap g)) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih => rw [List.flatMapM_cons]; exact (h a (.head _)).bind fun _ p => (ih fun b m => h b (.tail _ m)).bind fun _ q => .pure (List.rel_append p q)
/-- The bytes of the code C, from its forms on the inputs. -/
theorem makes_features {α} (C : Ints.Code) (L : List α) (g : α → Tensor.V) (ne : L ≠ [] ∧ (Menu.byte C).size = C.length) :
    Makes (Site.features.V x C (L.map g)) fun y => Menu.byte C ∈ y.axes ∧ ∀ Z w D v (φ : α → ℤ × List ℤ → Env → ℤ), Z.Lights D (Bounds' channels) →
      (channel, Readable.bare channels) ∈ D → (v, [Menu.byte C]) ∈ D → Lasts x w →
      (∀ a ∈ L, ∀ q ∈ C, Eqs Z w D (weighed.V q.2 (Tensor.bits.V (g a)) + q.1) (φ a q)) → Eqs Z w D y fun e =>
        let forms := (L.map fun a => ∑ j ∈ Finset.range C.length, (if e v = j then 1 else 0) * φ a (C.getD j default) e).sum
        if x.last.isSome then forms - lastEx.val w.W e * forms + C.feature (512 + 1024) (e v) * lastEx.val w.W e else forms := by
  have b : Bare [Menu.byte C] := by unfold Menu.byte; split <;> simp [Bare, Model.three, axis]
  have pos : 0 < C.length := by rw [← ne.2]; unfold Menu.byte; split <;> simp [Model.three, axis]
  unfold Site.features.V; rw [show ∀ f : Tensor.V → V (List Tensor.V), (L.map g).flatMapM f = L.flatMapM (f ∘ g) from fun f => by
    clear ne; induction L <;> simp_all [List.flatMapM_cons]]
  refine (makes_flattened (g := fun a => C.zipIdx.map (a, ·)) (R := fun p z => ∃ u : Atom.V, ShowsOn u [Menu.byte C] (fun η => if η (Menu.byte C) = p.2.2 then 1 else 0) ∧
    z = u * (weighed.V p.2.1.2 (Tensor.bits.V (g p.1)) + p.2.1.1)) fun a _ => ?_).bind fun l h => ?_
  · refine (makes_every (R := fun q z => ∃ u : Atom.V, ShowsOn u [Menu.byte C] (fun η => if η (Menu.byte C) = q.2 then 1 else 0) ∧
      z = u * (weighed.V q.1.2 (Tensor.bits.V (g a)) + q.1.1)) ?_).mono fun _ h => by rwa [List.forall₂_map_left_iff]
    rintro ⟨⟨one, coefs⟩, k⟩ -
    exact (showsOn_mapOf (A := []) b.sized).bind fun u s => .pure ⟨u, by simpa [bare_eq b, index, show Readable.bare [] = [] from rfl] using s.1, rfl⟩
  have mem : ∀ z ∈ l, Menu.byte C ∈ z.axes := fun z m => by
    obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem m; obtain ⟨u, s, e⟩ := h.get (h.length_eq ▸ lt) lt
    exact (show l[j] = _ from e) ▸ mem_mul.2 (.inl (by rw [show (u : Tensor.V).axes = _ from s.1.1.1.1, bare_eq b]; simp))
  have some : Menu.byte C ∈ (added.V l).axes := by
    obtain ⟨z, m⟩ := List.exists_mem_of_length_pos (l := l) (by
      rw [← h.length_eq]; obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil ne.1; simp; omega)
    exact mem_added.2 ⟨z, m, mem z m⟩
  have forms Z w D v (φ : α → ℤ × List ℤ → Env → ℤ) (k : (v, [Menu.byte C]) ∈ D) (s : ∀ a ∈ L, ∀ q ∈ C, Eqs Z w D (weighed.V q.2 (Tensor.bits.V (g a)) + q.1) (φ a q)) :
      Eqs Z w D (added.V l) fun e => (L.map fun a => ∑ j ∈ Finset.range C.length, (if e v = j then 1 else 0) * φ a (C.getD j default) e).sum := by
    refine (Eqs.added (fs := (L.flatMap fun a => C.zipIdx.map (a, ·)).map fun p e => (if e v = p.2.2 then 1 else 0) * φ p.1 p.2.1 e)
      (List.forall₂_map_right_iff.2 (List.forall₂_iff_zip.2 ⟨h.length_eq.symm, fun {z p} m => ?_⟩)) fun z m => List.ne_nil_of_mem (mem z m)).congr fun _ e _ _ => ?_
    · obtain ⟨u, o, rfl⟩ := (List.forall₂_iff_zip.1 h.flip).2 m
      obtain ⟨a, m', q, n, rfl⟩ : ∃ a ∈ L, ∃ q ∈ C.zipIdx, (a, q) = p := by simpa only [List.mem_flatMap, List.mem_map] using (List.of_mem_zip m).2
      exact (Zoned.shows o (fun _ _ _ c => (b.unmasked.bounds c).elim) fun η e m _ => by simp [m.get k, index]).1.mul (s a m' _ (List.fst_mem_of_mem_zipIdx n)) (.inl (by simp [Tensor.reads.V, o.1.2]))
    · have : C.zipIdx = (List.range C.length).map fun j => (C.getD j default, j) := List.ext_getElem (by simp) (by simp +contextual)
      rw [List.map_map, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]; congr 1; refine List.map_congr_left fun a _ => ?_
      rw [Function.comp, this]; simp only [List.map_map, sum_map_range]; rfl
  cases e : x.last with
  | none => exact .pure ⟨some, fun Z w D v φ _ _ k _ s => forms Z w D v φ k s⟩
  | some last =>
    refine (showsOn_numbers b.sized).bind fun u ⟨o, _⟩ => .pure ⟨mem_add.2 (.inl (mem_sub.2 (.inl some))), fun Z w D v φ lit c k p s => ?_⟩
    obtain ⟨r, q⟩ := p last e; have q := (q Z D lit c).1; have f := forms Z w D v φ k s
    have n : Zoned Z w D u fun e => C.feature (512 + 1024) (e v) := .shows o (fun _ _ _ c => (b.unmasked.bounds c).elim) fun η e m _ => by
      have := m.ok v; have := (m.same _ k).2; simp [Readable.volume, ne.2] at this
      rw [bare_eq b, ← m.get k, List.getD_eq_getElem _ _ (by simp; omega)]; simp
    exact (f.sub (q.mul f (.inl r)) ⟨List.ne_nil_of_mem some, List.ne_nil_of_mem (mem_mul.2 (.inr some))⟩).add (n.1.mul q (.inr (.inl r)))
      ⟨List.ne_nil_of_mem (mem_sub.2 (.inl some)), List.ne_nil_of_mem (mem_mul.2 (.inl (by rw [show (u : Tensor.V).axes = _ from o.1.1.1.1, bare_eq b]; exact .head _)))⟩
omit S [Kinded Z x.m] [Z.Marks channels] [Usual K] in
/-- m = ⌊numerator / divisor⌋, on a table with the fields m, rest and room at its start. -/
theorem Does.quotient {t : Grid.V} {D a b} {c : Spec.Cell} {m r : ℕ} {further h} (T : FieldsOn t ([("m", m), ("rest", r), ("room", r)] ++ further) h)
    (V : D.Valid) (u : Z.Spans D (Grid.sized.V t)) (f g : Spec.Ex) (o : Exactly K D (c.plane 0).free ∧ 0 < r ∧ ∀ v ∈ f.free ++ g.free, K.find v = none ∨ v ∈ D.vars) :
    Does (Site.quotient.V t a b) fun _ l => (∀ v ∈ l, v.Inside) ∧ Tells (fun y => Fit' K Z y D ∧ SitsOn Z y D t c ∧
      Zoned Z y D a ((K.sums f).val y.W) ∧ Zoned Z y D b ((K.sums g).val y.W)) l [] (fun y => y.Zero (K.rule (c.number 0 m * g + c.number m r - f)) ∧
        y.Zero (K.rule (c.number m r + c.number (m + r) r + 1 - g))) [] fun _ => True := by
  have w := T.width; simp at w
  have exact {z : Spec.Ex} (s : ∀ v, (v ∈ varsOf c.ixs → v ∈ z.free) ∧ (v ∈ z.free → v ∈ varsOf c.ixs ∨ v ∈ f.free ++ g.free)) : Exactly K D z.free :=
    fun v n => ⟨fun k => ((s v).2 k).elim (o.1 v n).1 fun k => (o.2.2 v k).resolve_left n, fun k => (s v).1 ((o.1 v n).2 k)⟩
  unfold Site.quotient.V; fields [T.field]
  refine .one .ruled fun _ _ => .last (.one .ruled fun _ _ => .pure ⟨by simp [Event.Inside], ?_⟩)
  refine (Tells.ruleK V _ ⟨by loose, exact (by frees [o.2.1])⟩ u ?_ (.ruleK V _ ⟨by loose, exact (by frees [o.2.1])⟩ u ?_ (.nil fun _ _ => trivial))).mono
    (fun _ => id) .rfl (fun _ _ => and_congr_right' (and_iff_left trivial)) fun _ => id
  all_goals rintro y ⟨F, s, p, q⟩; exact ⟨F, by wears, by agree_on []⟩
theorem Does.normWordsOn (N : Ints.Norm) (key : String) {a further} (eps : WordAt i x (N.name ++ "_eps") H)
    (floor : N.floored → WordAt i x (N.name ++ "_floor") H) (root : 0 < N.root) :
    Does (Site.normWords.V x a N further) fun r l => ((∀ v ∈ l, v.Inside) ∧
      Tabled r.1 x.m [] ([("m", N.m), ("rest", N.root), ("room", N.root)] ++ further) true) ∧
      Tells (fun y => H y ∧ Fit' K Z y (onChannels B) ∧ Feeds B i Z key a y) l [cellKey i (N.name ++ "/length"), cellKey i (N.name ++ "/scale")]
        (Dimmed K · ((fullWidth N).words B i key (further.map (·.2)).sum)) [] fun y =>
          SitsOn Z y (Seats.dict B) r.1 (N.scale B i) ∧ Zoned Z y (Seats.dict B) r.2 ((N.divisor B i).val y.W) := by
  let D := Seats.dict B; have V := Dict.valid D; have U := Dict.valid (onChannels B); let R := (fullWidth N).words B i key (further.map (·.2)).sum
  have eight : K.find Ints.eight = none := Usual.lacks.find; have E : Exactly K D (varsOf (tok B [])) := Usual.exact K []
  refine .one (.siteWords Z x (cellKey i (N.name ++ "/length")) (Seats.groups B ++ [])) fun r F =>
    .one (.siteWords Z x (cellKey i (N.name ++ "/scale")) (Seats.groups B ++ [])) fun s G => ?_
  have u := F.width; have w := G.width; have p : Z.Spans D _ := spans_kind (A := []) [] .nil F.sized; have q : Z.Spans D _ := spans_kind (A := []) [] .nil G.sized
  simp at u w; extract_lets divisor tail
  have dv y (h : SitsOn Z y D r (N.roots B i)) : Zoned Z y D divisor ((K.sums (N.divisor B i)).val y.W) := by
    unfold divisor; cases c : N.floored <;> simp [c] at u <;> simp [F.field, offset, c, ← two_mul] <;> agree_on [Norm.divisor, Norm.short, c]
  let P y := (H y ∧ Fit' K Z y (onChannels B) ∧ Feeds B i Z key a y) ∧ SitsOn Z y D r (N.roots B i) ∧ SitsOn Z y D s (N.scale B i)
  have fit y (h : P y) : Fit' K Z y D := h.1.2.1.mono (List.subset_cons_self ..)
  let c := N.roots B i; let n := N.root; let on := held i key (tok B [channel]); let past := c.number (3 * n + 2 + N.floorBits) n
  let z₀ := c.number 0 n * c.number 0 n + c.number n (n + 1) - .sum channel (on * on) - Ints.wordOf i ("words/" ++ N.name ++ "_eps")
  let z₁ := c.number n (n + 1) + c.number (2 * n + 1) (n + 1) - 2 * c.number 0 n
  let l₀ := [z₀, z₁, N.times B i * N.divisor B i + (N.scale B i).number N.m n - .num N.target, (N.scale B i).number N.m n + (N.scale B i).number (N.m + n) n + 1 - N.divisor B i]
  let z₂ := N.divisor B i - past - Ints.wordOf i ("words/" ++ N.name ++ "_floor")
  have zero : R.zero = l₀ ++ if N.floored then [N.short B i * past, z₂] else [] := rfl
  have free : (N.divisor B i).free ⊆ varsOf (tok B []) := by
    unfold Norm.divisor Norm.short; split <;> frees [Norm.roots]
  have rest : Does (tail ()) fun z l => ((∀ v ∈ l, v.Inside) ∧ z = (s, divisor)) ∧ Tells P l [] (fun y => ∀ z ∈ l₀, y.Zero (K.rule z)) [] fun _ => True := by
    refine .made eps fun e he => .one .ruled fun _ _ => .one .ruled fun _ _ => (Does.quotient Z K (c := N.scale B i) G.toFieldsOn V q (.num N.target) (N.divisor B i)
      ⟨E, root, E.sub free⟩).bind fun _ l ⟨k, t⟩ => .pure ⟨⟨by simpa [Event.Inside] using k, rfl⟩, ?_⟩
    refine (Tells.ruleK V z₀ ⟨by loose, E.congr (by frees [z₀, c, n, on, Norm.roots, root])⟩ p ?_ <|
      .ruleK V z₁ ⟨by loose, E.congr (by frees [z₁, c, n, Norm.roots, root])⟩ p ?_ <|
      .append t (fun y h => ⟨fit y h, h.2.2, .intCast, dv y h.2.1⟩) (fun _ => id) (.nil fun _ _ => trivial)).mono (fun _ => id) .rfl
        (fun _ _ => by simp [l₀, n, Norm.times]) fun _ => id
    all_goals
      intro y h; refine ⟨fit y h, ?_⟩; obtain ⟨⟨h, f, k⟩, _, _⟩ := h; have := (he y h).on (Z := Z).mono (List.nil_subset D)
      have := Zoned.sumK (z := on * on) channel (k.1.mul k.1) U (k.2.left k.1.fair) f
      simp [F.field, offset]; exact ⟨by wears, by agree_on [z₀, z₁, c, n, Ints.wordOf, Masks.masked_none eight, String.append_assoc]⟩
  have main {l S} (t : Tells P l [] S [] fun _ => True) (e : ∀ y, S y ↔ ∀ z ∈ R.zero, y.Zero (K.rule z)) :=
    (Tells.sited Z (on := []) [] V .nil F (w := 3 * N.root + 2 + if N.floored then N.floorBits + N.root else 0) ⟨by split <;> simp_all <;> omega, by omega⟩ nofun (fun _ h => h.2.1.mono (List.subset_cons_self ..))
      (Tells.sited Z (on := []) [] V .nil G (w := N.m + 2 * N.root + (further.map (·.2)).sum) ⟨by omega, by omega⟩ nofun (fun _ h => h.1.2.1.mono (List.subset_cons_self ..))
        (Tells.append t (fun _ h => ⟨h.1.1, h.1.2.2, h.2.2⟩) (fun _ => id) (.nil (post := fun y => SitsOn Z y D s (N.scale B i) ∧ Zoned Z y D divisor ((N.divisor B i).val y.W))
          fun y h => ⟨h.1.2.2, (dv y h.1.1.2.2).congr fun _ _ _ _ => by unfold Norm.divisor Norm.short; split <;> simp⟩)) (by simp [G.hashed])) (by simp [F.hashed])).mono
      (K := fun y => H y ∧ Fit' K Z y (onChannels B) ∧ Feeds B i Z key a y) (R' := (Dimmed K · R)) (fun _ => id) .rfl
        (fun y _ => by rw [masked_iff, e]; simp [R, Norm.words, Norm.roots, Norm.scale, Ints.cell, Dict.vars]; tauto) fun _ => id
  refine .ite (fun b => .one .zeroProduct fun _ _ => .made (floor b) fun e he => .one .ruled fun _ _ => rest.mono ?_) fun b => rest.mono ?_ <;> rintro _ l ⟨⟨k, rfl⟩, t⟩
  swap; · exact ⟨⟨by simpa [Event.Inside] using k, G⟩, by simpa using main t fun _ => by simp [zero, b]⟩
  simp [b] at u
  refine ⟨⟨by simpa [Event.Inside] using k, G⟩, ?_⟩
  have := main (Tells.entries V (c := c) (EntersOn.product (z := fun c => c.number (3 * n + 2) N.floorBits * c.number (3 * n + 2 + N.floorBits) n)
    (a := Grid.field.V r "short") (b := Grid.field.V r "past") fun Z x D c s => ?_) p
    (List.forall_mem_singleton.2 (.mul (by simp) (Touches.number root).right.2.1)) E (fun y h => ⟨fit y h, h.2.1⟩) <|
    .ruleK (a := divisor - Grid.field.V r "past" - e) V z₂ ⟨by loose, E.congr (by frees [z₂, past, c, n, Norm.roots, root])⟩ p (fun y h => ⟨fit y h, ?_⟩) t) fun _ => ?_
  · simpa using this
  · fields [F.field, b]; exact ⟨_, _, .run s (by omega), .run s (by omega), fun _ => by simp [n]; ring_nf⟩
  · have := dv y h.2.1; obtain ⟨⟨h, f, k⟩, _, _⟩ := h; have := (he y h).on (Z := Z).mono (List.nil_subset D)
    simp [F.field, offset, b]; exact ⟨by wears, by agree_on [z₂, past, c, n, Ints.wordOf, Masks.masked_none eight, String.append_assoc]⟩
  · simp [zero, Norm.short, b, past, c, n, or_imp, forall_and]; tauto
end Readable.Direct
