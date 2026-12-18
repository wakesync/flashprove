-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- How the heads of the families ints and wide stand for variables, and the rules of their attention. -/
import Direct.MenuSite
import Direct.MenuKinds
import Direct.ZoneGadgets
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Function
open Nemotron (tok each earlier Axis.tile Axis.keyspan Axis.key)
open Llama (pA cA)
open KL.Menu (channel)
variable [Setting] [M : Outline]
/-- E has the variables of a query's head, and F those of a key's. -/
class HeadVars (Z : Zone) (K : Masks) (A : Axles) (E F : outParam Dict) : Prop where
  queries : Listed E [11, 12, 170, 20] ["query", "one_query", "head0", "wide_head0", "head1", "head2"]
  keys : Listed F [12, 170, 20] ["head0", "wide_head0", "head1", "head2"]
  axes : E.axes = Readable.bare (A.query :: A.heads) ∧ F.axes = Readable.bare A.heads
  refines : F.vars ⊆ E.vars ∧ ∀ η e, Match E η e → Match F η e
  (query : Z.Marks [A.query]) (heads : Z.Marks A.heads)
  bounded : ∃ a ∈ A.heads, a.masks ≠ []
  lacks : K.Lacks [4, 5, 13, 14, 19, 35, 36]
  scores : ∀ i, ¬K.stored ⟨.cell, i, "scores"⟩
attribute [instance] HeadVars.queries HeadVars.keys HeadVars.query HeadVars.heads
variable (B : Batch) [S : Classy B] (i : ℕ) (E : Dict)
abbrev inOneHead : Dict := [(pA, [pair]), (cA, coordinate)]
abbrev headsOn : Dict := E ++ Seats.dict B
abbrev entriesOn : Dict := (E ++ inOneHead) ++ Seats.dict B
abbrev entryGroups : List Axes := Seats.groups B ++ (E ++ inOneHead).map (·.2)
abbrev Dict.entries : List Var := (E ++ inOneHead).vars
omit S M in
theorem Dict.entries_eq : E.entries = E.vars ++ [pA, cA] := List.map_append

/-! ## Rules -/
section
omit S
variable (key : String) (H : List Var)
def timesBy (f : Option Spec.Ex) (a : Spec.Ex) : Spec.Ex := f.elim a (· * a)
def turnedBy (f : Option Spec.Ex) (cos sin : Spec.Ex) : Spec.Ex := let y p := timesBy f (held i (key ++ "/sum") (tok B H ++ [p, .on [cA]]))
  Ints.weight i ("words/" ++ key) (each (H ++ [cA])) * (cos * y (.on [pA]) + sin * (is pA 1 * y (.num 0) - is pA 0 * y (.num 1)))
def lineBy : Spec.Ex := (held (i - 1) "stream/features" (tok B [Ints.three, channel]) * Ints.weight i key (each (H ++ [Ints.three, channel]))).sums [Ints.three, channel]
def openedBy (first notFirst : Spec.Ex) : Spec.Ex := notFirst * lineBy B i key H + first * Ints.weight i ("first_" ++ key) (each H)
/-- Ints.queries, with a shorter reach behind a long shift. -/
def queriesBy (shift : ℕ) (y : Spec.Ex) : Tab := let t := cell i "queries" (tok B H)
  tab t shift ["q"] [Ints.rounded i t "q" shift y] [honest ⟨.cell, i, "q"⟩ t.ixs (if shift ≤ 32 then 94 else 88)]
def outputBy (shift : ℕ) (times : Spec.Ex) : Tab := let t := cell i "o/rest" (tok B H)
  tab t shift [] [times * held i "mix" t.ixs + pow2 (shift - 1) - t.number 0 shift - pow2 shift * (held i "o/value" t.ixs + 128)]
end
variable (Z : Zone) (K : Masks) (x : Site.V) (F : Dict)
/-- The variables of z with masks are D's. -/
def MaskedIn (D : Dict) (z : Spec.Ex) : Prop := ∀ v ∈ z.free, K.find v = none ∨ v ∈ D.vars
/-- The site's words under key, on the axes of E and further ones. -/
abbrev HeadWords (key : String) (more : List ℕ) (y : Both) : Prop :=
  y.Reads ⟨.weight, i, "words/" ++ key⟩ (.flat s!"{x.layer}/{x.toAxles.family}/{key}" (E.map (Readable.volume ·.2) ++ more))
def HeadsBooked' [Booked] [Menu.Reach] : Prop := let X := [[Menu.byte codeFinest], Readable.bare channels]; let Q := (E ++ inOneHead).map (·.2); let P := (F ++ inOneHead).map (·.2)
  ∀ q ∈ [("q", Q ++ X, x.toAxles.queries ++ Menu.coded codeFinest), ("k", P ++ X, x.toAxles.keys ++ Menu.coded codeFinest), ("v", P ++ X, x.toAxles.keys ++ Menu.coded codeFinest),
    ("first_k", P, x.toAxles.keys), ("first_v", P, x.toAxles.keys)], Booked.on s!"{x.layer}/{x.toAxles.family}/{q.1}" ⟨.weight, i, q.1⟩ q.2.1 (laidOn x.m q.2.2)
theorem HeadsBooked'.of [Booked] [Menu.Reach] {Q P X N N'} (h : BookedAt id x.layer x.toAxles.family i (blockWeights x.toAxles Q P X N N'))
    (m : x.m = kindView x.layer x.toAxles.family "block") (e : Q.map Readable.bare = E.map (·.2) ∧ P.map Readable.bare = F.map (·.2)) : HeadsBooked' i E x F := by
  have b1 : Readable.bare [pair] = [pair] := rfl
  have b2 : Readable.bare coordinate = coordinate := bare_eq Names.bare
  have b3 : Readable.bare [Menu.byte codeFinest] = [Menu.byte codeFinest] := bare_eq Names.bare
  simp only [BookedAt, blockWeights, List.forall_mem_cons, List.map_append, List.map_cons, List.map_nil, e, b1, b2, b3, ← m, id] at h
  simp only [HeadsBooked', List.forall_mem_cons, List.map_append, List.map_cons, List.map_nil]
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, nofun⟩
/-- A public table of angles, at each token's position. -/
def Turning (H : Known) (a : Tensor.V) (z : Spec.Ex) : Prop := (Tensor.reads.V (x.toCommon.layout.byPosition a) = [] ∧ z.free ⊆ varsOf (tok B E.entries)) ∧
  ∀ y, H y → Eqs Z y (entriesOn B E) (x.toCommon.layout.byPosition a) ((K.sums z).val y.W)
/-- What a norm of q or k gives: a factor, its rules, and what is known of the constraints that wait. -/
structure Norming where
  (factor : Option Spec.Ex) (names : List Nm) (rules : Known) (shape : List Tensor.V → Prop) (post : List Tensor.V → Known)
def Norming.none : Norming := ⟨Option.none, [], fun _ => True, (· = []), fun _ _ => True⟩
/-- The value needs only the tables' names. -/
def Normed [Booked] (H : Known) (normed : String → Atom.V → StateT (List Tensor.V) RV Tensor.V) (key : String) (A : Axes) (N : Norming) : Prop :=
  (∀ f ∈ N.factor, f.free ⊆ varsOf (tok B E.vars)) ∧ ∀ a roots, Bordered a (x.m.tokens ++ A) →
    let named y := H y ∧ NamedOn y ⟨.cell, i, key ++ "/sum"⟩ (entryGroups B E) (x.m.tokens ++ A) a
    Does (normed key a roots) fun r l => ∃ c, ((∀ v ∈ l, v.Inside) ∧ r.2 = roots ++ c ∧ N.shape c) ∧
      (card ∈ r.1.axes ∧ other ∉ r.1.axes ∧ ∀ m, (a : Tensor.V).Fair → ¬r.1.Bears pair m) ∧ Tells named l N.names N.rules [] (N.post c) ∧ ∀ y, named y → (∀ v ∈ l, v.Given y) →
        Eqs Z y (entriesOn B E) r.1 ((K.sums (timesBy N.factor (held i (key ++ "/sum") (tok B E.entries)))).val y.W)
/-- A public factor with a constant term, which has masks only on the slot. -/
def Coarse (a : Tensor.V) : Prop := Tensor.reads.V a = [] ∧ (∃ s ∈ a.terms, s.factors = []) ∧ ∀ v m, a.Bears v m → v = slot
theorem coarse_one : Coarse 1 := ⟨rfl, ⟨_, .head _, rfl⟩, fun _ _ k => (bears_number number?_number k).elim⟩
variable [Menu.Reach]
abbrev scoreSeats : Dict := [(B.slot, [slot]), (B.card, [card]), (tileVar B, [row, fold]), (Spec.pos, [Model.pos]), (Axis.key, [Model.key])]
abbrev tilesOn : Dict := E ++ scoreSeats B
abbrev tiledBy : List Spec.Ix := @tiled _ (KL.Menu.fold B) B E.vars
abbrev scoreGroups : List Axes := [card] :: [slot] :: [row, fold] :: [Model.pos] :: E.map (·.2) ++ [[Model.key]]
/-- What a curve for exp gives on the cell c: its forms and entry rules, and what it stores. -/
structure Exp where
  (gap coarse fine top : Spec.Ex) (late : ℕ) (entry : List Spec.Ex) (names : List Nm) (rules : Known)
structure Powered [Booked] (D : Dict) (g : List Axes) (c : Spec.Cell) (fields : List (String × ℕ)) (exp : Grid.V → RV Site.Power.V) (P : Exp) : Prop where
  entry : ∀ z ∈ P.entry, Entry c z
  planar : (Planar c P.gap ∧ Touches c P.gap) ∧ Planar c P.coarse ∧ Planar c P.fine ∧ P.top.free ⊆ cellVars c
  does : ∀ t, FieldsOn t fields false → Z.Spans D (Grid.sized.V t) → Covers g (Grid.axes.V t) → Does (exp t) fun e l =>
    ((FormOn t e.coarse ∧ FormOn t e.fine) ∧ e.coarse.Fair ∧ e.fine.Fair) ∧ (∀ y, SitsOn Z y D t c → Zoned Z y D e.gap (P.gap.val y.W) ∧ Zoned Z y D e.coarse (P.coarse.val y.W) ∧
      Zoned Z y D e.fine (P.fine.val y.W) ∧ Zoned Z y D e.last ((c.plane P.late).val y.W)) ∧ ∃ r l₁ l₂, l = l₁ ++ l₂ ∧ (EntersOn t l₁ r ∧ r c = P.entry) ∧
      (∀ v ∈ l₂, v.Inside) ∧ Tells (fun y => Fit' K Z y D ∧ SitsOn Z y D t c) l₂ P.names P.rules [] fun y => Zoned Z y D e.top ((K.sums P.top).val y.W)

/-! ## One list of heads -/
omit [Menu.Reach] S in
/-- E has the variables of the axes A. -/
structure HeadAxes (A : Axes) : Prop where
  listed : Listed E [11, 12, 170, 20] ["query", "one_query", "head0", "wide_head0", "head1", "head2"]
  (axes : E.axes = Readable.bare A) (marks : Z.Marks A) (bounded : ∃ a ∈ A, a.masks ≠ []) (lacks : K.Lacks [4, 5, 13, 14, 19, 35, 36])
variable {B i E Z K x F} {A : Axes} {D : Dict} {y : Both} {a b : Tensor.V} {f g : Env → ℤ}
section
omit [Menu.Reach] S M
theorem HeadVars.asks {X} (h : HeadVars Z K X E F) : HeadAxes E Z K (X.query :: X.heads) :=
  ⟨h.queries, h.axes.1, inferInstance, h.bounded.imp fun _ k => ⟨.tail _ k.1, k.2⟩, h.lacks⟩
theorem HeadVars.given {X} (h : HeadVars Z K X E F) : HeadAxes F Z K X.heads :=
  ⟨⟨h.keys.vars.trans (by decide), have := h.keys.names; .wider, h.keys.size⟩, h.axes.2, inferInstance, h.bounded, h.lacks⟩
theorem HeadAxes.perm (h : HeadAxes E Z K A) : (Readable.bare (A ++ pair :: coordinate)).Perm (E ++ inOneHead).axes := .of_eq <| by
  rw [bare_append, ← h.axes, bare_eq (A := pair :: coordinate) Names.bare]; simp [Dict.axes]
theorem HeadAxes.off (h : HeadAxes E Z K A) (u) {s} [Name u s]
    (k : ((["query", "one_query", "head0", "wide_head0", "head1", "head2"] ++ [s]).map stem).Nodup := by decide +kernel) : u ∉ E.axes :=
  have := h.listed.names; fun m => Names.disjoint E.axes [u] k u m (.head _)
theorem HeadAxes.named (h : HeadAxes E Z K A) {v} (m : v ∈ E.vars) : v.name ∈ [11, 12, 170, 20] :=
  let ⟨_, k, e⟩ := List.mem_map.1 m; e ▸ h.listed.vars.subset (List.mem_map_of_mem k)
theorem HeadAxes.erase (h : HeadAxes E Z K A) : (A ++ pair :: coordinate).erase pair = A ++ coordinate := by
  rw [List.erase_append_right _ fun m => h.off pair (by decide +kernel) (h.axes ▸ mem_bare m), List.erase_cons_head]
theorem Eqs.pullBy (h : Eqs Z y D a f) (φ : Env → Env) (s : ∀ η e, Match E η e → Match D η (φ e)) (u : D.axes ⊆ E.axes) : Eqs Z y E a fun e => f (φ e) :=
  ⟨h.1, fun η e m i => h.2 η _ (s η e m) ⟨i.1, fun v k => i.2 v (u k)⟩⟩
theorem map_newName_apart {A C G : Axes} (h : ∀ a ∈ G, a ∉ A) : G.map (newName A C) = G :=
  (List.map_congr_left fun a m => (newName_cases A C a).resolve_right fun k => h a m (List.of_mem_zip k).1).trans G.map_id
theorem Match.append {η e} (h : Match D η e) (h' : Match E η e) : Match (D ++ E) η e := ⟨h.range, h.ok, List.forall_mem_append.2 ⟨h.same, h'.same⟩⟩
/-- From a key's head to a query's. -/
theorem HeadVars.pull {X} (h : HeadVars Z K X E F) {D'} (p : Zoned Z y (F ++ D) a f) (s : D ⊆ D') (u : E ⊆ D') : Zoned Z y D' a f :=
  p.pull id (fun η e m => (h.refines.2 η e (m.mono u)).append (m.mono s)) fun v k => by
    rw [Dict.axes, List.flatMap_append] at k
    exact (List.mem_append.1 k).elim (fun k => Dict.axes_mono u (by rw [h.axes.1]; exact .tail _ (show v ∈ Readable.bare _ from h.axes.2 ▸ show v ∈ F.axes from k))) (Dict.axes_mono s ·)
theorem Eqs.add_on (h : Eqs Z y D a f) (h' : Zoned Z y D b g) (o : b.axes ≠ [] ∨ Tensor.form?.V a = none) : Eqs Z y D (a + b) fun e => f e + g e :=
  .of (h.val.add h'.1.val) fun η e m i => by
    rw [ind_pos ((h'.lit m.range i).counts h'.fair), ind_pos (p := b.Counts a η) fun n => by simp [o.resolve_left (n <| Eqs.no_number ·)],
      h.2 η e m i, h'.1.2 η e m i]; simp
theorem Eqs.sub_on (h : Eqs Z y D a f) (h' : Zoned Z y D b g) (o : b.axes ≠ []) : Eqs Z y D (a - b) fun e => f e - g e :=
  h.add_on h'.neg (.inl (let ⟨_, k⟩ := List.exists_mem_of_ne_nil _ o; List.ne_nil_of_mem (mem_neg.2 k)))
theorem no_form {u : Atom.V} {v} (m : v ∈ b.axes) (n : v ∉ u.axes) : Tensor.form?.V (u * b) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun ⟨t, φ⟩ k => ?_
  obtain ⟨_, _, _, ⟨-, c⟩ | ⟨-, c⟩, -⟩ | e := mul_cases u b
  · simp [axes_of_number c] at m
  · rcases number?_some c with c | ⟨c, -⟩ <;> simp at c
  have q : v ∈ (u * b : Tensor.V).axes := mem_mul.2 (.inr m)
  obtain ⟨w, -, z⟩ := form?_some k
  rw [z] at q e
  have := congrArg (·.terms.map (·.factors.head?)) e
  rw [show united u b u = u from if_neg fun c => c.1.ne rfl] at this
  cases j : (united u b b).terms <;> simp [j, TermOf.times.V] at this
  exact n (this.1.2 ▸ q)
theorem reads_mul (p : (Tensor.form?.V a = none ∨ Tensor.number?.V b = none) ∧ (Tensor.form?.V b = none ∨ Tensor.number?.V a = none)) (h : Tensor.reads.V a = []) (h' : Tensor.reads.V b = []) :
    Tensor.reads.V (a * b) = [] := by
  obtain ⟨_, _, _, ⟨c, d⟩ | ⟨c, d⟩, -⟩ | e := mul_cases a b; · simp [c, d] at p
  · simp [c, d] at p
  refine List.eq_nil_iff_forall_not_mem.2 fun j k => ?_
  rw [e, mem_reads] at k
  simp only [united, h, h', ne_eq, not_true, and_false, if_false, List.mem_flatMap, List.mem_map] at k
  obtain ⟨_, ⟨s, hs, t, ht, rfl⟩, w, k, r⟩ := k
  rcases List.mem_append.1 k with k | k
  · exact List.ne_nil_of_mem (mem_reads.2 ⟨s, hs, w, k, r⟩) h
  · obtain ⟨w', k', rfl⟩ := List.mem_map.1 k; exact List.ne_nil_of_mem (mem_reads.2 ⟨t, ht, w', k', r⟩) h'
theorem reads_add (p : Tensor.form?.V a = none ∧ Tensor.form?.V b = none) (h : Tensor.reads.V a = []) (h' : Tensor.reads.V b = []) :
    Tensor.reads.V (a + b) = [] := by
  have q {A l} (s : ∀ t ∈ l, t ∈ a.terms ∨ t ∈ b.terms) : Tensor.reads.V ⟨A, l⟩ = [] := List.eq_nil_iff_forall_not_mem.2 fun j k =>
    let ⟨t, i, r⟩ := mem_reads.1 k; (s t i).elim (fun z => List.ne_nil_of_mem (mem_reads.2 ⟨t, z, r⟩) h) fun z => List.ne_nil_of_mem (mem_reads.2 ⟨t, z, r⟩) h'
  obtain ⟨_, _, -, -, e⟩ | ⟨_, _, _, ⟨c, -⟩ | ⟨c, -⟩, -⟩ | ⟨_, -, e⟩ | ⟨_, _, _, _, c, -⟩ | e := add_cases a b
  · rw [e]; unfold Tensor.number.V; split <;> rfl
  · simp [p] at c
  · simp [p] at c
  · exact e ▸ q fun _ k => (List.mem_append.1 k).symm
  · simp [p] at c
  · exact e ▸ q fun _ => List.mem_append.1
theorem formless (h : a.axes = []) : Tensor.form?.V a = none := Option.eq_none_iff_forall_ne_some.2 fun ⟨_, _⟩ k => by
  simp [axes_of_form k, Grid.axes.V] at h
theorem reads_rename {A C} (h : Tensor.reads.V a = []) : Tensor.reads.V (Tensor.rename.V a A C) = [] := List.eq_nil_iff_forall_not_mem.2 fun j k => by
  obtain ⟨_, i, _, k, r⟩ := mem_reads.1 k; obtain ⟨s, i', rfl⟩ := List.mem_map.1 i; obtain ⟨w, k', rfl⟩ := List.mem_map.1 k
  exact List.ne_nil_of_mem (mem_reads.2 ⟨s, i', w, k', r⟩) h
theorem reads_summed {A} (h : Tensor.reads.V a = []) : Tensor.reads.V (Tensor.summed.V a A) = [] := List.eq_nil_iff_forall_not_mem.2 fun j k => by
  obtain ⟨_, i, _, k, r⟩ := mem_reads.1 k; obtain ⟨s, i', rfl⟩ := List.mem_map.1 i; obtain ⟨w, k', rfl⟩ := List.mem_map.1 k
  rcases List.mem_append.1 k' with k | k; · exact List.ne_nil_of_mem (mem_reads.2 ⟨s, i', w, k, r⟩) h
  obtain ⟨_, -, e⟩ := List.mem_filterMap.1 k
  split at e <;> cases e; cases r
/-- No term is a constant. -/
def Solid (a : Tensor.V) : Prop := ∀ s ∈ a.terms, s.factors ≠ []
theorem Solid.united (h : Solid a) {u w} : Solid (united u w a) := by
  unfold Readable.united; split; exacts [by simp [Solid], h]
theorem Solid.right (h : Solid b) : Solid (a * b) := by
  obtain ⟨_, _, _, -, e⟩ | e := mul_cases a b <;> rw [e]; · simp [Solid, Grid.form.V]
  intro s k; obtain ⟨_, -, k⟩ := List.mem_flatMap.1 k; obtain ⟨t, j, rfl⟩ := List.mem_map.1 k
  simp [TermOf.times.V, TermOf.renamed.V, h.united t j]
theorem Solid.formless (h : Solid a) (h' : Solid b) (ne : a.axes ≠ [] ∧ b.axes ≠ []) : Tensor.form?.V (a * b) = none := by
  refine Option.eq_none_iff_forall_ne_some.2 fun ⟨t, φ⟩ k => ?_
  obtain ⟨_, _, _, ⟨-, c⟩ | ⟨-, c⟩, -⟩ | e := mul_cases a b; · exact ne.2 (axes_of_number c)
  · exact ne.1 (axes_of_number c)
  obtain ⟨w, -, z⟩ := form?_some k
  have : ⟨1, [(w, Grid.axes.V t)]⟩ ∈ (a * b).terms := z ▸ .head _
  obtain ⟨s, i, j⟩ := List.mem_flatMap.1 (e ▸ this :)
  obtain ⟨r, j, q⟩ := List.mem_map.1 j
  have := congrArg (·.factors.length) q; have := List.length_pos_iff.2 (h.united s i); have := List.length_pos_iff.2 (h'.united r j)
  simp [TermOf.times.V, TermOf.renamed.V] at *; omega
theorem mem_named {name u} (p : Unmasked a.axes) : u ∈ (Tensor.named.V a name (Tensor.sized.V a false) false).axes ↔ u ∈ a.axes := by
  rw [← p.bare]; simp [Tensor.named.V, Atom.laid.V, Tensor.sized.V, Readable.bare]
namespace MaskedIn
variable {z w : Spec.Ex}
@[simp] theorem add : MaskedIn K D (z + w) ↔ MaskedIn K D z ∧ MaskedIn K D w := List.forall_mem_append
@[simp] theorem mul : MaskedIn K D (z * w) ↔ MaskedIn K D z ∧ MaskedIn K D w := List.forall_mem_append
@[simp] theorem sub : MaskedIn K D (z - w) ↔ MaskedIn K D z ∧ MaskedIn K D w := List.forall_mem_append
@[simp] theorem num {j} : MaskedIn K D (.num j) := nofun
@[simp] theorem ofNat {j} : MaskedIn K D (no_index (OfNat.ofNat j)) := nofun
@[simp] theorem pow2 {j} : MaskedIn K D (Ints.pow2 j) := nofun
theorem sums {vs} (h : MaskedIn K D z) : MaskedIn K D (z.sums vs) := fun v m => h v (Free.sums.1 m).1
theorem inSum {v} (h : MaskedIn K D z) : MaskedIn K D (.sum v z) := fun v m => h v (Free.inSum.1 m).1
theorem plain (h : ∀ v ∈ z.free, K.find v = none) : MaskedIn K D z := fun v m => .inl (h v m)
theorem left (h : MaskedIn K (E ++ D) z) (n : ∀ v ∈ D.vars, K.find v = none) : MaskedIn K E z := fun v m =>
  (h v m).elim .inl fun k => (List.mem_append.1 (List.map_append ▸ show v ∈ (E ++ D).map (·.1) from k)).symm.imp_left (n v)
theorem mono (h : MaskedIn K D z) (s : D ⊆ E) : MaskedIn K E z := fun v m => (h v m).imp_right (List.map_subset _ s ·)
theorem of {vs} (e : Exactly K D vs) (s : z.free ⊆ vs) : MaskedIn K D z := e.sub s
theorem planar {c} (e : Exactly K D (cellVars c)) (p : Planar c z) : MaskedIn K D z := e.sub p.free
theorem exactly {c} (h : MaskedIn K D z) (e : Exactly K D (cellVars c)) (t : Touches c z) : Exactly K D z.free :=
  fun v n => ⟨fun m => (h v m).resolve_left n, fun m => t ((e v n).2 m)⟩
end MaskedIn
theorem Fit'.append (h : Fit' K Z y D) (h' : Fit' K Z y E) : Fit' K Z y (D ++ E) := ⟨h.1, List.forall_mem_append.2 ⟨h.2, h'.2⟩⟩
theorem Eqs.rename' {A C : Axes} (h : Eqs Z y D a f) (p : Bare A) (q : Bare C) (s : ∀ p ∈ A.zip C, p.1.size = p.2.size)
    (m : ∀ y ∈ D, (y.1, y.2.map (newName A C)) ∈ E) (l : ∀ u ∈ A, ∀ i, Z.live u i) : Eqs Z y E (Tensor.rename.V a A C) f :=
  .of (h.val.rename p q s) fun η e u i => h.2 _ e ⟨u.range.newName s, u.ok, fun w z => by
    have := index_map (A := w.2) (η := η) (newName A C) fun v _ => size_newName s v
    rw [← this.1, ← this.2]; exact u.same _ (m w z)⟩ ⟨i.1, fun v k => by
      obtain ⟨w, z, k⟩ := List.mem_flatMap.1 k
      have := i.2 _ (List.mem_flatMap.2 ⟨_, m w z, List.mem_map_of_mem k⟩)
      exact (newName_cases A C v).elim (fun e => by rw [comp, e]; rwa [e] at this) fun c => l _ (List.of_mem_zip c).1 _⟩
/-- A sum over an axis on which there are no masks. -/
theorem Eqs.total {u : Axis} (v : Var) (h : Eqs Z y ((v, [u]) :: D) a f) (V : Dict.Valid ((v, [u]) :: D)) (l : ∀ i, Z.live u i) (n : ∀ m, ¬a.Bears u m) :
    Eqs Z y D (Tensor.summed.V a [u]) fun e => ∑ j ∈ Finset.range (v.top + 1), f (update e v j) :=
  .of (h.val.summed' V.head V.proper.2.1 fun _ _ _ k _ m s => (n m (List.mem_singleton.1 k ▸ s.1)).elim) fun η e m i =>
    m.sumOn' (E := [(v, [u])]) V fun ξ e' k w => h.2 ξ e' k ⟨i.1, List.forall_mem_cons.2 ⟨l _, fun z d =>
      w z (fun c => (List.nodup_cons.1 V.nodup).1 (List.mem_singleton.1 c ▸ d)) ▸ i.2 z d⟩⟩
end
omit [Menu.Reach] S in
theorem Coarse.formless (c : Coarse a) : Tensor.form?.V a = none := Option.eq_none_iff_forall_ne_some.2 fun ⟨t, φ⟩ k => by
  obtain ⟨w, -, rfl⟩ := form?_some k; simpa using c.2.1
omit [Menu.Reach] S in
theorem Coarse.mul {t γ} (c : Coarse a) (h : Eqs Z y D a f) (form : FormOn t b) (s : slot ∈ Grid.axes.V t) (h' : Zoned Z y D b g) {u : Atom.V}
    (k : Zoned Z y D u γ) : Eqs Z y D (a * b * u) fun e => f e * g e * γ e := by
  have ab := h.mul h'.1 (.inl c.1)
  have shares v m (z : (a * b).Shares v m) : b.Bears v m := by
    refine (bears_mul h.1 h'.fair z.1).elim (fun o => ?_) id
    obtain rfl := c.2.2 _ _ o
    obtain ⟨_, _, _, ⟨j, -⟩ | ⟨-, j⟩, -⟩ | e := mul_cases a b; · simp [c.formless] at j
    · exact (bears_number j o).elim
    obtain ⟨φ, form⟩ := form; obtain ⟨w, -, rfl⟩ := form?_some form; obtain ⟨r, i, nil⟩ := c.2.1
    have W := h'.fair.within _ (.head _)
    have := z.2 (TermOf.times.V r _ _ _) (by rw [e]; simp only [united, c.1, ne_eq, not_true, false_and, and_false, if_false]; exact List.mem_flatMap.2 ⟨r, i, .head _⟩) (by
      refine mem_variablesOf.2 ⟨_, List.mem_append_right _ (.head _), List.mem_map.2 ⟨slot, s, ?_⟩⟩
      rw [lookup_diagonal, if_pos s])
    exact ((marks_times W h'.fair.axes.2.1 rfl).1 this).elim (fun o => by simp [nil, marks_iff] at o) fun o => ⟨rfl, _, .head _, o⟩
  refine .of (ab.val.mul k.1.val) fun η e m i => ?_
  rw [ind_pos (p := Tensor.V.Stays ..) fun _ => Alive.many (alive_iff.2 fun v q j => h'.lit m.range i v q (shares v q (ab.1.bounds.1 j))),
    ind_pos ((k.lit m.range i).stays k.fair), ab.2 η e m i, k.1.2 η e m i]; simp
section
variable [Usual K] (h : HeadAxes E Z K A)
include h
omit [Menu.Reach]
theorem HeadAxes.small : ∀ q ∈ K.axes, 5 < q.1.name := fun q m => by
  have := h.lacks q m; have := Usual.lacks q m; simp at *; omega
theorem HeadAxes.fit [KindZone Z] (f : Fit' K Z y E) : Fit' K Z y (entriesOn B E) :=
  (f.append (((⟨f.1, nofun⟩ : Fit' K Z y []).free (h.lacks.find) (KindZone.all coordinate)).free (h.lacks.find) (KindZone.all [pair]))).append (.tokens f.1 h.small)
theorem HeadAxes.fresh : ∀ v ∈ (E ++ inOneHead).vars, v.name ≠ 94 := fun v m => by
  rcases List.mem_append.1 (Dict.entries_eq E ▸ show v ∈ E.entries from m) with m | m
  · have := h.named m; simp at this; omega
  · simp at m; rcases m with rfl | rfl <;> decide
theorem HeadAxes.last : A ++ pair :: coordinate ≠ [] ∧ (A ++ pair :: coordinate).getLast!.masks = [] := by
  refine ⟨by simp, ?_⟩
  rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast (by simp))]
  exact ((Names.bare (A := pair :: coordinate)) _ (by rw [List.getLast_append_right (by simp)]; exact List.getLast_mem _)).2
omit h [Usual K] in
/-- A public table for the longest request, in a slot. -/
theorem makes_inSlot' [Menu.Reach] {u : Atom.V} {φ} (seats : KL.Menu.seats B) (r : u.reads = []) (s : Shows u (allSpans :: A) φ) (n : span ∉ A ∧ A ≠ []) :
    Makes (inSlot.V u) fun b => (Tensor.reads.V b = [] ∧ ∀ w, w ∈ b.axes ↔ w ∈ span :: A) ∧ ∀ θ, Has b θ fun η => φ (update η allSpans (η span)) := by
  have b : Bare [allSpans] := Names.bare; have b' : Bare [span] := Names.bare
  have far : allSpans ∉ A := (List.nodup_cons.1 s.proper.1).1
  have r' : Tensor.reads.V u = [] := by simp [Tensor.reads.V, r]
  unfold inSlot.V; split
  · refine .pure ⟨⟨reads_rename r', fun w => (mem_rename b b').trans ?_⟩, fun θ => ((s.2 θ).rename b b' (by simpa)).congr fun η _ => congrArg φ (funext fun w => ?_)⟩
    · rw [← List.mem_map, show (u : Tensor.V).axes = _ from s.1, List.map_cons, map_newName_apart fun a k z => far ((List.mem_singleton.1 z : a = allSpans) ▸ k)]; simp [newName]
    · by_cases e : w = allSpans <;> simp [newName, e, beq_false_of_ne]
  rename_i ne; have ne' : span ≠ allSpans := fun e => ne (e ▸ rfl)
  have c : Bare ([span] ++ [allSpans]) := List.forall_mem_append.2 ⟨b', b⟩
  refine (showsOn_mapOf c.sized).bind fun y ⟨q, _⟩ => ?_
  have p := q.shows c; rw [bare_eq b, bare_eq b'] at p
  refine .pure ⟨⟨reads_summed (reads_mul ⟨.inr number_atom, .inr number_atom⟩ (by simp [Tensor.reads.V, q.1.2]) r'), fun w => ?_⟩, fun θ =>
    (((p.2 θ).mul (s.2 θ)).summed (List.nodup_singleton _) b).congr fun η r => ?_⟩
  · simp only [mem_summed b, mem_mul, s.1, p.1, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by tauto, fun k => ⟨by tauto, by rintro rfl; exact k.elim (ne' ·.symm) far⟩⟩
  · have lt : η span < M.spans := r _ (zero_lt_one.trans S.spans.2); have := (seats_tiled seats).2.2.2; have := S.spans.1
    simp [sumOn, update_of_ne ne', lt, volume_allSpans seats, show η span < Spec.Reach.spans by omega]
omit h in
/-- The words under key, with an index for each variable of E and G. -/
theorem makes_headWords [Menu.Reach] {key} (G : Dict) [Z.Marks A] (e : (E ++ G).axes = Readable.bare A) (short : ¬(key.endsWith "_eps" ∨ key.endsWith "_target")) :
    Makes (Site.word.V x key A) fun a => ∃ u : Atom.V, a = u ∧ (Bordered u A ∧ u.reads = []) ∧ ∀ y D, HeadWords i E x key (G.map (Readable.volume ·.2)) y → E ++ G ⊆ D →
      Zoned Z y D u ((Ints.weight i ("words/" ++ key) (each (E ++ G).vars)).val y.W) :=
  (makes_siteWords (Zone.Marks.sized Z).1 short).mono fun _ ⟨u, a, s⟩ => ⟨u, a, s.1, fun y D r m => .told s r (spells_each _ rfl m)
    ⟨by simp [comp_def], fun _ _ => by rw [← List.flatMap_def, ← e]; rfl⟩ (Zone.lights fun _ k => .inl (Dict.axes_mono m (e ▸ k))) (by
      rw [← List.map_append]; intro z; obtain ⟨q, k, z⟩ := List.mem_map.1 z
      exact (List.prod_pos (List.forall_mem_map.2 fun v j => s.1.1.1.2.2.2 v (e ▸ List.mem_flatMap.2 ⟨q, k, j⟩))).ne' z)⟩
end
end Readable.Direct
