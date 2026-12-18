-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The axes, masks and zones of the family wide (KL.Broad). -/
import Direct.MenuFit
import Direct.MenuSite
import Direct.MenuIntsHeads
import Direct.Twins.MenuBroad
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Nemotron Function
open KL.Menu (Depth)
attribute [local instance] KL.Broad.aimed
variable [Setting] {Z : Zone} {x : Both} {D : Dict} {A C : Axes} {a b : Tensor.V} {f g : Env → ℤ} {v : Var} {t : Grid.V} {K : Masks} {e : Env}

/-! ## Tensors -/
theorem Zoned.subForm (h : Zoned Z x D a f) (h' : Zoned Z x D b g) (F : FormOn t b) :
    Wears (a - b) (Grid.sized.V t) ∧ Zoned Z x D (a - b) fun e => f e - g e := ⟨(Wears.right h.fair (F.wears h'.fair)).2, h.sub h'⟩
omit [Setting] in
theorem map_newName_one {u w : Axis} (n : u ∉ A) : A.map (newName [u] [w]) = A :=
  (List.map_congr_left fun a m => by simp [newName, beq_false_of_ne (ne_of_mem_of_not_mem m n)]).trans A.map_id
omit [Setting] in
theorem map_newName_wide {P Q : Axes} (n : ∀ u ∈ A, u ∉ P) : A.map (newName P Q) = A := (List.map_congr_left fun a m => by
  rw [newName, List.lookup_eq_none_iff.2 fun q k => by simpa using ne_of_mem_of_not_mem (List.of_mem_zip k).1 (n a m) |>.symm]; rfl).trans A.map_id
/-- The axis u of the first variable is renamed. -/
theorem Zoned.renameOne {u w : Axis} (h : Zoned Z x ((v, A ++ [u]) :: D) a f) (V : Dict.Valid ((v, A ++ [u]) :: D)) (b : Bare [w]) (s : u.size = w.size)
    (l : Z.live w ≤ Z.live u) : Zoned Z x ((v, A ++ [w]) :: D) (Tensor.rename.V a [u] [w]) f := by
  have p : Bare [u] := fun y m => V.bare y (by simp at m; simp [Dict.axes, m])
  have n := V.nodup; simp only [Dict.axes, List.flatMap_cons, List.append_assoc, List.nodup_append, List.cons_append, List.nil_append, List.nodup_cons] at n
  refine h.rename (by rwa [bare_eq p]) (by rwa [bare_eq b]) (by simpa) ?_ (by simpa [bare_eq p, bare_eq b])
  rw [bare_eq p, bare_eq b]
  refine List.forall_mem_cons.2 ⟨?_, fun y m => ?_⟩
  · rw [List.map_append, map_newName_one fun k => n.2.2 u k u (.head _) rfl]; simp [newName]
  · rw [map_newName_one fun k => n.2.1.1 (List.mem_flatMap.2 ⟨y, m, k⟩)]; exact .tail _ m
theorem Zoned.over (v) {X γ} (h : Zoned Z x ((v, X) :: D) a f) (V : Dict.Valid ((v, X) :: D)) (p : (Readable.bare A).Perm X) (o : Dark Z x a X)
    (s : Gate Z v X γ) : Zoned Z x D (Tensor.summed.V a A) fun e => ∑ i ∈ Finset.range (v.top + 1), γ (update e v i) * f (update e v i) :=
  Zoned.sums [(v, X)] h V (by simpa [Dict.axes]) (by simpa [Dict.axes]) (by rw [show Dict.axes [(v, X)] = X from List.append_nil X]; exact s)
theorem Zoned.over' (v) {X} (h : Zoned Z x ((v, X) :: D) a f) (V : Dict.Valid ((v, X) :: D)) (p : (Readable.bare A).Perm X) (l : ∀ u ∈ X, ∀ i, Z.live u i) :
    Zoned Z x D (Tensor.summed.V a A) fun e => ∑ i ∈ Finset.range (v.top + 1), f (update e v i) :=
  Zoned.sums' [(v, X)] h V (by simpa [Dict.axes]) (by simpa [Dict.axes])
theorem makes_narrow {name n mask} (s : Sized [boundedOf name n mask]) : Makes (narrowed.V a (boundedOf name n mask)) fun c =>
    ∃ y : Atom.V, c = a * y ∧ ShowsOn y [boundedOf name n mask] fun _ => 1 :=
  (showsOn_marking s (p := fun _ => true)).bind fun y h => .pure ⟨y, rfl, h⟩
/-- A stored product has the masks of its first factor's table. -/
theorem Zoned.spansProduct (h : Zoned Z x D (a * b) f) (F : FormOn t a) (F' : FormOn t b) (G : a.Fair ∧ b.Fair) (s : Z.Spans D (Grid.sized.V t)) :
    Z.Spans D (Tensor.sized.V (a * b) false) ∧ (Readable.bare (Tensor.sized.V (a * b) false)).Perm (Grid.axes.V t) := by
  have one := single_mul F.single F'.single; have W := (F.wears G.1).mul_left G.2 (.inl F.single) (some_terms F'.single)
  have p : (Readable.bare (Tensor.sized.V (a * b) false)).Perm (Grid.axes.V t) := h.fair.bare ▸ (List.perm_ext_iff_of_nodup h.fair.axes.1 (F.axes.1 ▸ G.1.axes.1)).2 fun v => by
    rw [mem_mul, F.axes.1, F'.axes.1, or_self]
  refine ⟨⟨h.2.mono (.refl _) fun _ _ => h.fair.bears, fun η r l => s.2 η r fun w i μ j => ?_⟩, p⟩
  obtain ⟨i, big⟩ := List.mem_filter.1 i; have k := W.2 _ μ ⟨w, i, rfl, j⟩
  obtain ⟨u, o, e, j⟩ := (h.fair.bounds (all := false)).2 ⟨k, fun s i _ => by
    obtain ⟨-, s', j, l⟩ := k; obtain ⟨u, e⟩ := List.length_eq_one_iff.1 one
    rw [e, List.mem_singleton] at i j; exact i ▸ j ▸ l⟩
  exact e ▸ l u (List.mem_filter.2 ⟨o, by rwa [show u.size = w.size from congrArg (·.size) e]⟩) μ j
omit [Setting] in
theorem vals_token {B : Batch} {j} (h : 3 < v.name) : vals (update e v j) B.token = vals e B.token := by
  have k (w : Var) (c : w.name ≤ 3) : update e v j w = e w := update_of_ne (by rintro rfl; omega) ..
  simp [Batch.token, Ix.val_on, k B.card (by simp [Batch.card]), k B.slot (by simp [Batch.slot]), k B.span (by simp [Batch.span]), k Spec.pos (by decide)]

omit [Setting] in
theorem free_argument {C : Ints.Placed} {c : Spec.Cell} : v ∈ (C.argument c).free ↔ v ∈ varsOf c.ixs :=
  ⟨(Planar.argument.free ·), (Touches.plane.left.1.left.2.2.left.2.2.right.2.1.right.1.left.2.2 ·)⟩
omit [Setting] in
theorem free_curve {C : Ints.Placed} {c : Spec.Cell} {f} : v ∈ (C.form c f).free ↔ f.2 ≠ [] ∧ v ∈ varsOf c.ixs := by
  obtain ⟨_, _ | _⟩ := f <;> free_simp [Ints.Placed.form] <;> simp <;> tauto
omit [Setting] in
theorem bits_update {B : Batch} {n W j} {ixs : List Spec.Ix} (h : 3 < v.name) : Cell.bits ⟨n, B.token ++ ixs⟩ W (update e v j) =
    fun k => W n (k :: (vals e B.token ++ vals (update e v j) ixs)) := funext fun k => by simp [Cell.bits, vals_token h]
theorem sums_wordOf [h : Usual K] {i key} : K.sums (Ints.wordOf i key) = Ints.wordOf i key := by
  rw [Ints.wordOf, Masks.sums_sum, Masks.masked_none (h.lacks.find (by simp))]; rfl

open Lean.Parser.Tactic in
/-- Compares values of rules, whose leaves stay. -/
macro "valued" "[" l:simpLemma,* "]" : tactic => `(tactic| (
  simp only [Ex.val_add, Ex.val_mul, Ex.val_sub, Ex.val_sum, Ex.val_num, Ex.val_ofNat, Ex.val_one, Ex.val_zero, Ex.val_upTo, Ex.val_tie, Ints.pow2, Ints.is,
    Masks.sums_add, Masks.sums_mul, Masks.sums_sub, Masks.sums_sum, Masks.sums_num, Masks.sums_ofNat, Masks.sums_leaf, Masks.sums_plane, Masks.sums_number,
    Masks.sums_held, Masks.sums_weight, Masks.sums_tie, Masks.sums_upTo, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one, String.reduceAppend, mul_one, one_mul, $l,*]
  all_goals try first | rfl | ring1))
open Lean.Parser.Tactic in
macro "agreed" "[" l:simpLemma,* "]" : tactic => `(tactic| (apply Zoned.congr; (· lit); intro _ _ _ _; valued [$l,*]))

open Lean.Parser.Tactic in
/-- Inclusions of lists. -/
macro "included" "[" l:simpLemma,* "]" : tactic => `(tactic| (
  intro v
  simp only [$l,*, Dict.axes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.mem_append, List.mem_cons, List.not_mem_nil, List.append_nil,
    bare_bounded, bare_axis, List.tail]
  clear * -; tauto))

/-! ## Tables -/
variable [M : Outline] {B : Batch} [S : Classy B] {m : Menu.View} {fields : List (String × ℕ)} {hashed : Bool}
section
variable (Z) [Inner Z m] [Z.Marks A]
include Z S
theorem Tabled.dark (T : Tabled t m A fields hashed) (h : Off x a (¬t.live ·)) (s : C ⊆ Readable.bare A) : Dark Z x a C :=
  have : Z.Marks (Grid.sized.V t) := .sub T.sized.subset
  h.dark' fun u k => .inl ((T.sized.map _).symm.subset (by rw [← Readable.bare, bare_append]; exact List.mem_append_right _ (s k)))
theorem Tabled.wears (T : Tabled t m A fields hashed) (h : Wears a (Grid.sized.V t)) : Wears a (m.tokens ++ []) :=
  h.sub fun u k => T.sized.symm.subset (List.mem_append_left _ (by simpa using k))
theorem Tabled.sits (T : Tabled t m A fields hashed) {n} (E : Dict) (h : Spread x n (Seats.groups B ++ E.map (·.2)) t) (p : Readable.bare A ⊆ E.axes) :
    SitsOn Z x (E ++ Seats.dict B) t ⟨n, tok B E.vars⟩ := h.on T.fair (spells_with E rfl (.refl _)) <|
  (lights_tokens (m := m) (A := A) fun u k => .inl (by rw [Dict.axes, List.flatMap_append]; exact List.mem_append_left _ (p k))).mono (.refl _)
    fun _ _ ⟨w, i, k⟩ => ⟨w, T.sized.subset i, k⟩
omit [Z.Marks A] in
theorem wears_summed (h : Wears a (m.tokens ++ [])) (p : (tokens ++ Readable.bare C).Nodup ∧ Proper (Readable.bare C)) :
    Wears (Tensor.summed.V a C) (m.tokens ++ []) := h.summed p.2 fun u k _ c =>
  (List.nodup_append.1 p.1).2.2 _ (Inner.tokens (Z := Z) (m := m) ▸ mem_bare (by simpa using k)) _ c rfl
end
variable [Booked] {H R post : Known} {l : Log} {names : List Nm} {tabs : List Tab}
include S in
theorem Does.onSpans (Z) [Inner Z m] [Z.Marks A] (n g) {name j2 slots} (p : (j2 ++ slots).Perm A) :
    Does (table.V name [] [m.slot, span] j2 slots Model.pos fields hashed 4 0 [Model.pos]) fun t l => l = [.table t n g] ∧ Tabled t m A fields hashed := by
  have e : (card :: [] ++ [m.slot, span] ++ j2 ++ slots ++ [Model.pos]).Perm (m.tokens ++ A) := by
    simpa [View.tokens, S.position] using (List.perm_append_singleton Model.pos (j2 ++ slots)).trans (p.cons _)
  refine (Does.tableOn n g ((show Fitted (m.tokens ++ A) from Inner.fitted Z).sub fun a k => e.subset ?_) (by simp [Unmasked, Model.pos, axis])).mono
    fun t l ⟨a, b, c, _⟩ => ⟨a, b, c ▸ e⟩
  exact List.mem_append_left _ (List.mem_cons_of_mem _ k)

theorem Tells.table' (Z) {C} [Kinded Z m] [Z.Marks C] [Usual K] (E : Dict) (V : (E ++ Seats.dict B).Valid) (p : (Readable.bare C).Perm E.axes) {n w}
    (T : Tabled t m C fields hashed) (width : t.table.width = w ∧ 0 < w) (fresh : ∀ v ∈ E.vars, v.name ≠ 94) (f : ∀ x, H x → Fit' K Z x (E ++ Seats.dict B))
    (h : Tells (fun x => H x ∧ (Spread x n (Seats.groups B ++ E.map (·.2)) t ∧ Unlit x n (Seats.groups B ++ E.map (·.2)) t) ∧
      SitsOn Z x (E ++ Seats.dict B) t ⟨n, tok B E.vars⟩) l names R tabs post)
    (one : t.table.hashed = false → Pins (fun x => H x ∧ ∀ u ∈ .table t n (Seats.groups B ++ E.map (·.2)) :: l, u.Given x) tabs t n (Seats.groups B ++ E.map (·.2))
      (.table t n (Seats.groups B ++ E.map (·.2)) :: l)) :
    Tells H (.table t n (Seats.groups B ++ E.map (·.2)) :: l) (n :: names) (fun x => (x.Bits (⟨n, tok B E.vars⟩, w) ∧ Both.Dim K x (⟨n, tok B E.vars⟩, w)) ∧ R x) tabs post :=
  sited Z E V p T width fresh f h one
theorem Tells.kept_at (Z) {C} [Kinded Z m] [Z.Marks C] [Usual K] (E : Dict) (V : (E ++ Seats.dict B).Valid) (p : (Readable.bare C).Perm E.axes) {n} {y : Atom.V}
    (z : Spec.Ex) (st : Stores y (m.tokens ++ C) a) (o : K.stored n ∧ z.free ⊆ varsOf (tok B E.vars))
    (s : ∀ x, H x → Fit' K Z x (E ++ Seats.dict B) ∧ Eqs Z x (E ++ Seats.dict B) a ((K.sums z).val x.W))
    (h : Tells (fun x => H x ∧ NamedOn x n (Seats.groups B ++ E.map (·.2)) (m.tokens ++ C) y) l names R tabs post) :
    Tells H (.kept y n (Seats.groups B ++ E.map (·.2)) :: l) (n :: names) (fun x => x.Zero (K.rule (.leaf n (tok B E.vars) - z)) ∧ R x) tabs post :=
  stored Z E V p z st o s h

/-! ## Constraints that wait -/
section
variable {α β σ : Type} {k : α → StateT σ RV β} {s : σ}
theorem lift_waits {m : RV α} : (StateT.lift m >>= k) s = m >>= fun a => k a s := rfl
theorem bind_waits {m : StateT σ RV α} : (m >>= k) s = m s >>= fun y => k y.1 y.2 := StateT.run_bind m k s
theorem pure_waits {a : α} : (pure a : StateT σ RV α) s = pure (a, s) := StateT.run_pure a s
theorem last_waits {m : RV α} : (StateT.lift m : StateT σ RV α) s = m >>= fun a => pure (a, s) := StateT.run_lift m s
theorem modify_waits {f : σ → σ} : (StateT.modifyGet fun s => (PUnit.unit, f s) : StateT σ RV PUnit) s = pure (⟨⟩, f s) := rfl
end
macro "waits" : tactic => `(tactic| simp only [↓lift_waits, bind_waits, pure_waits, last_waits, modify_waits, bind_assoc, LawfulMonad.pure_bind])

/-! ## Masks -/
namespace Broader
export KL.Ints (weight wordOf cell)
export KL.Wide (choice)
export KL.Broad (sharing lines rank other expert block every inner)
export KL.Sized (dense)
open KL.Broad
open KL.Sized (channel group)
variable [Depth] (j : ℕ) (γ : Spec.Ex)
abbrev star (j : ℕ) (key : String) : Nm := ⟨.weight, j, key⟩
abbrev nm (j : ℕ) (key : String) : Nm := ⟨.cell, j, key⟩
abbrev kept : Nm → Bool := fun n => n.kind = .cell ∧ n.key ∈ stores
def startK : Masks := ⟨[(channel, KL.Menu.wide.name)], γ, kept⟩
def wholeK : Masks := ⟨[(channel, KL.Menu.wide.name), (hA, star 0 "mask/wide_head0*"), (hB, star 0 "mask/wide_head0*"), (KL.Sized.dense, star j "mask/wide/dense*")], γ, kept⟩
def partK : Masks := ⟨[(channel, KL.Menu.wide.name), (expert, star 0 "mask/wide_expert*"), (group, star 0 "mask/wide_group*"),
  (chosen, star j "mask/wide/chosen*")], switch j "experts", kept⟩
theorem under_wide : KL.Broad.under [KL.Menu.wide] γ = startK γ := by unfold KL.Broad.under; rfl
theorem under_whole : KL.Broad.under (KL.Broad.whole (j + 1)) γ = wholeK (j + 1) γ := by
  simp [KL.Broad.under, KL.Broad.whole, wholeK, show KL.Menu.wide ≠ headMask by decide, show denseMask (j + 1) ≠ headMask from nofun]; constructorm* _ ∧ _ <;> first | rfl | (funext; simp)
theorem under_part : KL.Broad.under (part (j + 1)) (switch (j + 1) "experts") = partK (j + 1) := by
  simp [KL.Broad.under, part, partK, show KL.Menu.wide ≠ headMask by decide, show expertMask ≠ headMask by decide, show groupMask ≠ headMask by decide,
    show chosenMask (j + 1) ≠ headMask from nofun]; constructorm* _ ∧ _ <;> first | rfl | (funext; simp)
theorem kept_stores (i) : ∀ k ∈ KL.Sized.stores, kept ⟨.cell, i, k⟩ := fun _ m => decide_eq_true ⟨rfl, List.mem_append_left _ m⟩
/-- The names of the variables with masks. -/
class Few (K : Masks) : Prop where
  names : ∀ q ∈ K.axes, q.1.name ∈ [6, 16, 170, 171, 173, 174]
instance : Few (startK γ) := ⟨by simp [startK]⟩
instance : Few (wholeK j γ) := ⟨by simp [wholeK]⟩
instance : Few (partK j) := ⟨by simp [partK]⟩
theorem Few.lacks [h : Few K] {l : List ℕ} (n : ∀ a ∈ [6, 16, 170, 171, 173, 174], a ∉ l := by decide) : K.Lacks l := fun q k => n _ (h.names q k)
theorem Few.find [h : Few K] (n : K.find v ≠ none) : v.name ∈ [6, 16, 170, 171, 173, 174] :=
  by_contra fun c => n (Masks.Lacks.find (names := [v.name]) (fun q k e => c (List.mem_singleton.1 e ▸ h.names q k)) (.head _))
theorem vars_eq : channel = ⟨8191, 6⟩ ∧ KL.Menu.channel = ⟨8191, 6⟩ ∧ KL.Broad.inner.channel = ⟨8191, 6⟩ ∧ expert = ⟨255, 173⟩ ∧ KL.Broad.every = ⟨255, 178⟩ ∧
    rank = ⟨7, 176⟩ ∧ chosen = ⟨7, 174⟩ ∧ other = ⟨7, 177⟩ ∧ hA = ⟨63, 170⟩ ∧ hB = ⟨63, 171⟩ ∧ yB = ⟨1, 172⟩ ∧ groups = ⟨63, 179⟩ ∧ angles = ⟨1, 175⟩ ∧
    group = ⟨63, 16⟩ ∧ dense = ⟨255, 16⟩ ∧ KL.Sized.gA = ⟨0, 11⟩ ∧ KL.Wide.leader = ⟨1, 29⟩ ∧ KL.Wide.yA = ⟨1, 20⟩ ∧ KL.Wide.partner = ⟨1, 21⟩ ∧
    KL.Wide.keysApart = ⟨63, 25⟩ ∧ Llama.pA = ⟨1, 13⟩ ∧ Llama.cA = ⟨63, 14⟩ ∧ Llama.member = ⟨127, 17⟩ ∧ Ints.eight = ⟨7, 9⟩ ∧ Ints.two = ⟨1, 8⟩ ∧
    Ints.three = ⟨2, 7⟩ := by constructorm* _ ∧ _ <;> rfl
open Lean.Parser.Tactic in
/-- Proves Exactly. -/
macro "exactly" "[" l:simpLemma,* "]" : tactic => `(tactic| (
  rintro ⟨top, name⟩ n; have : name ∈ [6, 16, 170, 171, 173, 174] := Few.find n; clear n
  simp only [List.mem_cons, List.not_mem_nil, or_false] at this; rcases this with h | h | h | h | h | h <;> subst h <;>
  (free_simp [$l,*, List.getD_cons_succ, List.getD_cons_zero, Free.token, Dict.vars, Seats.dict, List.map, List.cons_append, List.nil_append, Ints.tab, datum,
    KL.Wide.ranks, KL.Wide.nears, KL.Wide.hot, KL.Wide.choice, KL.Wide.best, picks, parts, Llama.shares, free_curve, free_argument]
   simp only [Batch.card, Batch.slot, Batch.span, Spec.pos, vars_eq, Var.mk.injEq, Nat.reduceEqDiff, and_false, false_and, or_false, false_or, exists_false,
     and_true, not_false_eq_true, or_self, iff_self] <;> first | (simp; done) | (clear * -; tauto))))
open Lean.Parser.Tactic in
/-- Proves facts on all free variables. -/
macro "unbound" "[" l:simpLemma,* "]" : tactic => `(tactic| (
  intro v
  free_simp [$l,*, Dict.vars, Dict.entries, List.map, List.cons_append, List.nil_append, switch, Ints.Norm.innerX, datum]
  all_goals (try simp only [vars_eq]); clear * -; tauto))
instance {k} : Usual (startK (switch j k)) := ⟨Few.lacks, rfl, kept_stores⟩
instance {k} : Usual (wholeK j (switch j k)) := ⟨Few.lacks, rfl, kept_stores⟩
instance : Usual (partK j) := ⟨Few.lacks, rfl, kept_stores⟩

/-! ## Axes -/
abbrev ex : Axis := boundedOf "wide_expert" 32
abbrev dealt (u : Axis) : Axes := Readable.bare [ex, u]
abbrev ranks' : Axes := [Menu.Broad.rank]
include S in
theorem volume_dealt {u : Axis} (h : u.size = M.cards) : Readable.volume (dealt u) = 256 := by simp [axis, h, S.cards.2]
instance : Stands expert (dealt Menu.share) 173 := ⟨rfl, volume_dealt rfl⟩
instance : Stands expert (dealt owner) 173 := ⟨rfl, volume_dealt rfl⟩
instance : Stands every (dealt Menu.share) 178 := ⟨rfl, volume_dealt rfl⟩
instance : Stands every (dealt owner) 178 := ⟨rfl, volume_dealt rfl⟩
instance : Stands rank ranks' 176 := stands
instance : Stands KL.Broad.other ranks' 177 := stands
instance : Stands KL.Broad.other [axis "other_rank" 8] 177 := stands
instance : Stands chosen ranks' 174 := stands
instance : Stands KL.Wide.leader [axis "leader" 2] 29 := stands
instance : Stands Ints.eight [axis "eight" 8] 9 := stands
/-- The site of a kind in a layer. -/
structure At (y : Site.V) (layer kind : String) : Prop where
  (axles : y.toAxles = wideAxles) (named : y.layer = layer) (m : y.m = kindView layer "wide" kind)
abbrev zone (layer kind : String) : Zone := zoneAt layer (Up layer "wide" kind)
/-- The words and public tensors of the family. -/
def Given [Menu.Reach] (B : Batch) (x : Both) : Prop := WideWording x ∧ Based (KL.Broad.data B) x.W
variable [O : Orderly] {layer : String} {i : ℕ} [Y : LayerNo layer i]
include Y in
theorem switchOn {kind} (m : kind ∈ ["block", "plain", "experts", "q", "k", "o", "down"] := by simp) : Switch layer "wide" kind :=
  O.switches ⟨("wide", _), by simp [Menu.kinds], rfl, m⟩
instance : Switch layer "wide" "experts" := switchOn
instance : Switch layer "wide" "block" := switchOn
instance : Switch layer "wide" "plain" := switchOn
theorem val_switch (h : WideWording x) {kind} (m : kind ∈ ["block", "plain", "experts", "q", "k", "o", "down"]) (e) :
    (switch (i + 1) kind).val x.W e = if Up layer "wide" kind then 1 else 0 := h.switch (layer := layer) e ⟨("wide", _), by simp [Menu.kinds], rfl, m⟩
theorem fit_part (h : WideWording x) [KindZone Z] (u : Z.up ↔ Up layer "wide" "experts") : Fit' (partK (i + 1)) Z x (Seats.dict B) :=
  .tokens (fun e _ => by rw [u]; exact val_switch h (kind := "experts") (by simp) e) (by simp [partK])
variable [Fact Sane] [Menu.Reach] {y : Site.V}
include S Y in
theorem makes_single (a : y.toAxles = wideAxles ∧ y.layer = layer) (near : Depth.far = false) {key} (m : key ∈ wideLayer.short)
    (short : ¬(key.endsWith "_eps" ∨ key.endsWith "_target") := by decide +kernel) :
    Makes (Site.word.V y key []) fun w => Single' w ∧ ∀ x D, WideWording x → Is x D w ((Ints.wordOf (i + 1) ("words/" ++ key)).val x.W) :=
  (makes_siteShort m (by rw [a.1]; rfl) short).mono fun _ h => ⟨h.1, fun x D k => h.2 x D _ (a.2 ▸ k.wideLayer near)⟩
omit S Y
open KL.Wide (yA)
abbrev furtherK (j : ℕ) (key : String) : Masks := wholeK j (switch j key)
abbrev h0 : Axis := boundedOf "wide_head0" 32
abbrev others : Axes := [boundedOf "other_wide_head0" 32 "wide_head0", axis "other_head1" 2, axis "other_head2" 2]
abbrev keysBy (u v : Var) : Dict := [(u, Readable.bare [h0, axis "head1" 2]), (v, [axis "head2" 2])]
abbrev othersBy : Dict := [(hB, Readable.bare [boundedOf "other_wide_head0" 32 "wide_head0", axis "other_head1" 2]), (yB, [axis "other_head2" 2])]
instance : Stands hA (Readable.bare [h0, axis "head1" 2]) 170 := stands
instance : Stands hB (Readable.bare [h0, axis "head1" 2]) 171 := stands
instance : Stands hA (Readable.bare [axis "one_query" 1, h0, axis "head1" 2]) 170 := stands
instance : Stands hB (Readable.bare [boundedOf "other_wide_head0" 32 "wide_head0", axis "other_head1" 2]) 171 := stands
instance : Stands yA [axis "head2" 2] 20 := stands
instance : Stands yB [axis "head2" 2] 172 := stands
instance : Stands yB [axis "other_head2" 2] 172 := stands
instance : Stands KL.Sized.gA [axis "one_query" 1] 11 := stands
instance {p} : (zoneAt layer p).Marks wideAxles.heads := inferInstanceAs (Zone.Marks _ [h0, axis "head1" 2, axis "head2" 2])
instance {p} : (zoneAt layer p).Marks wideAxles.keys := inferInstanceAs (Zone.Marks _ (wideAxles.heads ++ pair :: coordinate))
instance {p} : (zoneAt layer p).Marks wideAxles.queries := inferInstanceAs (Zone.Marks _ (axis "one_query" 1 :: wideAxles.keys))
instance {p} : (zoneAt layer p).Marks others :=
  have := KindZone.marks (Z := zoneAt layer p) [axis "other_head1" 2, axis "other_head2" 2]; inferInstance
theorem bare_heads : Readable.bare wideAxles.heads = [axis "wide_head0" 32, axis "head1" 2, axis "head2" 2] := rfl
theorem bare_keys : Readable.bare wideAxles.keys = axis "wide_head0" 32 :: axis "head1" 2 :: axis "head2" 2 :: pair :: coordinate := rfl
theorem bare_queries : Readable.bare wideAxles.queries = axis "one_query" 1 :: axis "wide_head0" 32 :: axis "head1" 2 :: axis "head2" 2 :: pair :: coordinate := rfl
instance : Names (Readable.bare wideAxles.heads) ["wide_head0", "head1", "head2"] := by rw [bare_heads]; infer_instance
instance : Names (Readable.bare wideAxles.queries) ["one_query", "wide_head0", "head1", "head2", "pair", "c0", "c1"] := by rw [bare_queries]; infer_instance
/-- The heads of queries or keys. -/
structure Heading (E : Dict) (A : Axes) : Prop where
  vars : E.vars = [hA, yA]
  spells : ∀ u v D, keysBy u v ⊆ D → Spells D (each [u, v]) (E.map (·.2))
  refines : ∀ η e, Match E η e → Match wideKeys η e
  axes : wideAxles.keys ⊆ A ∧ A ⊆ wideAxles.queries ∧ Readable.bare A = E.axes ++ pair :: coordinate
theorem heading_keys : Heading wideKeys wideAxles.keys :=
  ⟨rfl, fun u v D s => spells_each (keysBy u v) rfl s, fun _ _ => id, .refl _, List.subset_cons_self .., rfl⟩
theorem index_asks {η} (r : InRange η) {A} : index (axis "one_query" 1 :: A) η = index A η := by
  have := r (axis "one_query" 1) one_pos; rw [index, Nat.lt_one_iff.1 this]; simp
theorem heading_asks : Heading wideAsks wideAxles.queries :=
  ⟨rfl, fun u v D s η e m => (spells_each (keysBy u v) rfl s η e m).trans (congrArg (· :: _) (index_asks m.range).symm),
    fun η e m => ⟨m.range, m.ok, List.forall_mem_cons.2 ⟨⟨(m.get (.head _)).trans (index_asks m.range), rfl⟩, fun q k => m.same q (.tail _ k)⟩⟩,
    List.subset_cons_self .., .refl _, rfl⟩
end Broader
end Readable.Direct
