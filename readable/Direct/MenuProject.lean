-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- q, k and v of the families ints and wide. -/
import Direct.MenuHeads
import Direct.ZoneNeurons
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL KL.Spec KL.Ints Model Readable.Menu Function
open Nemotron (tok each earlier Axis.tile Axis.keyspan Axis.key)
open Llama (pA cA)
open KL.Menu (channel)
variable [Setting] [Booked] [M : Outline] [Menu.Reach] (B : Batch) [S : Classy B] (i : ℕ) (Z : Zone) (K : Masks) [Usual K] (x : Site.V) [Kinded Z x.m]
  [Z.Marks channels] {E F : Dict} [X : HeadVars Z K x.toAxles E F] {H : Known}
local instance : Stands oA [other] 99 := ⟨rfl, rfl⟩
omit X in
theorem normed_none {key A} (h : HeadAxes E Z K A) : Normed B i E Z K x H (fun _ y => pure y) key (A ++ pair :: coordinate) .none := by
  have := h.marks; have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone; have := h.listed
  refine ⟨nofun, fun a roots b => ?_⟩
  have ax : (a : Tensor.V).axes = tokens ++ Readable.bare (A ++ pair :: coordinate) := b.1.1.trans (Inner.bare_with Z)
  refine .pure ⟨[], ⟨nofun, by simp, rfl⟩, ⟨ax ▸ .head _, fun m => ?_, fun m _ k => ?_⟩, .nil fun _ _ => trivial,
    fun y k _ => k.2.eqs (spells_with _ rfl fun _ => id)⟩
  · have V : Dict.Valid ((oA, [other]) :: entriesOn B E) := Dict.valid _
    refine (List.nodup_cons.1 V.nodup).1 ?_
    rw [ax] at m; show other ∈ (entriesOn B E).axes; rw [Dict.axes, List.flatMap_append]
    exact List.mem_append.2 ((List.mem_append.1 m).symm.imp (h.perm.subset ·) (tok_axes.symm.subset ·))
  · obtain ⟨w, j, e, k⟩ := b.bears.1 k
    have n := b.1.2.1; have p : pair ∈ x.m.tokens ++ (A ++ pair :: coordinate) := by simp
    obtain rfl := List.inj_on_of_nodup_map n j p e; cases k
section
omit X
variable {σ α β : Type} {s : σ}
theorem lift_at {m : RV α} : (StateT.lift m : StateT σ RV α) s = m >>= fun a => pure (a, s) := StateT.run_lift m s
theorem bind_at {m : StateT σ RV α} {k : α → StateT σ RV β} : (m >>= k) s = m s >>= fun p => k p.1 p.2 := StateT.run_bind m k s
theorem pure_at {a : α} : (pure a : StateT σ RV α) s = pure (a, s) := StateT.run_pure a s
theorem Does.up {m : RV α} {k : α → StateT σ RV β} {Q} (h : Does (m >>= fun a => k a s) Q) : Does ((StateT.lift m >>= k) s) Q := by
  simpa only [bind_at, lift_at, bind_assoc, LawfulMonad.pure_bind] using h
theorem Does.siteWeight {key n g A} (b : Booked.on s!"{x.layer}/{x.toAxles.family}/{key}" n g (laidOn x.m A)) [m : Z.Marks (laidOn x.m A)] {k : Tensor.V → RV α} {Q}
    (h : ∀ w : Atom.V, (∀ H tabs, Tells H [.weight w] [] (fun _ => True) tabs (NamedOn · n g (laidOn x.m A) w)) → Does (k w) fun r l => Q r (.weight w :: l)) :
    Does (Site.weight.V x key >>= k) Q := .assoc ((Does.booked b m.sized.2).bind fun w _ ⟨⟨e, _⟩, t⟩ => e ▸ h w (e ▸ t))
variable {B i Z K x} {A : Axes} (h : HeadAxes E Z K A) {y : Both} {key : String}
include h
theorem HeadAxes.laid {C} [Z.Marks C] : Z.Marks (laidOn x.m (A ++ C)) :=
  have := h.marks; marks_laidOn (.inl (h.bounded.imp fun _ k => ⟨List.mem_append_left _ k.1, k.2⟩))
theorem HeadAxes.laid' : Z.Marks (laidOn x.m (A ++ pair :: coordinate ++ Menu.coded codeFinest)) := by
  have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone; have : Z.Marks (Menu.coded codeFinest) := by unfold Menu.coded; infer_instance
  rw [List.append_assoc]; exact h.laid
theorem HeadAxes.line {input : Tensor.V} {w : Atom.V} (f : Fit' K Z y [(channel, Readable.bare channels)])
    (p : Zoned Z y ((Ints.three, [Menu.byte codeFinest]) :: onChannels B) input ((held (i - 1) "stream/features" (tok B [Ints.three, channel])).val y.W))
    (q : NamedOn y ⟨.weight, i, key⟩ ((E ++ inOneHead).map (·.2) ++ [[Menu.byte codeFinest], Readable.bare channels])
      (laidOn x.m (A ++ pair :: coordinate ++ Menu.coded codeFinest)) w) :
    Zoned Z y (entriesOn B E) (Tensor.summed.V (input * w) (Menu.coded codeFinest)) ((K.sums (lineBy B i key E.entries)).val y.W) := by
  have := h.marks; have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone; have := h.listed
  have := h.laid' (x := x)
  let G : Dict := [(Ints.three, [Menu.byte codeFinest]), (channel, Readable.bare channels)]
  have e : Readable.bare (Menu.coded codeFinest) = G.axes := by
    simp [G, Dict.axes, Menu.coded, Readable.bare, unmask (Name.bare (a := Menu.byte codeFinest)).2]
  have sp : Spells (G ++ entriesOn B E) (each (E.entries ++ [Ints.three, channel]))
      ((E ++ inOneHead).map (·.2) ++ [[Menu.byte codeFinest], Readable.bare channels]) := by
    have := spells_each (D := G ++ entriesOn B E) (vs := E.entries ++ [Ints.three, channel]) (E ++ inOneHead ++ G) (List.map_append (l₂ := G)).symm (by inside)
    rwa [List.map_append] at this
  refine Zoned.sumsK G ((p.mono (by unfold G; inside)).mul (q.on sp (Zone.lights fun u k => .inl ?_))) (Dict.valid _) (.of_eq e)
    (.right p.fair (q.off.dark fun u k => .inl ?_)) (f.free (Usual.lacks.find) (KindZone.all _))
  · rw [bare_laidOn, bare_append, e] at k
    exact (List.mem_append.1 k).elim (fun k => Dict.axes_mono (by inside) (h.perm.subset k)) (Dict.axes_mono (List.subset_append_left ..) ·)
  · rw [bare_laidOn, bare_append, e]; exact List.mem_append_right _ k
theorem HeadAxes.entry {n} {w : Atom.V} (q : NamedOn y n ((E ++ inOneHead).map (·.2)) (laidOn x.m (A ++ pair :: coordinate)) w) :
    Zoned Z y (entriesOn B E) w ((Spec.Ex.leaf n (each E.entries)).val y.W) :=
  have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone; have := h.laid (x := x) (C := pair :: coordinate)
  q.on (spells_each _ rfl (List.subset_append_left ..)) (Zone.lights fun _ k => .inl (Dict.axes_mono (List.subset_append_left ..) (h.perm.subset (bare_laidOn ▸ k))))
theorem HeadAxes.turned [KindZone Z] {a u cos sin : Tensor.V} {f : Option Spec.Ex} {c s : Spec.Ex} {swap : Atom.V} (free : ∀ g ∈ f, g.free ⊆ varsOf (tok B E.vars))
    (sw : swap.reads = [] ∧ Shows swap [pair, other] fun η => ([0, -1, 1, 0].getD (index [pair, other] η) 0 : ℤ))
    (ax : card ∈ a.axes ∧ other ∉ a.axes ∧ ∀ m, ¬a.Bears pair m) (r : Tensor.reads.V cos = [] ∧ Tensor.reads.V sin = [] ∧ Tensor.reads.V u = [])
    (p : Eqs Z y (entriesOn B E) a ((K.sums (timesBy f (held i (key ++ "/sum") (tok B E.entries)))).val y.W))
    (pc : Eqs Z y (entriesOn B E) cos ((K.sums c).val y.W)) (ps : Eqs Z y (entriesOn B E) sin ((K.sums s).val y.W))
    (pu : Eqs Z y (entriesOn B E) u ((Ints.weight i ("words/" ++ key) (each (E.vars ++ [cA]))).val y.W)) :
    Eqs Z y (entriesOn B E) (u * (cos * a + sin * Tensor.summed.V (swap * Tensor.rename.V a [pair] [other]) [other]))
      ((K.sums (turnedBy B i key E.vars f c s)).val y.W) := by
  have := h.listed
  have V : Dict.Valid ((oA, [other]) :: entriesOn B E) := Dict.valid _
  have V' : Dict.Valid ((pA, [pair]) :: (E ++ (cA, coordinate) :: Seats.dict B)) := Dict.valid _
  have far := (List.nodup_cons.1 V'.nodup).1
  have q := ((p.pullBy (E := (oA, [pair]) :: (E ++ (cA, coordinate) :: Seats.dict B)) (fun e => update e pA (e oA)) (fun η e m => ?_) ?_).rename'
    (A := [pair]) (C := [other]) (E := (oA, [other]) :: entriesOn B E) Names.bare Names.bare (by simp; rfl) (List.forall_mem_cons.2 ⟨by simp [newName], fun q m => by
      rw [map_newName_apart fun a k z => far (List.mem_flatMap.2 ⟨q, m, (List.mem_singleton.1 z : a = pair) ▸ k⟩)]; revert q; inside⟩) (KindZone.all _))
  rotate_left
  · have := ((m.mono (List.subset_cons_self ..)).cons V' m.range fun _ _ => rfl).mono (D := entriesOn B E) (by inside)
    rwa [← m.get (.head _)] at this
  · intro v k; simp only [Dict.axes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.mem_append, List.not_mem_nil] at k ⊢; tauto
  have w : Is y ((oA, [other]) :: entriesOn B E) swap fun e => [0, -1, 1, 0].getD (2 * e pA + e oA) 0 := .shows sw.2 fun η e m => by
    simp only [index, m.tok (v := oA) (a := other), m.tok (v := pA) (a := pair), volume_nil, one_mul]; rfl
  have t := (w.on.1.mul q (.inl (by simp [Tensor.reads.V, sw.1]))).total oA V (KindZone.all [other] (by decide +kernel) _ (.head _)) fun m k => by
    refine (bears_mul w.fair q.1 k).elim (w.1.plain _ _) fun k => ?_
    obtain ⟨v, e, k⟩ := bears_rename Names.bare Names.bare k
    exact (newName_cases _ _ v).elim (fun z => ax.2.1 (e ▸ z.symm ▸ k.mem p.1)) fun z => ax.2.2 m ((List.mem_singleton.1 (List.of_mem_zip z).1 : v = pair) ▸ k)
  have ne : card ∈ (Tensor.summed.V (swap * Tensor.rename.V a [pair] [other]) [other]).axes := (mem_summed Names.bare).2
    ⟨mem_mul.2 (.inr ((mem_rename Names.bare Names.bare).2 ⟨card, ax.1, rfl⟩)), by simp [card, cardAxis, other, axis]⟩
  refine (pu.mul ((pc.mul p (.inl r.1)).add (ps.mul t (.inl r.2.1)) ⟨List.ne_nil_of_mem (mem_mul.2 (.inr ax.1)), List.ne_nil_of_mem (mem_mul.2 (.inr ne))⟩)
    (.inl r.2.2)).congr fun η e m _ => ?_
  have off v (k : v ∈ varsOf (tok B E.vars)) : v.name ≠ 13 ∧ v.name ≠ 99 := by
    simp only [Free.tok, Free.token, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with (rfl | rfl | rfl | rfl) | k; exacts [⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩, ⟨nofun, nofun⟩, by have := h.named k; simp at this; omega]
  have k j : (K.sums (timesBy f (held i (key ++ "/sum") (tok B E.entries)))).val y.W (update (update e oA j) pA j) =
      (K.sums (timesBy f (held i (key ++ "/sum") (tok B E.vars ++ [.num j, .on [cA]])))).val y.W e := by
    have same v (k : v ∈ varsOf (tok B E.vars)) : update (update e oA j) pA j v = e v := by
      rw [Nemotron.update_other (off v k).1, Nemotron.update_other (off v k).2]
    have l : (held i (key ++ "/sum") (tok B E.entries)).val y.W (update (update e oA j) pA j) =
        (held i (key ++ "/sum") (tok B E.vars ++ [.num j, .on [cA]])).val y.W e := by
      have := List.map_congr_left fun v (k : v ∈ E.vars) => same v (Free.tok ▸ List.mem_append_right _ k)
      simp [held, Dict.entries_eq, this, Nemotron.row, Batch.card, Batch.slot, Batch.span, Spec.pos]
    cases f with
    | none => exact l
    | some g => exact congrArg₂ (· * ·) (Ex.val_free _ fun v u => same v (free g rfl (Masks.free_sums g u))) l
  have z : tok B E.vars ++ [.on [pA], .on [cA]] = tok B E.entries := by simp [tok, each, Dict.entries_eq]
  have : e pA = 0 ∨ e pA = 1 := by have : e pA ≤ 1 := m.ok _; omega
  simp only [update_self, k, turnedBy, z]
  rcases this with o | o <;> simp [Finset.sum_range_succ, o]
omit h in
theorem Stores.reach {u : Atom.V} {a n} (s : Stores u A a) (le : n ≤ 92) : Stores { u with reach := n } A a := ⟨s.1, fun θ f k => by
  have h := s.2 θ f k
  have e θ : Atom.V.val θ { u with reach := n } = u.val θ := funext fun _ => atom_val_eq.trans (atom_val_eq (a := u)).symm
  obtain ⟨G, c⟩ := fair_atom.1 h.1; obtain ⟨P, G⟩ := Atom.V.good_iff.1 G
  refine ⟨fair_atom.2 ⟨Atom.V.good_iff.2 ⟨{ P with
    reach := le, parts := by simp only [e]; exact P.parts, reads := by simpa only [e] using P.reads, kind := ?_
    tagged := fun z => (P.tagged z).trans (by funext c; simp only [Atom.V.core, e]) }, G⟩, c⟩, fun η r => by rw [val_atom, e, ← h.2 η r, val_atom]⟩
  have := P.kind; dsimp only; generalize u.kind = k at *; cases k <;> first | exact this | exact ⟨this.1, this.2.1, fun w e => { this.2.2 w e with }⟩⟩
omit h in
theorem Does.storedTo (n g) {name a reach} (u : Fitted A) (le : reach ≤ 92) : Does (StateT.lift (Readable.stored.V name a A)) fun y l =>
    l = [.kept { y with reach } n g] ∧ Stores { y with reach } A a :=
  step fun _ _ _ => (gives_stored' u).bind fun _ _ _ q => .pure ⟨⟨⟨q.1.1.1 ▸ q.1.1.2, q.2.1⟩, rfl⟩, Stores.reach ⟨q.1, q.2.2.2⟩ le⟩
/-- q or k: what the log tells behind the table t at the cell c, and what the table's own rule and bound follow from. -/
structure RoundsTo (H : Known) (N : Norming) (A : Axes) (t : Grid.V) (c : Spec.Cell) (key : String) (shift : ℕ) (turned : Spec.Ex) (z : Atom.V)
    (waits : List Tensor.V) (l : Log) : Prop where
  (within : ∀ v ∈ l, v.Inside) (shape : N.shape waits) (kept : .kept z ⟨.cell, i, key⟩ (entryGroups B E) ∈ l) (whole : .whole t z 15 ∈ l)
  tells : Tells (fun y => H y ∧ SitsOn Z y (entriesOn B E) t c) l (⟨.cell, i, key⟩ :: N.names) (fun y => N.rules y ∧ y.Zero (K.rule (Ints.rounded i c key shift turned)) ∧
    y.Within (honest ⟨.cell, i, key⟩ c.ixs (if shift ≤ 32 then 94 else 88)) ∧ (y.honest → y.Within (honest ⟨.cell, i, key⟩ c.ixs 15))) []
    fun y => NamedOn y ⟨.cell, i, key⟩ (entryGroups B E) (x.m.tokens ++ A) z ∧ N.post waits y
  masked : MaskedIn K (entriesOn B E) (Ints.rounded i c key shift turned)
  pins : ∀ y, H y → SitsOn Z y (entriesOn B E) t c → (∀ v ∈ l, v.Given y) → Called y ⟨.cell, i, key⟩ (entryGroups B E) z → ∀ η e, Match (entriesOn B E) η e →
    Z.In (entriesOn B E) η → (Event.whole t z 15).At y η → Spec.prime ∣ (K.sums (Ints.rounded i c key shift turned)).val y.W e ∧
      -2 ^ (if shift ≤ 32 then 94 else 88) ≤ y.W ⟨.cell, i, key⟩ (vals e c.ixs) ∧ y.W ⟨.cell, i, key⟩ (vals e c.ixs) ≤ 2 ^ (if shift ≤ 32 then 94 else 88)
theorem Does.roundedOn {t sums cos sin shift normed roots table fields} {c s : Spec.Ex} {N} {swap : Atom.V} (which : key ∈ ["q", "k"])
    (sw : swap.reads = [] ∧ Shows swap [pair, other] fun η => ([0, -1, 1, 0].getD (index [pair, other] η) 0 : ℤ))
    (T : Tabled t x.m (A ++ pair :: coordinate) (("rest", shift) :: fields) false) (b : Bordered sums (x.m.tokens ++ (A ++ pair :: coordinate)))
    (known : ∀ y, H y → Fit' K Z y E ∧ HeadWords i E x key [64] y) (tc : Turning B E Z K x H cos c) (ts : Turning B E Z K x H sin s)
    (n : Normed B i E Z K x H normed key (A ++ pair :: coordinate) N) : let on' := A ++ pair :: coordinate
    Does ((normed key sums >>= fun y => StateT.lift (StateT.lift (Site.word.V x key (on'.erase pair))) >>= fun w =>
      StateT.lift (StateT.lift (Site.store.V x key ((w * (x.toCommon.layout.byPosition cos * y + x.toCommon.layout.byPosition sin *
        Tensor.summed.V (swap * Tensor.rename.V y [pair] [other]) [other]) + 2 ^ (shift - 1) - Grid.field.V t "rest") / (2 ^ shift : ℕ)) on')) >>= fun z =>
      StateT.lift (Grid.whole.V t { z with reach := if shift ≤ 32 then 92 else 88 } 15) >>= fun _ =>
      Pure.pure (({ z with reach := if shift ≤ 32 then 92 else 88 } : Atom.V) : Tensor.V)) roots) fun r l => ∃ (z : Atom.V) (waits : _), r = (↑z, roots ++ waits) ∧
        RoundsTo (B := B) (i := i) (Z := Z) (K := K) (x := x) (E := E) (fun y => H y ∧ NamedOn y ⟨.cell, i, key ++ "/sum"⟩ (entryGroups B E) (x.m.tokens ++ on') sums) N on' t
          ⟨table, tok B E.entries⟩ key shift (turnedBy B i key E.vars N.factor c s) z waits l := by
  intro on'
  have := h.marks; have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone; have := h.listed
  have : Z.Marks on' := by unfold on'; infer_instance
  have V : (entriesOn B E).Valid := Dict.valid _
  have sp : Spells (entriesOn B E) (tok B E.entries) (entryGroups B E) := spells_with _ rfl fun _ => id
  have u := spans_kind (Z := Z) (m := x.m) _ h.perm .rfl
  have ex : Exactly K (entriesOn B E) (varsOf (tok B E.entries)) := Usual.exact K _
  have ⟨short, stored⟩ : ¬(key.endsWith "_eps" ∨ key.endsWith "_target") ∧ key ∈ KL.Sized.stores := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which; rcases which with rfl | rfl <;> decide
  simp only [bind_at, lift_at, pure_at, bind_assoc, LawfulMonad.pure_bind]
  refine (n.2 sums roots b).bind fun r l ⟨waits, ⟨ins, e, sh⟩, ax, tl, val⟩ => ?_
  rw [show on'.erase pair = _ from h.erase]
  refine .made (makes_headWords (i := i) (E := E) (Z := Z) [(cA, coordinate)] (by rw [bare_append, ← h.axes, bare_eq (A := coordinate) Names.bare]; simp [Dict.axes]) short) ?_
  rintro _ ⟨w, rfl, ⟨bw, rw'⟩, hw⟩
  generalize hn : (if shift ≤ 32 then 92 else 88) = reach
  refine .one (.storedTo (reach := reach) ⟨.cell, i, key⟩ (entryGroups B E) (Inner.fitted Z) (by subst hn; split <;> omega)) fun z st => .one .whole fun _ _ => ?_
  have bd : ({ z with reach } : Atom.V).bound = if shift ≤ 32 then 94 else 88 := by subst hn; unfold Atom.V.bound; split <;> simp_all
  rw [show (⟨z.axes, [⟨1, [({ z with reach }, z.axes)]⟩]⟩ : Tensor.V) = ({ z with reach } : Atom.V) from rfl]
  generalize ({ z with reach } : Atom.V) = z at st bd ⊢
  rw [show Grid.field.V t "rest" = t.run 0 shift from by simpa [offset] using T.field "rest"] at st
  have wt : shift ≤ t.table.width := by simp [T.width]
  let C : Spec.Cell := ⟨table, tok B E.entries⟩; let q := turnedBy B i key E.vars N.factor c s + pow2 (shift - 1) - C.number 0 shift
  have fr : q.free ⊆ varsOf (tok B E.entries) := by
    have a := tc.1.2; have b := ts.1.2; have d := n.1
    have f p : (timesBy N.factor (held i (key ++ "/sum") (tok B E.vars ++ [p, .on [cA]]))).free ⊆ varsOf (tok B E.vars) ++ varsOf [p, .on [cA]] := by
      cases e : N.factor with
      | none => exact fun _ k => Free.append ▸ k
      | some g => exact List.append_subset.2 ⟨List.subset_append_of_subset_left _ (d g e), fun _ k => Free.append ▸ k⟩
    have f1 := f (.on [pA]); have f2 := f (.num 0); have f3 := f (.num 1)
    simp only [q, C, turnedBy, Dict.entries_eq] at *
    generalize timesBy N.factor _ = y1 at f1 ⊢; generalize timesBy N.factor _ = y2 at f2 ⊢; generalize timesBy N.factor _ = y3 at f3 ⊢
    free_simp [] at a b f1 f2 f3 ⊢
    grind
  have value y (k : H y ∧ NamedOn y ⟨.cell, i, key ++ "/sum"⟩ (entryGroups B E) (x.m.tokens ++ on') sums) (g : ∀ v ∈ l, v.Given y) (p : SitsOn Z y (entriesOn B E) t C) :=
    ((h.turned (u := w) n.1 sw ⟨ax.1, ax.2.1, fun m => ax.2.2 m k.2.fair⟩ ⟨tc.1.1, ts.1.1, by simp [Tensor.reads.V, rw']⟩ (val y k g) (tc.2 y k.1) (ts.2 y k.1)
      (by simpa [Dict.vars] using (hw y (entriesOn B E) (by simpa [Stands.size (v := cA)] using (known y k.1).2) (by inside)).1)).add_on
      ((Zoned.ofNat (k := 2)).pow (k := shift - 1)) (.inr (no_form (v := card) (mem_add.2 (.inl (mem_mul.2 (.inr ax.1)))) fun m => by
        have V' : Dict.Valid ((B.card, [card]) :: (E ++ [(cA, coordinate)])) := Dict.valid _
        refine (List.nodup_cons.1 V'.nodup).1 ?_
        rw [bw.1.1, bare_append, ← h.axes, bare_eq (A := coordinate) Names.bare] at m
        show card ∈ (E ++ [(cA, coordinate)]).axes; rwa [show (E ++ [(cA, coordinate)]).axes = E.axes ++ coordinate by simp [Dict.axes]]))).sub_on (.run p (first := 0) (k := shift) (by omega))
      (by simp [axes_run, Grid.axes.V]) |>.congr (g := (K.sums q).val y.W) fun _ _ _ _ => by simp [q]
  replace stored : K.stored ⟨.cell, i, key⟩ := Usual.stored i _ stored
  refine .pure ⟨z, waits, by rw [e], List.forall_mem_append.2 ⟨ins, by simp [Event.Inside]⟩, sh, by simp, by simp, ?_,
    MaskedIn.sub.2 ⟨MaskedIn.mul.2 ⟨.pow2, .of ex fun _ => id⟩, .of ex fr⟩, fun y k p g cl η e m j o => ?_⟩
  · refine (Tells.append (P := fun y => N.post waits y ∧ (SitsOn Z y (entriesOn B E) t C → _)) ⟨tl.1, fun y k => ⟨tl.2 y k, value y k.1 k.2.1⟩⟩ (fun _ k => k.1) (fun _ => id)
      (.keptDiv V sp st (st.laid Z (by rw [← List.flatMap_def]; exact h.perm))
        (fun y k => ⟨u, k.2.2 k.1.2, (h.fit (known y k.1.1.1).1).defined' V stored ex fr⟩)
      (.wholeOn V sp (by rw [bd]; split <;> omega) (fun _ k => k.2) (fun η k => ((Zone.Marks.alive (Z := Z)).1 k).sub T.sized.subset)
      (.nil fun _ k => ⟨k.2, k.1.2.1⟩)))).mono (fun _ => id) List.perm_append_comm (fun _ _ => by rw [bd, and_true]; rfl) fun _ => id
  · have a := (value y k (fun v m => g v (List.mem_append_left _ m)) p).quotient_at (η := η) (e := e) (g := (Spec.Ex.leaf ⟨.cell, i, key⟩ (tok B E.entries)).val y.W) st u.1
    have b := Eqs.called (Z := Z) a.1 cl sp
    have := (b.small_at m j (by rw [bd]; split <;> (try split) <;> omega)).1 o
    refine ⟨by simpa [Ints.rounded, q, C, held] using a.2 b m j, ?_⟩
    revert this; rw [bd]
    by_cases c : shift ≤ 32 <;> simp only [c, if_true, if_false] <;> split <;> exact .imp (le_trans (by norm_num)) (le_trans · (by norm_num))
end
/-- What q, k and v read. -/
structure ProjectReads (E F : Dict) (input : Tensor.V) (first notFirst : Spec.Ex) (y : Both) : Prop where
  fit : Fit' K Z y E ∧ Fit' K Z y F ∧ Fit' K Z y [(channel, Readable.bare channels)]
  input : Zoned Z y ((Ints.three, [Menu.byte codeFinest]) :: onChannels B) input ((held (i - 1) "stream/features" (tok B [Ints.three, channel])).val y.W)
  words : HeadWords i E x "q" [64] y ∧ HeadWords i F x "k" [64] y
  first : Zoned Z y (Seats.dict B) x.first ((K.sums first).val y.W) ∧ Zoned Z y (Seats.dict B) x.notFirst ((K.sums notFirst).val y.W)
/-- **q, k and v.** -/
theorem Does.projectOn {input cos sin cos' sin' shift shift' normed roots} (first notFirst c s c' s' : Spec.Ex) (Nq Nk : Norming)
    (booked : HeadsBooked' i E x F) (known : ∀ y, H y → ProjectReads B i Z K x E F input first notFirst y)
    (free : first.free ++ notFirst.free ⊆ varsOf B.token) (le : shift ≤ 32) (pos : 0 < shift')
    (swap : ∃ u : Atom.V, x.swap = u ∧ u.reads = [] ∧ Shows u [pair, other] fun η => ([0, -1, 1, 0].getD (index [pair, other] η) 0 : ℤ))
    (tk : Turning B F Z K x H cos c ∧ Turning B F Z K x H sin s) (tq : Turning B E Z K x H cos' c' ∧ Turning B E Z K x H sin' s')
    (nq : Normed B i E Z K x H normed "q" x.toAxles.queries Nq) (nk : Normed B i F Z K x H normed "k" x.toAxles.keys Nk) :
    let a := queriesBy B i E.entries shift' (turnedBy B i "q" E.vars Nq.factor c' s'); let o key := openedBy B i key F.entries first notFirst
    let b := Ints.keys B i F.entries shift (turnedBy B i "k" F.vars Nk.factor c s) (o "v")
    Does (Site.project.V x input cos sin shift normed (cos', sin', shift') roots) fun r l => ∃ q k v : Atom.V, ∃ cq ck,
      ((∀ v ∈ l, v.Inside) ∧ r = ((↑q, ↑k, ↑v), roots ++ cq ++ ck) ∧ Nq.shape cq ∧ Nk.shape ck) ∧ (∀ u ∈ [k, v], ∃ n g, .kept u n g ∈ l) ∧
      Tells H l (["q/sum", "k/sum", "queries", "keys", "q", "k", "v"].map (⟨.cell, i, ·⟩) ++ (Nq.names ++ Nk.names))
        (fun y => (Dimmed K y a.own ∧ Dimmed K y b.own ∧ Dimmed K y {zero := [held i "q/sum" (tok B E.entries) - lineBy B i "q" E.entries,
            held i "k/sum" (tok B F.entries) - o "k", held i "v" (tok B F.entries) - (b.cell.number (shift + 8) 15 - pow2 14)]}) ∧
          (y.honest → y.Within (honest ⟨.cell, i, "q"⟩ (tok B E.entries) 15) ∧ y.Within (honest ⟨.cell, i, "k"⟩ (tok B F.entries) 15)) ∧
          Nq.rules y ∧ Nk.rules y) [K.tab a, K.tab b]
        fun y => (NamedOn y ⟨.cell, i, "q"⟩ (entryGroups B E) (x.m.tokens ++ x.toAxles.queries) q ∧ NamedOn y ⟨.cell, i, "k"⟩ (entryGroups B F) (x.m.tokens ++ x.toAxles.keys) k ∧
          NamedOn y ⟨.cell, i, "v"⟩ (entryGroups B F) (x.m.tokens ++ x.toAxles.keys) v) ∧ Nq.post cq y ∧ Nk.post ck y := by
  intro a o b
  have hq := X.asks; have hk := X.given; have := X.queries; have := X.keys; have := hq.marks
  have : KindZone Z := (inferInstance : Inner Z x.m).toKindZone
  have : Z.Marks x.toAxles.queries := inferInstanceAs (Z.Marks ((x.toAxles.query :: x.toAxles.heads) ++ pair :: coordinate))
  have : Z.Marks x.toAxles.keys := inferInstanceAs (Z.Marks (x.toAxles.heads ++ pair :: coordinate))
  have Vq : (entriesOn B E).Valid := Dict.valid _
  have Vk : (entriesOn B F).Valid := Dict.valid _
  have pq : (Readable.bare x.toAxles.queries).Perm (E ++ inOneHead).axes := hq.perm
  have pk : (Readable.bare x.toAxles.keys).Perm (F ++ inOneHead).axes := hk.perm
  have sq : Spells (entriesOn B E) a.cell.ixs (entryGroups B E) := spells_with _ rfl fun _ => id
  have sk : Spells (entriesOn B F) b.cell.ixs (entryGroups B F) := spells_with _ rfl fun _ => id
  have xq : Exactly K (entriesOn B E) (cellVars a.cell) := Usual.exact K _
  have xk : Exactly K (entriesOn B F) (cellVars b.cell) := Usual.exact K _
  have l1 : Z.Marks (laidOn x.m (x.toAxles.queries ++ Menu.coded codeFinest)) := hq.laid'
  have l2 : Z.Marks (laidOn x.m (x.toAxles.keys ++ Menu.coded codeFinest)) := hk.laid'
  have l3 : Z.Marks (laidOn x.m x.toAxles.keys) := hk.laid
  have lf key (G : Dict) : (lineBy B i key G.entries).free ⊆ varsOf (tok B G.entries) := by unfold lineBy; frees []
  have of key : (o key).free ⊆ varsOf (tok B F.entries) := by
    have f := (List.append_subset.1 free).imp (List.subset_append_of_subset_left F.entries) (List.subset_append_of_subset_left F.entries)
    rw [← Free.tok] at f
    exact List.append_subset.2 ⟨List.append_subset.2 ⟨f.2, lf key F⟩, List.append_subset.2 ⟨f.1, by frees []⟩⟩
  have opened key y (k : H y) {w w' : Atom.V} p p' : Zoned Z y (entriesOn B F) (x.notFirst * Tensor.summed.V (input * w) (Menu.coded codeFinest) + x.first * w')
      ((K.sums (o key)).val y.W) := (((known y k).first.2.mono (by inside)).mul (hk.line (x := x) (key := key) (known y k).fit.2.2 (known y k).input p)).add
    (((known y k).first.1.mono (by inside)).mul (hk.entry (x := x) (n := ⟨.weight, i, "first_" ++ key⟩) p'))
  simp only [HeadsBooked', List.forall_mem_cons] at booked
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := booked
  obtain ⟨u, hu, sw⟩ := swap
  unfold Site.project.V
  simp only [hu]
  refine .up (.assoc (.siteWeight (key := "q") Z x b1 fun w1 t1 => .pure_bind ?_))
  refine .up (.one (.siteStore Z x ⟨.cell, i, "q/sum"⟩ (entryGroups B E)) fun qs hqs => ?_)
  refine .up (.assoc (.assoc (.siteWeight (key := "k") Z x b2 fun w2 t2 => .pure_bind ?_)))
  refine .assoc (.siteWeight (key := toString "first_" ++ toString "k") Z x b4 fun w4 t4 => .pure_bind ?_)
  refine .up (.one (.siteStore Z x ⟨.cell, i, "k/sum"⟩ (entryGroups B F)) fun ks hks => ?_)
  refine .up (.one (.siteTable Z x a.cell.table (entryGroups B E) hq.last) fun ta ⟨Ta, _⟩ => ?_)
  refine .up (.one (.siteTable Z x b.cell.table (entryGroups B F) hk.last) fun tb ⟨Tb, _⟩ => ?_)
  rw [bind_at]
  refine (Does.roundedOn (table := a.cell.table) hq (by simp) sw Ta hqs.1 (fun y k => ⟨(known y k).fit.1, (known y k).words.1⟩) tq.1 tq.2 nq).bind ?_
  rintro _ lq ⟨q, cq, rfl, Q⟩
  rw [bind_at]
  refine (Does.roundedOn (table := b.cell.table) hk (by simp) sw Tb hks.1 (fun y k => ⟨(known y k).fit.2.1, (known y k).words.2⟩) tk.1 tk.2 nk).bind ?_
  rintro _ lk ⟨u', ck, rfl, P⟩
  have wa : ta.table.width = shift' := by simp [Ta.width]
  have wb : tb.table.width = shift + 29 := by simp [Tb.width]
  have e2 : Grid.field.V tb "low" = tb.run shift 8 := Tb.field _
  have e3 : Grid.field.V tb "code" = tb.run (shift + 8) 15 := Tb.field _
  have e4 : Grid.field.V tb "excess" = tb.run (shift + 23) (5 + 1) := Tb.field _
  simp only [e2, e3, from_run (show shift + 8 + 15 ≤ tb.table.width by omega)]
  refine .up (.assoc (.assoc (.siteWeight Z x b3 fun w3 t3 => .pure_bind (.assoc (.siteWeight Z x b5 fun w5 t5 => .pure_bind
    (.up ((Does.clampOn (top := shift + 17) (bits := 6) e4 (by omega)).bind fun y lc ⟨C, _, hy⟩ => .up (.one .own fun _ _ =>
    .up (.one (.siteStore Z x ⟨.cell, i, "v"⟩ (entryGroups B F)) fun v hv => .pure ⟨q, u', v, cq, ck, ⟨?_, rfl, Q.shape, P.shape⟩, ?_, ?_⟩)))))))))
  · simp only [List.forall_mem_cons, List.forall_mem_append]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, Q.within, P.within, trivial, trivial, C.inside, trivial, trivial, nofun⟩
  · simp only [List.forall_mem_cons]
    exact ⟨⟨⟨.cell, i, "k"⟩, entryGroups B F, by simp only [List.mem_cons, List.mem_append, P.kept, true_or, or_true]⟩,
      ⟨⟨.cell, i, "v"⟩, entryGroups B F, by simp⟩, nofun⟩
  have ua := spans_kind (Z := Z) _ pq Ta.sized; have ub := spans_kind (Z := Z) _ pk Tb.sized
  have fq y (k : H y) := hq.fit (B := B) (known y k).fit.1; have fk y (k : H y) := hk.fit (B := B) (known y k).fit.2.1
  have fv z (s : SitsOn Z z (entriesOn B F) tb b.cell) {a} (h : Zoned Z z (entriesOn B F) a ((K.sums (o "v")).val z.W)) :
      Zoned Z z (entriesOn B F) (a + 2 ^ 7 - (tb.run shift 8 + 2 ^ 8 * (tb.run (shift + 8) 15 - 2 ^ 14 + 2 ^ 9 * y))) ((K.sums (b.own.zero.getD 1 0)).val z.W) := by
    have := hy Z z _ _ s
    exact Zoned.congr (by lit) fun _ _ _ _ => by simp [b, Ints.keys, tab, Planar.beyond.sums]; ring
  have xv : MaskedIn K (entriesOn B F) (b.own.zero.getD 1 0) := MaskedIn.sub.2 ⟨MaskedIn.add.2 ⟨.of xk (of _), .ofNat⟩, .planar xk (by simp [b, Ints.keys, tab])⟩
  refine ((t1 _ []).append (fun _ => id) (by simp) (.stored Z _ Vq pq (lineBy B i "q" E.entries) hqs ⟨Usual.stored i _ (by decide), lf _ E⟩
      (fun z k => ⟨fq z k.1, (hq.line (known z k.1).fit.2.2 (known z k.1).input k.2).1⟩)
    ((t2 _ []).append (fun _ => id) (by simp) ((t4 _ []).append (fun _ => id) (by simp)
    (.stored Z _ Vk pk (o "k") hks ⟨Usual.stored i _ (by decide), of _⟩ (fun z k => ⟨fk z k.1.1.1.1, (opened "k" z k.1.1.1.1 k.1.2 k.2).1⟩)
    (.know (fun z => H z ∧ NamedOn z _ _ _ qs ∧ NamedOn z _ _ _ ks) (fun _ k => ⟨k.1.1.1.1.1, k.1.1.1.2, k.2⟩)
    (.sited Z _ Vq pq Ta ⟨wa, pos⟩ hq.fresh (fun z k => fq z k.2.1)
    (.sited Z _ Vk pk Tb ⟨wb, by omega⟩ hk.fresh (fun z k => fk z k.1.2.1)
    (Q.tells.append (fun _ k => ⟨⟨k.1.1.2.1, k.1.1.2.2.1⟩, k.1.2.2⟩) (by simp)
    (P.tells.append (fun _ k => ⟨⟨k.1.1.1.2.1, k.1.1.1.2.2.2⟩, k.1.2.2⟩) (by simp)
    ((t3 _ []).append (fun _ => id) (by simp) ((t5 _ []).append (fun _ => id) (by simp)
    (.know (fun z => H z ∧ SitsOn Z z _ tb b.cell) (fun _ k => ⟨k.1.1.1.1.1.1.2.1, k.1.1.1.1.2.2⟩)
    (.entries Vk C ub entry_clamp xk (fun z k => ⟨fk z k.2.1, k.2.2⟩)
    (.ownK Vk _ ⟨.sub rfl, xv.exactly xk (Touches.number (by decide)).left.1.right.2.2⟩ Tb.fair ub
      (fun z k => ⟨fk z k.2.1, (fv z k.2.2 (opened "v" z k.2.1 k.1.1.2 k.1.2)).1⟩)
    (.stored Z _ Vk pk (b.cell.number (shift + 8) 15 - pow2 14) hv ⟨Usual.stored i _ (by decide), Planar.free (c := b.cell) (by simp)⟩ (fun z k => ⟨fk z k.2.1, ?_⟩)
    (.nil fun _ k => ⟨⟨k.1.1.1.1.1.2.1, k.1.1.1.1.2.1, k.2⟩, k.1.1.1.1.1.2.2, k.1.1.1.1.2.2⟩)))))))))
    fun _ => .masked (q := b) (by simp) Vk Tb.fair ub ⟨rfl, wb.symm⟩ sk (List.forall_mem_cons.2 ⟨xk.sub fun _ => id, List.forall_mem_cons.2 ⟨P.masked,
      List.forall_mem_cons.2 ⟨xv, fun z m => MaskedIn.planar xk (entry_clamp z m).planar⟩⟩⟩) fun z k => ⟨fk z k.1.1.2.1, fun n η e m j ow => ?_⟩)
    fun _ => .masked (q := a) (by simp) Vq Ta.fair ua ⟨rfl, wa.symm⟩ sq (List.forall_mem_cons.2 ⟨xq.sub fun _ => id, List.forall_mem_singleton.2 Q.masked⟩)
      fun z k => ⟨fq z k.1.2.1, fun n η e m j ow => ?_⟩))))))).mono (fun _ => id) ?_ (fun z _ => ?_) fun _ => id
  · have := k.2.2
    exact (Zoned.congr (by lit) fun _ _ _ _ => by simp).1
  · have s : SitsOn Z z _ tb b.cell := Spread.on (k.2 _ (.head _)) Tb.fair sk ub.1
    have p := P.pins z ⟨k.1.1.2.1, k.1.1.2.2.2⟩ s (fun v u => k.2 v (by simp [u])) (n (.kept u' ⟨.cell, i, "k"⟩ (entryGroups B F))
      (by simp only [List.mem_cons, List.mem_append, P.kept, true_or, or_true]) _ rfl (.head _)) η e m j (ow _ (by simp [P.whole]) rfl)
    have w {w n g A} (t : ∀ H tabs, Tells H [.weight w] [] (fun _ => True) tabs (NamedOn · n g A w)) (u : (Event.weight w).Given z) : NamedOn z n g A w :=
      (t (fun _ => True) []).2 z ⟨trivial, List.forall_mem_singleton.2 u, List.forall_mem_singleton.2 trivial⟩
    rw [if_pos le] at p
    exact ⟨List.forall_mem_cons.2 ⟨p.1, List.forall_mem_cons.2 ⟨((fv z s (opened "v" z k.1.1.2.1 (w t3 (k.2 _ (by simp))) (w t5 (k.2 _ (by simp))))).1.zero_at m j).1
      (ow (.own tb _) (by simp) rfl), List.forall_mem_map.2 fun r u => ((entry_clamp r u).planar.sums K).symm ▸ C.own s m j (fun v u => ow v (by simp [u])) r u⟩⟩,
      List.forall_mem_singleton.2 (wb ▸ (s.bits_at m j).1 (ow _ (.head _) rfl)), List.forall_mem_singleton.2 p.2⟩
  · have s : SitsOn Z z _ ta a.cell := Spread.on (k.2 _ (.head _)) Ta.fair sq ua.1
    have p := Q.pins z ⟨k.1.2.1, k.1.2.2.1⟩ s (fun v u => k.2 v (by simp [u])) (n (.kept q ⟨.cell, i, "q"⟩ (entryGroups B E))
      (by simp only [List.mem_cons, List.mem_append, Q.kept, true_or, or_true]) _ rfl (.head _)) η e m j (ow _ (by simp [Q.whole]) rfl)
    exact ⟨List.forall_mem_singleton.2 p.1, List.forall_mem_singleton.2 (wa ▸ (s.bits_at m j).1 (ow _ (.head _) rfl)), List.forall_mem_singleton.2 p.2⟩
  · exact List.perm_iff_count.2 fun _ => by simp only [a, b, queriesBy, Ints.keys, tab, cell, List.count_append, List.count_cons, List.count_nil, List.map_cons, List.map_nil, String.reduceAppend]; omega
  · simp only [masked_iff, a, b, queriesBy, Ints.keys, tab, List.forall_mem_cons, if_pos le, Ints.whole, honest, cell, held]
    same_parts
end Readable.Direct
