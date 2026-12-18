-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A family under the names and on the axes of a key (KL.Menu.Parts). -/
import Direct.MenuFamily
import Direct.MenuViewKinds
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct
open KL hiding Parts
open KL.Spec Model
open KL.Menu (Depth Family headOn featuresOn stream)
/-- Tensors seen under other names, but for odd ones. -/
structure Look where
  (name : Nm → Nm) (odd : Nm → Prop) (see : Spec.World → Spec.World)
  same : ∀ W n, ¬odd n → see W n = W (name n)
  small : ∀ W : Spec.World, (∀ n l, 2 * |W n l| < Spec.prime) → ∀ n l, 2 * |see W n l| < Spec.prime
  cells : ∀ n, n.kind = .cell → ¬odd n ∧ (name n).kind = .cell ∧ (name n).layer = n.layer ∧ ∀ m, m.kind = .cell → name m = name n → m = n
  streams : ∀ i, ∀ k ∈ ["stream", "stream/x", "stream/features"], name ⟨.cell, i, k⟩ = ⟨.cell, i, k⟩
def Look.of (P : KL.Menu.Parts) : Look where
  name := P.name
  odd n := P.split n ∧ P.mask ≠ ""
  see := partsView P
  same _ _ h := funext fun _ => if_neg h
  small W h n l := by unfold partsView; (repeat' split) <;> first | exact h .. | decide
  cells := by
    rintro ⟨_, _, _⟩ ⟨⟩; refine ⟨by simp [KL.Menu.Parts.split], rfl, rfl, ?_⟩
    rintro ⟨_, _, _⟩ ⟨⟩ e; simp only [KL.Menu.Parts.name, Nm.mk.injEq] at e ⊢; exact ⟨trivial, e.2.1, KL.Menu.Parts.key_inj e.2.2⟩
  streams i k m := by
    have : KL.Menu.Parts.shared k := by revert k; decide +kernel
    simp [KL.Menu.Parts.name, KL.Menu.Parts.key, this]
def Look.plain : Look := ⟨id, fun _ => False, id, fun _ _ _ => rfl, fun _ => id, fun _ h => ⟨id, h, rfl, fun _ _ => id⟩, fun _ _ _ => rfl⟩
/-- The dealt rows in the place of the embedded ones. -/
def Look.dealt : Look where
  name := KL.Reach.renamed
  odd _ := False
  see W := W ∘ KL.Reach.renamed
  same _ _ _ := rfl
  small _ h _ := h _
  cells n h := by
    refine ⟨id, ?_, ?_, fun _ _ e => Equiv.injective _ e⟩ <;> rw [KL.Reach.renamed, Equiv.swap_apply_def] <;> split_ifs <;> first | rfl | exact h | (subst n; rfl)
  streams i k m := Equiv.swap_apply_of_ne_of_ne (fun e => by cases e; simp at m) fun e => by cases e; simp at m
/-- The masks of parts and groups are bits. -/
def PartBits [Depth] (P : KL.Menu.Parts) (W : Spec.World) : Prop := ∀ i < KL.Menu.layers,
  (∀ j < 4, W (P.parts (i + 1)).name [j] ∈ [0, 1]) ∧ ∀ j < 64, W (P.groups (i + 1)).name [j] ∈ [0, 1]
variable [Setting] [b : Booked] (L : Look)
@[reducible] def Look.both (x : Both) : Both := ⟨x.θ, L.see x.W, x.honest, L.small _ x.small⟩
@[reducible] def Look.booked : Booked where
  has s n g := ¬L.odd n ∧ Booked.has s (L.name n) g
  on s n g A := ¬L.odd n ∧ Booked.on s (L.name n) g A
  worded := Booked.worded
def Look.event : Event → Event | .table t n g => .table t (L.name n) g | .kept a n g => .kept a (L.name n) g | v => v
/-- Each of the tabs has its like among tabs'. -/
def Look.Tabs (H : Known) (tabs tabs' : List Tab) : Prop := ∀ t ∈ tabs, ∃ u ∈ tabs', (u.cell.table = L.name t.cell.table ∧ u.width = t.width ∧
  t.inner.map L.name ⊆ u.inner) ∧ ∀ e, Ok e → ∃ e', Ok e' ∧ vals e' u.cell.ixs = vals e t.cell.ixs ∧ ∀ x, H x → t.own.At (L.see x.W) e → u.own.At x.W e'
variable {L} {H H' R post : Known}
theorem Steps.look {r n l r' n'} (a : Steps r n l r' n') : Steps r n (l.map L.event) r' n' := by
  induction a with
  | nil le => exact .nil le
  | @cons _ _ v _ _ _ _ _ le p _ ih => exact .cons le (by cases v <;> exact p) ih
theorem Does.look {α} {m : RV α} {Q} (h : @Does _ L.booked _ m Q) : Does m fun y l => ∃ l', l = l'.map L.event ∧ Q y l' := fun r n s => by
  refine (h r n fun w i => let ⟨p, q, u, z⟩ := s w i; ⟨p, fun _ g k => q _ g k.2, fun _ g k => u _ g k.2, fun _ g A k => z _ g A k.2⟩).mono
    fun y n' _ ⟨l, a, q⟩ => ⟨_, a.look, l, rfl, q⟩
theorem Look.cell {x : Both} {n : Nm} (c : n.kind = .cell) : (L.both x).W n = x.W (L.name n) := L.same _ _ (L.cells n c).1
theorem Look.kept {v : Event} {x} (c : ∀ n ∈ v.name, n.kind = .cell) : (L.event v).Kept x ↔ v.Kept (L.both x) := by
  cases v <;> first | rfl | simp only [event, Event.Kept, Called, Unlit, L.same _ _ (L.cells _ (c _ rfl)).1]
theorem Look.given {v : Event} {x} (c : ∀ n ∈ v.name, n.kind = .cell) (h : (L.event v).Given x) : @Event.Given _ (L.both x) L.booked v := by
  cases v <;> try exact h
  · simpa only [event, Event.Given, Spread, L.same _ _ (L.cells _ (c _ rfl)).1] using h
  · rintro n g (k | ⟨A, k⟩) <;> simp only [Called, L.same _ _ k.1]; exacts [h _ g (.inl k.2), h _ g (.inr ⟨A, k.2⟩)]
theorem Look.alike (v : Event) : (L.event v).name = v.name.map L.name ∧ (L.event v).owner = v.owner ∧ (v.Laid → (L.event v).Laid) ∧ (v.Good → (L.event v).Good) ∧
    (v.Inside → (L.event v).Inside) ∧ ∀ x η, ((L.event v).At x η ↔ v.At (L.both x) η) ∧ ((L.event v).live η ↔ v.live η) := by
  cases v <;> exact ⟨rfl, rfl, id, id, id, fun _ _ => ⟨.rfl, .rfl⟩⟩
theorem Prescribed.look {l tabs tabs'} {G : Known} (h : Prescribed H' tabs l) (c : ∀ v ∈ l, ∀ n ∈ v.name, n.kind = .cell) (s : ∀ x, H x → G x ∧ H' (L.both x))
    (u : L.Tabs G tabs tabs') : Prescribed H tabs' (l.map L.event) := by
  induction l generalizing H H' with
  | nil => trivial
  | cons v l ih =>
    refine ⟨fun t n g e p => ?_, ih h.2 (fun w m => c w (.tail _ m)) fun x k => ⟨(s x k.1).1, (s x k.1).2, (L.kept (c v (.head _))).1 k.2⟩⟩
    obtain ⟨n, rfl, rfl⟩ : ∃ m, v = .table t m g ∧ n = L.name m := by cases v <;> cases e; exact ⟨_, rfl, rfl⟩
    obtain ⟨q, m, ⟨rfl, w⟩, k⟩ := h.1 t n g rfl p; obtain ⟨q', m', ⟨a, w', sub⟩, k'⟩ := u q m
    refine ⟨q', m', ⟨a, w'.trans w⟩, fun η r live => ?_⟩
    obtain ⟨e, o, same, z⟩ := k η r live; obtain ⟨e', o', same', z'⟩ := k' e o
    refine ⟨e', o', same'.trans same, fun x i kept own => z' x (s x i).1 (z _ (s x i).2 (fun y j n d f => ?_) fun ξ mate on y j d => ?_)⟩
    · exact (L.kept (c y j)).1 (kept _ (List.mem_map_of_mem (f := L.event) j) _ ((L.alike y).1 ▸ Option.mem_map_of_mem _ d) 
        (f.imp (sub <| List.mem_map_of_mem ·) (by cases y <;> exact id)))
    · exact ((L.alike y).2.2.2.2.2 x ξ).1.1 (own ξ mate on _ (List.mem_map_of_mem (f := L.event) j) ((L.alike y).2.1.trans d))
theorem Tells.look {l names tabs tabs'} (h : @Tells _ L.booked H' l names R tabs post) (cells : ∀ n ∈ names, n.kind = .cell)
    (s : ∀ x, H x → H' (L.both x)) (u : L.Tabs H tabs tabs') :
    Tells H (l.map L.event) (names.map L.name) (R <| L.both ·) tabs' (post <| L.both ·) := by
  obtain ⟨⟨named, laid, good, all, one⟩, after'⟩ := h
  have c v (m : v ∈ l) n (k : n ∈ v.name) : n.kind = .cell := cells n (named.subset (List.mem_filterMap.2 ⟨v, m, k⟩))
  have g x (k : ∀ v ∈ l.map L.event, v.Given x) v (m : v ∈ l) := L.given (c v m) (k _ (List.mem_map_of_mem m))
  have after x (k : H.after (l.map L.event) x) : @Known.after _ L.booked H' l (L.both x) :=
    ⟨s x k.1, g x k.2.1, fun v m => (L.kept (c v m)).1 (k.2.2 _ (List.mem_map_of_mem m))⟩
  refine ⟨⟨?_, List.forall_mem_map.2 fun v m => (L.alike v).2.2.1 (laid v m), fun x k => List.forall_mem_map.2 fun v m =>
    (L.alike v).2.2.2.1 (good _ (after x k) v m), fun x a k => ?_, one.look c (fun x k => ⟨k.1, s x k.1, g x k.2⟩) u⟩, fun x k => after' _ (after x k)⟩
  · simpa only [List.filterMap_map, List.map_filterMap, Function.comp_def, (L.alike _).1] using named.map L.name
  · rw [← all _ (s x a) (g x k), List.forall_mem_map]
    exact forall₂_congr fun v m => by simp only [Event.Holds, L.kept (c v m), (L.alike v).2.2.2.2.2 x]

/-- The kinds' rules, further zeros, and the bounds that an honest prover keeps. -/
def Kinds.known (ks : Kinds) (more : Rules) : Known := fun x =>
  (∀ q ∈ ks, Dimmed q.1 x q.2.2) ∧ (∀ z ∈ more.zero, x.Zero z) ∧ (x.honest → ∀ q ∈ more.within, x.Within q)
@[reducible] def shownBy (ks : ℕ → Kinds) (more : ℕ → Rules) (now later : ℕ → Spec.Ex) (names : ℕ → List Nm) (own : ℕ → Atom.V ⊕ Tensor.V → Known) : Shown' :=
  ⟨names, fun i => (ks i).known (more i), fun i => (ks i).tabs, now, later, own⟩
variable [M : Outline] [Depth] {B : Batch} {F : Menu.Family.V} {byte : Axis} {names : ℕ → List Nm} {own : ℕ → Atom.V ⊕ Tensor.V → Known}
def Keyed' (names : ℕ → List Nm) (keys : List String) : Prop :=
  ∀ i ≤ layers, (names i).Nodup ∧ ∀ n ∈ names i, n.kind = .cell ∧ n.layer % 128 = i ∧ n.key ∈ keys
/-- G is G' as L shows it. -/
structure Carried (L : Look) (B : Batch) (H : Known) (G' G : Family) (source := embedded) : Prop where
  rules : ∀ i ≤ layers, ∀ x, H x → ((G.rules B i).Hold x.W ↔ (G'.rules B i).Hold (L.see x.W)) ∧ ((G.promised B i).Hold x.W → (G'.promised B i).Hold (L.see x.W))
  tabs : ∀ i ≤ layers, L.Tabs H (G'.tabs B i) (G.tabs B i)
  caps : ∀ i ≤ layers, ∀ x e, H x → Ok e → (G.nowEx B i).val x.W e = (G'.nowEx B i).val (L.see x.W) e ∧ (G.laterEx B i).val x.W e = (G'.laterEx B i).val (L.see x.W) e
  keys : L.name embedded = source ∧ ∀ n, n.kind = .cell → n.key ∈ G'.keys → (L.name n).key ∈ G.keys
  forms : G.x = G'.x ∧ ∀ x e, H x → Ok e → (G.switch 0 "family").val x.W e = (G'.switch 0 "family").val (L.see x.W) e ∧
    (headOn B G).val x.W e = (headOn B G').val (L.see x.W) e ∧ ∀ i, (featuresOn B i G).val x.W e = (featuresOn B i G').val (L.see x.W) e
theorem Carried.back {G' G} (h : Carried L B H G' (G.to id)) : Carried L B H G' G := by rwa [family_to_id] at h
theorem Forms.to [Seats B] {G s} (h : Forms B F G H byte) (e : G.ownHead = none) : Forms B F (G.to s) H byte :=
  ⟨h.1, h.2, by simpa only [headOn, Family.to, e, Option.map_none, Option.elim_none] using h.3⟩
theorem Look.bits {W i e} : (stream B i).bits (L.see W) e = (stream B i).bits W e := by
  unfold Cell.bits; rw [L.same _ _ (L.cells _ rfl).1]; exact congrArg (fun n k => W n (k :: _)) (L.streams i _ (.head _))
theorem Look.form (f : KL.Menu.Form) (W i e) : (f.on (stream B i)).val (L.see W) e = (f.on (stream B i)).val W e := by
  rw [KL.Menu.Form.on, Ex.val_add, Ex.val_add, Cell.val_form, Cell.val_form, L.bits]; rfl
theorem NamedOn.look {x n k g A y} (h : NamedOn x k g A y) (c : n.kind = .cell) (e : L.name n = k) : NamedOn (L.both x) n g A y :=
  ⟨by simpa only [Called, L.same _ _ (L.cells _ c).1, e] using h.1, h.2, h.3⟩
theorem Plays'.look [Seats B] {G' G k source} (h : @Plays' _ L.booked _ B _ _ F G' k H' byte) (c : Carried L B H G' G source)
    (s : ∀ x, H x → H' (L.both x)) : Forms B F G H byte ∧ ∃ S, Blocks B F S k H source ∧ S.Are B G H := by
  obtain ⟨⟨owner, forms, head⟩, S, ⟨start, block⟩, a⟩ := h
  have sits {Z x t i} (h : SitsOn Z x (onChannels B) t (stream B i)) : SitsOn Z (L.both x) (onChannels B) t (stream B i) := by
    simpa only [SitsOn, L.bits] using h
  have core {y : Menu.Stream.V} {i x} (h : y.Core B i x) : y.Core B i (L.both x) := ⟨by
    simpa only [Spread, Unlit, L.same _ _ (L.cells ⟨.cell, i, "stream"⟩ rfl).1, L.streams i _ (.head _)] using h.1,
    h.2.look rfl (L.streams _ _ (by simp)), h.3.look rfl (L.streams _ _ (by simp))⟩
  let T : Shown' := ⟨fun i => (S.names i).map L.name, fun i x => S.rules i (L.both x), G.tabs B, G.nowEx B, G.laterEx B, fun i y x => S.own i y (L.both x)⟩
  have writes {i K K' into m} (le : i ≤ layers) (h : @Writes _ L.booked _ B _ S k i K' into m) (u : ∀ x, K x → H x ∧ K' (L.both x)) : Writes B T k i K into m := by
    refine (Does.look h).mono ?_
    rintro y _ ⟨l, rfl, ⟨j, o⟩, t⟩
    have t := t.look (H := fun x => K x ∧ into.Core B i x) (tabs' := G.tabs B i) (fun n m => ((a.names i le).2 n m).1) (fun x w => ⟨(u x w.1).2, core w.2⟩) fun q m =>
      (c.tabs i le q (a.tabs i le m)).imp fun _ => .imp_right (.imp_right fun z e ok => (z e ok).imp fun _ => .imp_right (.imp_right fun z x w => z x (u x w.1).1))
    refine ⟨⟨List.forall_mem_map.2 fun v m => (L.alike v).2.2.2.2.1 (j v m), o⟩, t.1, fun x w => (t.2 x w).imp_right fun z g => ?_⟩
    have e := fun e => c.caps i le x e (u x w.1.1).1; rw [← (a.caps i le).1, ← (a.caps i le).2] at e
    exact ⟨fun y => ((z g).1 y).imp_left (Eqs.congr · fun _ _ m _ => congrArg _ (e _ m.ok).1.symm),
      fun y => ((z g).2 y).imp_left (Eqs.congr · fun _ _ m _ => congrArg _ (e _ m.ok).2.symm)⟩
  refine ⟨⟨fun x k => Eqs.congr (owner (L.both x) (s x k)) fun _ e m _ => (c.forms.2 x e k m.ok).1.symm, fun t o => (Does.look (forms t o)).mono ?_,
    fun t o => (Does.look (head t o)).mono ?_⟩, T, ⟨fun y into o z => writes (Nat.zero_le _) (start y into o z) fun x k => ⟨k.1, s x k.1, k.2.look rfl c.keys.1⟩,
      fun i lt old into o o' z => writes lt (block i lt old into o o' z) fun x k => ⟨k.1, s x k.1, core k.2.1, k.2.2⟩⟩, fun i le => ⟨?_, ?_⟩,
    fun i le x k r => (c.rules i le x k).1.2 (a.sound i le _ (s x k) r), fun i le x k r q => a.honest i le _ (s x k) ((c.rules i le x k).1.1 r) ((c.rules i le x k).2 q),
    fun _ _ _ => id, fun _ _ => ⟨rfl, rfl⟩⟩
  · rintro y _ ⟨_, rfl, ⟨rfl, n⟩, z⟩; refine ⟨⟨rfl, n⟩, fun i x k w => (z i (L.both x) (s x k) (sits w)).imp (Eqs.congr (x := x) · fun _ e _ _ => ?_)
      (Eqs.congr · fun _ e m _ => ((c.forms.2 x e k m.ok).2.2 i).symm)⟩
    rw [c.forms.1]; exact L.form ..
  · rintro y _ ⟨_, rfl, ⟨rfl, n⟩, z⟩; exact ⟨⟨rfl, n⟩, fun x k w => Eqs.congr (z (L.both x) (s x k) (sits w)) fun _ e m _ => (c.forms.2 x e k m.ok).2.1.symm⟩
  · exact (a.names i le).1.map_on fun m u n w e => (L.cells n ((a.names i le).2 n w).1).2.2.2 m ((a.names i le).2 m u).1 e
  · exact List.forall_mem_map.2 fun n m => let ⟨u, w, z⟩ := (a.names i le).2 n m; ⟨(L.cells n u).2.1, (L.cells n u).2.2.1 ▸ w, c.keys.2 n u z⟩
theorem Plays'.plain [Seats B] {G' G k} (h : Plays' B F G' k H byte) (c : Carried .plain B H G' G) : Plays' B F G k H byte :=
  have e : Look.plain.booked = b := by cases b; simp [Look.booked, Look.plain, Booked.has, Booked.on, Booked.worded]
  Plays'.look (by rwa [e]) c fun _ => id
theorem Shortens.carried {P σ τ G ms ax} (h : Shortens P σ τ) (r : Resizes (τ ∘ σ)) (deep : layers = KL.Menu.layers) (c : KL.Menu.parted P G B)
    (e : L.name = P.name ∧ L.see = partsView P) (half : ∀ x, H x → Halving P (KL.Menu.has P G) x.W) (li : ReadsTabs G B) :
    Carried L B H (G.to (τ ∘ σ)) ((G.inParts P ms ax).to τ) := by
  obtain ⟨⟨-, words, cells, fixed, -⟩, ⟨-, -, head⟩, each⟩ := of_decide_eq_true c
  rw [← deep] at each
  have on W v l i e : (KL.Menu.formsOn v l (stream B i)).val W e = (KL.Menu.formsOn v l (stream B i)).val (L.see W) e := by
    rw [KL.Menu.formsOn, Ex.val_upTo, Ex.val_upTo]; exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (L.form ..).symm
  have closed {a x e} (k : H x) (c : KL.Menu.closed P G a) (o : Ok e) := h.closed (half x k) r (of_decide_eq_true c) o
  refine ⟨fun i le x k => ?_, fun i le => List.forall_mem_map.2 fun t m => ?_, fun i le x _ k o => ?_, ⟨?_, fun n u m => ?_⟩, rfl, fun x ε k o => ⟨?_, ?_, fun i => ?_⟩⟩
  · rw [e.2]; refine ⟨h.hold (half x k) (each i le).2.1.1, fun z => (h.hold (half x k) (each i le).2.1.2).1 ?_⟩
    change Rules.Hold (Rules.to _ (.all _)) _ at z; rw [Rules.to_all] at z; exact z.of_all (.head _)
  · obtain ⟨⟨whole, cell⟩, fit⟩ := (each i le).2.2.2 t m; obtain ⟨y, g, z⟩ := li i (deep ▸ le) t m
    have z := (of_decide_eq_true (of_decide_eq_true (List.all_eq_true.1 (of_decide_eq_true (each i le).2.1.1).2 _
      (List.mem_append_left _ (List.mem_map_of_mem z)))).1).1
    refine ⟨_, List.mem_map_of_mem (List.mem_map_of_mem m), by rw [e.1]; exact ⟨rfl, rfl, fun _ => id⟩, fun ε o => ?_⟩
    obtain ⟨ε', o', flat⟩ := Flatly.lower (P := P) o
    exact ⟨ε', o', (List.cons.inj (h.indices flat (by simp [KL.Menu.Parts.split, cell _ (.head _)]) z)).2, fun x k => e.2 ▸
      (h.at' (half x k) whole (fun a m => ⟨i, fit _ (List.mem_append_left _ (List.mem_map_of_mem m))⟩) flat).2⟩
  · rw [e.2]; exact ⟨closed k (each i le).2.2.1.1 o, closed k (each i le).2.2.1.2 o⟩
  · rw [e.1]; exact congrArg (Nm.mk _ _) (of_decide_eq_true (cells "embedded" (by simp))).1
  · rw [e.1, KL.Menu.Parts.name, u]; exact List.mem_map_of_mem m
  · have := of_decide_eq_true (words (G.key "family") (by simp))
    rw [e.2]; exact ((if_neg (this.2.2 ·.1)).trans (congrArg (x.W ⟨_, _, ·⟩ _) this.1)).symm
  · unfold headOn; dsimp only [Family.to, Family.inParts]
    cases z : G.ownHead with
    | none => exact on ..
    | some y => rw [e.2]; exact congrArg (_ * ·) (closed k (head y z) o)
  · unfold featuresOn; dsimp only [Family.to, Family.inParts]
    cases z : G.fixed with
    | none => exact on ..
    | some y =>
      have : L.see x.W ⟨.weight, 0, y.1⟩ = x.W ⟨.weight, 0, P.key .weight y.1⟩ := e.2 ▸ funext fun _ => if_neg ((fixed y z).2 ·.1)
      simp [← on, this]
/-- A family whose rules go by kinds. -/
theorem Shown'.Are.kinds {G : Family} {ks more now later} (k : Keyed' names G.keys) (c : ∀ i, ByKinds G B i (ks i) (more i) (now i) (later i)) :
    (shownBy ks more now later names own).Are B G H := by
  have zero {l} {x : Both} : Rules.Hold {zero := l} x.W ↔ ∀ z ∈ l, x.Zero z := by simp [x.hold_iff]
  refine ⟨k, fun i _ x _ r => ?_, fun i _ x _ r p => ?_, fun i _ => (c i).tabs ▸ fun _ => id, fun i _ => (c i).caps⟩
  · simp only [(c i).rules, Kinds.rules, hold_all, List.forall_mem_map, List.forall_mem_cons, zero, List.forall_mem_flatMap]
    exact fun q m => ⟨(r.1 q m).1, fun t j => (r.1 q m).2 _ ((c i).bits q m t j), nofun⟩
  · have := (c i).promised; have u := x.hold_iff _ |>.1 r; have w := x.hold_iff _ |>.1 p
    refine ⟨fun q m => ⟨?_, fun y j => ?_⟩, fun z m => w.1 z (this.2.1 m), fun _ z m => w.2.2 z (this.2.2 m)⟩
    · exact (((c i).rules ▸ r :).of_all (List.mem_map_of_mem m)).of_all (.head _)
    obtain ⟨⟨⟨n, _⟩, _⟩, a, o⟩ := this.1 q m y j
    have d : Both.Dim q.1 x _ := fun z i => (List.mem_append.1 (o i)).elim (u.1 z) (w.1 z)
    obtain rfl | ⟨l, k, rfl, rfl, lt, z⟩ := a; exacts [d, d.fixed (Nat.le_of_lt_succ lt) (by decide) fun i => z _ i rfl]
theorem placing_less (G : Family) (K : KL.Menu.Parts) (c) : (G.placing { K with cells := c }).less = K.less := rfl
attribute [local instance] Depth.reach
variable (deep : layers = KL.Menu.layers)
include deep
theorem plays_split [Seats B] {P : KL.Menu.Parts} {G σ ms ax ks more later k} (c : KL.Menu.parted P G B) (h : P.ok → Shortens P σ id) (r : Resizes σ) (li : ReadsTabs G B)
    (z : P.mask ≠ "" ∧ ¬KL.Menu.has P G 0) (u : ∀ i, ByKinds (G.to σ) B i (ks i) (more i) 0 (later i)) : let _ := (Look.of P).booked
    (∀ x, H x → PartBits P x.W ∧ H' ((Look.of P).both x)) → Forms B F (G.to σ) H' byte → Keyed' names G.keys →
    Blocks B F (shownBy ks more (fun _ => 0) later names own) k H' embedded → @Plays' _ b _ B _ _ F (G.inParts P ms ax) k H byte := fun s f n p => by
  refine Plays'.look ⟨f, _, p, .kinds n u⟩ (.back <| (h (of_decide_eq_true c).1.1).carried r deep c ⟨rfl, rfl⟩ (fun x a i o => ⟨z.1, ?_⟩) li) fun x a => (s x a).2
  cases i; exacts [(z.2 o).elim, (s x a).1 _ (of_decide_eq_true o).1]
theorem plays_twice [Seats B] {P Q : KL.Menu.Parts} {G σ ms ax ks more now} (c : KL.Menu.parted P G B ∧ KL.Menu.parted Q (G.inParts P ms ax) B)
    (h : (P.ok → Shortens P σ pickCut) ∧ (Q.ok → Shortens Q pickCut id)) (r : Resizes σ) (li : ReadsTabs G B) (z : ∀ X ∈ [P, Q], X.own = false ∧ X.mask = "")
    (no : ∀ i, ¬KL.Menu.has P G i ∧ ¬KL.Menu.has Q (G.inParts P ms ax) i) (u : ∀ i, ByKinds (G.to (pickCut ∘ σ)) B i (ks i) (more i) (now i) 0)
    (f : Forms B F (G.to (pickCut ∘ σ)) H byte) (n : Keyed' names G.keys) (p : Blocks B F (shownBy ks more now (fun _ => 0) names own) 1 H embedded) :
    Plays' B F ((G.inParts P ms ax).inParts Q [] []) 1 H byte :=
  have e X (m : X ∈ [P, Q]) : Look.plain.name = X.name ∧ Look.plain.see = partsView X :=
    have : X.name = id := funext fun _ => by simp [KL.Menu.Parts.name, KL.Menu.Parts.key, z X m]
    ⟨this.symm, funext₃ fun _ _ _ => by simp [partsView, this, z X m, Look.plain]⟩
  (Plays'.plain ⟨f, _, p, .kinds n u⟩ ((h.1 (of_decide_eq_true c.1).1.1).carried (r.comp resizes_pick) deep c.1 (e _ (by simp)) (fun _ _ i o => ((no i).1 o).elim) li)).plain
    (.back <| (h.2 (of_decide_eq_true c.2).1.1).carried resizes_pick deep c.2 (e _ (by simp)) (fun _ _ i o => ((no i).2 o).elim) (li.inParts c.1))
section
variable [Seats B] {D : Llama.Dial} (c : KL.Menu.checked D B) (p : Depth.parted)
include c p
theorem plays_ints : let P := KL.Menu.intsParts D; let _ := (Look.of P).booked
    (∀ x, H x → PartBits P x.W ∧ H' ((Look.of P).both x)) → Forms B F Sized.family H' byte → Keyed' names Sized.layerKeys →
    Blocks B F (shownBy (IntsCut.kinds B ·) (IntsCut.promised B) (fun _ => 0) (Sized.spilled B) names own) 0 H' embedded →
    @Plays' _ b _ B _ _ F (KL.Menu.ints D) 0 H byte := fun s f => have c := of_decide_eq_true c
  plays_split deep (c.2.2.2.2.2.2.2.1 p).1 (shortens_ints · rfl) resizes_ints (.kinds fun _ => ⟨rfl, rfl⟩) ⟨of_decide_eq_true (by kernel_eq), has_not (by kernel_eq)⟩
    (fun _ => ints_kinds c.1) s (Forms.to (b := _) f rfl)
theorem plays_super : Forms B F Super.Hybrid.family H byte → Keyed' names Super.Hybrid.keys →
    Blocks B F (shownBy (fun i => SuperCut.kinds (SuperCut.under i) (SuperCut.near B i)) (SuperCut.promised <| SuperCut.near B ·)
      (SuperCut.now B) (fun _ => 0) names own) 1 H embedded → Plays' B F KL.Menu.super 1 H byte := fun f =>
  plays_twice deep ((of_decide_eq_true c).2.2.2.2.2.2.2.1 p).2 ⟨(shortens_near · rfl rfl), (shortens_pick · rfl rfl)⟩ resizes_near (.parts (fun _ => rfl) fun _ => rfl)
    (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩) (fun i => by cases i <;> constructor <;> exact has_not (by kernel_eq))
    (fun _ => super_kinds) (f.to rfl)
theorem plays_wide (wide : Depth.broad) : let P := KL.Menu.broadParts; let _ := (Look.of P).booked
    (∀ x, H x → PartBits P x.W ∧ H' ((Look.of P).both x)) → Forms B F Broad.family H' byte → Keyed' names Broad.layerKeys →
    Blocks B F (shownBy (Broad.kinds B) (widePromised B) (fun _ => 0) (Broad.spilled B) names own) 2 H' embedded →
    @Plays' _ b _ B _ _ F KL.Menu.broad 2 H byte := fun s f =>
  plays_split deep ((of_decide_eq_true c).2.2.2.2.2.2.2.2 wide).1 (⟨·, fun _ _ => rfl, nofun, Function.injective_id, rfl, rfl, rfl⟩)
    ⟨Function.injective_id, fun _ => rfl, fun _ => rfl⟩ (.kinds fun _ => ⟨rfl, rfl⟩) ⟨of_decide_eq_true (by kernel_eq), has_not (by kernel_eq)⟩
    (fun _ => family_to_id.symm ▸ wide_kinds) s (family_to_id.symm ▸ f)
end
open KL.Reach
variable [Seats room] [Deal] {C : Ints.Cells} (c : KL.Reach.checked C)
include c
theorem plays_farInts : let P := KL.Reach.intsParts C; let _ := (Look.of P).booked
    (∀ x, H x → PartBits P x.W ∧ H' ((Look.of P).both x)) → Forms room F (Int.family C) H' byte → Keyed' names Int.layerKeys →
    Blocks room F (shownBy (IntsCut.farKinds · C) (IntsCut.promised room) (fun _ => 0) (Sized.spilled room) names own) 0 H' embedded →
    @Plays' _ b _ room _ _ F (KL.Reach.ints C) 0 H byte := fun s f =>
  plays_split deep (of_decide_eq_true c).2.2.1.1 (shortens_ints · rfl) resizes_ints (.kinds fun _ => ⟨rfl, rfl⟩) ⟨of_decide_eq_true (by kernel_eq), has_not (by kernel_eq)⟩
    (fun _ => far_kinds) s (Forms.to (b := _) f rfl)
theorem plays_farSuper : Forms room F Super.Hybrid.Far.family H byte → Keyed' names Super.Hybrid.Far.keys →
    Blocks room F (shownBy (fun i => SuperCut.kinds (SuperCut.upon i) (SuperCut.far i)) (SuperCut.promised <| SuperCut.far ·)
      (SuperCut.now room) (fun _ => 0) names own) 1 H embedded → Plays' room F KL.Reach.super 1 H byte := fun f =>
  plays_twice deep (of_decide_eq_true c).2.2.1.2 ⟨(shortens_far · rfl rfl), (shortens_pick · rfl (placing_less ..))⟩ resizes_far (.parts (fun _ => rfl) fun _ => rfl)
    (List.forall_mem_cons.2 ⟨⟨rfl, rfl⟩, List.forall_mem_singleton.2 ⟨rfl, rfl⟩⟩) (fun i => by cases i <;> constructor <;> exact has_not (by kernel_eq))
    (fun _ => farSuper_kinds (of_decide_eq_true c).1.1) (f.to rfl)
end Readable.Direct
