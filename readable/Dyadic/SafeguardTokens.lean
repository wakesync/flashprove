-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tokens as one-hot digits, their lines, and the safeguard's numbers. -/
import Dyadic.SafeguardLay
import Dyadic.Declares
noncomputable section
namespace Readable.Direct.Dy
open KL KL.Spec Readable.Model Model Function
open Finset hiding card
open Ends.Model (cell power)
variable [Setting] [Booked] [M : Bfloat] {E : Ends.Model} [X : Fit E] {D : Dict} {ixs : List Spec.Ix} {gs : List Axes} {name : String}
  {K : ℕ × ℕ × ℕ} {V U : Axes} (k0 k1 k2 k3 : String)
theorem sized_atom {w : Atom.V} (h : (w : Tensor.V).Good) : Atom.sized.V w = w.axes := (good_atom.1 h).1.sized
theorem Cut.axes (c : Cut K V) : (digitDict K V).axes = V := by
  have := c.length; obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ := V <;> first | rfl | simp at this
theorem Cut.listed (c : Cut K V) (p : E.Cuts K) {l} [n : Names V l] : Listed (digitDict K V) [54, 55, 56, 57] l :=
  ⟨.refl _, c.axes.symm ▸ n, by
    have := p.2; simp only [digitDict, List.forall_mem_cons, c.part, c.block, c.entry, c.lane]; simp [Model.lane, axis]; omega⟩
instance : Names ownedLines ["v_owner", "v_block", "v_piece", "v_entry", "v_lane"] := by
  simp only [ownedLines, embeddingLines, cutLines, List.tail]; infer_instance
instance : Cut E.byCard ownedLines := let c := X.byCard; ⟨rfl, c.part, c.block, c.entry, c.lane⟩
instance : Listed (digitDict E.byCard ownedLines) [54, 55, 56, 57] ["v_owner", "v_block", "v_piece", "v_entry", "v_lane"] :=
  Cut.listed inferInstance X.cuts.1
/-- The one-hot of a token, as lines reads it on the axes U. -/
def Hot (E : Ends.Model) [Fit E] (K : ℕ × ℕ × ℕ) (U : Axes) (hot : Tensor.V) (x : Both) : Prop :=
  let z := E.digitOn k0 (Ends.Model.part K) * E.digitOn k1 (Ends.Model.block K) * E.digitOn k2 (Ends.Model.entry K) * E.digitOn k3 Ends.Model.lane
  Is x (digitDict K U ++ rowDict E) (Tensor.rename.V hot (embeddingLines.take 1) ((U.take 1).filter (·.isCard))) (z.val x.W) ∧
    Is x (digitDict K embeddingLines ++ rowDict E) hot (z.val x.W)
/-- The cut by cards on the embedding's lines, or the head's. -/
inductive LinedUp (E : Ends.Model) : ℕ × ℕ × ℕ → Axes → Axes → Prop
  | embedding : LinedUp E E.byCard embeddingLines ownedLines
  | head : Cut E.cut embeddingLines → LinedUp E E.cut embeddingLines embeddingLines
theorem LinedUp.cut (h : LinedUp E K V U) : Cut K V ∧ Cut K U ∧ E.Cuts K := by
  cases h with
  | embedding => exact ⟨inferInstance, inferInstance, X.cuts.1⟩
  | head c => exact ⟨c, c, X.cuts.2⟩
theorem LinedUp.valid (h : LinedUp E K V U) : Dict.Valid (digitDict K V ++ rowDict E) := by
  obtain ⟨c, -, p⟩ := h.cut; cases h <;> (have := c.listed p; exact Dict.valid _)
theorem map_newName {a b : Axis} {A : Axes} (h : a ∉ A) : A.map (newName [a] [b]) = A :=
  (List.map_congr_left fun v m => by simp [newName, List.lookup, show (v == a) = false by simpa using fun e : v = a => h (e ▸ m)]).trans A.map_id
theorem LinedUp.hot (h : LinedUp E K V U) {x hot f} (p : Is x (digitDict K V ++ rowDict E) hot f) :
    Is x (digitDict K U ++ rowDict E) (Tensor.rename.V hot (embeddingLines.take 1) ((U.take 1).filter (·.isCard))) f := by
  have v := h.valid
  cases h with
  | head c => exact p.rename (Names.of_sub (List.take_sublist ..)).bare (B := []) nofun nofun fun y m => by
                rwa [show newName _ [] = id from funext fun _ => by simp [newName], List.map_id]
  | embedding =>
    refine p.rename (A := [axis "v_part" M.cards]) (B := [cardAxis "v_owner"]) Names.bare Names.bare (by simp; rfl) fun y m => ?_
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_cons.2 (.inl (by simp [newName, embeddingLines, cutLines, ownedLines]))
    · rw [map_newName fun u => (List.nodup_cons.1 v.nodup).1 (List.mem_flatMap.2 ⟨y, m, u⟩)]; exact List.mem_cons_of_mem _ m
theorem LinedUp.both (h : LinedUp E K V U) {x hot f} (p : Is x (digitDict K V ++ rowDict E) hot f) :
    Is x (digitDict K U ++ rowDict E) (Tensor.rename.V hot (embeddingLines.take 1) ((U.take 1).filter (·.isCard))) f ∧
      Is x (digitDict K embeddingLines ++ rowDict E) hot f := ⟨h.hot p, by cases h <;> exact p⟩
theorem Is.counted {x v A a f} {c : Atom.V} (m : v ∈ Ends.Model.state :: Ends.Model.digits E.byCard ++ Ends.Model.digits E.cut) (d : Dated E.data x.W)
    (V : Dict.Valid ((v, A) :: D)) (s : Shows c A fun η => index A η) (h : Is x ((v, A) :: D) a (Spec.Ex.val x.W f)) :
    Is x D (Tensor.summed.V (c * a) A) ((Ends.Model.counting v f).val x.W) :=
  (((Is.shows s (g := fun e => e v) fun η e u => by simp [u.get List.mem_cons_self]).mul h).sum v V).congr fun _ e _ =>
    sum_congr rfl fun i hi => by
      obtain ⟨_, d, s⟩ := d; simp [s ⟨.data, v.top, "ends/range"⟩ nofun nofun, Ends.Model.range_at d m (Nat.le_of_lt_succ (mem_range.1 hi))]
theorem Proves.digit (key) {v A} {n : ℕ} (m : v ∈ Ends.Model.state :: Ends.Model.digits E.byCard ++ Ends.Model.digits E.cut)
    (V : Dict.Valid ((v, A) :: rowDict E)) : Proves (fun x => Dated E.data x.W) (marks.V name A [] >>= fun t => let hot := Grid.field.V t "on"
      StateT.lift (Direct.V.require (decide (1 < Readable.volume A))) >>= fun _ => let a := Tensor.summed.V hot A - 1
      rule.V a (Tensor.sized.V a true) [] >>= fun _ => StateT.lift (counting.V A) >>= fun c =>
      Pure.pure ((n : Tensor.V) * Tensor.summed.V (c * hot) A, hot)) (fun _ => True) [cell key] (fun x => (E.digitRules key v).Hold x.W)
      fun y x => Is x (rowDict E) y.1 (fun e => n * (Ends.Model.counting v (E.digitOn key v)).val x.W e) ∧
        Is x ((v, A) :: rowDict E) y.2 ((E.digitOn key v).val x.W) := by
  have b := V.proper
  have few : Readable.volume A ≤ 2 ^ 126 := by
    obtain ⟨-, a, b, c, d, e⟩ := X.cuts.1; rw [X.cut] at m; generalize E.byCard = K at *
    have := Nat.le_mul_of_pos_right K.1 b; have := Nat.le_mul_of_pos_left K.2.1 a
    have := Nat.le_mul_of_pos_right (K.1 * K.2.1) c; have := Nat.le_mul_of_pos_left K.2.2 (Nat.mul_pos a b)
    rw [V.size _ (.head _)]; simp at m; rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  by_cases z : v.top = 0
  · exact Does.bind (Proves.marks key (D := [(v, A)]) V (.one (.head _) .nil) (by simpa using Covers.all (gs := [A]) (by simpa using b.1)) b.2.1)
      fun _ _ _ => .require fun h => by simp [V.size _ List.mem_cons_self, z] at h
  simp only [Ends.Model.digitRules, Ends.Model.digitOn, z, if_false]
  refine .mono (.bind (.marks key (D := [(v, A)]) V (.one (.head _) .nil) (by simpa using Covers.all (gs := [A]) (by simpa using b.1)) b.2.1)
    (fun _ _ => trivial) fun t _ => .made .require fun _ _ => .rule V.tail (.sum v ((E.rowCell key 40 [.on [v]]).plane 0) - 1)
      (fun x h => ((h.2.sum v V).sub .ofNat).congr fun _ _ _ => by simp) <| .made (makes_counting b.2.1 few) fun c s => .pure trivial fun x h =>
        ⟨Is.natCast.mul (h.2.counted m h.1 V s), h.2⟩) .rfl fun x _ => by simp [x.hold_iff, and_comm]
theorem Proves.oneHot (h : LinedUp E K V U) : Proves (fun x => Dated E.data x.W) (oneHot.V name V) (fun _ => True)
    [cell k0, cell k1, cell k2, cell k3] (fun x => (E.hotRules K k0 k1 k2 k3).Hold x.W)
      fun y x => Is x (rowDict E) y.1 ((E.spelled K k0 k1 k2 k3).val x.W) ∧ Hot k0 k1 k2 k3 E K U y.2 x := by
  obtain ⟨c, -, p⟩ := h.cut; have v := h.valid
  have m (w) (u : w ∈ Ends.Model.digits K) : w ∈ Ends.Model.state :: Ends.Model.digits E.byCard ++ Ends.Model.digits E.cut := by
    rcases p.1 with rfl | rfl <;> simp only [List.mem_cons (b := Ends.Model.state), List.mem_append, u, true_or, or_true]
  have s {q} (u : q ∈ digitDict K V) : (q :: rowDict E).Sublist (digitDict K V ++ rowDict E) := (List.singleton_sublist.2 u).append_right _
  unfold oneHot.V; rw [mapIdxM_eq]; simp only [List.zipIdx, List.mapM_cons, List.mapM_nil]
  refine .mono (.assoc <| .bind (.digit k0 (m _ (by simp)) (v.sub (s (.head _)))) (fun _ => id) fun a _ => .assoc <| .assoc <|
    .bind (.digit k1 (m _ (by simp)) (v.sub (s (.tail _ (.head _))))) (fun _ => And.left) fun b _ => .assoc <| .assoc <|
    .bind (.digit k2 (m _ (by simp)) (v.sub (s (.tail _ (.tail _ (.head _)))))) (fun _ h => h.1.1) fun d _ => .assoc <| .assoc <|
    .bind (.digit k3 (m _ (by simp)) (v.sub (s (.tail _ (.tail _ (.tail _ (.head _))))))) (fun _ h => h.1.1.1) fun f _ =>
    Proves.pure (y := (0 + a.1 + b.1 + d.1 + f.1, 1 * a.2 * b.2 * d.2 * f.2)) trivial ?_) .rfl fun x _ => by simp [Ends.Model.hotRules, hold_all]
  rintro x ⟨⟨⟨⟨-, a, a'⟩, b, b'⟩, d, d'⟩, f, f'⟩
  refine ⟨((((Is.ofNat.add a).add b).add d).add f).congr fun _ e _ => ?_, h.both (((((Is.ofNat.mul (a'.mono (s (.head _)).subset)).mul
    (b'.mono (s (by simp [digitDict])).subset)).mul (d'.mono (s (by simp [digitDict])).subset)).mul (f'.mono (s (by simp [digitDict])).subset)).congr
      fun _ _ _ => by simp)⟩
  have := c.length; have := c.block; have := c.entry; have := c.lane
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ := V <;> simp_all [Ends.Model.spelled, Model.lane, axis, ← mul_assoc]
theorem Does.oneHot (h : LinedUp E K V U) : Does (oneHot.V name V) fun y l => Clamps l [] ∧
    Tells (fun x => Dated E.data x.W) l [cell k0, cell k1, cell k2, cell k3] (fun x => (E.hotRules K k0 k1 k2 k3).Hold x.W) []
      fun x => Is x (rowDict E) y.1 ((E.spelled K k0 k1 k2 k3).val x.W) ∧ Hot k0 k1 k2 k3 E K U y.2 x :=
  Does.mono (Proves.oneHot k0 k1 k2 k3 h) fun _ _ => And.right
theorem Hot.plain {hot x} (h : Hot k0 k1 k2 k3 E K U hot x) : Is x (digitDict K embeddingLines ++ rowDict E) hot
    ((E.digitOn k0 (Ends.Model.part K) * E.digitOn k1 (Ends.Model.block K) * E.digitOn k2 (Ends.Model.entry K) * E.digitOn k3 Ends.Model.lane).val x.W) := h.2
theorem Both.Nil.zero {x : Both} {z : Spec.Ex} (h : x.Nil z) : x.Zero z := fun e o => by
  rw [show z.val x.W e = 0 by simpa using h e o]; exact dvd_zero _
theorem Does.lines (h : LinedUp E K V U) (n m : Nm) {hot} {w : Atom.V} (G : (w : Tensor.V).Good) (axes : w.axes = (U :: gs).flatten)
    (valid : Dict.Valid (digitDict K U ++ (D ++ rowDict E))) (s : Spells D ixs gs)
    (key : n.key ∈ ["noise#stored", "safeguard/steps"] := by simp) : Proves (fun x => Hot k0 k1 k2 k3 E K U hot x ∧ Named x m (U :: gs) w) (lines.V name hot w) (·.axes = tokens ++ gs.flatten) [n]
      (fun x => let z := E.stored n ixs - E.picking K k0 k1 k2 k3 fun v => .leaf m (v :: ixs); x.Zero z ∧ x.Nil z) fun y => (Named · n (rowGroups E ++ gs) y) := by
  obtain ⟨-, c, -⟩ := h.cut; have l := c.length
  have b : Proper w.axes := G.axes
  unfold lines.V
  rw [sized_atom G, axes, List.flatten_cons, List.take_left' l, List.drop_left' l, List.take_append_of_le_length (by omega)]
  rw [axes, List.flatten_cons] at b
  refine Does.mono (.store n (rowGroups E ++ gs) (bare_row (E := E) .rfl fun a u => b.2.1 a (List.mem_append_right _ u))) ?_
  rintro y _ ⟨rfl, ⟨a, p⟩, q⟩
  refine ⟨a, rfl, .mono (.kept (valid.sub (List.sublist_append_right ..)) (spells_row s)
    (a ▸ covers_row p.1 .rfl (.all (List.nodup_append.1 b.1).2.1)) _ (fun x u => ?_) (.nil fun _ => And.right) key) (fun _ => id) .rfl
    (fun _ _ => (and_iff_left trivial).trans (and_iff_right_of_imp Both.Nil.zero).symm) fun _ => id⟩
  refine (Is.of_has (.sums (digitDict K U) ((Is.mono u.1.1 (by intro; simp; tauto)).mul (u.2.is (.run (digitDict K U) (List.subset_append_left ..) rfl
    c.axes.symm (s.mono (by intro; simp; tauto))))) valid (c.axes.symm ▸ .rfl)) q).congr fun _ _ _ => (val_sums (x := _ * _)).symm
/-- The lines of weights in bf16. -/
theorem Yields.lines (h : LinedUp E K V U) (n m : Nm) {hot} {w : Atom.V} (G : (w : Tensor.V).Good) (axes : w.axes = (U :: gs).flatten)
    (valid : Dict.Valid (digitDict K U ++ (D ++ rowDict E))) (s : Spells D ixs gs) (long : n.kind = .long := by rfl) :
    Yields (fun x => Hot k0 k1 k2 k3 E K U hot x ∧ Titled x m (U :: gs) 133 w) (StateT.lift (lines.V name hot w))
      (·.axes = tokens ++ gs.flatten) [n] (·.Nil ⟨E.stored n ixs - E.picking K k0 k1 k2 k3 fun v => .leaf m (v :: ixs), 133⟩)
      fun y => (Titled · n (rowGroups E ++ gs) 133 y) := by
  obtain ⟨-, c, -⟩ := h.cut; have l := c.length
  have b : Proper w.axes := G.axes
  unfold lines.V
  rw [sized_atom G, axes, List.flatten_cons, List.take_left' l, List.drop_left' l, List.take_append_of_le_length (by omega)]
  rw [axes, List.flatten_cons] at b
  refine .last (.stored (bare_row (E := E) .rfl fun a u => b.2.1 a (List.mem_append_right _ u)) fun y a p q => .mono
    (.title (valid.sub (List.sublist_append_right ..)) (spells_row s) (covers_row p.1 .rfl (.all (List.nodup_append.1 b.1).2.1)) p (fun _ m => a ▸ m)
      ⟨E.picking K k0 k1 k2 k3 fun v => .leaf m (v :: ixs), 133⟩ (fun x u => ?_) (fun _ _ _ _ => grid_of_point le_rfl ..)
      (.pure a fun _ => And.right) long) .rfl fun x _ => (and_iff_left trivial).trans (forall₂_congr fun e _ => ?_))
  · exact (Equals.of_has (.sums (digitDict K U) (z := .whole _ * .leaf m _ 133) ((((Is.mono u.1.1 (by intro; simp; tauto)).equals.mul
      (u.2.equals (.run (digitDict K U) (List.subset_append_left ..) rfl c.axes.symm (s.mono (by intro; simp; tauto)))))).congr
      fun _ _ _ => by rw [Dy.val_mul, Dy.val_whole]; rfl) valid (c.axes.symm ▸ .rfl)) q).congr fun _ e _ => congrArg (Dy.val _ e) rfl
  · rw [Dy.val_sub]; simp [Dy.val, Dy.leaf, sub_div]

variable [G : Guarded] [Mannered]
theorem Named.words {x w} (h : Named x ⟨.guard, 0, "safeguard/words"⟩ [guardLines, probe :: channels] w) {i} (le : i ≤ layers + 1) :
    Is x [(E.which, [probe]), (E.channel, channels)] (Tensor.fix.V w guardLines i)
      ((Ends.Model.words (.num i) (.on [E.which, E.channel])).val x.W) :=
  ((h.is (.one List.mem_cons_self (.two (A := [probe]) (v := E.which) (w := E.channel) (by simp) (by simp) .nil))).fix E.line (Dict.valid _)
    (by simp [X.probes]; omega)).congr fun _ _ _ => by simp
instance : Stands (Ends.Model.limb 5) [axis "limb" 5] 53 := ⟨rfl, rfl⟩
theorem Proves.committedNumbers {ax : Axis} (v : Var) {first}
    (V : Dict.Valid [(Ends.Model.limb 5, [axis "limb" 5]), (E.channel, channels), (v, [ax])]) :
    Proves (fun _ => True) (committedNumbers.V ax first) (fun _ => True) [] (fun _ => True) fun y x =>
      ∃ g, Is x [(v, [ax])] y g ∧ ∀ e, Ok e → 5 * (first + e v + 1) ≤ E.channels → g e = (E.figureEx (first + e v)).val x.W e := by
  have b := V.bare; have size : ax.size = v.top + 1 := by simpa using V.size (v, [ax]) (by simp)
  have ne : v ≠ Ends.Model.limb 5 ∧ v ≠ E.channel := by have := V.vars; simp only [List.map, List.nodup_cons, List.mem_cons] at this; tauto
  refine .weight G.words fun w _ _ => .made (makes_mapOf (fun a m => b a (by simp [Dict.axes] at m ⊢; tauto)) (by simp [axis, mul_comm]))
    fun pick s => .made (makes_numbers Names.bare (by simp) (by decide)) fun y t => .pure trivial fun x h => ⟨_, Is.sums [_, _]
      (((Is.shows t (g := fun e => 2 ^ (16 * e (Ends.Model.limb 5))) fun η e m => ?_).mul
        (Is.shows s (g := fun e => if e E.channel = 5 * (first + e v) + e (Ends.Model.limb 5) then 1 else 0) fun η e m => ?_)).mul
        (((h.2.words (E := E) le_rfl).fix E.which (Dict.valid _) (Nat.zero_le _)).mono (by simp))) V (by simp [Dict.axes]), fun e o le => ?_⟩
  · have := m.ok (Ends.Model.limb 5); rw [← m.get List.mem_cons_self]; simp [show e (Ends.Model.limb 5) < 5 by simp at this; omega]
  · have a := m.ok (Ends.Model.limb 5); have c := m.ok v
    have p := m.get (v := Ends.Model.limb 5) List.mem_cons_self; have q := m.get (v := v) (A := [ax]) (by simp)
    rw [← m.get (v := E.channel) (by simp), show index [ax, axis "limb" 5] η = 5 * e v + e (Ends.Model.limb 5) by simp [index, p, q, axis]]
    simp [show 5 * e v + e (Ends.Model.limb 5) < 5 * ax.size by simp at a; omega, mul_add, add_assoc]
  · simp only [List.map, summed, Ends.Model.figureEx, Ex.val_total, List.map_map, sum_map_range]
    refine sum_congr rfl fun i hi => ?_
    simp at hi
    simp [ne.1, ne.2, X.probes, X.spare, show 5 * (first + e v) + i ≤ E.channels - 1 by omega, Nat.lt_succ_iff]
end Readable.Direct.Dy
