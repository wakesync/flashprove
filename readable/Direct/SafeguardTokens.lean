-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Tokens as one-hot digits, their lines, and the safeguard's numbers. -/
import Direct.SafeguardLay
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Function
open Finset hiding card
open Ends.Model (cell power)
variable [Setting] [Booked] [M : Outline] [Lined] {E : Ends.Model} [X : EndsFit E] {D : Dict} {ixs : List Spec.Ix} {gs : List Axes} {name :
    String}
  {K : ℕ × ℕ × ℕ} {V U : Axes} (k0 k1 k2 k3 : String)
theorem sized_atom {w : Atom.V} (h : (w : Tensor.V).Good) (o : w.name ≠ "masks") : Atom.sized.V w = w.axes :=
  (good_atom.1 h).2.2.elim (absurd ·.1 o) fun u => u.bare.symm.trans (good_atom.1 h).1.fine.bare
theorem Cut.axes (c : Cut K V) : (digitDict K V).axes = V := by
  have := c.length; obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ := V <;> first | rfl | simp at this
theorem Cut.listed (c : Cut K V) (p : E.Cuts K) {l} [n : Names V l] : Listed (digitDict K V) [54, 55, 56, 57] l :=
  ⟨.refl _, c.axes.symm ▸ n, by
    have := p.2; simp only [digitDict, List.forall_mem_cons, c.part, c.block, c.entry, c.lane]; simp [Model.lane, axis]; omega⟩
instance : Names ownedLines ["v_owner", "v_block", "v_piece", "v_entry", "v_lane"] := by
  obtain ⟨_, _, _, e⟩ := Lined.embedding; simp only [ownedLines, e, List.tail]; infer_instance
instance : Cut E.byCard ownedLines := by
  obtain ⟨_, _, _, e⟩ := Lined.embedding; have c := X.byCard; rw [ownedLines]; rw [e] at c ⊢; exact ⟨rfl, c.part, c.block, c.entry, c.lane⟩
instance : Listed (digitDict E.byCard ownedLines) [54, 55, 56, 57] ["v_owner", "v_block", "v_piece", "v_entry", "v_lane"] :=
  Cut.listed inferInstance X.cuts.1
abbrev hotEx (E : Ends.Model) (K : ℕ × ℕ × ℕ) : Spec.Ex := E.digitOn k0 (Ends.Model.part K) * E.digitOn k1 (Ends.Model.block K) *
  E.digitOn k2 (Ends.Model.entry K) * E.digitOn k3 Ends.Model.lane
/-- The one-hot of a token, as lines reads it on the axes U. -/
def Hot (E : Ends.Model) [EndsFit E] (K : ℕ × ℕ × ℕ) (U : Axes) (hot : Tensor.V) (x : Both) : Prop :=
  Is x (digitDict K U ++ rowDict E) (Tensor.rename.V hot (embeddingLines.take 1) ((U.take 1).filter (·.isCard)))
    ((hotEx k0 k1 k2 k3 E K).val x.W)
/-- The cut by cards on the embedding's lines, or the head's. -/
inductive LinedUp (E : Ends.Model) : ℕ × ℕ × ℕ → Axes → Axes → Prop
  | embedding : LinedUp E E.byCard embeddingLines ownedLines
  | head : Cut E.cut headAxes → LinedUp E E.cut headAxes headAxes
theorem LinedUp.cut (h : LinedUp E K V U) : Cut K V ∧ Cut K U ∧ E.Cuts K := by
  cases h with
  | embedding => exact ⟨inferInstance, inferInstance, X.cuts.1⟩
  | head c => exact ⟨c, c, X.cuts.2⟩
theorem LinedUp.valid (h : LinedUp E K V U) : Dict.Valid (digitDict K V ++ rowDict E) := by
  obtain ⟨c, -, p⟩ := h.cut; cases h <;> (have := c.listed p; exact Dict.valid _)
theorem map_newName {a b : Axis} {A : Axes} (h : a ∉ A) : A.map (newName [a] [b]) = A :=
  (List.map_congr_left fun v m => by simp [newName, List.lookup, show (v == a) = false by
    simpa using fun e : v = a => h (e ▸ m)]).trans A.map_id
theorem LinedUp.hot (h : LinedUp E K V U) {x hot f} (p : Is x (digitDict K V ++ rowDict E) hot f) :
    Is x (digitDict K U ++ rowDict E) (Tensor.rename.V hot (embeddingLines.take 1) ((U.take 1).filter (·.isCard))) f := by
  have v := h.valid
  cases h with
  | head c =>
    rw [show (headAxes.take 1).filter (·.isCard) = [] by obtain ⟨_, _, _, _, e, n⟩ := Lined.shape; simp [headAxes, e, n]]
    exact p.rename (Names.of_sub (List.take_sublist ..)).bare (B := []) nofun (by simp) fun y m => by
      rwa [show newName _ [] = id from funext fun _ => by simp [newName], List.map_id]
  | embedding =>
    obtain ⟨_, _, _, e⟩ := Lined.embedding; rw [ownedLines]; rw [e] at p v ⊢
    refine p.rename (A := [axis "v_part" M.cards]) (B := [cardAxis "v_owner"]) Names.bare Names.bare (by simp; rfl) fun y m => ?_
    rcases List.mem_cons.1 m with rfl | m
    · exact List.mem_cons.2 (.inl (by simp [newName]))
    · rw [map_newName fun u => (List.nodup_cons.1 v.nodup).1 (List.mem_flatMap.2 ⟨y, m, u⟩)]; exact List.mem_cons_of_mem _ m
theorem Is.counted {x v A a f} {c : Atom.V} (m : v ∈ Ends.Model.state :: Ends.Model.digits E.byCard ++ Ends.Model.digits E.cut)
    (d : Based E.data x.W)
    (V : Dict.Valid ((v, A) :: D)) (s : Shows c A fun η => index A η) (h : Is x ((v, A) :: D) a (Spec.Ex.val x.W f)) :
    Is x D (Tensor.summed.V (c * a) A) ((Ends.Model.counting v f).val x.W) :=
  (((Is.shows s (g := fun e => e v) fun η e u => by simp [u.get List.mem_cons_self]).mul h).sum v V).congr fun _ e _ =>
    sum_congr rfl fun i hi => by simp [Ends.Model.range_at d m (Nat.le_of_lt_succ (mem_range.1 hi))]
theorem Proves.digit (key) {v A} {n : ℕ} (m : v ∈ Ends.Model.state :: Ends.Model.digits E.byCard ++ Ends.Model.digits E.cut)
    (V : Dict.Valid ((v, A) :: rowDict E)) : Proves (fun x => Based E.data x.W) (marks.V name A [] >>= fun t =>
      let hot := Grid.field.V t "on"
      StateT.lift (Direct.V.require (decide (1 < Readable.volume A))) >>= fun _ => let a := Tensor.summed.V hot A - 1
      rule.V a (Tensor.sized.V a true) [] >>= fun _ => StateT.lift (counting.V A) >>= fun c =>
      Pure.pure ((n : Tensor.V) * Tensor.summed.V (c * hot) A, hot)) (fun _ => True) [cell key] (fun x =>
        (E.digitRules key v).Hold x.W)
      fun y x => Is x (rowDict E) y.1 (fun e => n * (Ends.Model.counting v (E.digitOn key v)).val x.W e) ∧
        Is x ((v, A) :: rowDict E) y.2 ((E.digitOn key v).val x.W) := by
  have b := V.proper
  by_cases z : v.top = 0
  · exact Does.bind (Proves.marks key (D := [(v, A)]) V (.one (.head _) .nil) (by simpa using Covers.all (gs := [A]) (by
      simpa using b.1)) b.2.1)
      fun _ _ _ => .require fun h => by simp [V.size _ List.mem_cons_self, z] at h
  simp only [Ends.Model.digitRules, Ends.Model.digitOn, z, if_false]
  refine .mono (.bind (.marks key (D := [(v, A)]) V (.one (.head _) .nil) (by simpa using Covers.all (gs := [A]) (by
    simpa using b.1)) b.2.1)
    (fun _ _ => trivial) fun t _ => .made .require fun _ _ => .rule V.tail (.sum v ((E.rowCell key 40 [.on [v]]).plane 0) - 1)
      (fun x h => ((h.2.sum v V).sub .ofNat).congr fun _ _ _ => by simp) <| .made (makes_counting b.2.1) fun c s =>
        .pure trivial fun x h =>
        ⟨Is.natCast.mul (h.2.counted m h.1 V s), h.2⟩) .rfl fun x _ => by simp [x.hold_iff, and_comm]
theorem Proves.oneHot' (h : LinedUp E K V U) : Proves (fun x => Based E.data x.W) (oneHot.V name V) (fun _ => True)
    [cell k0, cell k1, cell k2, cell k3] (fun x => (E.hotRules K k0 k1 k2 k3).Hold x.W)
      fun y x => Is x (rowDict E) y.1 ((E.spelled K k0 k1 k2 k3).val x.W) ∧
        Is x (digitDict K V ++ rowDict E) y.2 ((hotEx k0 k1 k2 k3 E K).val x.W) := by
  obtain ⟨c, -, p⟩ := h.cut; have v := h.valid
  have m (w) (u : w ∈ Ends.Model.digits K) : w ∈ Ends.Model.state :: Ends.Model.digits E.byCard ++ Ends.Model.digits E.cut := by
    rcases p.1 with rfl | rfl <;> simp only [List.mem_cons (b := Ends.Model.state), List.mem_append, u, true_or, or_true]
  have s {q} (u : q ∈ digitDict K V) : (q :: rowDict E).Sublist (digitDict K V ++ rowDict E) :=
    (List.singleton_sublist.2 u).append_right _
  unfold oneHot.V; rw [mapIdxM_eq]; simp only [List.zipIdx, List.mapM_cons, List.mapM_nil]
  refine .mono (.assoc <| .bind (.digit k0 (m _ (by simp)) (v.sub (s (.head _)))) (fun _ => id) fun a _ => .assoc <| .assoc <|
    .bind (.digit k1 (m _ (by simp)) (v.sub (s (.tail _ (.head _))))) (fun _ => And.left) fun b _ => .assoc <| .assoc <|
    .bind (.digit k2 (m _ (by simp)) (v.sub (s (.tail _ (.tail _ (.head _)))))) (fun _ h => h.1.1) fun d _ => .assoc <| .assoc <|
    .bind (.digit k3 (m _ (by simp)) (v.sub (s (.tail _ (.tail _ (.tail _ (.head _))))))) (fun _ h => h.1.1.1) fun f _ =>
    Proves.pure (y := (0 + a.1 + b.1 + d.1 + f.1, 1 * a.2 * b.2 * d.2 * f.2)) trivial ?_) .rfl fun x _ => by
      simp [Ends.Model.hotRules, hold_all]
  rintro x ⟨⟨⟨⟨-, a, a'⟩, b, b'⟩, d, d'⟩, f, f'⟩
  refine ⟨((((Is.ofNat.add a).add b).add d).add f).congr fun _ e _ =>
    ?_, (((((Is.ofNat.mul (a'.mono (s (.head _)).subset)).mul
    (b'.mono (s (by simp [digitDict])).subset)).mul (d'.mono (s (by simp [digitDict])).subset)).mul (f'.mono (s (by
      simp [digitDict])).subset)).congr
      fun _ _ _ => by simp)⟩
  have := c.length; have := c.block; have := c.entry; have := c.lane
  obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩ := V <;> simp_all [Ends.Model.spelled, Model.lane, axis, ← mul_assoc]
theorem Proves.oneHot (h : LinedUp E K V U) : Proves (fun x => Based E.data x.W) (oneHot.V name V) (fun _ => True)
    [cell k0, cell k1, cell k2, cell k3] (fun x => (E.hotRules K k0 k1 k2 k3).Hold x.W)
      fun y x => Is x (rowDict E) y.1 ((E.spelled K k0 k1 k2 k3).val x.W) ∧ Hot k0 k1 k2 k3 E K U y.2 x :=
  Does.mono (oneHot' k0 k1 k2 k3 h) fun _ _ q => ⟨q.1, q.2.1, q.2.2.1, fun x a => (q.2.2.2 x a).imp_right h.hot⟩
theorem Does.oneHot (h : LinedUp E K V U) : Does (oneHot.V name V) fun y l => Clamps l [] ∧
    Tells (fun x => Based E.data x.W) l [cell k0, cell k1, cell k2, cell k3] (fun x => (E.hotRules K k0 k1 k2 k3).Hold x.W) []
      fun x => Is x (rowDict E) y.1 ((E.spelled K k0 k1 k2 k3).val x.W) ∧ Hot k0 k1 k2 k3 E K U y.2 x :=
  Does.mono (Proves.oneHot k0 k1 k2 k3 h) fun _ _ => And.right
theorem Does.lines (h : LinedUp E K V U) (n m : Nm) {hot key} {w : Atom.V} (G : (w : Tensor.V).Good ∧ w.name = key) (axes :
    w.axes = (U :: gs).flatten)
    (valid : Dict.Valid (digitDict K U ++ (D ++ rowDict E))) (s : Spells D ixs gs) (o : key ≠ "masks" := by decide) :
    Proves (fun x => Hot k0 k1 k2 k3 E K U hot x ∧ Named x m (U :: gs) w) (lines.V name hot w) (·.axes = tokens ++ gs.flatten) [n]
      (·.Zero (E.stored n ixs - E.picking K k0 k1 k2 k3 fun v => .leaf m (v :: ixs))) fun y =>
        (Named · n (rowGroups E ++ gs) y) := by
  obtain ⟨-, c, -⟩ := h.cut; have l := c.length
  have b : Proper w.axes := G.1.axes
  unfold lines.V
  rw [sized_atom G.1 (G.2 ▸ o), axes, List.flatten_cons, List.take_left' l, List.drop_left' l, List.take_append_of_le_length (by omega)]
  rw [axes, List.flatten_cons] at b
  refine Does.mono (.store n (rowGroups E ++ gs) (bare_row (E := E) .rfl fun a u => b.2.1 a (List.mem_append_right _ u))) ?_
  rintro y _ ⟨rfl, ⟨a, p⟩, q⟩
  refine ⟨a, rfl, .mono (.kept (valid.sub (List.sublist_append_right ..)) (spells_row s)
    (a ▸ covers_row p.1 .rfl (.all (List.nodup_append.1 b.1).2.1)) _ (fun x u => ?_) (.nil fun _ => And.right)) (fun _ => id) .rfl
    (fun _ _ => and_iff_left trivial) fun _ => id⟩
  refine (Is.of_has (.sums (digitDict K U) ((Is.mono u.1 (by intro; simp; tauto)).mul (u.2.is (.run (digitDict K U)
    (List.subset_append_left ..) rfl
    c.axes.symm (s.mono (by intro; simp; tauto))))) valid (c.axes.symm ▸ .rfl)) q).congr fun _ _ _ => (val_sums (x := _ * _)).symm

variable [G : Guarded] [Mannered]
theorem Named.words {x w} (h : Named x ⟨.guard, 0, "safeguard/words"⟩ [guardLines, probe :: channels] w) {i} (le :
    i ≤ layers + 1) :
    Is x [(E.which, [probe]), (E.channel, channels)] (Tensor.fix.V w guardLines i)
      ((Ends.Model.words (.num i) (.on [E.which, E.channel])).val x.W) :=
  ((h.is (.one List.mem_cons_self (.two (A := [probe]) (v := E.which) (w := E.channel) (by simp) (by
    simp) .nil))).fix E.line (Dict.valid _)
    (by simp [X.probes]; omega)).congr fun _ _ _ => by simp
instance : Stands (Ends.Model.limb 5) [axis "limb" 5] 53 := ⟨rfl, rfl⟩
theorem Proves.committedNumbers {ax : Axis} (v : Var) {first}
    (V : Dict.Valid [(Ends.Model.limb 5, [axis "limb" 5]), (E.channel, channels), (v, [ax])]) :
    Proves (fun _ => True) (committedNumbers.V ax first) (fun _ => True) [] (fun _ => True) fun y x =>
      ∃ g, Is x [(v, [ax])] y g ∧ ∀ e, Ok e → 5 * (first + e v + 1) ≤ E.channels →
        g e = (E.figureEx (first + e v)).val x.W e := by
  have b := V.bare; have size : ax.size = v.top + 1 := by simpa using V.size (v, [ax]) (by simp)
  have ne : v ≠ Ends.Model.limb 5 ∧ v ≠ E.channel := by
    have := V.vars; simp only [List.map, List.nodup_cons, List.mem_cons] at this; tauto
  refine .weight G.words fun w _ _ => .made (makes_mapOf (fun a m => b a (by simp [Dict.axes] at m ⊢; tauto)) (by
    simp [axis, mul_comm]))
    fun pick s => .made (makes_numbers Names.bare (by simp)) fun y t => .pure trivial fun x h => ⟨_, Is.sums [_, _]
      (((Is.shows t (g := fun e => 2 ^ (16 * e (Ends.Model.limb 5))) fun η e m => ?_).mul
        (Is.shows s (g := fun e => if e E.channel = 5 * (first + e v) + e (Ends.Model.limb 5) then 1 else 0) fun η e m => ?_)).mul
        (((h.2.words (E := E) le_rfl).fix E.which (Dict.valid _) (Nat.zero_le _)).mono (by simp))) V (by
          simp [Dict.axes]), fun e o le => ?_⟩
  · have := m.ok (Ends.Model.limb 5); rw [← m.get List.mem_cons_self]; simp [show e (Ends.Model.limb 5) < 5 by
      simp at this; omega]
  · have a := m.ok (Ends.Model.limb 5); have c := m.ok v
    have p := m.get (v := Ends.Model.limb 5) List.mem_cons_self; have q := m.get (v := v) (A := [ax]) (by simp)
    rw [← m.get (v := E.channel) (by simp), show index [ax, axis "limb" 5] η = 5 * e v + e (Ends.Model.limb 5) by
      simp [index, p, q, axis]]
    simp [show 5 * e v + e (Ends.Model.limb 5) < 5 * ax.size by simp at a; omega, mul_add, add_assoc]
  · simp only [List.map, summed, Ends.Model.figureEx, Ex.val_total, List.map_map, sum_map_range]
    refine sum_congr rfl fun i hi => ?_
    simp at hi
    simp [ne.1, ne.2, X.probes, X.spare, show 5 * (first + e v) + i ≤ E.channels - 1 by omega, Nat.lt_succ_iff]
end Readable.Direct
