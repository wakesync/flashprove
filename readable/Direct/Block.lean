-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- A layer behind its attention is that of KL.Ten. -/
import Direct.Neurons
import Direct.Attention
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Finset Function
open Ten hiding expert features neurons channels
open Nemotron (tok each)
open Llama (pA cA member)
variable [Setting] [Booked] [M : Model]
def LayerBooked (name : String) (i : ℕ) (L : Model.Layer) : Prop := ∀ q ∈ layerGroups L,
    Booked.has (name ++ "/" ++ q.1) ⟨.weight, i, q.1⟩ q.2
omit [Setting] in
theorem LayerBooked.heads {name i L} (h : LayerBooked name i L) : HeadsBooked name i := fun q m =>
  h q (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left [_] m)))
section
variable {L : Model.Layer} {H : Half} [z : NeZero H.groups.size]
omit [Booked] M z in
theorem makes_groups {values : List ℤ} {f : ℕ → ℤ} (l : values.length = H.groups.size)
    (h : ∀ g < H.groups.size, values.getD g 0 = f g) :
    Makes (numbers.V ((neurons L H).take 2) values) (Shows · ((neurons L H).take 2) fun η =>
        f (index ((neurons L H).take 2) η)) :=
  (makes_numbers Names.bare (by rw [l, volume_groups]; exact id)).mono fun _ s => s.congr fun η lt =>
      by rw [h _ (volume_groups ▸ lt)]
omit [Booked] in
theorem makes_curves (ok : H.ok M.settings.sum) (plain : H.gates = 0 ∧ H.groups.all (·.long = [])) (plane)
    (_ : Name plane "plane")
    (size : plane.size = H.planes + 1) : Makes (numbers.V ((neurons L H).take 2 ++ [three, plane])
        (H.groups.toList.flatMap (curveForms H))) fun a =>
      ∀ θ, Has a θ fun η => H.coef M.settings.sum (index ((neurons L H).take 2) η) (η three) (η plane) := by
  have c (g) (lt : g < H.groups.size) := curveForms_coef H g ((of_decide_eq_true ok).2.2.2 g lt).1 plain.1
    (by simpa [Half.group, lt] using Array.all_eq_true.1 plain.2 g lt)
  have n (G) (m : G ∈ H.groups.toList) : (curveForms H G).length = 3 * (H.planes + 1) := by
    obtain ⟨g, lt, rfl⟩ := List.getElem_of_mem m; simpa [Half.group, show g < H.groups.size from lt] using (c g lt).1
  refine (makes_numbers Names.bare fun e => ?_).mono fun a s θ => ⟨(s.2 θ).1, fun η r => ((s.2 θ).2 η r).trans ?_⟩
  · rw [List.length_flatMap, List.map_congr_left n] at e; simp at e
  have g := index_lt (A := (neurons L H).take 2) r (volume_groups ▸ z.pos); rw [volume_groups] at g
  have f : η three < 3 := r three (by decide); have k := r plane (by omega)
  simp only [index_append, index, volume_cons, volume_nil, size, mul_one, one_mul, add_zero]
  rw [show three.size = 3 from rfl, getD_flatMap n g (by nlinarith), ← (c _ g).2 _ f _ (by omega)]; simp [Half.group]
end
omit M in
theorem tells_weights {l : Log} (h : ∀ v ∈ l, ∃ w, v = .weight w) {H post tabs} (p : ∀ x, H x → post x) :
    Tells H l [] (fun _ => True) tabs post ∧ Clamps l [] := by
  induction l with
  | nil => exact ⟨.nil p, rfl⟩
  | cons v l ih =>
    obtain ⟨w, rfl⟩ := h v List.mem_cons_self
    exact (ih fun u m => h u (.tail _ m)).imp_left (.skip ⟨rfl, trivial, trivial, fun _ => ⟨trivial, fun _ _ _ => trivial⟩⟩)
omit M in
theorem Does.halves {α β} {L : Model.Layer} {k : (String × Half) × α → RV β} {xs} {S : α → β → Log → Prop}
    {T : Router → α → β → Log → Prop}
    (len : xs.length = (Model.halves L).length)
    (p : ∀ x, Does (k (("", L.plain), x)) (S x)) (q : ∀ R ∈ L.router, ∀ x, Does (k (("routed_", R.half), x)) (T R x)) :
    Does (((Model.halves L).zip xs).mapM k) fun zs l => ∃ x z a, S x z a ∧ (L.router = none ∧ xs = [x] ∧ zs = [z] ∧ l = a ∨
      ∃ R y u b, L.router = some R ∧ xs = [x, y] ∧ zs = [z, u] ∧ l = a ++ b ∧ T R y u b) := by
  unfold Model.halves at len ⊢
  cases r : L.router <;> rw [r] at len
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 len
    exact (p x).bind fun z a s => .pure ⟨x, z, a, s, .inl ⟨rfl, rfl, rfl, List.append_nil _⟩⟩
  · obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 len
    exact (p x).bind fun z a s => (q _ r y).bind fun u b t => .pure ⟨x, z, a, s, .inr ⟨_, y, u, b, rfl, rfl, rfl, by simp, t⟩⟩

variable (B : Batch) (i : ℕ)
def forwardKeys (L : Model.Layer) := neuronKeys "" ++ (L.router.elim [] fun _ => ("routed_" ++ "gate_sums") ::
    neuronKeys "routed_") ++ ["end"]
def tailKeys (L : Model.Layer) := "middle" :: innerKeys L ++ forwardKeys L ++ outerKeys
/-- The heads' output o, through its matrix. -/
def middleOf (L : Model.Layer) (o : Spec.Ex) : Spec.Ex := Ints.held (i - 1) "carry" (tok B []) * Ints.held (i - 1) "stream/x"
    (tok B [channel]) +
  .num L.weight * (o * Ints.weight i "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]
def tailRulesOn (o : Spec.Ex) : Rules := let S := M.settings; let L := S.block i
  .all [(S.outer i).outer B i (S.code.bits + 3) "end", {zero := [Ten.features B i S.code "stream/features" "stream"
      (3 - (S.outer i).less)]},
    {zero := [Ints.held i "middle" (tok B [channel]) - middleOf B i L o]}, Ten.block L B i]
def tailRules : Rules := tailRulesOn B i (Ints.held i "o/value" (tok B [gA, hA, pA, cA]) + 128)
def tailWhole : Rules := ⟨[], [], (M.settings.block i).halves.map fun q => keptNeuron B i q.1 q.2.1⟩
def tailTabs : List Tab := let S := M.settings; let L := S.block i
  [(S.outer i).rest B i (S.code.bits + 3) "end", innerTable L B i, plainTable L B i] ++ L.router.toList.map (routedTable · B i)
variable [Seats B]
abbrev channelDict : Dict := (channel, channels) :: Seats.dict B
variable {B i} {x : Both} {D : Dict} {a w c : Tensor.V} {y y' : Spec.Ex} {u v : Var} {U V : Axes}
omit [Booked] M in
theorem Is.onTwo (h : Is x ((u, U) :: (v, V) :: D) a (y.val x.W)) (h' : Is x ((u, U) :: (v, V) :: D) w (y'.val x.W))
    (k : Dict.Valid ((u, U) :: (v, V) :: D)) {A} (e : U ++ V = A) : Is x D (Tensor.summed.V (a * w) A)
        (((y * y').sums [u, v]).val x.W) :=
  ((h.mul h').sums [(u, U), (v, V)] k (by simp [Dict.axes, e])).congr fun _ _ _ => rfl
omit [Booked] in
theorem Is.routed {R : Router} (p : Is x ((Ten.expert, owner :: expert) :: Seats.dict B) c
    (((Ten.choice B i).plane R.gap).val x.W))
    (s : Seats.dict B ⊆ D) (h : Is x ((u, U) :: (v, V) :: D) a (y.val x.W))
    (h' : Is x ((Ten.expert, owner :: expert) :: (u, U) :: (v, V) :: D) w (y'.val x.W))
    (k : Dict.Valid ((Ten.expert, owner :: expert) :: (u, U) :: (v, V) :: D)) {A} (e : U ++ V = A)
        (n : ∀ z ∈ [u, v], z.name ∉ [0, 1, 2, 3, 15]) :
    Is x D (Tensor.summed.V (c * a * w) (owner :: expert ++ A)) ((R.picked B i ((y * y').sums [u, v])).val x.W) := by
  refine ((((p.mono ?_).mul (h.mono (List.subset_cons_self ..))).mul h').sums [_, (u, U), (v, V)] k
      (by simp [Dict.axes, e])).congr fun _ e _ => ?_
  · exact List.cons_subset_cons _ fun _ m => .tail _ (.tail _ (s m))
  have off (z) (m : z ∈ [u, v]) (e j) : vals (update e z j) (Ten.choice B i).ixs = vals e (Ten.choice B i).ixs := by
    have k (w : Var) (h : w.name ∈ [0, 1, 2, 3, 15]) : update e z j w = e w := update_of_ne (by rintro rfl; exact n _ m h) ..
    simp [Ten.choice, Ints.cell, tok, each, Batch.token, Ix.val_on, k B.card (.head _), k B.slot (.tail _ (.head _)),
      k B.span (.tail _ (.tail _ (.head _))), k Spec.pos (by decide), k Ten.expert]
  simp [Spec.summed, Router.picked, Cell.bits, off, mul_sum, mul_assoc]
variable (B i) (L : Model.Layer)
/-- What a half declares: before its neurons the names more with the rules R. -/
def HalfAdds (H : Half) (half input : String) (gate up down : Spec.Ex) (more : List String) (K R : Known) (a : Atom.V)
    (r : Grid.V × Tensor.V) (l : Log) : Prop :=
  Tells (fun x => Based (H.data M.settings.sum i half) x.W ∧ Named x (cellName i input) (Seats.groups B ++ [features L.code]) a ∧
      K x) l
    ((more ++ neuronKeys half).map (cellName i))
    (fun x => R x ∧ x.Zero (H.on B i half "u" - up) ∧ (H.table B i half gate).own.Hold x.W ∧
        (x.honest → x.Within (keptNeuron B i H half)))
    [H.table B i half gate] (fun x => Is x (channelDict B) r.2 (down.val x.W)) ∧ Clamps l [] ∧ Idle l r.1
def forwardRules (x : Both) : Prop := ((x.Zero (L.plain.on B i "" "u" - plainSum L B i "up") ∧ (plainTable L B i).own.Hold x.W ∧
  (x.honest → x.Within (keptNeuron B i L.plain ""))) ∧ ∀ R ∈ L.router,
      x.Zero (R.half.on B i "routed_" "gate_sums" - routedSum L R B i "routed_gate") ∧
    x.Zero (R.half.on B i "routed_" "u" - routedSum L R B i "routed_up") ∧ (routedTable R B i).own.Hold x.W ∧
    (x.honest → x.Within (keptNeuron B i R.half "routed_"))) ∧
  x.Zero (Ints.held i "end" (tok B [channel]) - (.num L.keep * Ints.held i "middle" (tok B [channel]) + L.plain.down B i "" [] +
    L.router.elim 0 fun R => R.picked B i (R.half.down B i "routed_" [Ten.expert])))
omit [Setting] [Booked] in
theorem spells_channel : Spells (channelDict B) (tok B [channel]) (Seats.groups B ++ [channels]) :=
  (Seats.spells.mono (by simp)).append (.one (by simp) .nil)
variable {L}
section
variable [Stands Ten.expert (share :: expert) 15] [Stands Ten.expert (owner :: expert) 15]
omit [Stands Ten.expert (share :: expert) 15] in
theorem Does.feedForward {name V} {inner : Inner.V} (ok : L.ok M.settings) (s : supported L) (b : LayerBooked name i L)
    (len : inner.inputs.length = (Model.halves L).length) : Does (feedForward.V name L V inner) fun r l =>
      Tells (fun x => (∀ q ∈ Model.halves L, Based (q.2.data M.settings.sum i q.1) x.W) ∧
          Named x (cellName i "middle") (Seats.groups B ++ [channels]) V ∧ inner.Is B i L x) l ((forwardKeys L).map (cellName i))
        (forwardRules B i L) (plainTable L B i :: L.router.toList.map (routedTable · B i))
        (Named · (cellName i "end") (Seats.groups B ++ [channels]) r.1) ∧ Clamps l [] ∧ ∀ t ∈ r.2, Idle l t := by
  simp only [supported, decide_eq_true_eq, List.all_eq_true] at s
  have o (q) (m : q ∈ Model.halves L) : q.2.ok M.settings.sum := by
    simpa [Settings.bound, (s.2.2.2.2 q m).1] using groups_pos ok q m
  have nz (q) (m : q ∈ Model.halves L) : NeZero q.2.groups.size := ⟨(of_decide_eq_true (o q m)).2.1.ne'⟩
  have := Seats.named B
  have act (q) (m : q ∈ Model.halves L) {name gate up} (y u) {times : Atom.V} (τ : Shows times ((neurons L q.2).take 2) _) :=
      have := nz q m
    Does.activation B i q.1 (name := name) (gate := gate) (up := up) (of_decide_eq_true (o q m)).1 y u
      (fun p n e => (makes_curves (L := L) (o q m) (s.2.2.2.2 q m).2 p n e).bind fun _ h => .pure h) τ.2
  have times (H : Half) := makes_groups (L := L) (H := H) (values := H.groups.toList.map fun G => 96 / G.gate - 1)
    (f := fun g => ((96 / (H.group g).gate : ℕ) : ℤ) - 1) (by simp) fun g lt => by simp [Half.group, lt]
  have counts (H : Half) := makes_groups (L := L) (H := H) (values := (List.range H.groups.size).map H.count)
    (f := H.count) (by simp) fun g lt => by simp [lt]
  have book {half H under} (m : halfGroups L half H under ⊆ layerGroups L) {key g}
      (k : (half ++ key, g) ∈ halfGroups L half H under) {w : Atom.V}
      (e : w.name = s!"{name}/{half}" ++ key) : Booked.has w.name ⟨.weight, i, half ++ key⟩ g := e ▸ String.append_assoc ▸
          b _ (m k)
  have input {H key x a} (h : Named x (cellName i key) (Seats.groups B ++ [features L.code]) a) :
      Is x ((L.code.axis, (features L.code).take 1) ::
      (L.code.column, (features L.code).drop 1) :: neuronDict B L H) a ((featured B i L.code key).val x.W) :=
    h.is ((Seats.spells.mono (List.subset_append_right [_, _, _, _] _)).append
        (.run [(_, _), (_, _)] (List.subset_append_left [_, _] _) rfl (by simp [Dict.axes, -List.drop_one]) .nil))
  have scaled {H : Half} {half x} {n h : Atom.V} (d : Based (H.data M.settings.sum i half) x.W)
      (p : Shows n ((neurons L H).take 2) fun η =>
      H.count (index ((neurons L H).take 2) η)) (q : Named x (cellName i (half ++ "h")) (neuronCuts B L H) h) :
      Is x ((H.axis, (neurons L H).take 2) :: (member, (neurons L H).drop 2) :: channelDict B) (n * h)
        ((Ten.given i (half ++ "counts") (each [H.axis]) * H.on B i half "h").val x.W) :=
    Is.mul (.shows p fun η e m => by
      have := d.data _ (.tail _ (.tail _ List.mem_cons_self)) [e H.axis] (.cons (m.ok _) .nil)
      simp [Ten.given, each, this, ← m.get List.mem_cons_self]) (q.is ((spells_neurons B L H).mono
          (by simp +contextual [List.subset_def])))
  unfold feedForward.V
  refine (Does.halves len (S := HalfAdds B i L L.plain "" "inner/features" (plainSum L B i "gate") (plainSum L B i "up")
      (L.plain.down B i "" []) []
      (fun _ => True) fun _ => True)
    (T := fun R => HalfAdds B i L R.half "routed_" "routed/features" (R.half.on B i "routed_" "gate_sums")
        (routedSum L R B i "routed_up")
      (R.picked B i (R.half.down B i "routed_" [Ten.expert])) ["routed_" ++ "gate_sums"] (inner.Is B i L)
      (·.Zero (R.half.on B i "routed_" "gate_sums" - routedSum L R B i "routed_gate"))) (fun a => ?_) fun R r a => ?_).bind ?_
  · have m : ("", L.plain) ∈ Model.halves L := List.mem_cons_self
    have : NeZero L.plain.groups.size := nz _ m
    have k := @book "" L.plain [] fun _ m => List.mem_append_left _ (List.mem_append_right _ m)
    simp only [if_true, bind_assoc, LawfulMonad.pure_bind]
    refine .one .weight fun g ⟨gn, gg, _⟩ => .made (times _) fun τ hτ => .one .weight fun u ⟨un, ug, _⟩ =>
      (act _ m (plainSum L B i "gate") (plainSum L B i "up") hτ).bind fun ⟨t, h⟩ l ⟨T, C, e⟩ => .made (counts _) fun n hn =>
      .one .weight fun d ⟨dn, dg, _⟩ => .pure ⟨?_, C.append (c' := []) rfl, _, _, .tail _ (.tail _ (List.mem_append_left _ e)),
          by simp⟩
    have sums {x key w} (p : Named x (cellName i "inner/features") _ a) (q : Named x ⟨.weight, i, key⟩ _ w) :=
        (input (H := L.plain) p).onTwo
      (q.is (.one (A := (neurons L L.plain).take 2) (v := L.plain.axis) (by simp)
          (.one (A := (neurons L L.plain).drop 2) (v := member) (by simp)
        (.one List.mem_cons_self (.one (.tail _ List.mem_cons_self) .nil))))) (Dict.valid _) (List.take_append_drop ..)
    exact (Tells.weight gg (k List.mem_cons_self gn) <| .weight ug (k (.tail _ List.mem_cons_self) un) <|
      T.append (fun x p => ⟨p.1.1.1, sums p.1.1.2.1 p.1.2, sums p.1.1.2.1 p.2⟩) (fun _ => id) <|
      .weight dg (k (.tail _ (.tail _ List.mem_cons_self)) dn) <| .nil fun x p => (scaled p.1.1.1.1.1 hn p.1.2).onTwo
        (p.2.is (.one (by simp) (.one (by simp) (.one (by simp) .nil)))) (Dict.valid _) (List.take_append_drop ..)).mono
      (fun _ => id) (by simp) (fun _ _ => and_comm) fun _ => id
  · have m : ("routed_", R.half) ∈ Model.halves L := by simp [Model.halves, show L.router = _ from r]
    have : NeZero R.half.groups.size := nz _ m
    have k := @book "routed_" R.half [owner :: expert] fun _ m => List.mem_append_right _ (by simp [show L.router = _ from r, m])
    have nr : R.half.narrow = false := by simp [Half.narrow, show R.half.own = 0 from (s.2.2.2.2 _ m).1]
    simp only [show ¬"routed_" = "" by decide, if_false, bind_assoc, LawfulMonad.pure_bind]
    refine .one .weight fun g ⟨gn, gg, _⟩ => .one (.store (cellName i ("routed_" ++ "gate_sums")) (neuronCuts B L R.half)
        Names.bare)
      fun G ⟨Ga, Gh⟩ => .made (times _) fun τ hτ => .one .weight fun u ⟨un, ug, _⟩ =>
      (act _ m (R.half.on B i "routed_" "gate_sums") (routedSum L R B i "routed_up") hτ).bind fun ⟨t, h⟩ l ⟨T, C, e⟩ =>
          .made (counts _) fun n hn =>
      .one .weight fun d ⟨dn, dg, _⟩ => .pure ⟨?_, C.append (c' := []) rfl, _, _,
          .tail _ (.tail _ (.tail _ (List.mem_append_left _ e))), by simp⟩
    have sums {x key w} (c : inner.Is B i L x) (p : Named x (cellName i "routed/features") (Seats.groups B ++ [features L.code])
        a)
        (q : Named x ⟨.weight, i, key⟩ ([owner :: expert] ++ (neuronGroups L R.half ++ featureGroups L.code)) w) :
            Is x (neuronDict B L R.half)
        (Tensor.summed.V (inner.chosen * a * w) (owner :: expert ++ features L.code)) ((routedSum L R B i key).val x.W) := by
      simp only [routedSum, Router.code, nr]
      exact (c.chosen R r).routed (by simp) (input p) (q.is (.one (by simp)
          (.one (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil))))))
        (Dict.valid _) (List.take_append_drop ..) (by simp)
    exact (Tells.weight gg (k List.mem_cons_self gn) <| .kept (Dict.valid _) (spells_neurons B L R.half)
      (Seats.covers B (Ga.1 ▸ Ga.2.1) (by simp [Ga.1, neuronGroups])) _ (fun x p => (sums p.1.2.2 p.1.2.1 p.2).of_has Gh) <|
      .weight ug (k (.tail _ List.mem_cons_self) un) <|
      T.append (fun x p => ⟨p.1.1.1.1, p.1.2.is (spells_neurons B L R.half), sums p.1.1.1.2.2 p.1.1.1.2.1 p.2⟩) (fun _ => id) <|
      .weight dg (k (.tail _ (.tail _ List.mem_cons_self)) dn) <| .nil fun x p => (p.1.1.1.1.1.2.2.chosen R r).routed (by simp)
        (scaled p.1.1.1.1.1.1 hn p.1.2) (p.2.is (.one (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil)))))
            (Dict.valid _)
        (List.take_append_drop ..) (by simp)).mono (fun _ => id) (by simp) (fun _ _ => and_congr_right' (and_iff_left trivial))
            fun _ => id
  have last {H : Known} {e : Atom.V} {us tabs} {fs : Both → List (Env → ℤ)}
      (ea : e.axes = tokens ++ channels ∧ Proper (tokens ++ channels))
      (eh : ∀ θ f, Has (L.keep * V + added.V us) θ f → Has e θ f) (z : Spec.Ex)
          (h : ∀ x, H x → Named x (cellName i "middle") _ V ∧
        List.Forall₂ (Is x (channelDict B)) us (fs x) ∧ ∀ ε, L.keep * x.W (cellName i "middle") (vals ε (tok B [channel])) +
            ((fs x).map (· ε)).sum = z.val x.W ε) :=
    Tells.kept (n := cellName i "end") (tabs := tabs) (Dict.valid _) (spells_channel B)
        (Seats.covers B (ea.1 ▸ ea.2.1) (by simp [ea.1])) z (fun x k =>
      (((Is.intCast.mul ((h x k).1.is (spells_channel B))).add (.added' (h x k).2.1)).of_has eh).congr fun _ ε _ =>
          (h x k).2.2 ε) (.nil fun _ k => k.2)
  rintro _ _ ⟨a, ⟨t, d⟩, l, ⟨T, C, I⟩, ⟨r, ia, rfl, rfl⟩ | ⟨R, a', ⟨t', d'⟩, l', r, ia, rfl, rfl, T', C', I'⟩⟩ <;>
    refine .one (.store (cellName i "end") (Seats.groups B ++ [channels]) Names.bare) fun e ⟨ea, eh⟩ => .pure ?_
  · have inputs {x} (p : inner.Is B i L x) := by simpa only [ia, List.forall₂_cons] using p.inputs
    refine ⟨(T.append (fun x p => ⟨p.1 _ List.mem_cons_self, (inputs p.2.2).1, trivial⟩) (by simp [plainTable])
      (last ea eh (.num L.keep * Ints.held i "middle" (tok B [channel]) + L.plain.down B i "" [] + 0) fun x p =>
          ⟨p.1.2.1, .cons p.2 .nil, by simp [Ints.held]⟩)).mono
      (fun _ => id) (by simp [forwardKeys, r]) (fun x _ => by simp only [forwardRules, r]; simp [plainTable, Ints.held]) fun _ =>
          id,
      C.append (c' := []) rfl, List.forall_mem_singleton.2 (I.mono (by simp))⟩
  · have inputs {x} (p : inner.Is B i L x) := by simpa only [ia, r, Option.toList, List.map, List.forall₂_cons] using p.inputs
    rw [List.append_assoc]
    refine ⟨(T.append (fun x p => ⟨p.1 _ List.mem_cons_self, (inputs p.2.2).1, trivial⟩) (by simp [plainTable]) <|
      T'.append (fun x p => ⟨p.1.1 ("routed_", R.half) (by simp [Model.halves, r]), (inputs p.1.2.2).2.1, p.1.2.2⟩)
          (by simp [routedTable, r]) <|
      last ea eh (.num L.keep * Ints.held i "middle" (tok B [channel]) + L.plain.down B i "" [] + R.picked B i
          (R.half.down B i "routed_" [Ten.expert]))
        fun x p => ⟨p.1.1.2.1, .cons p.1.2 (.cons p.2 .nil), by simp [Ints.held, add_assoc]⟩).mono
      (fun _ => id) (by simp [forwardKeys, r])
      (fun x _ => by simp only [forwardRules, r]; simp [plainTable, routedTable, Ints.held, and_assoc]) fun _ => id,
      C.append (c' := []) (C'.append (c' := []) rfl), List.forall_mem_cons.2
          ⟨I.mono (by simp), List.forall_mem_singleton.2 (I'.mono (by simp))⟩⟩

/-- What a layer declares, given K. -/
def Layered (K : Known) (o : Spec.Ex) (stream : Stream.V) (A : Attended.V) (y : Stream.V × List Closing.V) (l : Log) : Prop :=
  Tells (fun x => K x ∧ stream.Is B (i - 1) (M.settings.outer (i - 1)) x ∧ Is x (queryDict B) A.o (o.val x.W)) l
    ((tailKeys (M.settings.block i)).map (cellName i)) (Rules.known (tailRulesOn B i o) (tailWhole B i)) (tailTabs B i)
        (y.1.Is B i (M.settings.outer i)) ∧
  (y.1.x.axes = tokens ++ channels ∧ ∀ u ∈ y.1.hashed, Idle l u) ∧ ∃ neurons inner more c d,
    y.2.map (·.tables) = [[y.1.rest], neurons, [inner], stream.hashed ++ A.hashed ++ more] ∧
    Site B l i 0 y.1.rest c ∧ Site B l i 2 inner d ∧ Clamps l (c ++ d) ∧ ∀ u ∈ neurons ++ more, Idle l u
theorem Does.layerOn {name stream A} {K : Known} (y : Spec.Ex) (ok : M.settings.ok) (h : 0 < i ∧ i ≤ layers)
    (hL : M.settings.block i = L) (b : LayerBooked name i L)
    (U : Dict.Valid ([(gA, [Model.query]), (hA, heads), (pA, [pair]), (cA, coordinate)] ++ channelDict B))
    (k : ∀ x, K x → (∀ q ∈ Model.halves L, Based (q.2.data (M.settings.bound q.2) i q.1) x.W) ∧ ∀ j ≤ Ten.expert.top,
        x.W ⟨.data, 0, "number"⟩ [j] = j) :
    Does (layer.V name L stream A) (Layered B i K y stream A) := by
  have o : L.ok M.settings := by
    have := M.settings.block_ok ok (i := i - 1) (by have : i ≤ M.settings.layers.size := h.2; omega);
        rwa [Nat.sub_add_cancel h.1, hL] at this
  obtain ⟨-, ⟨o1, o2, -, o3⟩, -⟩ := of_decide_eq_true o
  have out : M.settings.outer i = L.outer := by rw [Settings.outer, if_neg h.1.ne', hL]
  have := Seats.named B
  unfold layer.V
  refine .require fun s => ?_
  have z := s; simp only [supported, decide_eq_true_eq, List.all_eq_true, List.forall_mem_cons] at z
  refine .one .weight fun w ⟨wn, wg, _⟩ => .one (.store (cellName i "middle") (Seats.groups B ++ [channels]) Names.bare)
      fun V ⟨Va, Vh⟩ =>
    (Does.innerNorm B i L hL z.1.1.1 o1 fun R r => ⟨⟨o3 R r, (z.2.2.2.2 ("routed_", R.half)
        (by simp [Model.halves, show L.router = _ from r])).1⟩,
      show Booked.has (name ++ ("/" ++ "router")) _ _ from String.append_assoc ▸
          b ("router", _) (by simp [layerGroups, show L.router = _ from r])⟩).bind
    fun inner l1 ⟨T1, ⟨d, C1, S1⟩, len, I1⟩ => (Does.feedForward B i o s b len).bind fun ⟨E, ts⟩ l2 ⟨T2, C2, I2⟩ =>
    (Does.outerNorm B i "end" out z.1.2.1 o2).bind fun next l3 ⟨T3, ⟨c, C3, S3⟩, xa, I3⟩ =>
    (Does.mapM (S := fun _ w l => l = [.weight w]) fun _ _ => Does.weight.mono fun _ _ => And.left).bind ?_
  rintro ws l4 ⟨all, -, e, f⟩
  have W {H post} := tells_weights (l := l4) (H := H) (post := post) (tabs := tailTabs B i) fun v m => by
    obtain ⟨q, a, u⟩ := List.mem_flatMap.1 (e ▸ m); obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem a
    exact ⟨_, List.mem_singleton.1 (f.get (f.length_eq ▸ lt) lt ▸ u)⟩
  refine .pure ⟨?_, ⟨xa, fun u m => (I3 u m).mono fun _ m => by simp [m]⟩, ts, inner.table, inner.hashed, c, d, rfl,
      S3.mono fun _ m => by simp [m],
    S1.mono fun _ m => by simp [m],
    by simpa [Clamps] using C1.append (C2.append (C3.append (W (H := fun _ => True) fun _ => id).2)),
    List.forall_mem_append.2 ⟨fun u m => (I2 u m).mono fun _ m => by simp [m], fun u m => (I1 u m).mono fun _ m => by simp [m]⟩⟩
  have data {x : Both} (p : K x) (q) (m : q ∈ Model.halves L) := by
    simpa only [Settings.bound, if_pos (z.2.2.2.2 q m).1] using (k x p).1 q m
  rw [List.append_nil, out, hL]
  refine (Tells.weight wg (n := ⟨.weight, i, "o"⟩) (g := channels :: [Model.query] :: keyCuts)
    (wn ▸ show Booked.has (name ++ ("/" ++ "o")) _ _ from String.append_assoc ▸ b ("o", _) (by simp [layerGroups])) <|
    .kept (Dict.valid _) (spells_channel B) (Seats.covers B (Va.1 ▸ Va.2.1) (by simp [Va.1])) (middleOf B i L y)
        (fun x p => .of_has ?_ Vh) <|
    T1.append (fun x p => ⟨p.2, (k x p.1.1.1).2⟩) (by simp [tailTabs, hL]) <|
    T2.append (fun x p => ⟨data p.1.1.1.1, p.1.2, p.2⟩) (by simp [tailTabs, hL]) <|
    T3.append (fun x p => p.2) (by simp [tailTabs, out]) (W fun x p => p.2).1).mono (fun _ => id) (by simp [tailKeys])
        (fun x _ => ?_) fun _ => id
  · exact ((p.1.2.1.carry.is (List.append_nil (Seats.groups B) ▸ (Seats.spells.mono (by simp)).append .nil)).mul
        (p.1.2.1.stream.is (spells_channel B))).add
      (Is.intCast.mul (((p.1.2.2.mono (by simp +contextual [List.subset_def])).mul
          (p.2.is (.one (by simp) (.one (by simp) (.one (by simp) (.one (by simp) (.one (by simp) .nil))))))).sums
        [(gA, [Model.query]), (hA, heads), (pA, [pair]), (cA, coordinate)] U (by simp [Dict.axes, queryAxes, keyAxes])))
  have zero (l) : Rules.Hold { zero := l } x.W ↔ ∀ a ∈ l, x.Zero a := by simp [Both.hold_iff]
  have whole (l) : Rules.Hold ⟨[], [], l⟩ x.W ↔ ∀ a ∈ l, x.Within a := by simp [Both.hold_iff]
  simp only [Rules.known, tailRulesOn, tailWhole, forwardRules, Ten.block, Block.halves, hL, out, Ints.held, cellName]
  cases L.router <;> simp only [routed, hold_all, zero, whole, Option.elim, Option.toList, List.map, List.forall_mem_cons,
      List.not_mem_nil,
    Option.mem_def, Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, forall_and, and_true, true_and] <;>
    constructor <;> intro h <;> casesm* _ ∧ _ <;> constructorm* _ ∧ _ <;> assumption
end
theorem Does.layer [Short] {name stream A} (ok : M.settings.ok) (h : 0 < i ∧ i ≤ layers) (hL : M.settings.block i = L)
    (b : LayerBooked name i L) :
    Does (layer.V name L stream A) (Layered B i (Based ((body M.settings).data B) ·.W)
        (Ints.held i "o/value" (tok B [gA, hA, pA, cA]) + 128) stream A) :=
  .layerOn B i _ ok h hL b (Dict.valid _) fun x k => ⟨fun q m => k.mono fun a u =>
    .tail _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le h.2), by
      simp only [Ten.data, if_neg h.1.ne', hL]
      rcases List.mem_cons.1 m with rfl | m
      · exact List.mem_append_left _ (List.mem_append_right _ u)
      · obtain ⟨R, r, rfl⟩ := List.mem_map.1 m
        exact List.mem_append_right _ (by rwa [Option.mem_toList.1 r])⟩)), fun j le =>
            k.data _ List.mem_cons_self [j] (.cons le .nil)⟩
variable {i} (h : 0 < i)
include h
theorem layer_iff : Rules.known (@Ten.layer M.settings batch i batch.reach) (promised M.settings batch i) x ↔
    Rules.known (headRules i) (keptWhole batch i) x ∧ Rules.known (tailRules batch i) (tailWhole batch i) x := by
  simp only [Rules.known, Ten.layer, source, if_neg h.ne', headRules, tailRules, tailRulesOn, middleOf, output, hold_all,
      List.forall_mem_cons]
  simp only [Both.hold_iff, promised, keptWhole, tailWhole, keptNeuron, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
      implies_true]
  tauto
omit [Setting] [Booked] in
theorem layer_tabs : headTabs i ++ tailTabs batch i ⊆ @Ten.tables M.settings batch i batch.reach := by
  simp only [headTabs, tailTabs, Ten.tables, source, if_neg h.ne', List.cons_append, List.nil_append, List.cons_subset,
      List.mem_cons, true_or, or_true, true_and]
  iterate 7 apply List.subset_cons_of_subset
  exact fun _ => id
end Readable.Direct
