-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/MemberTenText.lean: a text under range_check = keygen has one list of numbers. -/
import KL.DslWalkTen
import KL.MemberTransformerSame
namespace KL.Dsl
open Eval Eval.Int Walk
mutual
/-- What a text that passed against the first value may admit. -/
def Kin (all : Bool) : Value → Value → Prop
  | .int n, v => IsConstant n v
  | .node a x, v => ∃ y, v = .node a y ∧ KinFields x y
  | .list x, v => (all ∧ ∃ n, IsConstant n (.list x) ∧ IsConstant n v) ∨ ∃ y, v = .list y ∧ KinItems all x y
  | a, v => v = a
termination_by structural a => a
def KinItems (all : Bool) : List Value → List Value → Prop | [], y => y = [] | a :: x, y => ∃ b z, y = b :: z ∧ Kin all a b ∧ KinItems all x z
termination_by structural a => a
def KinFields : List (String × Value) → List (String × Value) → Prop | [], y => y = [] | (k, a) :: x, y => ∃ b z, y = (k, b) :: z ∧ Kin (spreads k) a b ∧ KinFields x z
termination_by structural a => a
end
variable {all : Bool}
theorem all_atom {n a} : IsConstant n (.atom a) ↔ a = .int n := by simp [IsConstant, Value.parts]
theorem all_node {n a x} : ¬IsConstant n (.node a x) := by simp [IsConstant, Value.parts]
theorem all_list {n} {x : List Value} : IsConstant n (.list x) ↔ ∀ v ∈ x, IsConstant n v := by
  induction x with | nil => simp [IsConstant, Value.parts, Value.partsOfItems] | cons a x ih => simp_all [IsConstant, Value.parts, Value.partsOfItems, or_imp, forall_and]
mutual
theorem Kin.refl {all} : ∀ a : Value, Kin all a a
  | .atom a => by cases a <;> simp [Kin, all_atom]
  | .node _ x => ⟨_, rfl, KinFields.refl x⟩ | .list x => .inr ⟨_, rfl, KinItems.refl x⟩
  | .byLayer .. | .size .. | .upTo .. | .secret | .once .. | .automaton .. | .choice .. | .times .. => rfl
theorem KinItems.refl {all} : ∀ x, KinItems all x x | [] => rfl | a :: x => ⟨_, _, rfl, Kin.refl a, KinItems.refl x⟩
theorem KinFields.refl : ∀ x, KinFields x x | [] => rfl | (_, a) :: x => ⟨_, _, rfl, Kin.refl a, KinFields.refl x⟩
end
mutual
theorem kin_of {σ all} : ∀ (a : Value) {p b c u}, admit all p a b = .ok u → Admits σ a c → Kin all b c
  | .atom a, _, b, c, _, h, k => by
    cases a
    case int n =>
      rw [admit] at h; rw [Admits] at k; obtain ⟨s, t | rfl⟩ := of_decide_eq_true (need_ok h); swap; · exact k
      have := s b (by cases b <;> simp [Value.parts]); cases b <;> simp at this
      exacts [this ▸ k, .inl ⟨t, n, s, k⟩]
    all_goals (rw [admit] at h; simp only [Admits] at k; exact k ▸ equal_ok h ▸ Kin.refl _; nofun)
  | .node a x, _, b, _, _, h, ⟨_, e, k⟩ => by
    cases b <;> simp only [admit] at h <;> try cases h
    split at h; swap; · cases h
    subst_vars; exact ⟨_, rfl, kinFields_of x h k⟩
  | .list x, _, b, _, _, h, ⟨_, e, k⟩ => by
    cases b <;> simp only [admit] at h <;> try cases h
    exact .inr ⟨_, e, kinItems_of x h k⟩
  | .byLayer .., _, _, _, _, h, _ | .size .., _, _, _, _, h, _ | .upTo .., _, _, _, _, h, _ | .secret, _, _, _, _, h, _ | .once .., _, _, _, _, h, _ | .automaton .., _, _, _, _, h, _ | .choice .., _, _, _, _, h, _ | .times .., _, _, _, _, h, _ => by simp only [admit] at h; cases h
theorem kinItems_of {σ all} : ∀ (x : List Value) {p y z u}, admitItems all p x y = .ok u → ItemsAdmit σ x z → KinItems all y z
  | [], _, [], _, _, _, k => k | [], _, _ :: _, _, _, h, _ | _ :: _, _, [], _, _, h, _ => by cases h
  | a :: x, _, _ :: _, _, _, h, ⟨_, _, e, p, q⟩ => let ⟨_, s, t⟩ := bind_ok h; ⟨_, _, e, kin_of a s p, kinItems_of x t q⟩
theorem kinFields_of {σ} : ∀ (x : List (String × Value)) {p y z u}, admitFields p x y = .ok u → FieldsAdmit σ x z → KinFields y z
  | [], _, [], _, _, _, k => k | [], _, _ :: _, _, _, h, _ | _ :: _, _, [], _, _, h, _ => by cases h
  | (_, a) :: x, _, (_, _) :: _, _, _, h, ⟨_, _, e, p, q⟩ => by
    obtain ⟨_, r, h⟩ := bind_ok h; obtain ⟨_, s, t⟩ := bind_ok h; cases of_decide_eq_true (need_ok r); exact ⟨_, _, e, kin_of a s p, kinFields_of x t q⟩
end
namespace Kin
@[simp] theorem atoms {a b} : Kin all (.atom a) (.atom b) ↔ a = b := by cases a <;> simp [Kin, all_atom, eq_comm]
@[simp] theorem atom_node {a b x} : ¬Kin all (.atom a) (.node b x) := by cases a <;> simp [Kin, all_node]
@[simp] theorem atom_secret {a} : ¬Kin all (.atom a) .secret := by cases a <;> simp [Kin, IsConstant, Value.parts]
@[simp] theorem word_list {a x} : ¬Kin all (.word a) (.list x) := by simp [Kin]
@[simp] theorem list_word {a x} : ¬Kin all (.list x) (.word a) := by simp [Kin, all_atom]
@[simp] theorem node_atom {a b x} : ¬Kin all (.node b x) (.atom a) := by simp [Kin]
@[simp] theorem secret {v} : Kin all .secret v ↔ v = .secret := by simp [Kin]
@[simp] theorem nodes {a b x y} : Kin all (.node a x) (.node b y) ↔ a = b ∧ KinFields x y := by simp [Kin, and_assoc, eq_comm]
@[simp] theorem fields_nil : KinFields [] [] := rfl
@[simp] theorem fields_cons {k l a b x y} : KinFields ((k, a) :: x) ((l, b) :: y) ↔ k = l ∧ Kin (spreads k) a b ∧ KinFields x y := by simp [KinFields, and_assoc, eq_comm]
theorem items : ∀ {x y}, KinItems all x y ↔ List.Forall₂ (Kin all) x y | [], _ => by simp [KinItems] | _ :: _, [] => by simp [KinItems] | _ :: x, _ :: y => by simp [KinItems, and_assoc, items (x := x) (y := y)]
@[simp] theorem lists {x y} : Kin false (.list x) (.list y) ↔ List.Forall₂ (Kin false) x y := by simp [Kin, items]
theorem mapped {α} {f : α → Value} (h : ∀ a b, Kin false (f a) (f b) ↔ a = b) {x y : List α} : Kin false (.list (x.map f)) (.list (y.map f)) ↔ x = y := by simp [h, List.forall₂_eq_eq_eq]
@[simp] theorem one {x y} : Kin false (list₁ x) (list₁ y) ↔ x = y := mapped (by simp)
@[simp] theorem two {x y} : Kin false (list₂ x) (list₂ y) ↔ x = y := mapped fun _ _ => one
@[simp] theorem three {x y} : Kin false (list₃ x) (list₃ y) ↔ x = y := mapped fun _ _ => two
theorem entries {n f g} (h : Kin all (along n f) (along n g)) (i) (m : i < n) : (all ∧ ∃ k, IsConstant k (f i) ∧ IsConstant k (g i)) ∨ Kin all (f i) (g i) :=
  h.imp (·.imp_right (·.imp fun _ k => ⟨all_list.1 k.1 _ (List.mem_map_of_mem (List.mem_range.2 m)), all_list.1 k.2 _ (List.mem_map_of_mem (List.mem_range.2 m))⟩)) fun ⟨_, e, k⟩ => by
    cases e; simp only [items, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same] at k; exact k i (List.mem_range.2 m)
theorem same {α n} {d : α} {x y : List α} (a : x.length = n) (b : y.length = n) (h : ∀ i < n, x.getD i d = y.getD i d) : x = y := List.ext_getElem (by omega) fun i p q => by simpa [p, q] using h i (by omega)
theorem vector {n x y} (h : Kin all (vector n x) (vector n y)) (a : x.length = n) (b : y.length = n) : x = y := same (d := 0) a b fun i m => by
  obtain ⟨-, k, p, q⟩ | p := h.entries i m; exacts [Atom.int.inj ((all_atom.1 p).trans (all_atom.1 q).symm), Atom.int.inj (atoms.1 p)]
theorem matrix {n m x y} (h : Kin all (matrix n m x) (matrix n m y)) (a : x.length = n ∧ ∀ r ∈ x, r.length = m) (b : y.length = n ∧ ∀ r ∈ y, r.length = m) : x = y := same (d := []) a.1 b.1 fun i l =>
  vector ((h.entries i l).elim .inl id) (a.2 _ (by simp [a.1, l])) (b.2 _ (by simp [b.1, l]))
attribute [local simp] nat real orNone spreads
@[simp] theorem nats {x y} : Kin all (orNone nat x) (orNone nat y) ↔ x = y := by cases x <;> cases y <;> simp
@[simp] theorem ints {x y} : Kin all (orNone .int x) (orNone .int y) ↔ x = y := by cases x <;> cases y <;> simp
@[simp] theorem format {x y : Format} : Kin all x.written y.written ↔ x = y := by cases x <;> cases y <;> simp [Format.written]
@[simp] theorem clamped {x y : Clamped} : Kin all x.written y.written ↔ x = y := by obtain ⟨_, _, _ | _ | _⟩ := x <;> obtain ⟨_, _, _ | _ | _⟩ := y <;> simp [Clamped.written, Flag.word]
@[simp] theorem code {x y : ByteCode} : x.word = y.word ↔ x = y := by cases x <;> cases y <;> decide
@[simp] theorem norm {x y : RMSNorm} : Kin all x.written y.written ↔ x = y := by cases x; cases y; simp [RMSNorm.written, -orNone]
@[simp] theorem coded {x y : CodedLinear} : Kin all x.written y.written ↔ x = y := by obtain ⟨_, _, _ | _⟩ := x <;> obtain ⟨_, _, _ | _⟩ := y <;> simp [CodedLinear.written]
@[simp] theorem linear {x y} : Kin all (linear x) (linear y) ↔ x = y := by simp [Int.linear]
@[simp] theorem embedding {x y : Embedding} : Kin all x.written y.written ↔ x = y := by cases x; cases y; simp [Embedding.written]
@[simp] theorem head {x y : Int.Head} : Kin all x.written y.written ↔ x = y := by
  obtain ⟨_ | _, _⟩ := x <;> obtain ⟨_ | _, _⟩ := y <;> simp [Int.Head.written, -orNone] <;> simp [Int.linear, CodedLinear.written]
@[simp] theorem used {x y : UsedTokens} : Kin all x.written y.written ↔ x = y := by cases x <;> cases y <;> simp [UsedTokens.written]
@[simp] theorem curve {x y : BitCurve} {m n} : Kin all (x.written m) (y.written n) ↔ x = y ∧ m = n := by
  obtain ⟨_, _, _ | ⟨⟨⟩⟩, _⟩ := x <;> obtain ⟨_, _, _ | ⟨⟨⟩⟩, _⟩ := y <;> cases m <;> cases n <;> simp [BitCurve.written] <;> tauto
@[simp] theorem exp {x y : ExpTable} : Kin all x.written y.written ↔ x = y := by cases x <;> cases y <;> simp [ExpTable.written] <;> simp [BitCurve.written]
@[simp] theorem sigmoid {x y : SigmoidTable} : Kin all x.written y.written ↔ x = y := by cases x <;> cases y <;> simp [SigmoidTable.written] <;> simp [BitCurve.written]
@[simp] theorem softmax {x y : Softmax} : Kin all x.written y.written ↔ x = y := by
  obtain ⟨a, _ | ⟨⟨⟩⟩⟩ := x <;> obtain ⟨b, _ | ⟨⟨⟩⟩⟩ := y <;> simp [Softmax.written]; exacts [by cases a <;> simp [ExpTable.written, BitCurve.written], by cases b <;> simp [ExpTable.written, BitCurve.written]]
theorem rope {x y : Option RoPE} (near : ∀ R ∈ x, R.nearest) : Kin all (orNone (·.written) x) (orNone (·.written) y) ↔ x = y := by
  obtain _ | ⟨_ | _, _ | _⟩ := x <;> obtain _ | ⟨_ | _, _ | _⟩ := y <;> simp [RoPE.nearest] at near <;> simp [RoPE.written, AngleTable.fields, and_assoc]
@[simp] theorem late {x y : Option LogPosition} : Kin all (orNone (·.written) x) (orNone (·.written) y) ↔ x = y := by obtain _ | ⟨⟨⟩⟩ := x <;> obtain _ | ⟨⟨⟩⟩ := y <;> simp [LogPosition.written]
@[simp] theorem piece {x y : PiecewiseCurve} : Kin false x.written y.written ↔ x = y := by cases x; cases y; simp [PiecewiseCurve.written]
theorem bound {n} {x y : SpectralBound} (h : Kin all (x.written n) (y.written n)) (a : ∀ l, x = .given l → l.length = n) (b : ∀ l, y = .given l → l.length = n) : x = y := by
  cases x <;> cases y <;> first | rfl | exact congrArg _ (h.vector (a _ rfl) (b _ rfl)) | simp [SpectralBound.written, Int.vector, along] at h
theorem attention {x y : Attention} (h : Kin all x.written y.written) (a : x.Shaped) (b : y.Shaped) (near : ∀ R ∈ x.pos, R.nearest) : x = y := by
  have mask (u v : Option ℕ) : Kin false (u.elim (.word "causal") fun n => .node "chunked" [("length", .int n)]) (v.elim (.word "causal") fun n => .node "chunked" [("length", .int n)]) ↔ u = v := by cases u <;> cases v <;> simp
  cases x; cases y; simp [Attention.written, rope near, mask, -orNone] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, p, q, rfl, rfl, rfl, r, s, rfl, rfl, rfl, t, rfl, rfl, rfl, rfl, rfl⟩ := h
  simp only [Attention.Shaped, List.forall_mem_cons] at a b
  rw [p.matrix a.2.1.1 b.2.1.1, q.matrix a.2.2.1.1 b.2.2.1.1, r.bound a.2.1.2 b.2.1.2, s.bound a.2.2.1.2 b.2.2.1.2, t.vector a.1.2 b.1.2]
@[simp] theorem residual {x y} : KinFields (Residual.fields x) (Residual.fields y) ↔ x = y := by obtain _ | ⟨⟨⟩⟩ := x <;> obtain _ | ⟨⟨⟩⟩ := y <;> simp [Residual.fields]
theorem mlp {x y : MLP} {u v} (h : Kin all (x.written u) (y.written v)) (a : x.Shaped ∧ x.act = .piecewise x.act.steps x.act.pieces) (b : y.Shaped) : x = y ∧ u = v := by
  obtain ⟨_, _, _, _ | _, _⟩ := x <;> obtain ⟨_, _, _, _ | _, _⟩ := y <;> cases a.2 <;> simp [MLP.written, Activation.written, ← Prod.ext_iff, List.forall₂_eq_eq_eq] at h
  obtain ⟨rfl, rfl, p, ⟨rfl, q⟩, rfl, rfl, r, rfl⟩ := h
  rw [p.vector a.1.2.1 b.2.1, r.vector a.1.2.2.1 b.2.2.1, same (d := default) (a.1.2.2.2 _ _ rfl) (b.2.2.2 _ _ rfl) fun i m => by simpa using q.entries i m]; exact ⟨rfl, rfl⟩
theorem neurons {x y : FeedForward} (h : Kin all x.written y.written) (a : ∀ M ∈ x.mlp :: x.routed.toList.map (·.expert), M.Shaped ∧ M.act = .piecewise M.act.steps M.act.pieces) (b : y.mlp.Shaped) (c : ∀ R ∈ y.routed, R.expert.Shaped) : x = y := by
  obtain ⟨_, _ | ⟨⟨⟩⟩, _⟩ := x <;> obtain ⟨_, _ | ⟨⟨⟩⟩, _⟩ := y <;> simp [FeedForward.written] at h
  · simpa using h.mlp (a _ (.head _)) b
  iterate 2 · simp [MLP.written] at h
  obtain ⟨rfl, rfl, rfl, p, q, rfl⟩ := h
  rw [(p.mlp (a _ (.tail _ (.head _))) (c _ rfl)).1, (q.mlp (a _ (.head _)) b).1]
theorem ends {x y : Ends} (h : List.Forall₂ (Kin false ·.2 ·.2) x.fields y.fields) : x = y := by
  obtain ⟨_ | _, _, _, _, _, _ | _, _⟩ := x <;> obtain ⟨_ | _, _, _, _, _, _ | _, _⟩ := y <;> simpa [Ends.fields] using h
end Kin
variable {m : Model} {x : Numbers} {N : Network Transformer.scheme}
theorem Model.kin (h : m.numbers = .ok x) (k : N.Instantiates m) : N.ends.toEnds = x.ends ∧ List.Forall₂ (Kin false) x.written (N.layers.map (.list <| ·.map Transformer.scheme.written)) := by
  obtain ⟨-, σ, p, q, -⟩ := k
  obtain ⟨_, -, h⟩ := bind_ok h; obtain ⟨_, b, h⟩ := bind_ok h; obtain ⟨_, c, h⟩ := bind_ok h; obtain ⟨_, d, h⟩ := bind_ok h; obtain ⟨_, -, h⟩ := bind_ok h
  replace b := need_ok b; have len : x.written.length = m.layers.items.length := by cases h; simp [Numbers.written]
  rw [show _ = x from Except.ok.inj h] at c d; clear * - b c d len p q
  generalize m.layers = L at b c d len p; cases L <;> try cases b
  have two : ∀ {l u v : List Value}, l.length = u.length → (∀ z ∈ l.zip u, ∃ s, admit false s z.1 z.2 = .ok ()) → ItemsAdmit σ l v → List.Forall₂ (Kin false) u v := by
    intro l; induction l with
    | nil => rintro (_ | _) _ ⟨⟩ - rfl; exact .nil
    | cons a l ih => rintro (_ | _) _ e z ⟨_, _, rfl, r, s⟩; exacts [(nomatch e), .cons (kin_of a (z _ (.head _)).choose_spec r) (ih (Nat.succ.inj e) (fun y j => z y (.tail _ j)) s)]
  have all := two (by simpa [Value.items] using len.symm) (fun z k => let ⟨i, e⟩ := List.mem_iff_getElem?.1 k; ⟨_, forM_ok d (z, i) (List.mk_mem_zipIdx_iff_getElem?.2 e)⟩) p
  rw [← len, all.length_eq, List.length_map] at c
  refine ⟨(Kin.ends (x := x.ends) (y := N.ends.toEnds) (List.forall₂_iff_zip.2 ⟨rfl, fun {f g} z => kin_of _ (forM_ok c f (List.of_mem_zip z).1) (σ := σ) ?_⟩)).symm, all⟩
  suffices e : f.1 = g.1 by rw [e]; exact q g (List.of_mem_zip z).2
  revert z; simp only [Ends.fields, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false, or_imp]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro ⟨rfl, rfl⟩; rfl)
theorem Model.keygen (h : m.numbers = .ok x) (k : N.Instantiates m) : N.ends.keygen := (Model.kin h k).1 ▸ List.all_eq_true.1 (Model.numbers_ok h).1 _ (.head _)
end KL.Dsl
namespace KL.Eval.Int
variable {x : Numbers}
theorem Numbers.rule (h : x.offered) {l} (m : l ∈ x.layers) : ∀ r ∈ l.1.rules x ++ l.2.rules x, r.1 := fun r k =>
  let ⟨i, e⟩ := List.mem_iff_getElem?.1 m; List.all_eq_true.1 h (r.1, s!"layer {i}, {r.2}") (List.mem_append_right _ (List.mem_flatMap.2 ⟨(l, i), List.mk_mem_zipIdx_iff_getElem?.2 e, List.mem_map.2 ⟨r, k, rfl⟩⟩))
theorem MLP.shaped {M : MLP} {s} (h : ∀ r ∈ M.rules s, r.1) : M.Shaped ∧ M.act = .piecewise M.act.steps M.act.pieces := by
  simp only [rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at h; obtain ⟨-, a, b, c, d, -, e, -⟩ := h
  exact ⟨⟨⟨_, a.1⟩, b.1, by rw [e.1]; simp; omega, fun _ _ u => by rw [← d.1, u]; rfl⟩, c⟩
/-- What is offered has lists of the right lengths. -/
theorem Numbers.shaped (h : x.offered) {l} (m : l ∈ x.layers) : (l.1.Shaped ∧ ∀ R ∈ l.1.pos, R.nearest) ∧ ∀ M ∈ l.2.mlp :: l.2.routed.toList.map (·.expert), M.Shaped ∧ M.act = .piecewise M.act.steps M.act.pieces := by
  obtain ⟨a, b⟩ := List.forall_mem_append.1 (rule h m); have all := List.all_eq_true.1 h
  have dv : x.heads.2 ∣ x.heads.1 := of_decide_eq_true (all _ (.tail _ (.tail _ (.tail _ (.head _)))))
  simp only [Attention.rules, FeedForward.rules, List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq] at a b
  obtain ⟨-, e, -, p, -, -, -, s, t, -⟩ := a
  have bound {B : SpectralBound} {n} (k : B = .none ∨ B = .given B.list ∧ B.list.length = n) (y) (u : B = .given y) : y.length = n := by subst u; exact (k.resolve_left nofun).2
  refine ⟨⟨⟨⟨by rwa [← e] at dv, s.2.2⟩, by simp only [List.forall_mem_cons]; exact ⟨⟨s.1, bound t.1⟩, ⟨s.2.1, bound t.2⟩, nofun⟩⟩, fun R k => ?_⟩, List.forall_mem_cons.2 ⟨MLP.shaped b.1.1, List.forall_mem_map.2 fun R k => ?_⟩⟩
  · exact all (_, _) (List.mem_append_left _ (List.mem_append_right _ (by rw [← p.resolve_left (by simp [show l.1.pos = _ from k]), k]; exact .tail _ (.head _))))
  · rw [Option.mem_toList.1 k] at b; exact MLP.shaped fun r j => b.2 r (List.mem_append_left _ j)
end KL.Eval.Int
namespace KL.Eval.Transformer
open Dsl KL.Eval.Int
/-- **An instance in range has the numbers that the walk read.** -/
theorem written_of {m : Model} {x N} (h : m.numbers = .ok x) (k : N.Instantiates m) (b : KeygenBounds N) : Written x N := by
  obtain ⟨e, l⟩ := Model.kin h k
  simp only [Numbers.written, List.forall₂_map_left_iff, List.forall₂_map_right_iff] at l
  refine ⟨e, List.forall₂_iff_get.2 ⟨l.length_eq.symm, fun i p q => ?_⟩⟩
  obtain ⟨A, W, B, own, r, f, u, a, c, d⟩ := b.1 i p; have s := Numbers.shaped (Model.numbers_ok h).1 (List.getElem_mem q); have y := l.get q p
  simp only [List.get_eq_getElem, (List.getElem?_eq_some_iff.1 u).2, List.map, Kin.lists, List.forall₂_cons] at y ⊢
  exact ⟨W, own, r, f, by rw [y.1.attention s.1.1 a.1 s.1.2, y.2.1.neurons s.2 c.1 fun R j => (d R j).1]⟩
end KL.Eval.Transformer
