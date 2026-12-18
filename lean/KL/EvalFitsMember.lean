-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalFitsMember.lean: the models of a member's text are members of the spec, for texts that pass Tight and models that are Unpadded. -/
import KL.EvalFits
import KL.EvalTop
import KL.EvalRequireSame
import KL.DslFits
namespace KL.Dsl
open Value Eval
variable {ρ : String → Value} {K : List String} {S : Dsl.Scheme}
/-- A value of the text and the network's at its place. -/
structure Like (ρ : String → Value) (S : Dsl.Scheme) (K : List String) (m v : Value) : Prop where
  (admits : Admits ρ m v) (spelt : ∀ p ∈ m.parts, p.spelt S K) (regular : Written S v)
namespace Like
variable {m v : Value} (h : Like ρ S K m v)
theorem none : Like ρ S K (.word "none") (.word "none") := ⟨rfl, List.forall_mem_singleton.2 rfl, List.forall_mem_singleton.2 trivial⟩
theorem lookup {name key} : ∀ {l own}, FieldsAdmit ρ l own → let a := field (.node name l) key; let b := field (.node name own) key
    a = .word "none" ∧ b = .word "none" ∨ (key, a) ∈ l ∧ (key, b) ∈ own ∧ Admits ρ a b
  | [], _, rfl => .inl ⟨rfl, rfl⟩
  | (k, _) :: _, _, ⟨_, _, rfl, a, b⟩ => by
    have := lookup (name := name) (key := key) b; simp only [field, List.lookup_cons] at this ⊢
    by_cases e : key = k
    · subst e; simp [a]
    · rw [beq_false_of_ne e]; exact this.imp_right fun y => ⟨.tail _ y.1, .tail _ y.2.1, y.2.2⟩
include h
theorem bare : Like ρ S K m.bare v ∧ m.bare.bare = m.bare ∧ v.bare = v := by
  refine ⟨⟨Admits.bare h.1, fun p i => h.2 p (bare_parts i), h.3⟩, ?_, ?_⟩
  · have := h.2 m (self_part m); cases m <;> first | rfl | exact of_decide_eq_true this
  · have := h.3 v (self_part v); cases v <;> first | rfl | exact this.elim
variable (b : m.bare = m)
include b
theorem kind : (∃ name l own, m = .node name l ∧ v = .node name own ∧ FieldsAdmit ρ l own) ∨ (∀ n, m.isNode n = false ∧ v.isNode n = false ∧ m.field n = .word "none" ∧ v.field n = .word "none") ∧
    ∀ w ≠ "all", m.isWord w = v.isWord w := by
  have k := h.1; have s := h.2 m (self_part m)
  cases m with
  | node => obtain ⟨_, e, k⟩ := k; exact .inl ⟨_, _, _, rfl, e, k⟩
  | list => obtain ⟨_, rfl, -⟩ := k; exact .inr ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
  | atom a =>
    by_cases l : v.isList; swap; · rw [atom_eq k l]; exact .inr ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩
    cases v <;> cases l; cases a <;> first | exact .inr ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ | cases k
  | secret =>
    obtain rfl | k := k; · exact .inr ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun w e => by simp [isWord, e.symm]⟩
    rcases v with a | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> (try cases a) <;> first | exact .inr ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => rfl⟩ | exact (k rfl).elim
  | once => have := congrArg sizeOf b; simp [Value.bare] at this
  | byLayer => exact k.elim
  | _ => cases s
theorem isNode (n) : m.isNode n = v.isNode n := by obtain ⟨_, _, _, rfl, rfl, -⟩ | k := h.kind b; exacts [rfl, (k.1 n).1.trans (k.1 n).2.1.symm]
theorem isWord (w) (e : w ≠ "all") : m.isWord w = v.isWord w := by obtain ⟨_, _, _, rfl, rfl, -⟩ | k := h.kind b; exacts [rfl, k.2 w e]
theorem field (key) : Like ρ S K (m.field key) (v.field key) ∧ (key ∈ sizeKeys → v.field key = m.field key) ∧ (key ∈ ["expert", "shared"] → (m.field key).bare = m.field key) := by
  obtain ⟨_, _, _, rfl, rfl, k⟩ | k := h.kind b; swap; · rw [(k.1 key).2.2.1, (k.1 key).2.2.2]; exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨x, y⟩ | ⟨x, y, k⟩ := lookup k; · rw [x, y]; exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  have s := of_decide_eq_true (List.all_eq_true.1 (h.2 _ (.head _)) _ x); have r := Written.node.1 h.3 _ y
  exact ⟨⟨k, fun p i => h.2 p (.tail _ (parts_field x i)), r.2⟩, fun i => size_eq (s.2.1 i) i r.1 k, s.2.2⟩
theorem size (key) (i : key ∈ sizeKeys := by decide) : Cost.size v key = Cost.size m key := congrArg Value.most ((h.field b key).2.1 i)
theorem plain (key) : Like ρ S K (Cost.plain m key) (Cost.plain v key) ∧ (Cost.plain m key).bare = Cost.plain m key := by
  have e (x : Value) : Cost.plain x key = (x.field key).bare := by unfold Cost.plain; cases x.field key <;> rfl
  have := (h.field b key).1.bare; rw [e, e, this.2.2]; exact ⟨this.1, this.2.1⟩
theorem hidden (role) (i : role ∈ ["expert", "shared"] := by decide) : Cost.hidden v role = Cost.hidden m role := (h.field b role).1.size ((h.field b role).2.2 i) _
end Like
theorem costs_eq {l own : List Value} (h : List.Forall₂ (fun m v => Like ρ S K m v ∧ m.bare = m) l own) (T st) :
    (Cost.has T st own = Cost.has T st l ∧ Cost.steps T st own = Cost.steps T st l) ∧ Cost.partings T own = Cost.partings T l ∧ Cost.causal own = Cost.causal l := by
  have k (n) : own.any (·.isNode n) = l.any (·.isNode n) ∧ Like ρ S K (Cost.block l n) (Cost.block own n) ∧ (Cost.block l n).bare = Cost.block l n := by
    unfold Cost.block
    induction h with
    | nil => exact ⟨rfl, .none, rfl⟩
    | cons a _ ih => simp only [List.any_cons, List.find?_cons, ← a.1.isNode a.2, ih.1, true_and]; split; exacts [a, ih.2]
  have size (n key) (i : key ∈ sizeKeys) := (k n).2.1.size (k n).2.2 key i; have hidden (n key) (i : key ∈ ["expert", "shared"]) := (k n).2.1.hidden (k n).2.2 key i
  have p (n key) := (k n).2.1.plain (k n).2.2 key; have node (n key x) := ((p n key).1.isNode (p n key).2 x).symm; have word (n key x) (e : x ≠ "all") := ((p n key).1.isWord (p n key).2 x e).symm
  have up (n) := have e := (k n).2.1.field (k n).2.2 "expert"; have u := e.1.plain (e.2.2 (by decide)) "up"; u.1.size u.2 "bytes"
  have causal : Cost.causal own = Cost.causal l := word _ _ _ (by decide)
  have dense : Cost.dense own = Cost.dense l := by simp (disch := decide) only [Cost.dense, size, hidden]
  refine ⟨⟨funext fun x => ?_, funext₃ fun _ _ x => ?_⟩, by rw [Cost.partings, dense]; rfl, causal⟩
  · cases x <;> simp (disch := decide) only [Cost.has, (k _).1, causal, size, node, word]
  · cases x <;> simp (disch := decide) only [Cost.steps, dense, size, hidden, up]
mutual
theorem Written.rewrite {f : Value → Value} (k : ∀ x, ¬(∃ e, x = .byLayer e) → f x = x) : (v : Value) → Written S v → v.rewrite f = v
  | .node _ l, h => by rw [Value.rewrite, fields_same k l fun x i => (Written.node.1 h x i).2]; exact k _ nofun
  | .list l, h => by rw [Value.rewrite, items_same k l (Written.list.1 h)]; exact k _ nofun
  | .atom _, _ | .secret, _ => k _ nofun
  | .byLayer _, h | .size .., h | .upTo .., h | .once .., h | .automaton .., h | .choice .., h | .times .., h => (h _ (.head _)).elim
theorem items_same {f : Value → Value} (k : ∀ x, ¬(∃ e, x = .byLayer e) → f x = x) : (l : List Value) → (∀ x ∈ l, Written S x) → rewriteItems f l = l
  | [], _ => rfl
  | x :: l, h => by rw [rewriteItems, Written.rewrite k x (h _ (.head _)), items_same k l fun y i => h y (.tail _ i)]
theorem fields_same {f : Value → Value} (k : ∀ x, ¬(∃ e, x = .byLayer e) → f x = x) : (l : List (String × Value)) → (∀ x ∈ l, Written S x.2) → rewriteFields f l = l
  | [], _ => rfl
  | (_, x) :: l, h => by rw [rewriteFields, Written.rewrite k x (h _ (.head _)), fields_same k l fun y i => h y (.tail _ i)]
end
theorem Written.inLayer {v i} (h : Written S v) : v.inLayer i = v := h.rewrite (fun x k => by split; exacts [(k ⟨_, rfl⟩).elim, rfl]) v
theorem Written.atom {a} : Written S (.atom a) := List.forall_mem_singleton.2 trivial
theorem Written.secret : Written S .secret := List.forall_mem_singleton.2 trivial
end KL.Dsl
namespace KL.Eval
open Dsl
variable {S : Scheme} {N : Network S}
/-- An instance keeps the require lines that the text keeps. -/
theorem Network.Instantiates.keeps (W : S.Writes) {member : Model} {K} (spelt : member.spelt K) (h : N.Instantiates member) {most step lines} (k : member.KeepsAll most step lines) : N.written.KeepsAll most step lines := by
  obtain ⟨⟨name, keys⟩, ρ, rows, ends, -⟩ := h; obtain ⟨⟨wide, listed, each⟩, spelt⟩ := of_decide_eq_true spelt; rw [name] at spelt
  obtain ⟨m, e⟩ : ∃ m, member.layers = .list m := by revert listed; cases member.layers <;> simp [Value.isList]
  rw [e] at rows spelt each; obtain ⟨long, rows⟩ := List.forall₂_iff_get.1 (itemsAdmit_forall.1 rows); rw [List.length_mapIdx] at long
  have deep : member.depth = m.length := by rw [Model.depth, e]; rfl
  have width : N.written.width = member.width := by
    obtain f | f := N.written.look "d_model"
    · have f := (List.mem_cons.1 f).resolve_left fun c => absurd (Prod.mk.inj c).1 (by decide); have a := ends _ f
      unfold Model.width at wide ⊢; generalize member.field "d_model" = x at *; cases x <;> cases wide; exact size_eq (key := "d_model") rfl (by decide) (W.ends _ _ f).2.1 a
    · exact f.2.trans ((member.look _).resolve_left fun g => f.1 (keys (List.mem_map.2 ⟨_, g, rfl⟩))).2.symm
  have row (i) : List.Forall₂ (fun a v => Like ρ S.numerics K a v ∧ a.bare = a) (member.blocks i) (N.written.blocks i) := by
    have r := W.layer (N := N); rw [Model.blocks, e]; change List.Forall₂ _ ((m.getD i _).inLayer i).items (Value.inLayer i ((N.layers.map (Value.list <| ·.map S.written)).getD i (.list []))).items
    generalize N.layers.map _ = own at *
    by_cases c : i < m.length; swap; · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]; exact .nil
    have a : Admits ρ (m[i].inLayer i) (own[i]'(long ▸ c)) := by simpa using rows i (by simpa) (long ▸ c)
    have s := spelt _ (List.mem_append_left _ (List.getElem_mem c)) i (by omega); have l := List.all_eq_true.1 each _ (List.getElem_mem c); have r := r _ (List.getElem_mem (long ▸ c))
    rw [List.getD_eq_getElem _ _ c, List.getD_eq_getElem _ _ (long ▸ c), r.inLayer]
    generalize m[i] = x, own[i]'_ = y at *; cases x <;> cases l; obtain ⟨_, rfl, a⟩ := a
    exact List.forall₂_iff_zip.2 ((List.forall₂_iff_zip.1 (itemsAdmit_forall.1 a)).imp_right fun k _ _ j => have z := List.of_mem_zip j
      ⟨⟨k j, fun p i => s p (.tail _ (Value.parts_item z.1 i)), Written.list.1 r _ z.2⟩, of_decide_eq_true (List.all_eq_true.1 (s _ (.head _)) _ z.1)⟩)
  have c i := costs_eq (row i) S.numerics step
  have depth : N.written.depth = member.depth := (deep.trans long).symm
  unfold Model.KeepsAll Model.counts Cost.counts at *; rw [name] at k
  simpa only [show N.written.scheme = S.numerics from rfl, width, depth, fun i => (c i).1.1, fun i => (c i).1.2, fun i => (c i).2.1, fun i => (c i).2.2] using k

/-! ## The four schemes -/
theorem free {T k v} (h : (scalar T k || angled T k) = false) : Ranked T k v := by cases v <;> simp_all [Ranked, Arrayed]
theorem lone {T k a} : Ranked T k (.atom a) := trivial
local macro "sees" "[" l:Lean.Parser.Tactic.simpLemma,+ "]" : tactic => `(tactic| simp (disch := decide) only [$l,*, Written.node, Written.list, Written.atom, Written.secret, free, lone, List.forall_mem_cons, List.forall_mem_map,
  List.not_mem_nil, List.cons_append, List.nil_append, Option.elim, Sum.elim_inl, Sum.elim_inr, array, array₂, array₃, format, Value.int, Value.word, and_self, and_true, true_and, implies_true, false_imp_iff, String.reduceNe, ite_true, ite_false, Bool.false_eq_true, *])
theorem used {T a b} : Written T (usedTokens a b) := by unfold usedTokens; dsimp only; split_ifs <;> sees [lone]
theorem Hybrid.writes : Hybrid.scheme.Writes := by
  refine ⟨fun ⟨b, _, _⟩ => ?_, fun E => ?_, fun _ => nofun⟩
  · change Written .hybrid (Hybrid.Block.written _)
    rcases b with M | A | E
    · sees [Block.written, Mamba2.fields, linearText, codedLinearText, rmsNormText]
    · cases e : A.softmax <;> sees [Block.written, Attention.fields, linearText, codedLinearText, rmsNormText]
    · cases e : E.three_bytes <;> sees [Block.written, MoE.fields, linearText, codedLinearText, rmsNormText]
  · change ∀ x ∈ Ends.fields E, _ ∧ Ranked .hybrid _ _ ∧ Written .hybrid _
    sees [Ends.fields, rmsNormText, used, embeddingAndHead]
theorem General.writes : General.scheme.Writes := by
  have some (x) : Written .general (Option.elim x (.word "none") Value.int) := by cases x <;> sees [lone]
  simp only [Option.elim, Value.word] at some
  have head (N : HeadScale) (n) : Written .general (N.written n) := by cases N <;> sees [HeadScale.written]
  have out (N : OutScale) (n) : Written .general (N.written n) := by cases N <;> sees [OutScale.written, linear]
  refine ⟨fun b => ?_, fun E => ?_, fun _ => nofun⟩
  · rcases b with A | M
    · change Written .general A.written; cases e : A.pos <;> cases f : A.mask <;> sees [Attention.written, RoPE.written, RMSNorm.written, linear, coded]
    · change Written .general M.written; sees [TiledMLP.written, Router.written, RMSNorm.written, linear, coded]
  · change ∀ x ∈ Ends.written E, _ ∧ Ranked .general _ _ ∧ Written .general _
    sees [Ends.written, RMSNorm.written, used, embeddingAndHead]
theorem Bf16.writes : Bf16.scheme.Writes := by
  have norm (N : RMSNorm) : Written .bf16 N.written := by cases e : N.dim <;> sees [RMSNorm.written]
  have rope (R : RoPE) : Written .bf16 R.written := by cases e : R.scaling <;> cases f : R.period <;> sees [RoPE.written, optional, decimal]
  refine ⟨fun ⟨_, b⟩ => ?_, fun E => ?_, fun b => List.forall_mem_singleton.2 ⟨by simp, norm _⟩⟩
  · change Written .bf16 b.written
    rcases b with A | _ | _ | _ | _
    · rcases e : A.pos with (_ | _) | _ | _ <;> cases f : A.mask <;> cases g : A.kv_map <;> sees [Sublayer.written, Attention.written, LogPosition.written, RotaryTable.written, optional, decimal]
    all_goals sees [Sublayer.written, MoE.written, Mamba2.written, LatentMoE.written, writtenSiluMLP, writtenRelu2MLP, flag]
  · by_cases u : E.used_tokens = E.vocab <;> sees [scheme, schemeWith]
namespace Int
theorem form_ok (x : Format) : Written .transformer x.written := by cases x <;> sees [Format.written, nat]
theorem norm_ok (x : RMSNorm) : Written .transformer x.written := by rcases x with ⟨_, _, _, _, _, _ | _⟩ <;> sees [RMSNorm.written, Clamped.written, nat, orNone]
theorem curve_ok (x : BitCurve) (n) : Written .transformer (x.written n) := by cases n <;> cases e : x.cells <;> sees [BitCurve.written, nat, orNone, list₁, list₂, list₃]
theorem exp_ok (x : ExpTable) : Written .transformer x.written := by cases x <;> sees [curve_ok, ExpTable.written, nat]
theorem gate_ok (x : SigmoidTable) : Written .transformer x.written := by cases x <;> sees [curve_ok, SigmoidTable.written, nat]
theorem soft_ok (x : Softmax) : Written .transformer x.written := by cases e : x.blockwise <;> sees [exp_ok, Softmax.written, nat, list₁]
theorem bound_ok (x : SpectralBound) (n) : Written .transformer (x.written n) := by cases x <;> sees [SpectralBound.written, vector, Int.along]
theorem rope_ok (x : RoPE) : Written .transformer x.written := by
  rcases x with ⟨_ | ⟨_, _ | _⟩, _ | _⟩ <;> sees [RoPE.written, AngleTable.fields, nat, real, orNone, Int.along, vector, list₁] <;> simp +decide [Ranked, Arrayed, Value.rank]
theorem act_ok (x : Activation) (n) : Written .transformer (x.written n) := by cases x <;> sees [Activation.written, PiecewiseCurve.written, nat, Int.along, matrix, vector, list₁]
theorem mlp_ok (x : MLP) (r) : Written .transformer (x.written r) := by cases r <;> sees [form_ok, norm_ok, act_ok, MLP.written, Residual.fields, CodedLinear.written, linear, nat, orNone, vector, Int.along]
theorem or_ok {α} {f : α → Value} {x a} (h : ∀ y, Written .transformer (f y)) : Written .transformer (Option.elim x (.word a) f) := by cases x; exacts [.atom, h _]
theorem attention_ok (A : Attention) : Written .transformer A.written := by
  have a := or_ok (x := A.pos) (a := "none") rope_ok
  have b := or_ok (x := A.temperature) (a := "none") (f := (·.written)) fun _ => by sees [LogPosition.written, nat, real]
  have c := or_ok (x := A.mask) (a := "causal") (f := fun n => .node "chunked" [("length", nat n)]) fun _ => by sees [nat]
  simp only [Attention.written, orNone, Written.node, List.forall_mem_cons, a, b, c]; clear a b c
  sees [form_ok, norm_ok, soft_ok, bound_ok, Clamped.written, CodedLinear.written, linear, nat, matrix, vector, Int.along]
end Int
open Int in
theorem Transformer.writes : Transformer.scheme.Writes := by
  have := form_ok; have := norm_ok; have := gate_ok; have := mlp_ok
  refine ⟨fun b => ?_, fun E => ?_, fun _ => nofun⟩
  · rcases b with ⟨A, _⟩ | ⟨B, _⟩
    · exact attention_ok A
    · change Written .transformer B.written; cases e : B.routed <;> sees [FeedForward.written, Residual.fields, linear, nat, orNone]
  · change ∀ x ∈ Ends.fields E.toEnds, _ ∧ Ranked .transformer _ _ ∧ Written .transformer _
    have tokens (x : UsedTokens) : Written .transformer x.written := by cases x <;> sees [UsedTokens.written, nat]
    have head (x : Int.Head) : Written .transformer x.written := by rcases x with ⟨_ | _, _ | _, _⟩ <;> sees [Int.Head.written, CodedLinear.written, linear, nat, orNone]
    simp (disch := decide) only [Ends.fields, List.forall_mem_cons, free]; sees [Embedding.written, nat]

/-! ## Members -/
/-- The fields that variables of values stand in. -/
def varied (family : Model) : List String := family.value.parts.flatMap fun x => (x.fields.filter (·.2.varies)).map (·.1)
/-- **The test on the two texts**: sizes are atoms, variables of values stand in fields, no integer stands for an array where the class has such a variable, in bf16 d_model is within the bound, and require lines have their forms. -/
def Tight (member spec : Spec) : Prop := ∀ own ∈ member.families, ∀ family ∈ spec.families, family.scheme = own.scheme →
  family.keyed (varied family) own.depth ∧ own.spelt (varied family) ∧ (own.scheme = .bf16 → own.width.most ≤ family.width.most) ∧ (family.requires ++ spec.requires).all Cost.shaped
instance {a b} : Decidable (Tight a b) := by unfold Tight; infer_instance
/-- No selection bias in bf16 is the least one, which a class keeps for experts that a member lacks. -/
def LanguageModel.Unpadded : LanguageModel → Prop
  | .bf16 N => ∀ layer : List Bf16.Block, layer ∈ N.layers → ∀ b ∈ layer, ∀ E, b.sublayer = .latentMoE E → ∀ e < E.experts, E.selection_bias e ≠ -1020 * 2 ^ 120
  | _ => True
theorem Network.IsMemberWith.of_member {member spec : Spec} {P Q} (h : N.IsMemberWith member P) (W : S.Writes) (fit : member.Member spec) (tight : Tight member spec)
    (more : ∀ own family : Model, (S.numerics = .bf16 → own.width.most ≤ family.width.most) → P own → Q family) : N.IsMemberWith spec Q := by
  obtain ⟨own, e, -, family, m, ⟨τ, fit⟩, keeps⟩ := fit; obtain ⟨_, i, a, -, b⟩ := h
  have t := tight _ i _ m; rw [e] at i; cases List.mem_singleton.1 i; have t := t (of_decide_eq_true fit.1).1.symm
  exact ⟨family, m, a.of_fits W fit t.1 t.2.1, (Require.meets_iff t.2.2.2).1 fun k => a.keeps W t.2.1 (keeps k), more _ _ (a.1.1 ▸ t.2.2.1) b⟩
theorem Bf16.RMSNorm.InBounds.mono {N : Bf16.RMSNorm} {n B B'} (le : B ≤ B') (h : N.InBounds n B) : N.InBounds n B' :=
  ⟨h.1, ⟨h.2.1.1, Finset.Icc_subset_Icc_right (by gcongr) h.2.1.2⟩, fun d m => ⟨(h.2.2 d m).1, Finset.Icc_subset_Icc_right (by gcongr) (h.2.2 d m).2⟩⟩
/-- **What fits says of models**: if a text is a member of a spec and the two pass Tight, its models are members too, in bf16 those without the least selection bias (Unpadded). One way. -/
theorem IsMember.of_member {member spec : Spec} (fit : member.Member spec) (tight : Tight member spec) : ∀ {M : LanguageModel}, M.Unpadded → IsMember member M → IsMember spec M
  | .transformer _, _, h => Network.IsMemberWith.of_member h Transformer.writes fit tight fun _ _ _ => id
  | .hybrid _, _, h => Network.IsMemberWith.of_member h Hybrid.writes fit tight fun _ _ _ => id
  | .general _, _, h => Network.IsMemberWith.of_member h General.writes fit tight fun _ _ _ => id
  | .bf16 _, u, h => Network.IsMemberWith.of_member h Bf16.writes fit tight fun _ _ le k => have le := le rfl
    ⟨⟨⟨Finset.Icc_subset_Icc_right le k.1.1.1, k.1.1.2⟩, k.1.2.1.mono le, k.1.2.2⟩, fun l m => ⟨(k.2 l m).1, fun b i => ⟨((k.2 l m).2 b i).1.mono le, by
      have a := ((k.2 l m).2 b i).2; have u := u l m b i; generalize b.sublayer = x at a u
      cases x <;> first | exact a | exact ⟨a.1, a.2.1, fun e lt => ⟨(a.2.2.1 e lt).1, fun _ => u _ rfl e lt⟩, a.2.2.2⟩⟩⟩⟩
theorem IsMember.of_fits {member spec : Spec} {answer} (h : fits member spec = .ok answer) (tight : Tight member spec) {M : LanguageModel} : M.Unpadded → IsMember member M → IsMember spec M :=
  of_member ((fits_iff ..).1 ⟨_, h⟩) tight
/-- **kld fits.** It doesn't test Unpadded. -/
def fitsTight (member spec : Spec) : Except String (ℕ × Assignment) := do
  let answer ← fits member spec
  if Tight member spec then return answer else throw "the text fits, but a variable of the class meets an integer that stands for an array, or a field where variables aren't offered"
theorem IsMember.of_fitsTight {member spec : Spec} {answer} (h : fitsTight member spec = .ok answer) {M : Member} : M.Unpadded → IsMember member M → IsMember spec M := by
  obtain ⟨_, a, h⟩ := Dsl.bind_ok h; split at h; exacts [of_fits a ‹_›, nomatch h]
end KL.Eval
