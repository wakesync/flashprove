-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Norms in bf16 (KL.Bf16.normRules). -/
import Dyadic.Sites
import Dyadic.Twins.Ends
noncomputable section
set_option linter.unusedSectionVars false
namespace Readable.Direct.Dy
open KL KL.Spec KL.Bf16 Model Bfloat Readable.Model Readable.Bfloat Function
open Nemotron (tok each)
macro "amid" : tactic => `(tactic| (intro q m; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at m ⊢;
                                     clear * - m; (try casesm* _ ∨ _) <;> simp only [*, true_or, or_true]))
theorem Based.mono {D E W} (h : Based D W) (s : E ⊆ D) : Based E W := ⟨fun q m => h.data q (s m)⟩
theorem Match.one {D η e} (m : Match D η e) (v a) (h : (v, [a]) ∈ D := by simp) : η a = e v := by simpa using (m.get h).symm
theorem covers_of {g : List Axes} {A l} [Names A l] (p : g.flatten.Perm A) (h : (l.map stem).Nodup := by decide +kernel) :
    Covers g A :=
  ⟨p.nodup_iff.2 (Names.nodup A h), p.subset, fun _ m _ => p.symm.subset m⟩
variable [M : Bfloat]
class Spanned : Prop where
  (broad : batch.broad) (longest : batch.longest = M.spans)
abbrev tokDict : Dict := [(batch.slot, [slot]), (batch.card, [card]), (batch.span, [span]), (Spec.pos, [Model.pos])]
abbrev tokGroups : List Axes := [[card], [slot], [span, Model.pos]]
/-- A channel of a token. -/
abbrev streamDict : Dict := (M.frame.d, channels) :: tokDict
theorem spells_tok {D ixs g} (s : tokDict ⊆ D) (h : Spells D ixs g) : Spells D (tok batch [] ++ ixs) (tokGroups ++ g) :=
  .one (s (by simp)) (.one (s (by simp)) (.two (A := [span]) (B := [Model.pos]) (s (by simp)) (s (by simp)) h))
instance : Names tokens ["card", "slot", "span", "pos"] := inferInstanceAs (Names [card, slot, span, Model.pos] _)
instance : Names tokens.tail ["slot", "span", "pos"] := inferInstanceAs (Names [slot, span, Model.pos] _)
def wordNames (w : Bf16.Words) : List Nm := w.cell.table :: w.fields.map fun f => ⟨.long, w.layer, w.key ++ "/" ++ f.1⟩
variable [Setting] [Booked] [S : Short]
/-- The norm of layer i with these names, of the stream z. -/
structure Bfloat.Normed.V.Is (n : Normed.V) (i : ℕ) (key gain : String) (z : Spec.Dy) (x : Both) : Prop where
  stream : Equals x streamDict n.x (z.val x.W)
  factor : Equals x tokDict n.factor (((normWords batch i key).field "factor").val x.W)
  gain : Equals x [(M.frame.d, channels)] n.gain ((weights i gain (each [M.frame.d])).val x.W)
theorem Bfloat.Normed.V.Is.tensor {n : Normed.V} {i key gain z x} (h : n.Is i key gain z x) :
    Equals x streamDict (Normed.tensor.V n) ((normedEx M.frame batch i key gain z).val x.W) :=
  (((h.stream.mul (h.factor.mono (by amid))).mul (h.gain.mono (by amid))).mul .two).congr fun _ _ _ => by simp [normedEx]
theorem Yields.reading {β H name key n g C names R post} {j : Tensor.V → XV β} (b : Booked.float s!"{name}/{key}" n g)
    (h : ∀ w : Atom.V, Proper w.axes → w.axes = g.flatten → Yields (fun x => H x ∧ Titled x n g 133 w) (j w) C names R post) :
    Yields H (read.V name key >>= j) C names R post := .assoc (.weight b fun w G e => h w G.axes e)
theorem Both.fields {x : Both} {D g as} {w : Bf16.Words} (p : Spells D w.ixs g) (h : List.Forall₂ (fun q a => ∀ f ∈ w.fields,
    f.2 = q →
    Titled x ⟨.long, w.layer, w.key ++ "/" ++ f.1⟩ g 0 a) (w.fields.map (·.2)) as) :
    List.Forall₂ (fun k a => Equals x D a ((w.field k).val x.W)) (w.fields.map (·.1)) as :=
  List.forall₂_map_left_iff.2 (((List.forall₂_and_left ..).2 ⟨fun _ => id, List.forall₂_map_left_iff.1 h⟩).imp fun f _ k =>
    (k.2 f k.1 rfl).equals p)
theorem Yields.norm (i : ℕ) (key numbers gain : String) (z : Spec.Dy) {name which a u v}
    (b : Booked.float s!"{name}/{u}" ⟨.long, i, numbers⟩ [[quantity], [Bfloat.piece]]) (c : Booked.float s!"{name}/{v}" ⟨.long,
      i, gain⟩ [channels]) :
    Yields (fun x => Based (longData M.frame batch) x.W ∧ Equals x streamDict a (z.val x.W)) (Bfloat.norm.V name which a
      channels [] u v)
      (·.x = a) (wordNames (normWords batch i key)) (fun x => (normRules M.frame batch i key numbers z).Hold x.W)
      fun n x => n.Is i key gain z x := by
  have sp : Spells tokDict (tok batch []) tokGroups := spells_tok (fun _ => id) .nil
  unfold Bfloat.norm.V
  apply Yields.mono
  case r => intro x _; simp only [normRules, both_all, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true]; rfl
  case p => exact .of_eq (List.append_nil _)
  refine .bind (.words (Bf16.normWords batch i key) (D := tokDict) rfl (fun _ => List.mem_map_of_mem) (Dict.valid ((Bf16.word
    108, [wordAxis 108]) :: _))
    sp (covers_of (.of_eq rfl)) Names.bare) (fun x h => h.1.mono fun q m => ?_) ?_
  · simp only [longData, List.mem_append, List.mem_cons] at m ⊢
    exact m.elim (by simp +contextual) fun m => .inl (.inl (.inl (.inr m)))
  rintro ⟨t, _ | ⟨y0, _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | ⟨y8, _ | ⟨y9, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ - <;>
    try exact .fail
  refine .reading b fun w _ _ => .bind (names' := []) (.exacts (D := tokDict) (Dict.valid _) ?_) (fun _ => id) fun _ _ =>
    .reading c fun g _ _ =>
    .pure rfl fun x h => ⟨h.1.1.1.1.2, ?_, h.2.equals (.one (.head _) .nil)⟩
  swap; · obtain _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨-, _ | ⟨k, -⟩⟩⟩⟩⟩ := x.fields sp h.1.1.1.2.2; exact k
  have given x (h : Titled x ⟨.long, i, numbers⟩ [[quantity], [Bfloat.piece]] 133 w) k (le : k ≤ 1) :
      Equals x tokDict (Tensor.summed.V (Tensor.fix.V w [quantity] k) [Bfloat.piece])
        ((Spec.Dy.sum Bf16.piece (weights i numbers [.num k, .on [Bf16.piece]])).val x.W) :=
    .congr (.sum Bf16.piece (.fix number (h.equals (.one (.head _) (.one (.tail _ (.head _)) .nil))) (Dict.valid _) le)
      (Dict.valid _))
      fun _ _ _ => by simp [weights, Bf16.long, Spec.Dy.val_leaf]
  iterate 8
    refine .cons (fun x h => ?_) ?_
    · have := (h.1.1.2.mul h.1.1.2).sum _ (Dict.valid _); have := given x h.2 0 zero_le_one; have := given x h.2 1 le_rfl
      obtain _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, -⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ := x.fields sp h.1.2.2
      equals_at η e m; simp <;> norm_num
  exact .nil
end Readable.Direct.Dy
