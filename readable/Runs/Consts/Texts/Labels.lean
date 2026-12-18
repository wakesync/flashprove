-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.DslTie
import KL.Entry
/- A key's text from its parts, and labels that are the digests of what they name. -/
namespace Texts
open KL KL.Dsl KL.Klv KL.Says
open KL.Bridge hiding tag indexed
def meantBy (text : String) : Option StatementLanguage.Statement := match readKey text with
  | .ok (spec, parameters, key) => some (spec.inner.statement parameters key text)
  | .error _ => if "spec 3\nmodel ".toList <+: text.toList then some (blank text) else if "spec 3\n".toList <+: text.toList then (readBlocks (.ofList (text.toList.drop 7))).toOption.map (joined · |>.statement text) else none
theorem meant_eq : @Dsl.meant = @meantBy := funext fun t => by
  unfold Dsl.meant meantBy; simp only [String.startsWith_string_iff, ← String.toList_copy_drop, String.ofList_toList]; rfl
variable (x : Inputs)
def bare : Value := x.key.set "name" (.word "none")
def tail : String := print (protocolSource (atKey x.parameters x.key).fields)
/-- The text is the tag, the spec's text A and the parameters at the key. -/
def joins (A text : String) : Bool := let own := (atKey x.parameters x.key).fields
  (text = tag ++ A ++ tail x ∧ (protocolText own).toOption = tail x ∧ x.key ∈ (x.parameters.field "keys").items) ∧ (atKey (.node "protocol" own) (bare x) = .node "protocol" own ∧ own.lookup "keys" = some (.list [bare x])) ∧
  (match parted' "\nprotocol P {\n" (text.toList.drop 7) with | [a, b] => decide (.ofList (a ++ ['\n']) = A ∧ .ofList ("protocol P {\n".toList ++ b) = tail x) | _ => false : Bool)
variable {x} in
theorem whole {A text} (a : x.spec.text.toOption = some A) (h : joins x A text) : x.whole text := by
  obtain ⟨⟨e, b, m⟩, k, c⟩ := of_decide_eq_true h; replace a := ok_of a; replace b := ok_of b
  refine ⟨?_, m⟩
  have : readParts text = .ok (x.spec, (atKey x.parameters x.key).fields) := by
    unfold readParts; split at c; swap; · cases c
    obtain ⟨u, v⟩ := of_decide_eq_true c; rename_i z
    simp only [z, u, v, readTied, readSpec, show readWritten [A] = _ from Spec.read_text a, read_protocolText b]; rfl
  simp only [keyText, a, b, bind, Except.bind, ← e, this]; exact congrArg _ (if_pos ⟨rfl, k⟩)
/-- The reader of keys, with the answers that are known. -/
def memo (known : List (String × Inputs)) (t : String) := (known.lookup t).elim (readKey t) fun x => .ok (x.spec, .node "protocol" (atKey x.parameters x.key).fields, bare x)
theorem reads {known} (h : ∀ q ∈ known, q.2.whole q.1) : readKey = memo known := funext fun t => by
  unfold memo; cases e : known.lookup t; rfl
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 e; exact readKey_keyText (ok_of (h _ (List.mem_append_right _ (.head _))).1)

def bytes (s : String) : List UInt8 := s.toUTF8.toList
def framed (front : List UInt8) (text : String) (last : List UInt8) : List UInt8 := front ++ ((bytes ", states " ++ digest (bytes text) ++ bytes ", laid as ") ++ last)
variable (T : Papers) (L : Setup) (text : String)
def commitment : String := tag ++ (readKey text).toOption.elim "" (commitmentText ·.2.1)
/-- **The labels** are the digests of what the text names. -/
structure Labelled : Prop where
  model : ∃ u, u.length = 64 ∧ T.model.frame = framed (bytes "model" ++ Says.made (commitment text) [49]) (modelText text) u
  guard : ∃ u, u.length = 64 ∧ T.guard.frame = framed (bytes "constraints, for " ++ digest (bytes (modelText text)) ++ Says.made (commitment text) [49]) (guardText text) u
  states : T.states = digest (bytes text)
  plain : plainIndexes T
  tied : tied T L
theorem cut {front text read} (b : List.length read = 64) : let f := framed front text read; Says.front f = front ∧ Last f text ∧ f.drop (f.length - 64) = read := by
  have a : (bytes ", states " ++ digest (bytes text) ++ bytes ", laid as ").length = 83 := by simp only [List.length_append, digest, length_hexDigest]; decide +kernel
  unfold Last Says.front framed; dsimp only; rw [← bytes, ← bytes, ← bytes]; generalize _ ++ bytes ", laid as " = u at a ⊢
  refine ⟨List.take_left' (by simp [a, b]), by rw [List.drop_left' (by simp [a, b]), List.take_left' a], ?_⟩
  rw [← List.append_assoc, List.drop_left' (by simp [a, b])]
attribute [local irreducible] Texts.framed digest hexDigest Last readBlocks Dsl.tag Says.front plainIndexes
namespace Labelled
variable {x T L text} {M G : String} (h : Labelled T L text)
include h
theorem lasts : Last T.model.frame (modelText text) ∧ Last T.guard.frame (guardText text) := ⟨h.model.elim fun _ e => e.2 ▸ (cut e.1).2.1, h.guard.elim fun _ e => e.2 ▸ (cut e.1).2.1⟩
variable (w : x.whole text) (m : x.spec.modelAlone.text.toOption = some M)
include w m
omit h in
theorem model_eq : modelText text = tag ++ M := by rw [modelText_key (readKey_keyText (ok_of w.1)), tagged, m, Dsl.tag]; rfl
theorem headed (c : (atKey x.parameters x.key).fields.lookup "commitment" = some (x.parameters.field "commitment")) : x.headed T := by
  have c : commitment text = tag ++ commitmentText x.parameters := by simp only [commitment, readKey_keyText (ok_of w.1), Except.toOption, Option.elim, commitmentText, Value.field.eq_1, c, Option.getD_some]
  obtain ⟨_, u, a⟩ := h.model; obtain ⟨_, v, b⟩ := h.guard; replace a := a ▸ (cut u).1; replace b := b ▸ (cut v).1
  have g : generator T.model.frame = [49] := by
    rw [generator, a, Says.made, ← List.append_assoc]; exact List.drop_left' (by simp only [List.length_append, digest, length_hexDigest]; decide +kernel)
  rw [Inputs.headed, m, Option.any_some, Says.headed]; exact decide_eq_true (by rw [g, ← c, ← model_eq w m]; exact ⟨by decide, ⟨a, b⟩, h.plain⟩)
theorem framed (g : x.own.guardText.toOption = some G ∧ (readBlocks G).toOption = some x.own.blocks) : x.framed T L text :=
  ⟨h.states, by rw [m, Option.any_some]; exact decide_eq_true (model_eq w m ▸ h.lasts.1), by rw [g.1, Option.any_some]; exact decide_eq_true ⟨by have := h.lasts.2; rw [guardText_key (readKey_keyText (ok_of w.1)), tagged, ← Inputs.own, g.1] at this; rw [Dsl.tag]; exact this, g.2⟩⟩
end Labelled
end Texts
