-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The key of a class runs its text. -/
import Direct.ClassKind
import Direct.ClassKeyed
import Direct.Owned
noncomputable section
namespace Readable
open KL KL.Klv KL.Bridge Direct Roll Model
namespace Menu.Class
variable (C : Class) (Y : Shapes) (file : ℕ)
abbrev frame : Frame := (C.once.laid Y).1
abbrev guard : Frame := @guardFrame C.ends
abbrev run := @proof C Y C.ends ((C.frame Y).copy.stack 1 512) (C.guard.copy.stack 8 (@guardWidth C.ends)) (startIndex file) file
abbrev runV [Setting] := proof.V C Y C.ends ((C.frame Y).copy.stackV 1 512) (C.guard.copy.stackV 8 (@guardWidth C.ends))
  (startIndex.V file ⟨⟨[2], Setting.start indexZ⟩, none⟩) file
/-- The batch's text without its last test. -/
abbrev text (q : ℕ) : Text := ⟨(C.batch Y q file).parameters, checkedByReaders (C.run Y file) >>= finishBatch⟩
def own : List Own := (@ownOn C.ends C.names C.rows 1).map (·.2)
variable {C Y file}
theorem share_pos : C.share ≠ 0 := by unfold share; split <;> decide
theorem blinds {q} : Blinds (C.batch Y q file) (C.text Y file q) := ⟨rfl, share_pos, rfl⟩
theorem den_run [Setting] (h : Starts (C.frame Y).copy 1 ∧ Starts C.guard.copy 8 ∧ indexZ ∈ Setting.shown) : den .bare (C.run Y file) (C.runV Y file) :=
  Class.proof.den _ le_rfl C C rfl _ le_rfl Y Y (den_refl ..) _ le_rfl _ _ rfl _ le_rfl _ _ (den_stack h.1) _ le_rfl _ _ (den_stack h.2.1) _ le_rfl _ _
    (den_startIndex h.2.2) _ le_rfl _ _ rfl
theorem twinned {q} : BatchTwinned (C.text Y file q) (C.frame Y).copy C.guard.copy :=
  ⟨_, rfl, fun _ _ _ run e => e ▸ readers_own run, fun a b c => ⟨_, den_app checkedByReaders.den (den_run ⟨a, b, c rfl⟩)⟩⟩
theorem owns {s X t} (h : (checkedByReaders (C.run Y file) >>= finishBatch) s = .ok X t) : X.Owns C.own := by
  obtain ⟨_, _, h, o⟩ := checked_owns h
  iterate 3 obtain ⟨_, _, -, h⟩ := ran_bind h
  obtain ⟨_, _, p, h⟩ := ran_bind h; obtain ⟨_, _, -, h⟩ := ran_bind h; obtain ⟨_, _, _, ⟨⟩, e⟩ := proveBatch_own h
  obtain ⟨⟨_, _, _, _⟩, _, -, p⟩ := ran_bind p; obtain ⟨⟨_, _, Q, _⟩, _, f, p⟩ := ran_bind p
  iterate 2 obtain ⟨⟨_, _⟩, _, -, p⟩ := ran_bind p
  cases p; rw [e] at o
  obtain ⟨_, _, _, _, _, _, _ | n, _⟩ := C
  · iterate 6 obtain ⟨_, _, -, f⟩ := ran_bind f
    cases f; exact o
  · rw [function, if_pos n.succ_pos] at f
    iterate 9 obtain ⟨_, _, -, f⟩ := ran_bind f
    obtain ⟨_, _, s, ⟨⟩⟩ := ran_bind f; obtain ⟨_, _, -, ⟨⟩⟩ := ran_bind s; exact o
end Menu.Class
/-- **The key's batch is the class's text.** -/
structure Key.OfClass (K : Key) (C : Menu.Class) (Y : Menu.Shapes) : Prop where
  (weights : K.weights.On (C.frame Y)) (safeguard : K.safeguard.On C.guard) (terms : K.terms = C.terms) (cards : C.cards = 8)
  (verdicts : K.verdicts = @Readable.verdicts C.ends) (slots : K.slots = C.ends.slots * volume C.names) (kinds : K.kinds = K.batch.kinds)
  owns : K.batch.Owns C.own
variable {x : Inputs} {C lines passes Y} {K : Key}
theorem Inputs.ofClass (m : x.menu = some (C, lines)) (e : key x passes = .ok K) : ∃ Y, C.once.shapes = .ok Y ∧ K.OfClass C Y ∧
    (C.text Y x.batchFile x.queryWork).Gives (x.choices "proof") passes K.batch := by
  obtain ⟨T, o⟩ := key_opened e; obtain ⟨Y, y, rfl⟩ := x.texts_menu m o.texts
  have g := (Menu.Class.blinds.gives o.batch).1
  have k : K.batch.Owns C.own := by
    obtain ⟨e, -⟩ | e := g <;> unfold Text.expand at e <;> split at e <;> (try split at e) <;> cases e <;> exact Menu.Class.owns ‹_›
  refine ⟨Y, y, ⟨⟨_, _, congrArg (·.weights) o.is⟩, ⟨_, _, congrArg (·.safeguard) o.is⟩, (congrArg (·.terms) o.is).trans (x.menu_terms m).1.symm,
    (x.menu_terms m).2, congrArg (·.verdicts) o.is, (congrArg (·.slots) o.is).trans ?_, congrArg (·.kinds) o.is, k⟩, g⟩
  dsimp only; rw [k.1]; unfold Menu.Class.own ownOn ownArrays Ends.Terms.keys; split <;> simp [Own.leaf, requests, Seating.parts, Seating.names]
theorem Key.OfClass.numbered (k : K.OfClass C Y) : ∃ shape : String → List ℕ,
    @ownOn C.ends C.names C.rows 1 = C.terms.keys.mapIdx (fun i k => (k, ⟨i + 1, shape k⟩)) ∧
    K.batch.own.map (fun x => (x.id, tops x.shape)) = Roll.numbered C.terms fun k => tops (shape k) :=
  (ownOn_eq (M := C.ends)).imp fun _ e => ⟨e, by rw [k.owns.1, Menu.Class.own, e]; unfold Roll.numbered Ends.Terms.keys; split <;> rfl⟩
theorem Key.starts_blinded [Setting] {f g N p future Fits} (a : K.weights.On f) (b : K.safeguard.On g) (some : K.batch.index.isSome) :
    let X := K.listing.blinded.batchGiven N p future Fits; {i | i ∈ X.shown} ⊆ Setting.shown → Setting.words = {q | q ∈ X.words} →
    Starts f.copy 1 ∧ Starts g.copy 8 ∧ indexZ ∈ Setting.shown := fun shown words => by
  obtain ⟨_, u⟩ := Option.isSome_iff_exists.1 some; obtain ⟨_, _, a⟩ := a; obtain ⟨_, _, b⟩ := b
  have i : ∀ i ∈ [2, 3, 9, 10, indexZ], i ∈ Setting.shown := fun i m => shown (by
    simp only [Key.batchGiven, show K.listing.blinded.batch.index = _ from u]; exact .tail _ m)
  simp only [List.forall_mem_cons] at i
  simp [Starts, i, words, Key.batchGiven, Key.listing, Key.blinded, a, b, KL.given, guardWord, Frame.copy]
theorem Key.OfClass.starts (k : K.OfClass C Y) [Setting] {N p future Fits} (some : K.batch.index.isSome) :
    let X := K.listing.blinded.batchGiven N p future Fits; {i | i ∈ X.shown} ⊆ Setting.shown → Setting.words = {q | q ∈ X.words} →
    Starts (C.frame Y).copy 1 ∧ Starts C.guard.copy 8 ∧ indexZ ∈ Setting.shown := Key.starts_blinded k.weights k.safeguard some
end Readable
