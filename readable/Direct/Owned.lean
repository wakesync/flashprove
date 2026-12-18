-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The readers' arrays of a key, from the inputs. -/
import Protocol.Verifier
import Direct.Finish
namespace Readable
open List Model
theorem ran_bind {α β} {x : P α} {f : α → P β} {s b t} (h : (x >>= f) s = .ok b t) : ∃ a u, x s = .ok a u ∧ f a u = .ok b t := by
  simp only [bind, EStateM.bind] at h; split at h; exacts [⟨_, _, ‹_›, h⟩, nomatch h]
theorem ran_map {α β} {x : P α} {f : α → β} {s b t} (h : (f <$> x) s = .ok b t) : ∃ a, x s = .ok a t ∧ b = f a := by
  simp only [Functor.map, EStateM.map] at h; split at h <;> cases h; exact ⟨_, ‹_›, rfl⟩
theorem Text.ran {x : Text} {c passes X} (h : x.expandChecked c passes = .ok X) : ∃ s t, x.run s = .ok X t := by
  have k {x : Text} {X} (h : x.expand c = .ok X) : ∃ s t, x.run s = .ok X t := by unfold expand at h; split at h <;> (try split at h) <;> cases h; exact ⟨_, _, ‹_›⟩
  unfold expandChecked at h; cases u : x.expand c <;> rw [u] at h; · cases h
  replace h : ite .. = _ := h; split at h; exacts [by cases h; exact k u, k (x := x.direct) h]
def Program.Owns (P : Program) (own : List Own) : Prop := P.own = own.map (·.leaf) ∧ P.told = own.getLast!.leaf.id ∧ P.mask = [] ∧ own.length < 2 ^ 20
theorem checked_owns {m u X v} (h : (checkedByReaders m >>= finishBatch) u = .ok X v) : ∃ y t, m u = .ok y t ∧ X.Owns y.1 := by
  replace h := ran_bind h; obtain ⟨own, _, h, last⟩ := h; obtain ⟨Y, _, e, ⟨⟩⟩ := ran_bind last; obtain ⟨-, -, _, _, -, -, rfl⟩ := finish_ok e
  obtain ⟨⟨_, _⟩, _, g, k⟩ := ran_bind h; obtain ⟨_, _, -, k⟩ := ran_bind k; obtain ⟨_, _, -, k⟩ := ran_bind k; obtain ⟨_, _, r, k⟩ := ran_bind k
  injection k with k; subst k
  unfold require at r; split at r; swap; cases r
  clear r; rename_i r; replace r := of_decide_eq_true r
  exact ⟨_, _, g, rfl, rfl, rfl, by rw [← length_map (·.number), r.1, length_range']; exact r.2⟩
theorem proveBatch_own {_ : Outline} {a b i seating stages file words limbs u y v} (h : proveBatch a b i seating @stages file words limbs u = .ok y v) :
    ∃ Q s t, seating s = .ok Q t ∧ y.1 = (@ownArrays _ Q).map (·.2) := by
  iterate 3 obtain ⟨_, _, -, h⟩ := ran_bind h
  obtain ⟨Q, _, e, h⟩ := ran_bind h
  obtain ⟨_, _, h, a⟩ := ran_bind h; obtain ⟨_, _, h, c⟩ := ran_bind h
  iterate 3 obtain ⟨_, _, -, h⟩ := ran_bind h
  cases h; cases c; cases a; exact ⟨Q, _, _, e, rfl⟩
theorem batchOf_owns {_ : Outline} {a b i seating stages file words limbs u X v} (h : (checkedByReaders (proveBatch a b i seating @stages file words limbs) >>= finishBatch) u = .ok X v) :
    ∃ Q s t, seating s = .ok Q t ∧ X.Owns ((@ownArrays _ Q).map (·.2)) :=
  let ⟨_, _, h, o⟩ := checked_owns h; let ⟨Q, s, t, e, k⟩ := proveBatch_own h; ⟨Q, s, t, e, k ▸ o⟩
def Inputs.own (x : Inputs) : List Own := let spans := x.terms.rows / 32
  match x.lineup with
  | .ten settings => let _ : Model := { x with settings, cards := 8, spans, slots := x.slots / 8 / if x.packed then spans else 1 }
    (@ownArrays _ (if x.packed then Sharing.seating default else alone)).map (·.2)
  | .every S .. => let _ : Model := { x with settings := S.1, cards := 8, spans := spans / 8 }
    let _ := Long.byTokens (KL.Every.longer S.1)
    (@ownArrays _ { alone with names := [], rows := card :: position }).map (·.2)
  | .exact frame _ _ n => let _ : Bfloat := { x with frame, cards := 8, spans, atOnce := 1024 * n
                                                     slots := x.slots / 8 / if x.packed then spans else 1 }
    (@ownArrays _ (if x.packed then Sharing.seating default else alone)).map (·.2)
  | .far frame _ _ piece setting =>
    let _ : Far := { x with frame, piece, setting, cards := 8, spans := frame.turns / 32, atOnce := 0
                            slots := x.slots * (x.terms.rows / frame.turns) / 8 }
    (@ownArrays _ { alone with names := [card], parts := Chain.parts, rows := axis "part" Chain.parts :: position }).map (·.2)
  | .hybrid frame _ _ _ n => let _ : Bfloat := { x with frame, cards := 8, spans, atOnce := 1024 * n, slots := x.slots / 8 }
    (@ownArrays _ (if x.packed then Sharing.seating default else alone)).map (·.2)
  | _ => []
def Inputs.Plain (x : Inputs) : Prop := x.lineup matches .ten _ | .every ..
def Inputs.Seated (x : Inputs) : Prop := x.lineup matches .ten _ | .every .. | .exact .. | .hybrid .. | .far ..
instance {x : Inputs} : Coe x.Plain x.Seated := ⟨by unfold Inputs.Plain Inputs.Seated; cases x.lineup <;> simp⟩
theorem key_owns {x K passes} (plain : x.Seated) (h : key x passes = .ok K) : K.batch.Owns x.own ∧ K.slots = x.own.head!.shape.prod ∧ K.terms = x.terms ∧ x.own.map (·.number) = range' 1 x.terms.keys.length := by
  have ex {α β} {a : Except String α} {f : α → Except String β} {b} (h : a >>= f = .ok b) : ∃ y, a = .ok y ∧ f y = .ok b := by cases a; exacts [(nomatch h), ⟨_, rfl, h⟩]
  obtain ⟨T, e, h⟩ := ex h; obtain ⟨X, b, h⟩ := ex h; obtain ⟨_, _, b⟩ := Text.ran b
  iterate 4 obtain ⟨_, -, h⟩ := ex h
  cases h
  suffices k : X.Owns x.own ∧ _ from ⟨k.1, by dsimp only; rw [k.1.1]; cases x.own <;> rfl, rfl, k.2⟩
  have n [M : Outline] [Seating] : (ownArrays.map (·.2)).map (·.number) = range' 1 M.terms.keys.length := ext_getElem (by simp [ownArrays]) (by simp [ownArrays, add_comm])
  unfold Inputs.texts Inputs.own Inputs.Seated at *
  cases l : x.lineup <;> simp only [l] at e plain ⊢ <;> cases plain <;> cases e <;> refine ⟨?_, @n ..⟩ <;> obtain ⟨Q, _, _, s, o⟩ := batchOf_owns b
  pick_goal 4; · obtain ⟨_, _, -, ⟨⟩⟩ := ran_bind s; exact o
  pick_goal 3; · (iterate 3 obtain ⟨_, _, -, s⟩ := ran_bind s); cases s; exact o
  all_goals
    revert s o; dsimp only [Bfloat.seating]; cases x.packed <;> intro s o
    · cases s; exact o
    · obtain ⟨_, -, rfl⟩ := ran_map s; exact o
theorem Program.Owns.told {P : Program} {own} {keys : List String} (h : P.Owns own) (n : own.map (·.number) = range' 1 keys.length) (some : keys ≠ []) :
    keys[(P.own.map (·.id)).idxOf P.told]? = keys.getLast? := by
  have len : own.length = keys.length := by simpa using congrArg length n
  have e : P.own.map (·.id) = (range' 1 keys.length).map ownNumber := by rw [h.1, ← n, map_map, map_map]; rfl
  have nd : (P.own.map (·.id)).Nodup := e ▸ (nodup_range' ..).map_on fun a u b v k => by
    have := h.2.2.2; simp only [mem_range'_1, ownNumber] at u v k; rw [if_neg (by omega), if_neg (by omega)] at k; omega
  have lt : keys.length - 1 < (P.own.map (·.id)).length := by have := length_pos_iff.2 some; simp [e]; omega
  rw [show P.told = (P.own.map (·.id))[keys.length - 1] by simp [h.1, h.2.1, getLast?_eq_getElem?, len, getElem?_eq_getElem (show keys.length - 1 < own.length by simpa [h.1] using lt)], nd.idxOf_getElem, getLast?_eq_getElem?]
end Readable
