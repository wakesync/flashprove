-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/NarrowBody.lean: a body with further one-time rules, and without what isn't laid, pays its debts if it does so without them. -/
import KL.Narrow
import KL.ModelHonest
namespace KL.Spec
open Narrow (More)
variable (M : Body) (H : Body.Honest) (X : More)
/-- The cut counts if the further rules begin with its zeros. -/
def _root_.KL.Narrow.More.cutting : Cut := if X.cut.zeros.isPrefixOf X.rules.zero then X.cut else {}
def Body.narrowed : Body := let K := X.cutting
  { M with Format w := M.Format w ∧ X.rules.Passes X.data w, onceData := M.onceData ++ X.data, once := K.once (M.onceData ++ X.data) (M.once ++ X.rules)
           cappedEx B i := K.lean (M.cappedEx B i), tabs B := K.tabs (M.data B) (M.tabs B), rules := K.batch M }
def Body.Honest.narrowed : Body.Honest := let K := X.cutting; { H with Valid w := H.Valid w ∧ X.rules.Passes X.data w, onceKeys := H.onceKeys ++ X.keys, promised B := K.promised (H.promised B) }
/-- The rules read weights, their own advice and their own data. -/
def _root_.KL.Narrow.More.apart : Bool := X.rules.reads X.keys X.data ∧ ∀ k ∈ H.onceKeys, k ∉ X.keys
variable {M H X} {B : Batch} {W : World}
theorem Rules.hold_append {R R' : Rules} : (R ++ R').Hold W ↔ R.Hold W ∧ R'.Hold W :=
  ⟨fun h => ⟨fun e he => ⟨fun a m => (h e he).zero a (List.mem_append_left _ m), fun a m => (h e he).bits a (List.mem_append_left _ m), fun a m => (h e he).within a (List.mem_append_left _ m)⟩,
    fun e he => ⟨fun a m => (h e he).zero a (List.mem_append_right _ m), fun a m => (h e he).bits a (List.mem_append_right _ m), fun a m => (h e he).within a (List.mem_append_right _ m)⟩⟩,
   fun h e he => ⟨List.forall_mem_append.2 ⟨(h.1 e he).zero, (h.2 e he).zero⟩, List.forall_mem_append.2 ⟨(h.1 e he).bits, (h.2 e he).bits⟩, List.forall_mem_append.2 ⟨(h.1 e he).within, (h.2 e he).within⟩⟩⟩
theorem zeros_in : X.cutting.zeros ⊆ X.rules.zero := by unfold More.cutting; split; exacts [(List.isPrefixOf_iff_prefix.1 ‹_›).subset, nofun]
theorem cut_zero {w} (h : X.rules.Passes X.data w) : X.cutting.Zero w := by obtain ⟨W, b, rfl, h⟩ := h; exact Cut.zero_of b.small fun a m e he => (h e he).zero a (zeros_in m)
theorem Body.narrowed_format (h : ∀ W, Based M.onceData W → M.once.Hold W → M.Format W.weights) (W) (D : Based (M.narrowed X).onceData W) (k : (M.narrowed X).once.Hold W) : (M.narrowed X).Format W.weights := by
  obtain ⟨U, D, e, k⟩ := Cut.once_seen D k
  have k := Rules.hold_append.1 k; exact e ▸ ⟨h U (D.mono (List.subset_append_left ..)) k.1, U, D.mono (List.subset_append_right ..), rfl, k.2⟩
theorem Body.narrowed_once {w} (h : Fills (Keyed H.onceKeys) fun W => Based M.onceData W → W.weights = w → M.once.Hold W) (v : X.rules.Passes X.data w) (a : X.apart H) :
    Fills (Keyed (H.narrowed X).onceKeys) fun W => Based (M.narrowed X).onceData W → W.weights = w → (M.narrowed X).once.Hold W := have a := of_decide_eq_true a
  (h.append (v.fills a.1) a.2).imp fun _ p D r => Cut.once_kept (fun _ m => List.mem_append_right _ (zeros_in m)) D (Rules.hold_append.2 ⟨p.1 (D.mono (List.subset_append_left ..)) r, p.2 (D.mono (List.subset_append_right ..)) r⟩)
theorem Body.Forced.narrowed (h : M.Forced B) : (M.narrowed X).Forced B := by
  refine ⟨Body.narrowed_format h.format, fun t m => List.append_nil (M.data B) ▸ Cut.tabs_one (E := []) (F := (M.narrowed X).Format) (fun _ f => cut_zero f.2) rfl (fun t m => by rw [List.append_nil]; exact (h.one t m).mono fun _ => And.left) t m, fun W u e n he D f R hn hu => ?_⟩
  intro t ht
  obtain ⟨U, ⟨b, w, r⟩, ⟨x, y⟩, z⟩ := Cut.batch_seen (E := []) (cut_zero f.2) rfl (by rwa [List.append_nil]) R
  have := h.forces U u e n he (by rwa [List.append_nil] at b) (w ▸ f.1) r hn (x ▸ hu) ht
  rw [w, y] at this; exact ⟨this.1, fun c m i k => by have := this.2 c m i k; rwa [(z i k).1, (z i k).2 e he] at this⟩
theorem Body.Total.narrowed (h : M.Total H B) (a : X.apart H) : (M.narrowed X).Total (H.narrowed X) B where
  format w v := ⟨h.format w v.1, v.2⟩
  once w v := Body.narrowed_once (h.once w v.1) v.2 a
  batch w u v k := (h.batch w u v.1 k).imp fun _ p D r x => have z := r ▸ cut_zero v.2; (p D r x).imp (Cut.batch_kept z D) (Cut.promised_kept z)
  short w u t v := h.short w u t v.1
theorem Body.Packs.narrowed (h : M.Packs B) : (M.narrowed X).Packs B := by
  refine ⟨Body.narrowed_format h.format, fun L a => Cut.tabs_one (fun _ f => cut_zero f.2) (Cut.layout_plain L) fun t m => (h.one L a t m).mono fun _ => And.left, fun L W u e n a he D f R hn hu => ?_⟩
  intro t o v ht
  obtain ⟨U, ⟨b, w, r⟩, ⟨x, y⟩, z⟩ := Cut.batch_seen (M := M) (cut_zero f.2) (Cut.layout_plain L) D R
  have := h.forces L U u e n a he b (w ▸ f.1) r hn (x ▸ hu) ht
  rw [w, y] at this; exact ⟨this.1, fun c m i k => by have := this.2 c m i k; rwa [(z i k).1, (z i k).2 e he] at this⟩
theorem Body.PacksTotal.narrowed (h : M.PacksTotal H B) (a : X.apart H) : (M.narrowed X).PacksTotal (H.narrowed X) B where
  format w v := ⟨h.format w v.1, v.2⟩
  once w v := Body.narrowed_once (h.once w v.1) v.2 a
  batch L w u s v k := (h.batch L w u s v.1 k).imp fun _ p D r x => have z := r ▸ cut_zero v.2; (p D r x).imp (Cut.batch_kept z D) (Cut.promised_kept z)
  short w u t v := h.short w u t v.1
end KL.Spec
namespace KL.Ends.Model
def narrowed (S : Model) (X : Narrow.More) : Model := { S with body := S.body.narrowed X }
theorem Reaches.narrowed {S : Model} {H n X} (h : S.Reaches H n) : (S.narrowed X).Reaches (H.narrowed X) n := fun g w u t v q => h g w u t v q.1
end KL.Ends.Model
