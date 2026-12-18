-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.VerifierCallWithSlots
import KL.FinalOnceCommit
import KL.FinalSides
import Proofs.Core.Versions
import Proofs.Earlier.Core

/-! Stored files under any versions that their notes name. -/

namespace Proofs.Calls
open Statements KL.Entry Proofs.Picked
open KL.Klv hiding fits checked
open KL.Hash (blake)
open Quick.Run (L)

theorem back (x : Bytes) : x.toByteArray.toList = x := by rw [Proofs.Surface.toList_eq, Quick.Run.L_toByteArray]
theorem forth (x : ByteArray) : x.toList.toByteArray = x := Quick.Run.L_inj (by rw [Quick.Run.L_toByteArray, Proofs.Surface.toList_eq])
theorem hash_eq (x : Bytes) : (concreteHash x).toByteArray = blake false x.toByteArray := by rw [Proofs.Surface.blake_eq, back]
theorem hash_L (x : Bytes) : concreteHash x = L (blake false x.toByteArray) := by rw [← hash_eq, Quick.Run.L_toByteArray]

theorem refit {t v v' n} (a : fits none v n) (b : fits t v' n) : fits t v n := decide_eq_true ⟨(of_decide_eq_true a).1, (of_decide_eq_true b).2⟩
theorem unfit {t v n} (b : fits t v n) : fits none v n := decide_eq_true ⟨(of_decide_eq_true b).1, .inr rfl⟩
theorem base_fits (v x) : fits none v (baseNote v x) := by
  refine decide_eq_true ⟨String.startsWith_string_iff.2 ⟨(" base " ++ KL.Main.hex x ++ ", " ++ label none ++ ", for hold= alone").toList, ?_⟩, .inr rfl⟩
  rw [← String.toList_append]; congr 1
  simp only [baseNote, Core.Versions.plain, show ", base " = "," ++ " base " by decide, String.append_assoc]

theorem hex_list (b : Bytes) : (KL.Main.hex b).toList = (KL.Bridge.hex b).map (·.toChar) := by
  have digit : ∀ x : UInt8, (x >>> 4).toNat.digitChar = (KL.Bridge.nibble (x >>> 4)).toChar ∧ (x &&& 15).toNat.digitChar = (KL.Bridge.nibble (x &&& 15)).toChar := by decide +kernel
  unfold KL.Main.hex KL.Bridge.hex
  induction b using List.reverseRecOn with
  | nil => simp
  | append_singleton l x ih => simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, String.toList_push, ih]; simp [digit x, -UInt8.toNat_shiftRight, -UInt8.toNat_and]

theorem base_inj {v v' x y} (e : baseNote v (concreteHash x) = baseNote v' (concreteHash y)) : concreteHash x = concreteHash y := by
  have len z : (KL.Main.hex (concreteHash z)).toList.length = 64 := by
    have : (concreteHash z).length = 32 := by rw [concreteHash, Proofs.Hash.blake2bHash_eq]; exact FlashProve.Compiler.length_digestBytes _
    rw [hex_list, List.length_map, KL.Bridge.hex, List.length_flatMap]; simp [this]
  replace len := (len x).trans (len y).symm
  generalize concreteHash x = a at *; generalize concreteHash y = b at *
  simp only [baseNote, Core.Versions.plain, String.append_left_inj] at e
  replace e := congrArg String.toList e; rw [String.toList_append, String.toList_append (t := KL.Main.hex b)] at e
  have := (List.append_inj' e len).2
  rw [hex_list, hex_list] at this
  exact KL.Bridge.Tie.hex_inj (List.map_injective_iff.2 (fun a b e => UInt8.toUInt32_inj.1 (congrArg Char.val e)) this)

attribute [local irreducible] noteOf blake readKept readThin writeThin writeKept fits baseNote Kept.fused KL.Klv.opened hold base bare

theorem opening_at {t log c c' f l v v' d a} (h : fits none v (noteOf a)) : opening t log c c' f l v' d a = none ∨ opening t log c c' f l v' d a = opening t log c c' f l v d a := by
  unfold opening; split; exacts [.inr (if_pos (refit h ‹_›)).symm, .inl rfl]
theorem held_at {t c c' v v' d a} (h : fits none v (noteOf a 3)) : held t c c' v' d a = none ∨ held t c c' v' d a = held t c c' v d a := by
  unfold held; split; exacts [.inr (if_pos (refit h ‹_›)).symm, .inl rfl]
theorem holding_at {t log c c' f l v v' d a x} (h : fits none v (noteOf a)) (m : x ∈ holding t log c c' f l v' d a) : x ∈ holding none log c c' f l v d a := by
  unfold holding opening at m ⊢
  by_cases k : fits t v' (noteOf a); · rwa [if_pos k, ← if_pos h (t := KL.Klv.opened ..) (e := none)] at m
  rw [if_neg k] at m; unfold hold at m; cases m
theorem opening_other {t log c c' f l v d a} (h : L (blake false a) ≠ L d) : opening t log c c' f l v d a = none := by
  unfold opening KL.Klv.opened; rw [if_neg h]; exact ite_self _
theorem held_other {t c c' v d a} (h : L (blake false a) ≠ L d) : held t c c' v d a = none := by
  unfold held unheld; rw [if_neg h]; exact ite_self _
theorem held_ids {t log c c' f l v d a x} (m : x ∈ holding t log c c' f l v d a) {e e'} (ne : (c, c') ≠ (e, e')) (t' v') : held t' e e' v' (blake false x) x = none := by
  replace m := (Option.filter_eq_some_iff.1 m).1
  unfold hold at m
  simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at m
  obtain ⟨q, -, h, -, r, e⟩ := m; rw [e] at r
  have inj := FlashProve.Compiler.CodeToy.digestBytes_injective
  unfold held unheld; rw [if_pos rfl, r, Option.filter_some]; erw [if_neg (t := some _) fun y => ne (inj.prodMap inj (of_decide_eq_true y))]; exact ite_self _

theorem split_gives {v d a b own} (room : split v d a = some (b, own)) : ∃ w : Bytes, b.toList = w ++ (noteOf b).toUTF8.toList ∧ noteOf b = baseNote v (concreteHash w) ∧
    ∃ t ∈ readThin own, t.ids.1 = concreteHash w := by
  simp only [split, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at room
  obtain ⟨k, -, ⟨⟨p, -⟩, -, m⟩, e, e'⟩ := room; rw [e'] at p
  refine ⟨L (writeKept (base k)), ?_, by rw [← e, m, Surface.concreteHash_L], _, p, by unfold bare; rw [Surface.concreteHash_L]⟩
  rw [← e, m, Surface.toList_eq, Surface.toList_eq, Core.Versions.L_append]

theorem parts_eq {v v' d d' a a' b b' own own'} (room : split v d a = some (b, own)) (other : split v' d' a' = some (b', own'))
    (apart : Set.InjOn concreteHash {x | x <+: b.toList ∨ x <+: b'.toList}) (same : noteOf b = noteOf b') : b = b' := by
  obtain ⟨w, e, n, -⟩ := split_gives room; obtain ⟨w', e', n', -⟩ := split_gives other
  obtain rfl := apart (.inl ⟨_, e.symm⟩) (.inr ⟨_, e'.symm⟩) (base_inj (n.symm.trans (same.trans n')))
  rw [← forth b, e, same, ← e', forth]

theorem join_any {t t' log c c' f l v v' u d' a a' b b' own own' heads x} (room : split v (blake false a) a = some (b, own)) (other : split v' d' a' = some (b', own'))
    (apart : Set.InjOn concreteHash {x | x <+: b.toList ∨ x <+: b'.toList}) (once : heads ∈ holding t' log c c' f l u (blake false b') b')
    (joined : x ∈ join t c c' v (blake false own) own (blake false heads) heads) : x ∈ holding t log c c' f l v (blake false a) a := by
  obtain ⟨w, -, n, y, r, id⟩ := split_gives room
  obtain rfl : b = b' := by
    refine parts_eq room other apart ?_
    simp only [join, Option.mem_def, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at joined
    obtain ⟨_, ⟨-, r'⟩, _, -, ⟨g, -⟩, -⟩ := joined
    cases r.symm.trans r'
    rw [n, ← id, ← g]; exact (notes (digest' := .empty) (a' := .empty)).1 _ once
  exact join_eq room room (holding_at (n ▸ base_fits ..) once) joined fun _ => rfl

theorem base_any {g t log c v v' d d' e e' a a' b b' own own' w} (room : split v d a = some (b, own)) (other : split v' d' a' = some (b', own'))
    (apart : Set.InjOn concreteHash {x | x <+: b.toList ∨ x <+: b'.toList}) (yes : committingBase g t log c v e own e' b' w) :
    fits t v (noteOf a) ∧ ∃ k ∈ readKept a, ¬k.papers.openOnce ∧ (k.commit g log c w).isSome := by
  obtain ⟨w, -, n, y, r, id⟩ := split_gives room
  obtain rfl : b = b' := by
    refine parts_eq room other apart ?_
    obtain ⟨t, u, y⟩ := (Option.any_eq_true _ _).1 (of_decide_eq_true yes).2
    cases r.symm.trans (Option.ite_none_right_eq_some.1 u).2
    rw [n, ← id]; exact (of_decide_eq_true y).1.1.symm
  exact committingBase_eq room room yes fun _ => rfl

theorem out_mem {o : Option ByteArray} {x : Bytes} (m : x ∈ o.map (·.toList)) : x.toByteArray ∈ o := by
  obtain ⟨y, m, rfl⟩ := Option.map_eq_some_iff.1 m
  rwa [forth]

attribute [local irreducible] holding holdSide joinSides Kept.side in
theorem held_of_second {build slots file C π second} (h : (cachingVerifierWithSlots build slots).IsCommitmentCache file C π second) (log) :
    ∃ t v, second.toByteArray ∈ holding t log C π.safeguardCommitment { π with batch := [] }.shared π.links v (blake false file.toByteArray) file.toByteArray := by
  obtain ⟨o, m⟩ | ⟨o, outcome, m, each⟩ := h
  · have := out_mem m; rw [KL.Final.Proof.quiet _ o.logging log] at this; exact ⟨_, _, this⟩
  obtain ⟨_, _, u, a⟩ := each false; obtain ⟨_, _, v, c⟩ := each true
  have apart {g other} (u : Set.InjOn concreteHash {(cachingVerifierWithSlots build slots).read file g, (cachingVerifierWithSlots build slots).read other g}) :
      SidesApart g file.toByteArray other.toByteArray := fun k x k' y e => by
    simp only [cachingVerifierWithSlots, cachingCalls, Option.mem_def.1 x, Option.mem_def.1 y, Option.elim_some] at u
    have := u (.inl rfl) (.inr rfl) (by rwa [Surface.concreteHash_toList, Surface.concreteHash_toList])
    exact (forth _).symm.trans ((congrArg _ this).trans (forth _))
  have a := out_mem a; have c := out_mem c
  exact ⟨_, _, (KL.Final.joinedSides_isHeld (shared := { π with batch := [] }.shared) (links := π.links) a c ⟨apart u, apart v⟩).1 _ (out_mem m) log⟩

theorem attached {text files s} (own : Statements.attachFiles text files = some s) : s.toSpec = text := by
  unfold Statements.attachFiles at own
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 own
  cases e; rfl

end Proofs.Calls
