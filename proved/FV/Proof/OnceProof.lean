-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- once_proof.rs against KL.File.first. -/
import FV.Gen.Funs
import FV.Sound.Once
import FV.Proof.Machine
import FV.Proof.Transcript
import FV.Proof.Trees
import FV.Proof.FieldBytes
open Aeneas Aeneas.Std Result Tie fv FV.ByteIo FV.Hash FV.TreeKit
open Quick.Run (L L_toByteArray L_length)
open KL.File (Cur cut takeL hashL)
open KL.Hash (blake drawn)
open KL.Klv (Half)
open FlashProve.Compiler (Bytes littleEndian number tagged digestBytes)
open FV.Low.Once (elements)
namespace FV.Once

/-! ## Lists -/

@[simp] theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem single_spec {α : Type} (x : α) : once_proof.single x ⦃ v => v.val = [x] ⦄ok := by
  unfold once_proof.single
  exact ospec_mono (o_push _ _) fun v h => by simpa using h

theorem joined_spec (a b : Slice U8) : once_proof.joined a b ⦃ v => v.val = a.val ++ b.val ⦄ok := by
  unfold once_proof.joined
  ob o_extend _ _ => v hv
  exact ospec_mono (o_extend _ _) fun w h => by simpa [hv] using h

theorem part_spec (a : Slice U8) (o n : Usize) :
    once_proof.part a o n ⦃ v => o.val + n.val ≤ a.val.length ∧ v.val = (a.val.drop o.val).take n.val ⦄ok := by
  unfold once_proof.part
  step*
  refine ospec_mono (o_extend _ _) fun w h => ?_
  simp_all

theorem littleEndian_number : ∀ l : Bytes, littleEndian l.length (number l) = l
  | [] => rfl
  | b :: l => by
    have := b.toNat_lt
    rw [littleEndian, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ _ (UInt8.toNat_inj.1 (by simp [number])) (Eq.trans (List.map_congr_left fun i _ => ?_) (littleEndian_number l))
    have : number (b :: l) >>> 8 = number l := by rw [Nat.shiftRight_eq_div_pow]; show (b.toNat + 256 * number l) / _ = _; omega
    rw [Function.comp, show 8 * i.succ = 8 + 8 * i by omega, Nat.shiftRight_add, this]

/-! ## Lean's parser, one step at a time -/

theorem bind_at {α β : Type} {x : Cur α} {f : α → Cur β} {o a o'} (h : x o = some (a, o')) : (x >>= f) o = f a o' := congrArg (Option.bind · _) h
theorem takeL_at {l : List U8} {o n} (h : o + n ≤ l.length) : takeL (arr l) n o = some (((bytes l).drop o).take n, o + n) := by
  rw [takeL, bind_at (show KL.File.take (arr l) n o = _ from if_pos (by rw [size_arr]; omega)), KL.File.L_cut, L_arr]; rfl
theorem guard_at {p : Prop} [Decidable p] {o} (h : p) : (guard p : Cur Unit) o = some ((), o) := by rw [guard, if_pos h]; rfl
theorem whole_at {β : Type} {x : Cur β} {l : List U8} {b} (h : x 0 = some (b, l.length)) : KL.File.whole (arr l) x = some b := by
  simp [KL.File.whole, h]

/-! ## The parts of first -/

/-- A commitment's part, under the label of its one-time proof or of its link. -/
abbrev partOf (h : Half) (safeguard : Bool) (label : String) : FlashProve.Compiler.Committed ℕ Unit := { h.committed safeguard with label }

theorem unsealed_spec (h : Half) (safeguard text) (proof : Slice U8) (pos rows : Usize) (root : Std.Array U8 32#usize) (label frame : Slice U8)
    (hr : rows.val = h.rows) (hl : bytes label.val = Chain.letters (h.committed safeguard).sampleLabel) (hf : bytes frame.val = h.frame) :
    once_proof.unsealed proof pos rows root label frame ⦃ leaf pos' =>
      KL.File.opening (blake true) (arr proof.val) (h.committed false).sealShape (arr root.val) [0] pos.val = some ([arr leaf.val], pos'.val) ∧
      KL.File.unsealed (blake true) (arr proof.val) (partOf h safeguard text) (bytes root.val) pos.val = some ((bytes leaf.val).take 32, pos.val) ⦄ok := by
  unfold once_proof.unsealed; simp only [lift, bind_tc_ok]
  ob o_mul _ _ => i hi; ob o_add _ _ => n hn; ob single_spec _ => v hv
  ob Trees.opening_spec _ _ _ _ _ => last opened
  ob o_add _ _ => o ho; ob part_spec _ _ _ => leaf ⟨-, hleaf⟩
  ob part_spec _ _ _ => anchor ⟨-, ha⟩; ob joined_spec _ _ => x hx
  ob Chain.start_spec _ _ => state hs
  ob take_spec _ _ _ => sample ⟨-, hsample⟩
  ob joined_spec _ _ => y hy; ob tagged_spec _ _ => d hd; ob o_same _ _ => b hb; ob o_assert _ => _ same
  oend
  have opened : KL.File.opening (blake true) (arr proof.val) (h.committed false).sealShape (arr root.val) [0] pos.val = some ([arr leaf.val], last.val) := by
    convert opened using 2
    · simp [FlashProve.Compiler.Committed.sealShape, Half.committed, Trees.toShape, hn, hi, hr, TreeLeaves.toRule]
    · simp [hv, Distinct.nums]
    · simp only [Trees.contents, hv, List.length_singleton, List.range_one, List.map_singleton, Prod.mk.injEq, and_true, List.cons.injEq]
      exact arr_eq (by simp [KL.File.L_cut, hleaf, ho, Trees.start, TreeLeaves.toRule, FlashProve.Compiler.LeafRule.saltLength])
  refine ⟨opened, ?_⟩
  rw [KL.File.unsealed, bind_at (a := pos.val) (o' := pos.val) rfl]
  refine (bind_at opened).trans ((bind_at (guard_at ?_)).trans (by simp; rfl))
  have first := congrArg L (hs _ hl)
  have second := hd.symm.trans (congrArg bytes (hb same))
  simp [arr, hx, ha, hf, L_toByteArray] at first
  simp [hy, hsample, first] at second
  simpa [H, Half.committed, show littleEndian 8 0 = [0, 0, 0, 0, 0, 0, 0, 0] from rfl] using second

theorem written_spec (front : Slice U8) (o n : Usize) (table : Slice field.F) :
    once_proof.written front o n table ⦃ _ => ((bytes front.val).drop o.val).take (16 * n.val) = elements (Field.zs table.val) n.val ⦄ok := by
  refine for_inv0 (fun i => ((bytes front.val).drop o.val).take (16 * i) = elements (Field.zs table.val) i) (by simp [elements]) fun i _ _ inv => ?_
  unfold once_proof.written_loop.body
  for_next lt
  · ob o_mul _ _ => a ha; ob o_add _ _ => b hb; ob FieldBytes.take_128_spec _ _ => x ⟨room, hx⟩
    ob o_sidx _ _ => y hy; ob Field.value_spec _ => v hv; ob o_assert _ => _ same
    oend
    refine ⟨lt, ‹_›, rfl, ?_⟩
    have entry : Field.zs table.val i.val = Field.z y := by simp [Field.zs, hy]
    rw [mul_add, List.take_add, inv, elements, elements, List.range_succ, List.flatMap_append, List.flatMap_singleton, entry, ← hv, ← same, hx,
      List.drop_drop, show o.val + 16 * i.val = b.val by scalar_tac]
    refine congrArg _ ((littleEndian_number _).symm.trans (congrArg (littleEndian · _) ?_))
    simp; omega
  · oend
    rwa [show n.val = i.val by scalar_tac]

theorem inputs_spec (proof : alloc.vec.Vec U8) (state) (pos : Usize) (root) (leaf : Slice U8) :
    once_proof.inputs proof state pos root leaf ⦃ v => v.val.map (·.abs) =
      [.ofBytes (bytes proof.val), .ofBytes (bytes state.val), .numbers [pos.val], .ofBytes ((bytes leaf.val).take 32),
        .ofBytes (bytes root.val), .ofBytes (((bytes leaf.val).drop 32).take 32), .ofBytes ((bytes leaf.val).drop 64)] ⦄ok := by
  unfold once_proof.inputs; simp only [lift, bind_tc_ok]
  ob o_push _ _ => _ v1; ob part_spec _ _ _ => _ ⟨-, x2⟩; ob o_push _ _ => _ v2; ob single_spec _ => _ x3; ob o_push _ _ => _ v3
  ob part_spec _ _ _ => _ ⟨-, x4⟩; ob o_push _ _ => _ v4; ob part_spec _ _ _ => _ ⟨-, x5⟩; ob o_push _ _ => _ v5
  ob part_spec _ _ _ => _ ⟨-, x6⟩; ob o_push _ _ => _ v6; ob o_sub _ _ => _ n; ob part_spec _ _ _ => _ ⟨-, x7⟩
  refine ospec_mono (o_push _ _) fun _ v7 => ?_
  simp_all [value.Val.abs, List.take_of_length_le]

theorem ended_spec (outputs : Slice value.Val) (size rows : Usize) (front : Slice U8) {a b c} (h : outputs.val.map (·.abs) = [a, b, c]) :
    once_proof.ended outputs size rows front ⦃ _ => Low.Ends a size.val ∧
      ((bytes front.val).drop 66).take (32 + 32 * rows.val) = elements b.f 2 ++ elements c.f (2 * rows.val) ⦄ok := by
  obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 (by simpa using congrArg List.length h : outputs.val.length = 3)
  obtain ⟨rfl, rfl, rfl⟩ : x.abs = a ∧ y.abs = b ∧ z.abs = c := by simpa [e] using h
  unfold once_proof.ended
  ob o_sidx _ _ => x' hx; ob Value.transcript_spec _ => last hl; ob o_assert _ => _ same
  ob o_sidx _ _ => y' hy; ob Value.fs_spec _ => s hs; ob written_spec _ _ _ _ => _ first
  ob o_mul _ _ => n hn; ob o_sidx _ _ => z' hz; ob Value.fs_spec _ => t ht
  refine ospec_mono (written_spec _ _ _ _) fun _ second => ?_
  obtain rfl : x = x' := by simpa [e] using hx
  obtain rfl : y = y' := by simpa [e] using hy
  obtain rfl : z = z' := by simpa [e] using hz
  constructor
  · exact ⟨_, hl, congrArg UScalar.val same⟩
  · rw [Value.zs_eq hs] at first; rw [Value.zs_eq ht, hn] at second
    rw [List.take_add, List.drop_drop]
    exact congrArg₂ _ first (by simpa [← mul_assoc] using second)

/-! ## first -/

theorem digestBytes_of {l : Bytes} (h : l.length = 32) : digestBytes (fun i => (number l).testBit i) = l := by
  have small : number l < 2 ^ 256 := by have := Quick.Run.ofLE_lt l; rwa [h, ← FlashProve.Compiler.number_eq] at this
  rw [digestBytes, Nat.ofBits_testBit, Nat.mod_eq_of_lt small, ← h, littleEndian_number]

theorem first_spec {h : Half} {safeguard code linkCode packed more} (hp : Low.pack (Low.Once.parts h safeguard code linkCode) = .ok packed)
    {plan : Slice U8} (same : bytes plan.val = L packed) (kind : U8) (id : Std.Array U8 32#usize) (proof : alloc.vec.Vec U8)
    (text : String) (mine : ByteArray) (rounds : Bytes → KL.File.Q ℕ Bytes) (low : kind.val ≤ 1)
    (hc : (Low.Once.parts h safeguard code linkCode)[kind.val]? = some mine) (ht : (Low.Once.parts h safeguard code linkCode)[2 + kind.val]? = some (Low.Once.letters text))
    (runs : Low.Once.Runs h more (rounds [u8 kind, 0]) mine) :
    once_proof.first plan kind id proof ⦃ front => (bytes proof.val).head? = some (u8 kind) ∧
      KL.File.first (blake true) (drawn true) (partOf h safeguard text) rounds (fun i => (number (bytes id.val)).testBit i) (arr proof.val) more =
        some (bytes front.val, ((bytes front.val).drop 34).take 32, (bytes front.val).drop 66) ⦄ok := by
  have part (k : Usize) {a} (e : (Low.Once.parts h safeguard code linkCode)[k.val]? = some a) : sections.section plan k ⦃ r => bytes r.val = L a ⦄ok :=
    ospec_mono (Machine.section_spec hp same k) fun _ ⟨_, e', r⟩ => Option.some.inj (e'.symm.trans e) ▸ r
  obtain ⟨m, compiled, ties⟩ := runs
  unfold once_proof.first; simp only [lift, bind_tc_ok]
  ob part 7#usize rfl => s rows; ob part 4#usize rfl => frame hf
  replace rows : s.len.val = h.rows := by simpa [L_toByteArray] using congrArg List.length rows
  rw [L_toByteArray] at hf
  ob o_mul _ _ => i hi; ob o_add _ _ => n hn; ob part_spec _ _ _ => front ⟨room, hfront⟩
  ob take_spec _ _ _ => options ⟨-, ho⟩; ob o_same _ _ => _ hb; ob o_assert _ => _ yes
  replace ho := congrArg bytes (ho.symm.trans (hb yes))
  ob take_spec _ _ _ => root ⟨-, hroot⟩; ob joined_spec _ _ => x hx; ob tagged_spec _ _ => d hd; ob o_same _ _ => _ hb; ob o_assert _ => _ yes
  replace hd := hd.symm.trans (congrArg bytes (hb yes))
  ob part 6#usize rfl => sample hs
  ob unsealed_spec h safeguard text _ _ _ _ _ _ rows (hs.trans (L_toByteArray _)) hf => ⟨leaf, pos⟩ ⟨opened, unsealed⟩
  ob o_add _ _ => k hk
  ob part k (by simpa [hk] using ht) => label hl; ob part 5#usize rfl => configuration hcf
  ob part_spec _ _ _ => y ⟨-, hy⟩; ob joined_spec _ _ => statement hst; ob Chain.start_spec _ _ => state hstate
  replace hstate := hstate text (hl.trans (L_toByteArray _))
  ob part _ (by simpa using hc) => own hown; ob inputs_spec _ _ _ _ _ => inputs hin
  ob Machine.run_spec compiled hown _ => outputs ⟨ν, rs, returns, given, results⟩
  simp only [hin, show List.range 7 = [0, 1, 2, 3, 4, 5, 6] from rfl, List.map_cons, List.cons.injEq, deref_val] at given
  obtain ⟨ν1, ν2, ν3, ν4, ν5, ν6, ν7, -⟩ := given
  obtain ⟨a, b, c, rfl, run⟩ := (ties ν).out returns
  ob ended_spec _ _ _ _ (by simpa using results) => _ ⟨ended, index⟩
  oend
  rw [← ν1, ← ν2, ← ν3, ← ν4, ← ν5, ← ν6, ← ν7] at run
  replace hn : n.val = 98 + 32 * h.rows := by scalar_tac
  simp only [deref_val, hn] at room hfront ho hroot hy opened unsealed hstate index
  have size : front.len.val = 0 + 2 + 32 + 32 + (32 + 32 * h.rows) := by simp [hfront] at room ⊢; omega
  replace room : 98 + 32 * h.rows ≤ proof.val.length := by simpa using room
  replace ho : ((bytes proof.val).drop 0).take 2 = [u8 kind, 0] := by simpa [Array.make] using ho
  replace hroot : ((bytes proof.val).drop (0 + 2)).take 32 = bytes root.val := by simp [hroot]
  replace hfront : bytes front.val = (bytes proof.val).take (98 + 32 * h.rows) := by simp [hfront]
  have copies : ((bytes proof.val).drop (0 + 2 + 32)).take 32 = ((bytes front.val).drop 34).take 32 := by
    rw [hfront, List.drop_take, List.take_take, min_eq_left (by omega)]
  have tail : ((bytes proof.val).drop (0 + 2 + 32 + 32)).take (32 + 32 * h.rows) = (bytes front.val).drop 66 := by
    rw [hfront, List.drop_take]; congr 1; omega
  have head : [u8 kind, 0] ++ bytes root.val ++ ((bytes front.val).drop 34).take 32 = (bytes proof.val).take 66 := by
    rw [← ho, ← hroot, ← copies, List.drop_zero, ← List.take_add, ← List.take_add]
  rw [size] at opened unsealed
  specialize run (arr leaf.val) _ _ ended opened (by simp) (by simp)
  rw [← rows, ← index, rows, List.take_of_length_le (i := 32 + 32 * h.rows) (by rw [← tail]; simp)] at run
  refine ⟨by simpa [List.head?_take] using congrArg List.head? ho, whole_at ?_⟩
  rw [bind_at (takeL_at (by omega)), bind_at (takeL_at (by omega)), bind_at (takeL_at (by omega)),
    show (partOf h safeguard text).indexLength = 32 + 32 * h.rows from rfl, bind_at (takeL_at (by omega)), ho, hroot, copies, tail]
  refine (bind_at (guard_at ⟨List.all_eq_true.2 fun _ e => decide_eq_true (by obtain rfl | rfl := List.mem_pair.1 e; exacts [low, by decide]), ?_⟩)).trans ?_
  swap
  · rw [digestBytes_of (by simp), ← hd]; simp [hx, hf, KL.File.fileHashes, Half.committed, H]
  have started : KL.File.chain (blake true) KL.File.zero32 text
      ((partOf h safeguard text).configuration ++ KL.File.fileHashes (blake true) (partOf h safeguard text) ++ [u8 kind, 0] ++ bytes root.val ++
        ((bytes front.val).drop 34).take 32).toByteArray = arr state.val := by
    rw [hstate, arr, hst, bytes_append, hcf, L_toByteArray, deref_val, hy]; simp [← head, KL.File.fileHashes, Half.committed]
  rw [bind_assoc, bind_at unsealed, bind_assoc, KL.File.Q.start, started]
  refine (bind_at run).trans ((bind_at (guard_at rfl)).trans ?_)
  rw [head, ← tail, ← List.take_add, show 66 + (32 + 32 * h.rows) = 98 + 32 * h.rows by omega, ← hfront]
  simp; rfl
end FV.Once
