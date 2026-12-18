-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- halves.rs computes FV.Op.Table.halve and raise. -/
import FV.Gen.Funs
import FV.Op.Halves
import FV.Proof.Scalar
open Aeneas Aeneas.Std Result Tie fv
namespace FV.Halves
open Op.Table (weight)

/-- Under v, the trait's methods are the operations of the field R. -/
structure Means {T C : Type} (S : halves.Scalar T C) (ring : C) (R : Base) (v : T → R.K) : Prop where
  plus (a b) : S.plus ring a b ⦃ r => v r = v a + v b ⦄ok
  minus (a b) : S.minus ring a b ⦃ r => v r = v a - v b ⦄ok
  times (a b) : S.times ring a b ⦃ r => v r = v a * v b ⦄ok
  power (a) (e : U128) : S.power ring a e ⦃ r => v r = v a ^ e.val ⦄ok
theorem prime : Means field.F.Insts.FvHalvesScalarTuple () .F Field.z := ⟨Field.add_spec, Field.sub_spec, Field.mul_spec, Field.pow_spec⟩
theorem binary : Means ext.E.Insts.FvHalvesScalarTuple () .E (·.val) := ⟨Ext.add_spec, Ext.sub_spec, Ext.mul_spec, Ext.pow_spec⟩
theorem late {m h} (V : Residue.Valid m (2 * h + 1)) : Means residue.Q.Insts.FvHalvesScalarModulus m (.late h) (Residue.res (2 * h + 1)) :=
  ⟨Residue.plus_spec V, Residue.minus_spec V, Residue.times_spec V, Residue.pow_spec V⟩

def entries (a : Val) : (R : Base) → List R.K | .F => a.fs | .E => a.es | .late h => a.rs.map (Nat.cast : ℕ → ZMod (2 * h + 1)) | .G => a.gs | .L => a.ls
def ofList : (R : Base) → List R.K → Val | .F => .prime | .E => .binary | .late h => fun l => .residues h (l.map ZMod.val) | .G => .third | .L => .logs
theorem table_eq (R n g) : Val.table R n g = ofList R ((List.range n).map g) := by cases R; exacts [rfl, rfl, congrArg _ (List.map_map ..).symm, rfl, rfl]

variable {T C : Type} {S : halves.Scalar T C} {ring : C} {R : Base} {v : T → R.K} {table coins : Slice T} {a b : Val}

theorem entry_spec (h : table.val.map v = entries a R) (i : Usize) : table.index_usize i ⦃ y => v y = a.tab R i.val ⦄ok :=
  ospec_mono (o_sidx _ _) fun y hy => by
    rw [show a.tab R i.val = (entries a R).getD i.val 0 by
      cases R <;> try rfl
      simp only [Val.tab, entries, List.getD_eq_getElem?_getD, List.getElem?_map]; cases a.rs[i.val]? <;> simp, ← h]; simp [hy]
theorem word_spec (w : Slice Usize) (i : Usize) : w.index_usize i ⦃ y => (w.val.map (·.val)).getD i.val 0 = y.val ⦄ok :=
  ospec_mono (o_sidx _ _) fun y hy => by simp [hy]

variable (M : Means S ring R v)
include M
section
variable {U P : Type} {I : scalar.Scalar T U P C} (L : Nests.Lawful I ring R) (same : L.val = v)
include same

theorem row_spec (ha : table.val.map v = entries a R) (EQ) (out : alloc.vec.Vec T) (first m : Usize) {f c zero} (hf : L.factor f c) (hz : v zero = 0) :
    halves.row EQ S I ring out table first m f zero ⦃ r =>
    r.val.map v = out.val.map v ++ (List.range (2 * m.val)).map fun j => a.tab R (first.val + j / 2) * weight EQ c (j % 2 = 1) ⦄ok := by
  refine for_inv (fun k (r : alloc.vec.Vec T) => r.val.map v = out.val.map v ++
    (List.range (2 * k)).map fun j => a.tab R (first.val + j / 2) * weight EQ c (j % 2 = 1)) (by simp) ?_
  rintro k s - le inv
  unfold halves.row_loop.body; for_next hk
  · ob o_add _ _ => p hp; ob entry_spec ha _ => y hy; ob L.scaled hf _ _ => upper hu
    rw [same, hz, add_zero, mul_comm] at hu
    refine ospec_bind (P := fun r => v r = v y * weight EQ c False) ?_ fun lower hl => ?_
    · cases EQ
      · simp [halves.lower, weight]
      · exact ospec_mono (M.minus _ _) fun r hr => by simp [hr, hu, weight, mul_sub]
    ob o_push _ _ => t ht; ob o_push _ _ => r hr; oend
    refine ⟨hk, ‹_›, rfl, ?_⟩
    simp [hr, ht, inv, hl, hu, hy, hp, Nat.mul_succ, List.range_succ, weight, show (2 * k.val + 1) / 2 = k.val by omega]
  · oend; rwa [show m.val = k.val by scalar_tac]

theorem parted_spec (ha : table.val.map v = entries a R) (hb : coins.val.map v = entries b R) (EQ) (rows m first stride place step : Usize) :
    halves.parted EQ S I ring table coins rows m first stride place step ⦃ r => r.val.map v = (List.range (2 * m.val * rows.val)).map fun i =>
      a.tab R (first.val + stride.val * (i / (2 * m.val)) + i % (2 * m.val) / 2) *
        weight EQ (b.tab R (place.val + step.val * (i / (2 * m.val)))) (i % (2 * m.val) % 2 = 1) ⦄ok := by
  unfold halves.parted; ob o_mul _ _ => _ -; ob o_mul _ _ => _ -
  generalize hg : (fun i : ℕ => a.tab R (first.val + stride.val * (i / (2 * m.val)) + i % (2 * m.val) / 2) *
    weight EQ (b.tab R (place.val + step.val * (i / (2 * m.val)))) (i % (2 * m.val) % 2 = 1)) = g
  refine for_inv (fun d (r : alloc.vec.Vec T) => r.val.map v = (List.range (2 * m.val * d)).map g) rfl ?_
  rintro d s - le inv
  unfold halves.parted_loop.body; for_next hd
  · ob o_mul _ _ => p hp; ob o_add _ _ => p' hp'; ob o_mul _ _ => q hq; ob o_add _ _ => q' hq'; ob entry_spec hb _ => c hc
    ob L.prepare _ _ => f hf; ob L.of _ => zero hz; rw [same] at hf hz
    ob row_spec M L same ha _ _ _ _ hf (hz.trans R.ofWord_zero) => r hr; oend
    refine ⟨hd, ‹_›, rfl, ?_⟩
    rw [hr, inv, Nat.mul_succ, List.range_add, List.map_append, List.map_map, hc, hq', hq, hp', hp]
    refine congrArg _ (List.map_congr_left fun j hj => ?_)
    replace hj := List.mem_range.1 hj
    simp only [← hg, Function.comp, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mul_add_div (by omega : 2 * m.val > 0), Nat.div_eq_of_lt hj, Nat.add_zero]
  · oend; rwa [show rows.val = d.val by scalar_tac]

theorem halve_spec {x : List Val} (ha : table.val.map v = entries (x.getD 0 .none) R) (hb : coins.val.map v = entries (x.getD 1 .none) R) (w) :
    halves.halve S I ring table coins w ⦃ r => ofList R (r.val.map v) = Op.Table.halve R x (w.val.map (·.val)) ⦄ok := by
  unfold halves.halve
  ob word_spec _ _ => rows h0; ob word_spec _ _ => m h1; ob word_spec _ _ => first h2; ob word_spec _ _ => stride h3
  ob word_spec _ _ => place h4; ob word_spec _ _ => step h5; ob word_spec _ _ => eq h6
  unfold Op.Table.halve; erw [h0, h1, h2, h3, h4, h5, h6]
  split <;> refine ospec_mono (parted_spec M L same ha hb _ _ _ _ _ _ _) fun r hr => ?_
  · rw [hr, show (eq.val != 0) = false by simp [*]]; exact (table_eq ..).symm
  · rw [hr, show (eq.val != 0) = true by simp; scalar_tac]; exact (table_eq ..).symm
end

theorem raise_spec {x : List Val} (ha : table.val.map v = entries (x.getD 0 .none) R) (w) :
    halves.raise S ring table w ⦃ r => ofList R (r.val.map v) = Op.Table.raise R x (w.val.map (·.val)) ⦄ok := by
  unfold halves.raise; simp only [lift, bind_tc_ok]
  ob word_spec _ _ => rows h0; ob word_spec _ _ => place h1; ob word_spec _ _ => add h2; ob word_spec _ _ => low h3; ob word_spec _ _ => high h4
  ob Field.join_spec _ _ => e he
  replace he : low.val + 2 ^ 64 * high.val = e.val := by simp [he]
  unfold Op.Table.raise; erw [h0, h1, h2, h3, h4, he, table_eq]
  refine for_inv (fun d (r : alloc.vec.Vec T) => r.val.map v = (List.range d).map fun d =>
    (x.getD 0 .none).tab R (place.val + d) ^ e.val + if add.val = 0 then 0 else (x.getD 0 .none).tab R (place.val + d)) rfl ?_
  rintro d s - le inv
  unfold halves.raise_loop.body; for_next hd
  · ob o_add _ _ => p hp; ob entry_spec ha _ => y hy
    refine ospec_bind (P := fun r => v r = v y ^ e.val) ?_ fun t ht => ?_
    · unfold halves.raised; split
      · exact ospec_mono (M.times _ _) fun r hr => by rw [hr, ‹e = _›]; exact (pow_two _).symm
      · exact M.power _ _
    refine ospec_bind (P := fun r => v r = v t + if add.val = 0 then 0 else v y) ?_ fun u hu => ?_
    · unfold halves.added; split
      · simp [‹add = _›]
      · rw [if_neg (by scalar_tac)]; exact M.plus _ _
    ob o_push _ _ => r hr; oend
    refine ⟨hd, ‹_›, rfl, ?_⟩
    simp only [hr, List.range_succ, List.map_append, inv, List.map_singleton, hu, ht, hy, hp]
  · oend; dsimp only; rw [inv, show rows.val = d.val by scalar_tac]
end FV.Halves
