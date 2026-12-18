-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Floats
import Consts.Moved
import Consts.Texts.Under
/- The classifier's tests in bf16. -/
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open KL KL.Spec KL.Klv KL.Bridge KL.Ends KL.Says KL.Says.Further Consts Consts.Small Consts.Moved
namespace Floats
def other (n : Nm) : Bool := match n.kind with | .cell => n.layer ≠ 0 || n.key ≠ "safeguard/verdict" | .own => n.key ≠ "verdict" | _ => true
theorem other_ok {n} (h : other n) : Behind.other n := decide_eq_true ⟨by rintro rfl; exact absurd h (by decide), by rintro rfl; exact absurd h (by decide)⟩
noncomputable def without (a : Ex) : Bool := Ex.rec (fun _ => true) (fun n _ => other n) (fun _ _ => true) (fun _ _ x y => x && y) (fun _ _ x y => x && y) (fun _ _ x => x) a
theorem without_ok (a : Ex) : without a → ∀ n ∈ a.names, Behind.other n := by
  induction a with
  | leaf n => exact fun h => List.forall_mem_singleton.2 (other_ok h)
  | add _ _ x y | mul _ _ x y => exact fun h => have h := Bool.and_eq_true_iff.1 h; List.forall_mem_append.2 ⟨x h.1, y h.2⟩
  | sum _ _ x => exact x
  | _ => exact fun _ => List.forall_mem_nil _
noncomputable def free (R : Both) : Bool := (R.plain.zero.all without && (R.plain.bits.map (·.1.table) ++ R.plain.within.map (·.1)).all other) && (R.exact.zero ++ R.exact.sized.map (·.1)).all (without ·.ex)
theorem free_ok {R} (h : free R) : untabled R ∧ ∀ p : Nm → Bool, (∀ n, Behind.other n → p n) → R.reads p := by
  simp only [free, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨⟨⟨fun a m k => absurd (without_ok a (h.1.1 a m) _ k) (by decide), fun m => absurd (h.1.2 _ m) (by decide)⟩, fun a m k => absurd (without_ok _ (h.2 a m) _ k) (by decide)⟩, fun p k => ?_⟩
  simp only [Both.reads, Rules.only, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map] at h ⊢
  exact ⟨⟨⟨⟨⟨fun a m n u => k n (without_ok a (h.1.1 a m) n u), fun a m => k _ (other_ok (h.1.2.1 a m))⟩, fun a m => k _ (other_ok (h.1.2.2 a m))⟩, fun a m n u => k n (without_ok _ (h.2.1 a m) n u)⟩,
    fun a m n u => k n (without_ok _ (h.2.2 a m) n u)⟩, fun _ _ => ⟨k _ (other_ok rfl), k _ (other_ok rfl)⟩⟩
theorem free_all {l : List Both} (h : l.all free) : free (.all l) := by
  simp only [free, Both.all, Rules.all, Exacts.all, Bool.and_eq_true, List.all_eq_true, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap] at h ⊢
  exact ⟨⟨fun R m => (h R m).1.1, fun R m => (h R m).1.2.1, fun R m => (h R m).1.2.2⟩, fun R m => (h R m).2.1, fun R m => (h R m).2.2⟩
variable (W : Bf16.Whole)
noncomputable def layer (i : ℕ) : Bool := free (@Bf16.layerRules W.Z W.B i W.B.reach) && letI := W.B.reach; free (.all (Bf16.attentionMore W.Z W.B i (Bf16.streamEx W.Z W.B i) ++ Bf16.secondMore W.Z W.B i))
noncomputable def ends : Bool := (free (Bf16.spelledOut 0 (Bf16.lastShapes W.Z)) && free (Bf16.normRules W.Z W.B 0 "last/norm" "last/numbers" (Bf16.streamEx W.Z W.B W.Z.layers))) &&
  (W.tokenExact :: (List.range W.ends.turns).map W.turnExact ++ if W.question = 0 then [] else
    W.logitRule "clear" (W.lineOf "head/lines" (.num W.ends.clear)) (Bf16.Whole.unused (.num W.ends.clear)) :: (List.range (W.Z.layers + 1)).map W.probeExact).all free
noncomputable def sized : Bool := (free { exact := { sized := [(Bf16.streamEx W.Z W.B 0, 2 ^ 128)] } } && free W.storeSized) && (W.bitSized :: (List.range W.ends.turns).map W.marginMore).all free
theorem free_of {W} (a : layer W 0) (b : ∀ j, layer W (j + 1)) (c : ends W) (f : sized W) : free W.exact ∧ free W.more := by
  have l i := Bool.and_eq_true_iff.1 (show layer W i by cases i; exacts [a, b _])
  simp only [ends, sized, Bool.and_eq_true] at c f
  have two {x y : Bool} (u : x = true) (v : y = true) : (x && y) = true := Bool.and_eq_true_iff.2 ⟨u, v⟩
  exact ⟨free_all (two (free_all (two c.1.1 (two c.1.2 (List.all_eq_true.2 (List.forall_mem_map.2 fun i _ => (l i).1))))) c.2),
    free_all (two (free_all (two (free_all (two f.1.1 (List.all_eq_true.2 (List.forall_mem_map.2 fun i _ => (l i).2)))) (two f.1.2 rfl))) f.2)⟩
def plain : Further := let bits := ["bit_0", "bit_1", "bit_2", "bit_3", "bit_4", "bit_5", "bit_6", "bit_7"]
  { thresholds := [none], counts := [none], shown := bits, policy := none, last := "bit_8", names := bits.zipIdx, top := 8, classes := true, tells := true
    fixes := {}, expressions := [], tokens := "", steps := ⟨.empty, 0, 0, [], [], true, 2, 0⟩ }
/-- The bit check's tests and those of the way back, but for the exact rules. -/
noncomputable def told : Bool := let K := Behind.floats W 96; let b := Behind.onto W.ends K W.late.toBranch
  (plain.toTelling.ok W.ends b ∧ plain.apart W.ends plain.place b ∧ (Behind.honestly W.ends K (Behind.slackly W).honest).promised.only (plain.spare W.ends plain.place)) ∧
    pastParts W.ends plain.place plain.items 0 = 0 ∧ Behind.leaves W.ends K { W.late with exact := {} } {} {}
def behind (n length slots : ℕ) : Bf16.Whole := ((short n).whole (batch (short n) (terms length (some 96)) slots 0) (terms length (some 96)).toManner).get rfl
def rest (n : ℕ) : Bool := Behind.ok W.ends (Behind.floats W 96) (keptLate ⟨⟨[], []⟩, short n⟩ W.B W.late).toBranch ∧ ∀ q ∈ W.late.longData, q.1.kind = .long
#lift layer ends sized rest told
def Tried (n length slots : ℕ) : Prop := let W := behind n length slots; (free W.exact ∧ free W.more) ∧ rest W n ∧ told W
theorem behind1024 : Tried 7 1024 96 := ⟨free_of (by quick) (by rw [Consts.Behind.Floats.layer.eq]; at_hidden; kern) (by quick) (by quick), by quick, by quick⟩
theorem behind2048 : Tried 6 2048 48 := ⟨free_of (by quick) (by rw [Consts.Behind.Floats.layer.eq]; at_hidden; kern) (by quick) (by quick), by quick, by quick⟩
theorem behind4096 : Tried 4 4096 16 := ⟨free_of (by quick) (by rw [Consts.Behind.Floats.layer.eq]; at_hidden; kern) (by quick) (by quick), by quick, by quick⟩
theorem tried {n length slots} (k : (n, length, slots) ∈ [(7, 1024, 96), (6, 2048, 48), (4, 4096, 16)]) : Tried n length slots := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at k
  rcases k with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩; exacts [behind1024, behind2048, behind4096]
theorem behind_ok {T : Papers} {L : Bridge.Setup} {n length} (k : (n, length, T.slots) ∈ [(7, 1024, 96), (6, 2048, 48), (4, 4096, 16)])
    (e : L.lineup = short n ∧ T.terms = terms length (some 96) ∧ T.spans = 0) : behindOk T L 96 := by
  obtain ⟨a, b, -⟩ := tried k; obtain ⟨_, U⟩ := L; obtain ⟨rfl, t, s⟩ := e
  unfold behindOk; rw [unshared_eq, t, s]
  exact decide_eq_true ⟨(of_decide_eq_true b).1, (free_ok a.1).1, (of_decide_eq_true b).2⟩
theorem told_ok {W} (a : free W.exact ∧ free W.more) (t : told W) {X : Further} (e : X.toTelling = plain.toTelling ∧ X.place = plain.place) :
    let K := Behind.floats W 96; let b := Behind.onto W.ends K W.late.toBranch; let p := X.spare W.ends X.place
    (X.toTelling.ok W.ends b ∧ X.apart W.ends X.place b ∧ (Behind.honestly W.ends K (Behind.slackly W).honest).promised.only p) ∧
      (W.late.exact.reads p ∧ W.more.reads p) ∧ Behind.leaves W.ends K W.late {} W.more := by
  obtain ⟨x, y, z⟩ := of_decide_eq_true t; obtain ⟨u, v, w, z⟩ := of_decide_eq_true z; rw [e.1, e.2]
  have s n (h : Behind.other n) : plain.spare W.ends plain.place n := by rw [Telling.spare, y]; exact decide_eq_true fun m => (of_decide_eq_true h).2 (List.mem_singleton.1 m)
  exact ⟨x, ⟨(free_ok a.1).2 _ s, (free_ok a.2).2 _ s⟩, decide_eq_true ⟨u, v, ⟨w.1, w.2.1, (free_ok a.1).2 _ fun _ => id, (free_ok a.2).2 _ fun _ => id⟩, z⟩⟩
/-- The sizes under further settings, where nothing is public and the raw rows are 2,048 places of 512 words. -/
theorem behind_sizes {X : Further} (facts : X.toFacts = ⟨[], [none], [none], none⟩) (steps : X.steps.block = 0 ∧ X.steps.shown = []) :
    ∀ k ∈ [(7, 1024, 96), (6, 2048, 48), (4, 4096, 16)], let q := terms k.2.1 (some 96); let B := batch (short k.1) q k.2.2 0
      ((request (filler q).1 (filler q).2).Valid q ∧ B.spans ≤ B.longest) ∧ ∀ P ∈ (short k.1).members false oneSlot q.toManner,
        P.ends.channels = 6144 ∧ X.toFacts.ok P.ends ⟨2048, 512, 12⟩ ∧ X.roomy P.ends ⟨2048, 512, 12⟩ (2 ^ 20) 6144 [] := by
  have this E C a b : X.roomy E C a b [] = plain.roomy E C a b [] := by 
    have p : plain.toFacts = ⟨[], [none], [none], none⟩ ∧ plain.steps.block = 0 ∧ plain.steps.shown = [] := ⟨rfl, rfl, rfl⟩
    unfold Further.roomy Further.value; simp only [facts, steps, p, ne_eq, not_true, false_imp_iff]
  simp only [this, facts]; clear * -; kern
end Floats
