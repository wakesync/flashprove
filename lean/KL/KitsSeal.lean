-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KitsSeal.lean: which inputs provers hash beside seals (after KL/StarOnly); roots of seals drawn ahead; equal roots. -/
import KL.KitsAhead
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star Prob HashCore HashCore.ZK
open RandomizedOracleAlgorithm (each)
open HashCore.Hide.Twin2.Addr (labLaw)
attribute [-simp] evaluate_hash
local notation "RA" => RandomizedOracleAlgorithm
local notation "Bytes" => Compiler.Bytes
local notation "Pr" => VerifiableInference.Prob
variable {α β W V V' : Type} {h : Hash} {ok : BitString → Prop} {labels : Set String}
/-- As Clear, but for the leaves of seals. -/
structure Free (labels : Set String) (h : Hash) (ok : BitString → Prop) : Prop where
  even : ∀ b : Bytes, Even b.length → ok (bitsOfBytes b)
  use : ∀ u ∈ [7, 9, 11, 16, 18, 21, 22, 44, 6, 23, 24, 26], ∀ x, ok (bitsOfBytes (tagged u x))
  leaf : ∀ x tree place, tree % 256 ≠ 0 → ok (bitsOfBytes (tagged 1 (x ++ littleEndian 2 (leafMark tree place))))
  inner : ∀ y, ∀ label ∈ innerLabels, ∀ data, ok (chainInput (digestBytes (h y)) label data)
  cell : ∀ y, ∀ u ∈ [3, 8, 12], ∀ x, ok (bitsOfBytes (tagged u (digestBytes (h y) ++ x)))
  first : ∀ l d, Ride.Fit l → l ∉ labels → ok (chainInput zeros l d)
theorem Clear.free (k : Clear labels h ok) : Free labels h ok := ⟨k.lets.even, fun u m => (by revert u; decide : u ∈ [1, 7, 9, 11, 16, 18, 21, 22, 44] ∨ u ∈ [6, 23, 24, 26]).elim (k.lets.use u) (k.seals u),
  fun _ _ _ _ => k.lets.use 1 (.head _) _, k.lets.inner, k.lets.cell, k.first⟩
def Unsealed (y : BitString) : Prop := ∀ salt content, y ≠ bitsOfBytes (sealInput salt content)
theorem unsealed : Free labels h Unsealed := by
  have use u (m : u < 128 ∧ u ≠ 1) x : Unsealed (bitsOfBytes (tagged u x)) := fun _ _ e => m.2 (hashInput_inj m.1 (by norm_num) e).1
  refine ⟨fun b even _ _ e => HashCore.Hide.Twin2.tagged_even even (bitsOfBytes_injective e).symm, fun u m => use u (by revert u; decide), fun x tree place n _ _ e => n ?_,
    fun _ _ _ _ => use 2 (by decide) _, fun _ u m _ => use u (by revert u; decide) _, fun _ _ _ _ => use 2 (by decide) _⟩
  have := congrArg (fun l : Bytes => (l.headD 0).toNat) (List.append_inj' (hashInput_inj (by norm_num) (by norm_num) e).2 (by simp [littleEndian])).2
  simpa [littleEndian, leafMark, List.range_succ] using this
namespace Free
variable (lets : Free labels h ok)
include lets
theorem seals : Seals ok := fun u m => lets.use u (by revert u; decide)
theorem tagged (u : ℕ) (x : Bytes) (m : u ∈ [7, 9, 11, 16, 18, 21, 22, 44, 6, 23, 24, 26] := by decide) : Only h ok (hash (tagged u x)) := only_hash (lets.use u m x)
theorem levelAbove : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelAbove l)
  | [], _ | [_], _ => only_pure _
  | a :: b :: l, all => (only_hash (lets.even _ (by rw [List.length_append, all a (by simp), all b (by simp)]; decide))).bind
    ((levelAbove l fun d m => all d (by simp [m])).bind (only_pure _))
theorem levelsAbove : ∀ (k : ℕ) (l : List Bytes), (∀ d ∈ l, d.length = 32) → Only h ok (levelsAbove k l)
  | 0, _, _ => only_pure _
  | k + 1, l, all => (lets.levelAbove l all).bind ((levelsAbove k _ ((levelAbove_facts h l).2.1 all)).bind (only_pure _))
theorem fours : ∀ l : List Bytes, (∀ d ∈ l, d.length = 32) → Only h ok (levelOfFours l)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => only_pure _
  | a :: b :: c :: d :: l, all => (only_hash (lets.even _ (by simp only [List.length_append, all a (by simp), all b (by simp), all c (by simp), all d (by simp)]; decide))).bind
    ((fours l fun d m => all d (by simp [m])).bind (only_pure _))
theorem build {shape : TreeShape} {leaves : Leaves} (even : shape.EvenAt leaves) (off : Off shape) : Only h ok (shape.build leaves) := by
  refine (only_mapM fun place m => ?_).bind ?_
  · cases e : shape.rule with
    | salted tree padded => exact only_hash (lets.leaf _ _ _ (off _ _ e))
    | whole => exact only_hash (lets.even _ (even e place (List.mem_range.1 m)))
    | parts count =>
      refine (only_mapM fun i _ => only_hash ?_).bind (only_hash ?_) <;> split
      exacts [lets.even _ (by rw [‹List.length _ = _›]; decide), lets.use 16 (by decide) _, lets.even _ (Ride.even_flatten (by simp)), lets.use 18 (by decide) _]
  have long : ∀ d ∈ ((List.range shape.leaves).mapM fun place => shape.rule.hash place (leaves place).1 (leaves place).2).evaluate h, d.length = 32 := by simp [length_leafHash]
  dsimp only
  split
  · exact (lets.fours _ long).bind ((lets.levelsAbove _ _ (levelOfFours_facts h _).2.1).bind (only_pure _))
  · exact (lets.levelsAbove _ _ long).bind (only_pure _)
theorem flush {t : Transcript} (l : Answer h t.state) : Only h ok t.flush ∧ Answer h (t.flush.evaluate h).state := by
  unfold Transcript.flush
  split
  exacts [⟨only_pure _, l⟩, let ⟨_, e⟩ := l; chain' (e ▸ lets.inner _ _ (by decide) _)]
theorem absorb {t : Transcript} (l : Answer h t.state) (label data) (inner : label ∈ innerLabels := by decide) : Only h ok (t.absorb label data) ∧ Answer h ((t.absorb label data).evaluate h).state :=
  have ⟨a, _, e⟩ := lets.flush l
  have b := chain' (h := h) (e ▸ lets.inner _ label inner data)
  ⟨a.bind b.1, by rw [Transcript.absorb, evaluate_bind]; exact b.2⟩
theorem value {state : Bytes} (l : Answer h state) (cell : Cell) : Only h ok (cell.value state) := by
  obtain ⟨y, rfl⟩ := l
  cases cell
  exacts [only_hash (lets.cell y 3 (by decide) _), only_hash (lets.cell y 8 (by decide) _), only_hash (List.append_assoc .. ▸ lets.cell y 12 (by decide) _)]
theorem search (bits : ℕ) (state : Bytes) : ∀ tries first, Only h ok (search bits state tries first)
  | 0, _ => only_pure _
  | tries + 1, first => (lets.tagged 44 _).bind (by
    split
    exacts [only_pure _, search bits state tries _])
theorem run (s : Strategy ℕ α) : Aside s → ∀ (t : Transcript) trees file, Answer h t.state → Only h ok (s.run t trees file) := by
  induction s with
  | done => exact fun _ _ _ _ l => only_pure _
  | message _ _ ih => exact fun e _ _ _ l => ih e _ _ _ l
  | oracle _ _ _ _ ih => exact fun e t _ _ l => (lets.build e.1.1 e.1.2).bind ((lets.absorb l _ _).1.bind (ih e.2 _ _ _ (lets.absorb l _ _).2))
  | coins _ _ ih => exact fun e t _ _ l => (lets.flush l).1.bind ((only_mapM fun _ _ => lets.value (lets.flush l).2 _).bind (ih _ (e _) _ _ _ (lets.flush l).2))
  | draw _ _ ih => exact fun e t _ _ l => have a := lets.absorb (lets.flush l).2 "drawn" []
      (lets.flush l).1.bind ((only_mapM fun _ _ => lets.value (lets.flush l).2 _).bind (a.1.bind (ih _ (e _) _ _ _ a.2)))
  | answer _ _ marked _ ih =>
    intro e t _ _ l
    cases marked
    exacts [(lets.flush l).1.bind (ih e _ _ _ (lets.flush l).2), (lets.absorb l "open" []).1.bind (ih e _ _ _ (lets.absorb l "open" []).2)]
  | work _ _ ih => exact fun e t _ _ l => have a d := lets.absorb (lets.flush l).2 "c" d
      (lets.flush l).1.bind ((lets.search _ _ _ _).bind ((a _).1.bind (ih _ (e _) _ _ _ (a _).2)))
theorem steps (τ a b) (s : Strategy ℕ α) : Aside s → ∀ k trees, Only h ok (steps τ a b s k trees) := by
  induction s with
  | done => exact fun _ _ _ => only_pure _
  | message _ _ ih | answer _ _ _ _ ih => exact fun e _ _ => (ih e _ _).bind (only_pure _)
  | oracle _ _ _ _ ih => exact fun e _ _ => (lets.build e.1.1 e.1.2).bind ((ih e.2 _ _).bind (only_pure _))
  | coins _ _ ih | draw _ _ ih | work _ _ ih => exact fun e _ _ => (ih _ (e _) _ _).bind (only_pure _)
theorem lay {σ τ opening} : ∀ (l : List Star.Step) p k file, Only h ok (lay σ τ opening l p k file)
  | [], _, _, _ => only_pure _
  | .message _ :: l, _, _, _ | .root _ :: l, _, _, _ | .coins _ :: l, _, _, _ | .draw _ :: l, _, _, _ | .answer .. :: l, _, _, _ => lay l _ _ _
  | .work bits :: l, p, _, _ => by
    rw [Star.lay]; split; · exact only_pure _
    refine (lets.search _ _ _ _).bind ?_
    cases DeterministicOracleAlgorithm.evaluate h (Compiler.search ..); exacts [only_pure _, lay l _ _ _]
theorem write {attempts : Attempts ℕ α} (even : ∀ second, Aside (attempts second).2) {label} (fit : Ride.Fit label ∧ label ∉ labels) (statement retry trees) : Only h ok (attempts.write retry label statement trees) := by
  have one (second : Bool) : Only h ok (chain zeros label (statement (attempts second).1) >>= fun t => (attempts second).2.run t trees [] >>= fun r => pure ((attempts second).1, r)) :=
    have k := chain' (h := h) (lets.first _ _ fit.1 fit.2); k.1.bind ((lets.run _ (even _) _ _ _ k.2).bind (only_pure _))
  refine (one false).bind ?_
  split
  exacts [one true, only_pure _]
theorem string (pieces) : Only h ok (drawString pieces) := only_mapM fun _ _ => lets.tagged 11 _
theorem commitment {N X} (part : Committed N X) (root) : Only h ok (part.commitment root) := Only.bind (x := part.fileHashes) ((only_mapM fun _ _ => lets.tagged 9 _).bind (only_pure _)) fun _ m => List.mem_singleton.1 m ▸ lets.use 7 (by decide) _
end Free
theorem Aside.salted : ∀ {s : Strategy ℕ α} σ, Aside s → Aside (s.salted σ) ∧ s.EvenLeaves := by
  intro s
  induction s with
  | done => exact fun _ _ => ⟨trivial, trivial⟩
  | message _ _ ih | answer _ _ _ _ ih => exact ih
  | oracle _ _ _ _ ih => exact fun _ e => (ih _ e.2).imp (⟨e.1, ·⟩) (⟨e.1.1, ·⟩)
  | coins _ _ ih | draw _ _ ih | work _ _ ih => exact fun σ e => ⟨fun v => (ih v _ (e v)).1, fun v => (ih v σ (e v)).2⟩

/-! ## Answers at new inputs -/
attribute [local irreducible] low in
theorem marks {k} {pre : RA W} {x : W → Fin k → BitString} (off : ∀ w j, ¬ ok (x w j)) (avoids : ∀ h, Avoids h ok pre) {rest : W → (Fin k → Digest) → RA V} {mid : (Fin k → Digest) → RA V'} {E E' c}
    (under : ∀ L h, eventProbability ((mid L).run h) E' ≤ expect (pre.run h) (fun w => if (x w).Injective then eventProbability ((rest w L).run (hashWithValues ((flat fun j => [(x w j, L j)]).lookup ·) h)) E else 0) + c) :
    expect (labLaw Finset.univ) (fun L => Pr (mid L) E') ≤ Pr (pre.bind fun w => (each fun j => .query (x w j) .done).bind (rest w)) E + c := by
  let keyed : Keyed (Fin k) V := .lift pre fun w => keach (fun j κ => .mark j (x w j) fun d => κ [d]) fun made => .lift (rest w fun e => (made e).headD default) fun v => .done (some v)
  refine le_trans ?_ (add_le_add ((Keyed.ahead_le (B := Finset.univ) keyed E).trans (prob_mono fun h => ?_)) le_rfl); swap
  · simp only [keyed, Keyed.plain_lift, Ride.run_bind, event_eq, expect_bind, Keyed.gives]
    refine expect_mono _ fun w => (keach_plain (h := h) (F := fun p => expect (p.plain.run h) (·.elim 0 (E.indicator 1))) (a := fun j => .query (x w j) fun a => .done [a]) (fun e κ => ?_) _).trans ?_
    · exact (expect_pure ..).ge
    rw [each_map (h := h) (f := fun j => .query (x w j) .done) (g := fun j => .query (x w j) fun a => .done [a]) (fun _ a => [a]) fun _ => Eq.symm (PMF.pure_map ..), expect_map]
    refine expect_mono _ fun y => ?_
    rw [Keyed.plain_lift]; erw [Ride.run_map, expect_map]; rfl
  rw [← expect_const (labLaw (Finset.univ : Finset (Fin k))) c, ← expect_add]
  refine expect_mono _ fun L => prob_le fun h => (under L h).trans (add_le_add ?_ le_rfl)
  simp only [event_eq, Keyed.gives]
  refine le_trans (expect_mono _ fun w => ?_) ((low_lift (U := fun c => c.val < 0) nofun _ (avoids h)).trans (low_le _ nofun nofun))
  split; swap; · exact zero_le
  rename_i one
  refine le_trans ?_ (keach_low (P := fun _ => True) (fun _ _ => id) (a := fun j => DeterministicOracleAlgorithm.asExperimentStep (.done (some ([L j], [(x w j, L j)])))) (I := fun i old => ∀ z ∈ old, ∃ e, e.val < i ∧ z.1 = x w e) (U := fun i (c : Fin k) => c.val < i)
    (fun e old before κ G _ le => ?_) [] nofun _ (fun y => if ∃ e, y e = none then 0 else expect ((rest w fun e => ((pack y).1 e).headD default).run (hashWithValues ((pack y).2.lookup ·) h)) (E.indicator 1))
    (fun x u => if_pos (u.resolve_right fun n => n trivial)) fun x own => ?_)
  · rw [each_sure, expect_pure, if_neg nofun]; rfl
  · rw [Ride.run_step, expect_pure]
    exact (le (_, [_]) (List.forall_mem_cons.2 ⟨⟨e, Nat.lt_succ_self _, rfl⟩, fun z u => (before z u).imp fun _ k => ⟨k.1.trans (Nat.lt_succ_self _), k.2⟩⟩)).trans (low_mark (Finset.mem_univ _) (lt_irrefl _) (off w e)
      (fun z u c => let ⟨_, lt, o⟩ := before z u; lt.ne (congrArg _ (one (o.symm.trans c)))) fun a u => u.elim (·.trans (Nat.lt_succ_self _)) (· ▸ Nat.lt_succ_self _))
  rw [List.append_nil]
  unfold low; refine le_iInf₂ fun _ _ => le_iInf₂ fun _ _ => ?_
  rw [Keyed.run_last, expect_map]
  split; exacts [zero_le, le_rfl]
/-- Answers at inputs that can't be foretold are seldom met. -/
theorem unmet {Ω} {μ : PMF Ω} {v : Ω → VerifiableInference.Table} {δ} (rare : ∀ y, eventProbability μ {ω | v ω y ≠ none} ≤ δ) (E) : ∀ (a : RA α) (q : ℕ), a.QueryBound q →
    eventProbability (a.run h) E ≤ expect μ (fun ω => eventProbability (a.run (hashWithValues (v ω) h)) E) + q * δ
  | .done _, _, _ => (expect_const ..).ge.trans le_self_add
  | .query .., 0, b => b.elim
  | .sample n next, q, b => by
    rw [RandomizedOracleAlgorithm.QueryBound] at b
    simp only [RandomizedOracleAlgorithm.run, event_bind]
    rw [expect_comm, ← expect_const (unif (Fin (n + 1))) (_ * _), ← expect_add]
    exact expect_mono _ fun i => unmet rare E (next i) q (b i)
  | .query x next, q + 1, b => by
    refine (unmet rare E (next (h x)) q (b _)).trans ?_
    rw [Nat.cast_succ, add_mul, one_mul, add_comm (_ * _), ← add_assoc]
    refine add_le_add (le_trans ?_ (add_le_add le_rfl (rare x))) le_rfl
    rw [event_eq μ, ← expect_add]
    refine expect_mono _ fun ω => ?_
    cases e : v ω x
    · exact le_add_right (by simp [RandomizedOracleAlgorithm.run, hashWithValues, e])
    · exact (event_le_one ..).trans (by simp [e])

/-! ## Equal roots -/
/-- The leftmost path from a root down to an input of a leaf, among given inputs. -/
inductive Spine (h : Hash) (S : BitString → Prop) (x : Bytes) : Bytes → Prop
  | leaf : S (bitsOfBytes (tagged 1 x)) → Spine h S x ((hash (tagged 1 x)).evaluate h)
  | node {a b} : Spine h S x a → b.length = 32 → S (bitsOfBytes (a ++ b)) → Spine h S x ((hash (a ++ b)).evaluate h)
variable {S : BitString → Prop}
theorem Spine.one (no : ∀ x y, S x → S y → h x = h y → x = y) {x d} (u : Spine h S x d) : d.length = 32 ∧ ∀ {y d'}, Spine h S y d' → d = d' → x = y := by
  have same {a b} (u v) (e : (hash a).evaluate h = (hash b).evaluate h) : a = b := bitsOfBytes_injective (no _ _ u v (CodeToy.digestBytes_injective e))
  have long {x d} (u : Spine h S x d) : d.length = 32 := by cases u <;> exact length_digestBytes _
  refine ⟨long u, ?_⟩
  induction u with
  | leaf s =>
    rintro _ _ (s' | ⟨v, l, s'⟩) e <;> replace e := same s s' e
    exacts [(HashCore.Hide.Twin2.tagged_use (by norm_num) (by norm_num) e).2, (HashCore.Hide.Twin2.tagged_even (by rw [List.length_append, long v, l]; decide) e).elim]
  | node u l s ih =>
    rintro _ _ (s' | ⟨v, l', s'⟩) e <;> replace e := same s s' e
    exacts [(HashCore.Hide.Twin2.tagged_even (by rw [List.length_append, long u, l]; decide) e.symm).elim, ih v (List.append_inj' e (l.trans l'.symm)).1]
theorem asked {x} (o : Only h S (hash x)) : S (bitsOfBytes x) := o _ (.head _)
theorem spine {shape : TreeShape} {leaves : Leaves} (salted : shape.rule.saltLength ≠ 0 ∧ 0 < shape.leaves) (plain : ¬shape.InFours) (only : Only h S (shape.build leaves)) :
    ∃ u v, v.length = 6 ∧ Spine h S (u ++ (leaves 0).1 ++ v) ((shape.build leaves).evaluate h).root := by
  have up {x} : ∀ (k : ℕ) (l : List Bytes) d, All32 (d :: l) → Spine h S x d → Only h S (levelsAbove k (d :: l)) → Spine h S x (top ((levelsAbove k (d :: l)).evaluate h)) := fun k => by
    induction k with
    | zero => exact fun _ _ _ u _ => u
    | succ k ih =>
      intro l d all u o
      obtain ⟨o, o'⟩ := only_bind.1 o
      have long := (levelAbove_facts h _).2.1 all
      have last : top ((levelsAbove (k + 1) (d :: l)).evaluate h) = top ((levelsAbove k ((Compiler.levelAbove (d :: l)).evaluate h)).evaluate h) := by
        simp only [levelsAbove, evaluate_bind, evaluate_pure]; cases k <;> simp [top, levelsAbove]
      rw [last]; replace o' := (only_bind.1 o').1
      cases l; · exact ih _ _ all u o'
      simp only [Compiler.levelAbove, evaluate_bind, evaluate_pure] at long o' ⊢
      exact ih _ _ long (.node u (all _ (.tail _ (.head _))) ((only_bind.1 o).1 _ (.head _))) o'
  obtain ⟨n, length, rule, fours⟩ := shape
  obtain _ | n := n; · cases salted.2
  cases rule <;> try exact absurd rfl salted.1
  rename_i tree padded
  have long : All32 (((List.range (n + 1)).mapM fun place => (LeafRule.salted tree padded).hash place (leaves place).1 (leaves place).2).evaluate h) := by simp [All32, length_leafHash]
  simp only [TreeShape.build, if_neg plain, evaluate_bind, evaluate_pure, List.range_succ_eq_map, List.mapM_cons, levels, LeafRule.hash] at only long ⊢
  obtain ⟨u, v⟩ := only_bind.1 only
  simp only [evaluate_bind, evaluate_pure] at v
  have a := asked (only_bind.1 u).1
  have b := (only_bind.1 v).1
  have := up _ _ _ long (.leaf a) b
  exact ⟨_, _, by simp [littleEndian], (List.append_assoc ..).subst (motive := (Spine h S · _)) this⟩
end FlashProve.Compiler.Kits
