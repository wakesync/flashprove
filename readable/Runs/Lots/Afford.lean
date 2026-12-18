-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Consts.Reach
import KL.CardsRoomOk
/- The test that weights ask no more tiles and pages than the layout has, in a form that the kernel evaluates. -/
namespace KL.Menu.Afford
open Spec Budget _root_.KL.Even
def order (q : Mask × ℕ) : ℕ := (q.1.layer * 256 + q.1.axis.name) * 2 ^ 40 + q.1.axis.top * 2 ^ 20 + q.2
def sort (l : Sizes) : Sizes := l.insertionSort (order · ≤ order ·)
variable (ms : ℕ → List Mask) (sw : ℕ → List String)
def asked' (t : List Lots.Count) : Mono := let u := t.foldr (times ms sw) ⟨1, 0, [], []⟩; { u with sizes := sort u.sizes }
variable [Depth]
def paid' (q : ℕ × Cost) : Option Mono := let k := q.2.kind
  (q.2.sizes.mapM fun s => (maskIn ms q.1 k s.1).map (·, s.2)).map fun l => if k = .stream then ⟨q.2.factor, 0, [], sort l⟩ else ⟨q.2.factor, q.1 + 1, [switchKey k], sort l⟩
def kits (fs : List Family) := fs.map fun G => (G.key G.whole, keysOf G, states G)
deriving instance DecidableEq for Fact
/-- Switches of a layer that are on only with one of these. -/
def needs (A : Lots.Laws) (keys : List String) (i : ℕ) : List Fact := (A.needs.filter fun q => q.1.layer == i && keys.contains q.2.key).map fun q => ⟨[(q.1, 0, true), (q.2, 0, false)], [], 0, 0, false⟩
def base (fs : List Family) (off : List String) (lines : List Narrow.Line) : List Fact := off.map (fun k => ⟨[(⟨.weight, 0, k⟩, 0, true)], [], 0, 0, false⟩) ++
  fs.map (fun F => ⟨[(⟨.weight, 0, F.key "family"⟩, 0, true)], [bytes], 0, F.head.length, false⟩) ++ lineFacts ms false lines
def rawLines (bounds : List (List ℕ)) : List Line := (bounds.flatMap (Budget.lines layers)).map fun l => { l with costs := l.costs.filter fun q => offeredIn sw q.1 q.2.kind }
/-- Untrusted: masks and switches by layer, facts, and for each family the cases of layer 0 and of the others. -/
structure Kit where
  (masks : List (List Mask)) (firsts keys : List String) (facts : List Fact) (cases : List (List Cases × List Cases))
namespace Kit
variable (Z : Kit) (fs : List Family)
def maskAt (i : ℕ) : List Mask := Z.masks.getD i []
def keysAt (i : ℕ) : List String := if i = 0 then Z.firsts else Z.keys
def at' (c : List Cases × List Cases) (i : ℕ) : List Cases := if i = 0 then c.1 else if i ≤ layers then c.2 else []
def layer (A : Lots.Laws) (i : ℕ) : Bool := (Z.maskAt i = masksAt fs i ∧ Z.keysAt i = switches fs i) ∧ Z.cases.map (at' · i) = fs.map fun F => casesAt fs (kits fs) (Z.facts ++ needs A (Z.firsts ++ Z.keys) i) (F.key "family") i
/-- A demand, with the number of a require line for each family. -/
def pays (bounds : List (List ℕ)) (d : Lots.Demand × List ℕ) : Bool := let t := d.1.terms.map (asked' Z.maskAt Z.keysAt)
  Z.cases.length ≤ d.2.length && (Z.cases.zip d.2).all fun q => q.1.1.any (·.2.isEmpty) || let l := (rawLines Z.keysAt bounds).getD q.2 ⟨[], 0⟩; let c := d.1.most / l.most
    (beyond (at' q.1) c t.length t (l.costs.filterMap (paid' Z.maskAt))).any (c * l.most + · ≤ d.1.most)
end Kit
variable {ms sw} {W : World} {fs : List Family}
omit [Depth] in
theorem worth_sort (k) : worth W (sort k) = worth W k := ((List.perm_insertionSort ..).map _).prod_eq
omit [Depth] in
theorem asked_val (t) : (asked' ms sw t).val W = (asked ms sw t).val W := by simp only [asked', asked, Mono.val, worth_tidy, worth_sort]
theorem paid_total (l : List (ℕ × Cost)) : total W (l.filterMap (paid' ms)) = total W (l.filterMap (paid ms)) := by
  have this (q) : (paid' ms q).map (·.val W) = (paid ms q).map (·.val W) := by
    simp only [paid', paid, Option.map_map]; congr 1; funext l; dsimp only [Function.comp]; split_ifs <;> simp only [Mono.val, worth_tidy, worth_sort]
  simp only [total, List.map_filterMap, this]
omit [Depth] in
theorem needs_hold {A : Lots.Laws} {keys i} (law : A.Hold W) : ∀ f ∈ needs A keys i, f.Holds W := List.forall_mem_map.2 fun q m => by
  refine ⟨nofun, fun t => ?_⟩
  have := law.2.2 q (List.mem_filter.1 m).1
  obtain ⟨a, b⟩ := t _ (.head _); obtain ⟨c, d⟩ := t _ (.tail _ (.head _)); rw [← a] at b; rw [← c] at d
  exact absurd ((this b).symm.trans d) one_ne_zero
/-- **All demands are met.** -/
theorem Kit.met {Z : Kit} {bounds levers lines few off A} {jobs : List (Lots.Demand × List ℕ)} (each : (List.range (layers + 1)).all (Z.layer fs A)) (long : Z.masks.length ≤ layers + 1) (facts : Z.facts = base Z.maskAt fs off few) (sub : few ⊆ lines)
    (c : jobs.all (Z.pays bounds)) (ok : ok fs) (h : (common fs).Passes [] W.weights) (law : A.Hold W) (dark : ∀ k ∈ off, W ⟨.weight, 0, k⟩ [0] ≠ 1) (said : Narrow.Hold levers W.weights lines)
    (keeps : Budget.Keeps layers bounds (counted fs W.weights)) : ∀ d ∈ jobs.map (·.1), d.Met W := List.forall_mem_map.2 fun d m => by
  obtain ⟨F, ch⟩ := chosen ok h; have C := countable ok h
  replace each i (hi : i ≤ layers) := of_decide_eq_true (List.all_eq_true.1 each i (List.mem_range.2 (Nat.lt_succ_of_le hi)))
  have K i : ∀ m ∈ bytes :: Z.maskAt i, m ∈ Menu.masks fs := List.forall_mem_cons.2 ⟨.tail _ (.head _), fun x j => by
    by_cases hi : i ≤ layers; swap; · rw [Kit.maskAt, List.getD_eq_default _ _ (by omega)] at j; cases j
    rw [(each i hi).1.1] at j; obtain rfl | j := List.mem_cons.1 j; exacts [.head _, .tail _ (.tail _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 (by omega), j⟩))]⟩
  have held : ∀ f ∈ Z.facts, f.Holds W := by
    have all := facts_hold (lean := false) (once := {}) (lines := few) C K nofun ch (fun _ _ => ⟨nofun, nofun, nofun⟩) fun x m => said x (sub m)
    rw [facts, base, List.append_assoc]; refine List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun k j => ⟨nofun, fun t => absurd (t _ (.head _)).2 (dark k j)⟩, fun f j => all f ?_⟩
    refine List.foldrRecOn (motive := (f ∈ ·)) _ _ (List.mem_append_right _ (List.mem_append_right _ ?_)) fun _ h _ _ => List.mem_append_right _ h
    simpa using j
  obtain ⟨n, lt, rfl⟩ := List.getElem_of_mem ch.mem
  have len : Z.cases.length = fs.length := by simpa using congrArg List.length (each 0 (Nat.zero_le _)).2
  have g : Good W (Kit.at' (Z.cases[n]'(len ▸ lt))) := fun i k j => by
    by_cases hi : i ≤ layers; swap; · rw [Kit.at', if_neg (by omega), if_neg hi] at j; cases j
    have e := congrArg (·[n]?) (each i hi).2; simp only [List.getElem?_map, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem (len ▸ lt), Option.map_some, Option.some.injEq] at e
    exact cases_good ch (List.forall_mem_append.2 ⟨held, needs_hold law⟩) i k (e ▸ j)
  obtain ⟨a, c⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 c d m); replace a := of_decide_eq_true a
  replace c := Bool.or_eq_true_iff.1 (List.all_eq_true.1 c (Z.cases[n]'(len ▸ lt), d.2[n]'(by omega)) (List.mem_iff_getElem.2 ⟨n, by simp; omega, by simp⟩))
  obtain c | c := c; · obtain ⟨k, j, z⟩ := List.any_eq_true.1 c; obtain ⟨s, y, -⟩ := g 0 k j; rw [List.isEmpty_iff.1 z] at y; cases y
  dsimp only at c; generalize hl : List.getD _ _ _ = l at c; obtain ⟨e, b, le⟩ := (Option.any_eq_true ..).1 c
  have z : total W (l.costs.filterMap (paid' Z.maskAt)) ≤ l.most := by
    by_cases no : l.costs = []; · rw [no]; exact Nat.zero_le _
    have y : l ∈ budgetLines bounds (switches fs) := List.mem_eraseDups.2 (List.mem_filter.2 ⟨?_, decide_eq_true no⟩)
    · rw [paid_total]; exact (paid_le (fun i hi => (each i hi).1.1) fun q k => (line_ok y q k).imp_right And.right).trans (keeps_iff.1 keeps l y)
    have y : l ∈ rawLines Z.keysAt bounds := by
      rw [List.getD_eq_getElem?_getD] at hl; cases u : (rawLines Z.keysAt bounds)[d.2[n]'(by omega)]? <;> rw [u] at hl; exacts [absurd (hl ▸ rfl) no, hl ▸ List.mem_of_getElem? u]
    clear hl; obtain ⟨x, u, rfl⟩ := List.mem_map.1 y; obtain ⟨_, -, v⟩ := List.mem_flatMap.1 u
    exact List.mem_map.2 ⟨x, u, congrArg (Line.mk · _) (List.filter_congr fun q j => by rw [offeredIn, offeredIn, (each _ (lines_near x v q j)).1.2])⟩
  refine le_trans ?_ ((beyond_le g _ _ _ _ _ b).trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ z) _).trans (of_decide_eq_true le)))
  rw [total, List.map_map]; exact List.sum_le_sum fun t _ => (asked_le C K t).trans_eq (asked_val t).symm
end KL.Menu.Afford
namespace KL.Cards
open _root_.KL.Even Spec Ends Klv Bridge
/-- What the test of lots shows. -/
def Lotted (shape : List ℕ) (laid : List Entry) (zeros : List (List Aff)) (once : Rules) (uses : List (Nm × List Spec.Ix × Gates)) (free : Nm → Bool) (A : Lots.Laws) (demands : List Lots.Demand) : Prop :=
  ∀ W : World, (∀ n l, 2 * |W n l| < prime) → once.Hold W → A.Hold W → (∀ d ∈ demands, d.Met W) → Lots.Used uses free W.weights →
    ∃ w : List ℕ → ZMod HashCore.F128.p128, clip shape w = w ∧ Bridge.Tidy (neat laid) w ∧ Agree (proper laid) (tensors .weight laid w) W.weights ∧ ∀ e, Ok e → ∀ a ∈ zeros, w (a.map (Aff.val e)) = 0
/-- What the test of budgets shows. -/
def Afforded [P : Menu.Depth] (D : Llama.Dial) (A : Lots.Laws) (off : List String) (lines : List Narrow.Line) (demands : List Lots.Demand) : Prop := let fs := Menu.families D
  ∀ W : World, Menu.ok fs → (Menu.common fs).Passes [] W.weights → A.Hold W → (∀ k ∈ off, W ⟨.weight, 0, k⟩ [0] ≠ 1) → Narrow.Hold (Menu.levers D) W.weights lines → Budget.Keeps Menu.layers P.budgets (Menu.counted fs W.weights) → ∀ d ∈ demands, d.Met W
/-- **roomed**, without a secret ahead, from what its tests show. -/
theorem roomy_of (T : Papers) (laid : Bridge.Setup) {P : Menu.Depth} {D A off lines demands once data free} (e : laid.lineup = .menu P D)
    (is : let b := ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).branch; b.once = once ∧ b.onceData = data)
    (r : withinAxes (proper (laid.laid.getD 0 [])) once []) (word : laid.word = []) (one : (data.map (·.1)).Nodup) (kinds : Consts.Small data) (ok : Menu.ok (Menu.families D))
    (k : Menu.narrowing D = some lines) (fine : lines.all (·.ok)) (dark : ∀ k ∈ off, .leaf ⟨.weight, 0, k⟩ [.num 0] ∈ once.zero) (laws : (Menu.laws (Menu.families D)).more once = A) (paid : Afforded D A off lines demands) (loose : ∀ q ∈ Menu.ungated D, free ⟨.weight, q.1, q.2.1⟩)
    (c : Lotted T.pair.shape (laid.laid.getD 0 []) ((laid.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) once gated free A demands)
    (formed : Formed T laid) (w : Tensors) (small : ∀ i k l, 2 * |w i k l| < prime) (f : ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).Format w) (sparse : Menu.Sparse D w) :
    ∃ x : List ℕ → ZMod HashCore.F128.p128, ((clip T.pair.shape x = x ∧ Bridge.Tidy (neat (laid.laid.headD [])) x) ∧ ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).Format (tensors .weight (laid.laid.getD 0 []) x) ∧
      ∀ e, Ok e → sumT (fun _ => x) e laid.word 0 = 0 ∧ ∀ a ∈ (laid.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩], x (a.map (Aff.val e)) = 0) ∧ Agree (proper (laid.laid.getD 0 [])) (tensors .weight (laid.laid.getD 0 []) x) w := by
  have hS : (pair T laid)[0]? = some ((Menu.lined D oneSlot).at (unshared T laid) T.terms.toManner).player := by rw [pair, pairAt, Setup.members, e]; rfl
  obtain ⟨back, forth⟩ := formed _ (List.mem_of_getElem? hS); obtain ⟨-, p⟩ := forth w f
  have common := (Menu.format_is (D := D) ▸ f.1.1 :).1; have more := f.1.2
  rw [show setsOf T laid = [] by rw [setsOf, e]; rfl] at back
  replace is : _ = once ∧ _ = data := show (Model.player _).branch.once = once ∧ (Model.player _).branch.onceData = data from is
  rw [show Model.Format _ = (Model.player _).branch.Format from rfl]
  generalize Model.player _ = S at back p is ⊢; obtain ⟨rfl, rfl⟩ := is
  obtain ⟨said, V, s, budget⟩ := Menu.more_passes k more
  replace p := p.elim id (fills_pass one kinds small)
  have ⟨W, B, u, hold⟩ := p; subst u
  have keeps := Menu.budgeted (s ▸ Menu.countable ok common) budget; rw [s] at keeps
  have law := laws ▸ (Menu.laws_hold ok common).more B.small hold
  obtain ⟨x, a, tidy, agree, zero⟩ := c W B.small hold law (paid W ok common law (fun k m o => by simpa [Ex.val, vals, Spec.Ix.val, o, Spec.prime] using (hold _ ok_zero).zero _ (dark k m))
    (Narrow.lines_hold Menu.Levers.sound (List.all_eq_true.1 fine) said) keeps) fun i k l no => gated_used sparse i k l fun z => no (by
      obtain ⟨q, m, ⟨⟩⟩ := List.mem_map.1 (by simpa only [Std.HashSet.contains_ofList, List.contains_iff_mem] using z); exact loose q m)
  exact ⟨x, ⟨⟨a, by rwa [List.headD_eq_head?_getD, List.head?_eq_getElem?]⟩, back _ (agree_passes r agree (fun i k l => least_small prime_eq _) (fun q m => (kinds q m).1) nofun p).1 nofun, fun e he => ⟨by simp [word], zero e he⟩⟩, agree⟩
end KL.Cards
