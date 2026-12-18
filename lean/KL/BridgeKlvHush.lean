-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeKlvHush.lean: at weights that hear no source and have q = k = 0, either far program has tables for all valid batches. -/
import KL.BridgeKlvBlank
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv
variable (T : Papers) (L : Setup)
/-- Weights at which a far line-up's first program has tables. -/
def _root_.KL.Ends.Lineup.hushed (U : Lineup) (w : Tensors) : Prop := match U.core with | .far Z .. => Far.Hushed Z.layers w | _ => False
/-- **What a text owes for a far line-up's first program.** -/
def HushTotal (P : PairPlans) : Prop := let S := T.guarded (pairMeaning T L); T.model.part.rules.length = 1 ∧ (∃ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1)) ∧ ∀ s : S.safe.Weights, ∀ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) → ∃ ω, (honests T L)[L.branch w.1]?.isSome ∧
    ∀ W : S.Witnesses, W.model.branch w = 0 → W.batch () (w, s) = ω → (∀ texts slot, ∃ h ∈ (honests T L)[L.branch w.1]?, W.verdict () (w, s) texts slot = h.verdict (L.at .weight w.1 w.1) (L.at .guard w.1 s.1) (texts.getD slot ([], []))) →
      ∀ requests, requests.length ≤ T.slots → (∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) → S.Met P W (w, s) () requests
/-- **A narrow batch** of a far line-up, for these rows of weights and safeguard. -/
def narrowBatch (w s : List ℕ → ZMod HashCore.F128.p128) (texts : List (List ℕ × List ℕ)) : Prop := ∃ X ∈ L.lineup.distant (unshared T L) T.terms.toManner, X.Narrow (L.at .weight w w) (L.at .guard w s) texts
/-- **And for narrow batches.** -/
def NarrowTotal (P : PairPlans) : Prop := let S := T.guarded (pairMeaning T L); ∀ (s : S.safe.Weights) (w : S.model.Weights) requests, narrowBatch T L w.1 s.1 (System.texts requests) → ∃ ω, (honests T L)[L.branch w.1]?.isSome ∧
    ∀ W : S.Witnesses, W.model.branch w = 0 → W.batch () (w, s) = ω → (∀ texts slot, ∃ h ∈ (honests T L)[L.branch w.1]?, W.verdict () (w, s) texts slot = h.verdict (L.at .weight w.1 w.1) (L.at .guard w.1 s.1) (texts.getD slot ([], []))) →
      requests.length ≤ T.slots → (∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) → S.Met P W (w, s) () requests
/-- The way back, as in backAt, and a place for these weights. -/
def hushAt (B : Batch) (F : Files) (P : PairPlans) (once batch : List Named) : List String := let m := T.pair.modulus; let laid := L.laid.getD 0 []; let shape := T.pair.shape
  match L.lineup.distant B T.terms.toManner with
  | none => ["no far line-up"]
  | some X => T.part.door.spares (HushTotal T L P ∧ NarrowTotal T L P) <| let b := keptLate L B X.late
    let h := lateTotalHints m T.slots ⟨{ T.model.part with rules := [P.owed F.toPrograms false 0] }, listed T.model.data, once⟩ ⟨{ T.part with rules := [P.owed F.toPrograms true 0] }, listed T.data, batch⟩ T.terms.keys ((namings T L B).map (·, b, {}, X.more))
    lateTotalFaults guide F P T.terms [(b, {}, X.more)] h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 false ++ guardsBack T L P once ++ emptyFaults L.toLayout T.pair.toPrograms P.toPlans 1 ++
      blankFaults m wts shape laid L.word 0 ((L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) X.hush (spread m shape laid L.word 0 X.hush) (L.laid.headD []) ++ turnFaults m shape laid L.word 0 ((L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) (L.laid.headD []) X.near ++ need (X.S.lines ≤ 2 ^ 20 ∧ T.model.part.rules.length = 1) fun _ => "sizes"
def hushBack := hushAt T L (unshared T L) (flatFiles T L)
theorem wider {p} [Big p] {G : Ground p} {F σ ρ now} {P : Props} (h : P.Holds { G with Format := F } σ ρ now) (k : ∀ w, F w → G.Format w) : P.Holds G σ ρ now :=
  ⟨h.1, fun d m => by have := h.2 d m; cases d <;> first | exact this | exact k _ this⟩
theorem hushed_iff {U : Lineup} {B q X} (k : U.distant B q = some X) (w) : U.hushed w ↔ Far.Hushed X.Z.layers w := by cases U <;> cases k <;> rfl
theorem narrow_hushed {w} (h : L.lineup.hushed (L.at .weight w w)) (s texts) : narrowBatch T L w s texts := by
  unfold narrowBatch; generalize L.at .weight w w = w at h; revert h; cases L.lineup <;> first | exact False.elim | exact fun h => ⟨_, rfl, Far.Whole.narrow_hushed (by exact h) _ _⟩
theorem narrow_total {P once batch} (door : T.part.door.lets True) (c : hushBack T L P once batch = []) : NarrowTotal T L P := by
  unfold hushBack hushAt at c; dsimp only at c; split at c; exacts [(nomatch c), ((Door.spares_open door).1 c).2]
theorem hush_total {P once batch} (c : pairFaults T L once batch = []) (c' : hushBack T L P once batch = []) : let S := T.guarded (pairMeaning T L); T.model.part.rules.length = 1 ∧ (∃ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1)) ∧ ∀ s : S.safe.Weights, ∀ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) → ∃ ω, (honests T L)[L.branch w.1]?.isSome ∧
    ∀ W : S.Witnesses, W.model.branch w = 0 → W.batch () (w, s) = ω → (∀ texts slot, ∃ h ∈ (honests T L)[L.branch w.1]?, W.verdict () (w, s) texts slot = h.verdict (L.at .weight w.1 w.1) (L.at .guard w.1 s.1) (texts.getD slot ([], []))) →
      ∀ requests, requests.length ≤ T.slots → (∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) → S.Met P W (w, s) () requests := by
  have pr : ((HashCore.F128.p128 : ℕ) : ℤ) = prime := by decide +kernel
  obtain ⟨z, c, side⟩ := pair_parts T L c; obtain ⟨⟨n, z, -⟩, maps, -⟩ := flat_facts T L z
  unfold hushBack hushAt at c'; dsimp only at c'; split at c'; · cases c'
  rename_i X k
  by_cases shut : T.part.door.lets True; · exact ((Door.spares_open shut).1 c').1
  rw [Door.spares_shut shut] at c'; replace maps := maps shut
  simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c'
  obtain ⟨⟨⟨⟨⟨c', g'⟩, u⟩, bl⟩, tu⟩, few, one⟩ := c'
  obtain ⟨e, -, hon, -⟩ := Lineup.late_distant k
  obtain ⟨⟨r, p, sp, cards⟩, o, x, y, all⟩ := distant_sized T L z k
  have h := (congr (congr (congrArg _ x) (show _ = T.slots by rw [r, ← n, cards, one_mul])) y).mp (Far.Whole.total_on o p)
  replace all W (D : Spec.Based ((keptLate L (unshared T L) X.late).data ++ (flatMaps T L).map (·.datum)) W) : Spec.Based X.late.data W :=
    List.append_nil X.late.data ▸ all.based (b := X.late.toBranch) (E := []) (by simpa [keptLate, kept, flatMaps, (Lineup.leans_of (B := oneSlot) (q := 0)).1 sp] using D)
  simp only [sideFaults, Door.spares_shut shut, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at side
  have safe := guards_total (X := files T L) (Gr := { (T.guarded (pairMeaning T L)).toGround with Format := guards T L }) rfl prime_eq (pub_leaves _ _) (guarding_owes side.1) side.2.2 g'
  replace c := (List.append_eq_nil_iff.1 c).2; rw [Door.spares_shut shut] at c; unfold lineFaults at c; simp only [e] at c; obtain ⟨c, c₁⟩ := List.append_eq_nil_iff.1 c
  have hs : honests T L = [X.honest] := by rw [honests, honesty, honesty_nil T L e, e, hon]; rfl
  have ps : pair T L = [X.player] := (Lineup.late_members e).1
  let b := keptLate L (unshared T L) X.late; let H : Branch.Honest := { X.honest with Valid := fun w => X.Format w ∧ (X.K.total ∨ Far.Hushed X.Z.layers w) }
  let Fm (w : List ℕ → ZMod HashCore.F128.p128) := Whole L.toLayout [plainly b] w ∧ Far.Hushed X.Z.layers (L.at .weight w w)
  have fm (w : List ℕ → ZMod HashCore.F128.p128) : Whole L.toLayout [plainly b] w ↔ (pairMeaning T L).Format w := by
    rw [pairMeaning, ← kept_meaning L (unshared T L), ps, List.map_singleton, kept_late L e]; rfl
  have tot := totalLate (h := (T.guarded (pairMeaning T L)).prime) (Gr := (T.guarded (pairMeaning T L)).toGround) (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩)
    (places := fun _ texts => ∀ t ∈ texts, (request t.1 t.2).Valid T.terms) (said := fun _ _ w g texts i => X.honest.verdict w g (texts.getD i ([], []))) (Fm := Fm) (Sh := guards T L) (bs := [(b, H, X.more)]) c (late_bare _ ▸ c₁) c'
    (pub_leaves _ _) (fun _ => ⟨pub_leaves _ _, maps⟩) (pub_leaves _ _) (fun _ _ i => ⟨i, le_rfl, fun _ _ => rfl⟩) nofun
    (List.forall_mem_singleton.2 ⟨fun _ t k => Far.Whole.tabs_one t k, fun _ => And.left, fun _ => ⟨fun _ => And.left, Far.Whole.lawful o p _ all⟩⟩)
    (by rintro (_ | _) _ ⟨⟩; exact ⟨h.once, fun _ w g texts a b c f => (h.batch w g texts a b c f).mono (fun _ => id) fun V k W B D x y own asks => k W B (all _ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩)
    (fun w k => (whole_valid (bs := [(plainly b, X.honest)]) u (List.forall_mem_singleton.2 fun _ h => h) w k.1).imp_right (And.imp_left fun ⟨_, m, v⟩ => by
      have q := k.2; change _ ∈ [X.honest][L.branch w]? at m; change ∃ h ∈ [H][L.branch w]?, _
      generalize L.branch w = d at m ⊢; cases d <;> cases m; exact ⟨H, rfl, v, .inr q⟩)) ?_ fun _ => safe
  swap
  · rintro s g (_ | _) _ ⟨⟩
    have := g.2 0 (by omega); unfold guarding pairAt Setup.members at this
    revert k this; cases L.lineup <;> rintro ⟨⟩ this <;> exact (this _ rfl :)
  refine ⟨one, ?_, fun s ⟨w, a, full⟩ quiet => ?_⟩
  · obtain ⟨w, a, ⟨v, V, lies, z⟩, word⟩ := blank_turns (Y := X.near) pr o.2.1.1 (few.trans_lt (by norm_num)) ⟨_, blank_ok pr bl⟩ tu
    have br : L.branch w = 0 := by rw [Layout.branch, (word _ ok_zero).1]; simp
    have wt : L.at .weight w w = tensors .weight (L.laid.getD 0 []) w := by rw [Layout.at, br]
    exact ⟨⟨w, a.1, (fm w).1 ⟨⟨⟨_, by rw [br]; rfl, wt ▸ v⟩, a.2⟩, fun e he => br ▸ (word e he).1, fun q hq j hj r hr => by
      have := (word _ ((ok_zero.update (v := ⟨q.1, 0⟩) hj).update (v := ⟨q.2.2, 1⟩) hr)).2 _ (List.mem_map_of_mem (br ▸ hq))
      simp at this; exact this⟩⟩, (hushed_iff k _).2 (wt ▸ fun i hi key m => z i key (by clear * - m; revert key; simp) (Far.Whole.hush_zero o lies i hi key m))⟩
  replace full : Fm w := ⟨(fm w).2 full, (hushed_iff k _).1 quiet⟩
  have br : L.branch w = 0 := by obtain ⟨_, m, -⟩ := full.1.1.1; revert m; cases L.branch w <;> simp
  obtain ⟨W', meets, takes, tells⟩ := tot.2 (⟨w, a, full⟩, s)
  refine ⟨W'.batch () (⟨w, a, full⟩, s), by rw [hs, br]; rfl, fun W zero tables verdicts requests short valid => ?_⟩
  have met := meets.2.2 (⟨w, a, full⟩, s) () requests (.inl ((takes ..).2 ⟨short, List.forall_mem_map.2 valid⟩))
  have z' : W'.model.branch ⟨w, a, full⟩ = 0 := Nat.lt_one_iff.1 ((meets.1 _).1.trans_eq ((List.length_map _).trans one))
  have same : W.verdict () (⟨w, a, (fm w).1 full.1⟩, s) = W'.verdict () (⟨w, a, full⟩, s) := funext₂ fun texts slot => by
    obtain ⟨_, m, q⟩ := verdicts texts slot; rw [hs, br] at m; cases m; exact q.trans (congrFun₂ (tells () (⟨w, a, full⟩, s)).2 _ _).symm
  have up {σ} {Q : Props} (h : Q.Holds { (T.guarded (pairMeaning T L)).toGround with Format := Fm } σ 0 0) := wider h fun w k => (fm w).1 k.1
  simp only [Guarded.Met, Guarded.tables, Guarded.verdictAt, zero, z', tables, same] at met ⊢
  refine ⟨met.1, fun Q a b => up (met.2.1 Q a b), fun slot text m rel mine k => up (met.2.2.1 slot text m ⟨?_, rel.2⟩ mine k), fun slot lt => (met.2.2.2 slot lt).imp_right up⟩
  have : (pairMeaning T L).claim w text.1 text.2 := rel.1
  rw [pairMeaning, ← kept_meaning L (unshared T L), ps, List.map_singleton, kept_late L e] at this; exact this
end KL.Bridge
