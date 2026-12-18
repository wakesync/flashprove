-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ToldHush.lean: far's first program under card 14 has tables at the weights of KL/BridgeKlvHush, whose proof this follows. -/
import KL.CardsToldHide
import KL.BridgeKlvHush
namespace KL.Says.Further
open KL.Klv KL.Bridge KL.Ends Spec _root_.KL.Even
variable (X : Further) (T : Papers) (L : Setup) (P : PairPlans) (once batch : List Bridge.Named)
def HushTotal : Prop := let S := T.guarded (X.meaning T L); T.model.part.rules.length = 1 ∧ (∃ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1)) ∧ ∀ s : S.safe.Weights, ∀ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) → ∃ ω, (honests T L)[L.branch w.1]?.isSome ∧
    ∀ W : S.Witnesses, W.model.branch w = 0 → W.batch () (w, s) = ω → (∀ texts slot, ∃ h ∈ (honests T L)[L.branch w.1]?, W.verdict () (w, s) texts slot = X.share X.place (h.verdict (L.at .weight w.1 w.1) (L.at .guard w.1 s.1) (texts.getD slot ([], [])))) →
      ∀ requests, requests.length ≤ T.slots → (∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) → S.Met P W (w, s) () requests
def hushBack : List String := let m := T.pair.modulus; let laid := L.laid.getD 0 []; let shape := T.pair.shape; let B := unshared T L; let F := flatFiles T L
  match L.lineup.distant B T.terms.toManner with
  | none => ["no far line-up"]
  | some Y => let b := keptLate L B Y.late; let c := X.tellFar Y b; let free := X.spare (farCells Y) X.place
    let h := lateTotalHints m T.slots ⟨{ T.model.part with rules := [P.owed F.toPrograms false 0] }, Bridge.listed T.model.data, once⟩ ⟨{ T.part with rules := [P.owed F.toPrograms true 0] }, Bridge.listed T.data, batch⟩ T.terms.keys ((namings T L B).map (·, c, {}, Y.more))
    T.part.door.spares (X.HushTotal T L P) (lateTotalFaults guide F P T.terms [(c, {}, Y.more)] h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 false ++ X.rawBack T L P once (X.raw T L) ++ emptyFaults L.toLayout T.pair.toPrograms P.toPlans 1 ++
      Bridge.blankFaults m wts shape laid L.word 0 ((L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) Y.hush (spread m shape laid L.word 0 Y.hush) (L.laid.headD []) ++ turnFaults m shape laid L.word 0 ((L.empty 0).map fun q => [var ⟨q.1, 0⟩, shift q.2.1 ⟨q.2.2, 1⟩]) (L.laid.headD []) Y.near) ++
      need ((X.apart (farCells Y) X.place b.toBranch (farSeat Y) ∧ b.longData.all (·.1.kind = .long) ∧ b.exact.reads free ∧ Y.more.reads free ∧ 2 ^ (X.bits fun _ => false).length ≤ T.verdicts) ∧ Y.S.lines ≤ 2 ^ 20 ∧ T.model.part.rules.length = 1) fun _ => "sizes"
variable {X T L P once batch}
theorem hush_total (c : X.allFaults T L once batch = []) (c' : X.hushBack T L P once batch = []) : let S := T.guarded (X.meaning T L); T.model.part.rules.length = 1 ∧ (∃ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1)) ∧ ∀ s : S.safe.Weights, ∀ w : S.model.Weights, L.lineup.hushed (L.at .weight w.1 w.1) → ∃ ω, (honests T L)[L.branch w.1]?.isSome ∧
    ∀ W : S.Witnesses, W.model.branch w = 0 → W.batch () (w, s) = ω → (∀ texts slot, ∃ h ∈ (honests T L)[L.branch w.1]?, W.verdict () (w, s) texts slot = X.share X.place (h.verdict (L.at .weight w.1 w.1) (L.at .guard w.1 s.1) (texts.getD slot ([], [])))) →
      ∀ requests, requests.length ≤ T.slots → (∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) → S.Met P W (w, s) () requests := by
  have pr : ((HashCore.F128.p128 : ℕ) : ℤ) = prime := by decide +kernel
  simp only [allFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨flat, pn⟩, c⟩ := c; obtain ⟨⟨n, z, -⟩, maps, -⟩ := flat_facts _ L flat
  unfold hushBack at c'; dsimp only at c'; split at c'; · cases c'
  rename_i Y k
  by_cases shut : T.part.door.lets True; · exact (Door.spares_open shut).1 (List.append_eq_nil_iff.1 c').1
  rw [Door.spares_shut shut] at c'; replace maps := maps shut
  simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c'
  obtain ⟨⟨⟨⟨⟨c', g'⟩, u⟩, bl⟩, tu⟩, ⟨ap, lg, ex, mo, bits⟩, few, one⟩ := c'
  obtain ⟨e, -, hon, -⟩ := Lineup.late_distant k
  obtain ⟨⟨r, p, sp, cards⟩, o, x, y, all⟩ := distant_sized (full T) L z k
  have h := (congr (congr (congrArg _ x) (show _ = T.slots by rw [r]; exact (one_mul _).symm.trans (cards ▸ n :))) y).mp (Far.Whole.total_on o p)
  replace all W (D : Spec.Based ((keptLate L (unshared T L) Y.late).data ++ (flatMaps T L).map (·.datum)) W) : Spec.Based Y.late.data W :=
    List.append_nil Y.late.data ▸ all.based (b := Y.late.toBranch) (E := []) (by simp only [keptLate, kept, flatMaps, (Lineup.leans_of (B := oneSlot) (q := 0)).1 sp, or_true, if_true] at D; exact D)
  have none : L.lineup.whole (unshared T L) T.terms.toManner = none := by revert k; cases L.lineup <;> rintro ⟨⟩ <;> rfl
  simp only [ruleFaults, longFaults, Door.spares_shut shut, none, k, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨⟨⟨⟨ok, idle, -⟩, c, c₁⟩, ⟨-, top⟩, -⟩, -⟩, -, filed, rows⟩ := c
  have safe s (k : (X.meaning T L).Shaped s) := raw_back (Gr := { (T.guarded (X.meaning T L)).toGround with Format := (X.meaning T L).Shaped }) rows g' (given filed) s k.2.2.2
  have hs : honests T L = [Y.honest] := by rw [honests, honesty, honesty_nil T L e, e, hon]; rfl
  have ps : pair T L = [Y.player] := (Lineup.late_members e).1
  let d := keptLate L (unshared T L) Y.late; let b := X.tellFar Y d; let H : Branch.Honest := { Y.honest with Valid := fun w => Y.Format w ∧ (Y.K.total ∨ Far.Hushed Y.Z.layers w) }
  let Fm (w : List ℕ → ZMod HashCore.F128.p128) := Whole L.toLayout [plainly b] w ∧ Far.Hushed Y.Z.layers (L.at .weight w w)
  have fm (w : List ℕ → ZMod HashCore.F128.p128) : Whole L.toLayout [plainly b] w ↔ (X.meaning T L).Format w := by
    refine .trans ?_ ⟨(loose · (by unfold fixesAt; split; exacts [idle, by decide])), And.left⟩
    rw [pairMeaning, ← kept_meaning L (unshared T L), ps, List.map_singleton, kept_late L e]
    exact (congrFun (Whole.congr rfl rfl fun x => by unfold Branched; cases L.branch x <;> simp <;> rfl) w).to_iff
  have t : (farSeat Y).terms = T.terms := x; have w : wide (farCells Y) = T.terms.bits := by rw [wide, ← t]; rfl
  let M : Modes HashCore.F128.p128 := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩
  have f := Telling.lateAt (place := X.place) (b := d) (H := H) (M := M) (E := fun _ => (flatMaps T L).map (·.datum)) (few := T.verdicts) (said := fun _ w g texts i => Y.honest.verdict w g (texts.getD i ([], []))) (places := fun _ texts => ∀ t ∈ texts, (request t.1 t.2).Valid T.terms)
    (fun _ => Nat.lt_of_le_of_lt (min_le_right ..) (by rw [w]; simp [pn] at top; omega)) (fun _ => ⟨fun q k => (maps.1 q k).1, by simp [M, Request.own]⟩) ⟨fun _ => flat_reads flat k, bits⟩ ok ap ⟨⟨rfl, lg⟩, ex, mo⟩
    (by rw [w, t]; exact ⟨h.once, fun _ w g texts a b c f => (h.batch w g texts a b c f).mono (fun _ => id) fun V k W B D x y own asks => k W B (all _ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩)
  rw [t, show X.shareAt (farCells Y) X.place = X.shownAt T from funext₂ fun _ _ => (if_neg fun y => nomatch y.1).trans (if_neg (by simp [pn])).symm] at f
  have tot := totalLate (h := (T.guarded (X.meaning T L)).prime) (Gr := (T.guarded (X.meaning T L)).toGround) (M := M)
    (places := fun _ texts => ∀ t ∈ texts, (request t.1 t.2).Valid T.terms) (said := fun _ _ w g texts i => X.shownAt T i (Y.honest.verdict w g (texts.getD i ([], [])))) (Fm := Fm) (Sh := (X.meaning T L).Shaped) (bs := [(b, H, Y.more)]) c (late_bare _ ▸ c₁) c'
    (pub_leaves _ _) (fun _ => ⟨pub_leaves _ _, maps⟩) (pub_leaves _ _) (fun _ _ i => ⟨i, le_rfl, fun _ _ => rfl⟩) nofun
    (List.forall_mem_singleton.2 ⟨fun _ t k => Far.Whole.tabs_one t k, fun _ => And.left, fun _ => ⟨fun _ => And.left, Far.Whole.lawful o p _ all⟩⟩) (by rintro (_ | _) _ ⟨⟩; exact f)
    (fun w k => (whole_valid (bs := [(plainly b, Y.honest)]) u (List.forall_mem_singleton.2 fun _ h => h) w k.1).imp_right (And.imp_left fun ⟨_, m, v⟩ => by
      have q := k.2; change _ ∈ [Y.honest][L.branch w]? at m; change ∃ h ∈ [H][L.branch w]?, _
      generalize L.branch w = d at m ⊢; cases d <;> cases m; exact ⟨H, rfl, v, .inr q⟩)) ?_ fun _ => safe
  swap
  · rintro s g (_ | _) _ ⟨⟩
    have := g.1.2 0 (by omega); unfold guarding pairAt Setup.members at this
    clear * - this k; revert k this; cases L.lineup <;> rintro ⟨⟩ this <;> exact (this _ rfl :)
  refine ⟨one, ?_, fun s ⟨w, a, full⟩ quiet => ?_⟩
  · obtain ⟨w, a, ⟨v, V, lies, z⟩, word⟩ := blank_turns (Y := Y.near) pr o.2.1.1 (few.trans_lt (by norm_num)) ⟨_, blank_ok pr bl⟩ tu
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
    obtain ⟨_, m, q⟩ := verdicts texts slot; rw [hs, br] at m; cases m; exact q.trans ((if_neg (by simp [pn])).symm.trans (congrFun₂ (tells () (⟨w, a, full⟩, s)).2 _ _).symm)
  have up {σ} {Q : Props} (h : Q.Holds { (T.guarded (X.meaning T L)).toGround with Format := Fm } σ 0 0) := wider h fun w k => (fm w).1 k.1
  simp only [Guarded.Met, Guarded.tables, Guarded.verdictAt, zero, z', tables, same] at met ⊢
  refine ⟨met.1, fun Q a b => up (met.2.1 Q a b), fun slot text m rel mine k => up (met.2.2.1 slot text m ⟨?_, rel.2⟩ mine k), fun slot lt => (met.2.2.2 slot lt).imp_right up⟩
  have : (pairMeaning T L).claim w text.1 text.2 := rel.1
  rw [pairMeaning, ← kept_meaning L (unshared T L), ps, List.map_singleton, kept_late L e] at this
  obtain ⟨_, m, q⟩ := this; rw [br] at m; cases m; exact ⟨plainly b, show _ ∈ [plainly b][L.branch w]? by rw [br]; rfl, q⟩
end KL.Says.Further
