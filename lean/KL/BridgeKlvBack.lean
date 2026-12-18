-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeKlvBack.lean: the third debt for each line-up, at valid weights and safeguards. -/
import KL.BridgeKlv
import KL.BridgeLateBackOk
import KL.LineupTotal
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv

variable (T : Papers) (L : Setup)
def honestyAt (B : Batch) : List (Model × Honesty) := (L.models.zip (L.lineup.honests (L.laid.length == 3))).map fun q => (q.1.at B T.terms.toManner, q.2)
def honesty := honestyAt T L (unshared T L)
noncomputable def honests : List Branch.Honest := (honesty T L).map (fun q => q.1.worked.honest q.2.toHonest) ++ (L.lineup.late (unshared T L) T.terms.toManner).toList.map fun _ => L.lineup.lateHonest (unshared T L) T.terms.toManner
theorem honesty_fst (B) : (honestyAt T L B).map (·.1.player) ++ (L.lineup.late B T.terms.toManner).toList.map (·.1) = pairAt T L B := by
  rw [pairAt, Setup.members, Lineup.members, ← List.map_fst_zip (l₁ := L.lineup.models _) (Lineup.length_pick (α := Honesty)).ge, honestyAt, List.map_map, List.map_map]; rfl
theorem honesty_mem {B q} (m : q ∈ honestyAt T L B) : ∃ S ∈ L.models, q.1 = S.at B T.terms.toManner := let ⟨_, k, e⟩ := List.mem_map.1 m; ⟨_, (List.of_mem_zip k).1, e ▸ rfl⟩
theorem honesty_branch {B} (k : L.lineup.late B T.terms.toManner = none) : ((honestyAt T L B).map fun q => (kept L B q.1.branch, q.1.worked.honest q.2.toHonest)).map (·.1) = (pairAt T L B).map (kept L B ·.branch) := by
  rw [← honesty_fst, k, Option.toList, List.map_nil, List.append_nil, List.map_map, List.map_map]; rfl
def guardsBack (P : PairPlans) (once : List Named) : List String := let H := pairGuard T L once 0
  guardBack guide (files T L) P (guarding T L) H (backs (guardGiven T once) T.pair.modulus H (fun _ => (guarding T L).raw) 0)
theorem guards_shaped {s j n k p} (h : guards T L s) : Shaped L.toLayout ((honestyAt T L ⟨j, n, k, p⟩).map fun q => q.1.worked.honest q.2.toHonest) s := fun d x m => by
  simp only [honestyAt, List.getElem?_map, Option.mem_def, Option.map_eq_some_iff] at m
  obtain ⟨_, ⟨q, a, rfl⟩, rfl⟩ := m
  replace a := (List.getElem?_zip_eq_some.1 a).1
  have b : (pairAt T L oneSlot)[d]? = some (q.1.at oneSlot T.terms.toManner).player := by
    rw [pairAt, Setup.members, Lineup.members, List.getElem?_append_left (by simpa [Setup.models] using (List.getElem?_eq_some_iff.1 a).1), List.getElem?_map]; exact congrArg (Option.map _) a
  exact h.2 d ((List.getElem?_eq_some_iff.1 b).1.trans_le Lineup.length_members.2) (q.1.at oneSlot _) (by rw [List.getElem?_map, b]; rfl)
def backAt (B : Batch) (X : Files) (Q : PairPlans → Prop) (P : PairPlans) (once batch : List Named) : List String := let m := T.pair.modulus
  need (L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most) (fun _ => "the honest sizes" ++ L.lineup.why B true) ++ T.part.door.spares (Q P ∧ X.once.rules.length ≤ 1) (match L.lineup.late B T.terms.toManner with
  | none => let h := hintsAt T L B once batch; let bs := (honestyAt T L B).map fun q => (kept L B q.1.branch, q.2.promised q.1.toBatch)
    totalFaults guide X P T.terms bs h.1.2 h.2.2 (backs h.1.1 m h.1.2 (bs[·]?.elim {} (·.1.once))) (backs h.2.1 m h.2.2 (bs[·]?.elim {} fun q => q.1.rules ++ q.2 ++ holder T.slots)) false
  | some W => let b := keptLate L B W.2; let more := (L.lineup.lateMore B T.terms.toManner).1; let h := lateTotalHints m T.slots ⟨{ T.model.part with rules := [P.owed X.toPrograms false 0] }, listed T.model.data, once⟩ ⟨{ T.part with rules := [P.owed X.toPrograms true 0] }, listed T.data, batch⟩ T.terms.keys ((namings T L B).map (·, b, {}, more))
    lateTotalFaults guide X P T.terms [(b, {}, more)] h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 false) ++ T.part.door.spares True (guardsBack T L P once) ++ T.part.door.spares True (emptyFaults L.toLayout T.pair.toPrograms P.toPlans (pairAt T L B).length)
/-- **What a text owes in the stead of the way back**: tables that meet the plans' rules and promises, for all valid requests, with the function's verdicts. -/
def FlatTotal (P : PairPlans) : Prop := let S := T.guarded (pairMeaning T L); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
      ∀ mode x texts slot, ∃ h ∈ (honests T L)[L.branch x.1.1]?, W.verdict mode x texts slot = h.verdict (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) (texts.getD slot ([], []))
def pairBack := backAt T L (unshared T L) (flatFiles T L) (FlatTotal T L)
theorem back_open {B X Q P once batch} (o : T.part.door.lets True) (c : backAt T L B X Q P once batch = []) : Q P :=
  ((Door.spares_open o).1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1).2).1
theorem honesty_total {j n k p} (ok : L.lineup.served) : ∀ q ∈ honestyAt T L ⟨j, n, k, p⟩, q.2.Serves q.1 ∧ ∀ B : Batch, B.broad → L.lineup.ok B → q.1.toBatch = B → q.1.worked.body.PacksTotal q.2.toHonest B :=
  List.forall_mem_map.2 fun q m => let h := Lineup.total ok q m; ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4⟩, fun _ a b e => by cases e; exact h.2 _ _ a b⟩
theorem kept_format {B b} : (kept L B b).Format = b.Format := by unfold kept; split <;> rfl
theorem rules_back {j n k p free P once batch h Gr} {M : Modes HashCore.F128.p128} {E places} {said : ℕ → _} {Q Q'} (shut : ¬T.part.door.lets True) (c : ruleFaults T L ⟨j, n, k, p⟩ { files T L with free } once batch Q = []) (side : sideFaults T L once = [])
    (c' : backAt T L ⟨j, n, k, p⟩ { files T L with free } Q' P once batch = []) (hb : ∀ m, Even.Pub (M.data m) (files T L).batchData ∧ Gives (M.data m) free (E m))
    (held : ∀ L r i, ∀ key ∈ ["number", "reveal", "verdict"], M.own L r i key = r.own T.terms i key) (none : ∀ m, places m []) (eight : L.lineup.spread = false → j = 8)
    (plain : ∀ d, ∀ q ∈ (honestyAt T L ⟨j, n, k, p⟩)[d]?, let b := kept L ⟨j, n, k, p⟩ q.1.branch; (∀ m, ∀ t ∈ b.tabs, t.One (b.data ++ E m) b.Format) ∧ Fulfils (b, q.1.worked.honest q.2.toHonest) M E places (said d) T.terms T.slots T.verdicts)
    (late : ∀ W ∈ L.lineup.late ⟨j, n, k, p⟩ T.terms.toManner, let b := keptLate L ⟨j, n, k, p⟩ W.2; ((∀ m, ∀ t ∈ b.tabs, t.One (b.data ++ E m) b.Format) ∧ (∀ w, b.Format w → ∀ s ∈ b.sets, s.Holds w) ∧ ∀ m, b.Lawful (E m)) ∧
      FulfilsLate b (L.lineup.lateHonest ⟨j, n, k, p⟩ T.terms.toManner) (L.lineup.lateMore ⟨j, n, k, p⟩ T.terms.toManner).1 M E places (said 0) T.terms T.slots T.verdicts) :
    let bs := (pairAt T L ⟨j, n, k, p⟩).map (kept L ⟨j, n, k, p⟩ ·.branch); let S : Guarded _ := { systemAt { files T L with free } h Gr (T.model.data.leaves T.model.part) (T.guard.data.leaves T.guard.part) M T.terms bs with Format := Whole L.toLayout bs, Shaped := guards T L }
    S.Settled ∧ ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ places mode (System.texts requests)) ∧
      ∀ mode x, L.branch x.1.1 < bs.length ∧ W.verdict mode x = said (L.branch x.1.1) mode (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) := by
  simp only [sideFaults, backAt, Door.spares_shut shut, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at side c'
  obtain ⟨⟨⟨⟨s, -⟩, c'⟩, g'⟩, u⟩ := c'
  have safe := guards_total (X := files T L) (Gr := { Gr with Format := guards T L }) rfl prime_eq (pub_leaves _ _) (guarding_owes side.1) side.2.2 g'
  replace c := (List.append_eq_nil_iff.1 c).2; rw [Door.spares_shut shut] at c; unfold lineFaults at c; split at c <;> rename_i e <;> simp only [e] at c'
  · rw [← List.length_map (kept L ⟨j, n, k, p⟩ ·.branch)] at u; rw [← honesty_branch T L e] at c u ⊢; rw [List.length_map] at u; intro _; rw [List.length_map]
    exact totalWith c (by rw [List.map_map]; exact c') (pub_leaves _ _) hb (pub_leaves _ _) (⟨_, le_rfl, held · · ·⟩) none (List.forall_mem_map.2 fun q m => let ⟨d, m⟩ := List.getElem?_of_mem m; (plain d q m).1)
      (fun d _ m => by obtain ⟨q, y, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans m); exact (plain d q y).2)
      (whole_valid u (List.forall_mem_map.2 fun q m w h => by rw [kept_format] at h; exact ⟨(honesty_total T L s q m).1.valid w h.1, h⟩)) (fun s k => by rw [List.map_map]; exact guards_shaped T L k) fun _ => safe
  · rename_i W; rw [pairAt, Setup.members, (Lineup.late_members e).1] at u ⊢; rw [List.map_singleton, kept_late L e]; obtain ⟨c, c₁⟩ := List.append_eq_nil_iff.1 c
    have H : let H := L.lineup.lateHonest ⟨j, n, k, p⟩ T.terms.toManner; H.promised = {} ∧ H.Valid = W.2.Format := by revert e; cases L.lineup <;> rintro ⟨⟩ <;> exact ⟨rfl, rfl⟩
    refine totalLate (bs := [(_, L.lineup.lateHonest ⟨j, n, k, p⟩ T.terms.toManner, _)]) c (late_bare _ ▸ c₁) (by rwa [List.map_singleton, H.1]) (pub_leaves _ _) hb (pub_leaves _ _) (⟨_, le_rfl, held · · ·⟩) none (List.forall_mem_singleton.2 (late W e).1)
      (by rintro (_ | _) _ ⟨⟩; exact (late W e).2) (whole_valid (bs := [(plainly _, _)]) u (List.forall_mem_singleton.2 fun _ h => H.2 ▸ h)) ?_ fun _ => safe
    rintro s k (_ | _) _ ⟨⟩
    have := k.2 0 (by omega); unfold guarding pairAt Setup.members at this
    revert e this eight; cases L.lineup <;> rintro eight ⟨⟩ this; exacts [by cases eight rfl; exact (this _ rfl :), (this _ rfl :), by cases eight rfl; exact (this _ rfl :)]
theorem honesty_nil {B W} (k : W ∈ L.lineup.late B T.terms.toManner) : honestyAt T L B = [] := by rw [honestyAt, Setup.models, (Lineup.late_members k).2]; rfl
theorem flat_total (c : flatSizes T L = []) (s : L.lineup.served) (room : L.lineup.roomy (unshared T L)) {S H} (k : S ∈ L.models) (m : (S.at (unshared T L) T.terms.toManner, H) ∈ honestyAt T L (unshared T L)) :
    (S.at (unshared T L) T.terms.toManner).worked.body.TotalOn H.toHonest (unshared T L) S.Lined ∧ (S.gauged → (S.at (unshared T L) T.terms.toManner).bears (32 * reach T L)) := by
  obtain ⟨⟨-, z, ok⟩, -⟩ := flat_facts T L c; obtain ⟨-, t⟩ := honesty_total T L s _ m
  cases p : L.lineup.spread
  · exact ⟨((t _ (ok p) (Lineup.suits_ok z.1 (.inl p)) rfl).whole (ok p) rfl).on _, fun g => by have := Lineup.gauged (q := T.terms.toManner) (ok p) (Lineup.suits_ok z.1 (.inl p)) S k g; rwa [(ok p).whole rfl] at this⟩
  obtain ⟨q, a, b⟩ := List.mem_map.1 m
  exact ⟨by have := Lineup.spread_total (m := T.terms.toManner) s z.1 room p q a; rwa [(Prod.mk.inj b).2, (Prod.mk.inj b).1, show q.1.Lined = S.Lined from congrArg (·.1.Lined) b] at this, fun _ => .inr <| .inl ⟨((Lineup.forced (q := T.terms.toManner) z.1 p (by by_contra n; obtain ⟨_, n⟩ := Option.ne_none_iff_exists'.1 n; simp [Setup.models, (Lineup.late_members n).2] at k)).2 S k).1, Lineup.spread_bears z.1 p S k⟩⟩
theorem flat_fulfils (c : flatSizes T L = []) {B} (e : B = unshared T L) (h : L.lineup.served ∧ L.lineup.roomy B ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most) {x y} :
    let M : Modes HashCore.F128.p128 := ⟨Unit, x, y, fun _ => (·.own T.terms)⟩; let E (_ : Unit) := (flatMaps T L).map (·.datum); let places (_ : Unit) texts := ∀ t ∈ texts, (request t.1 t.2).Valid T.terms
    let said (d : ℕ) (_ : Unit) w g (texts : List _) i := (honests T L)[d]?.elim 0 (·.verdict w g (texts.getD i ([], [])))
    (∀ d, ∀ q ∈ (honestyAt T L B)[d]?, let b := kept L B q.1.branch; (∀ m, ∀ t ∈ b.tabs, t.One (b.data ++ E m) b.Format) ∧ Fulfils (b, q.1.worked.honest q.2.toHonest) M E places (said d) T.terms T.slots T.verdicts) ∧
    ∀ W ∈ L.lineup.late B T.terms.toManner, let b := keptLate L B W.2; ((∀ m, ∀ t ∈ b.tabs, t.One (b.data ++ E m) b.Format) ∧ (∀ w, b.Format w → ∀ s ∈ b.sets, s.Holds w) ∧ ∀ m, b.Lawful (E m)) ∧
      FulfilsLate b (L.lineup.lateHonest B T.terms.toManner) (L.lineup.lateMore B T.terms.toManner).1 M E places (said 0) T.terms T.slots T.verdicts := by
  subst e; have owes := @pair_owes T L c x y
  obtain ⟨⟨n, z, ok⟩, -, forced⟩ := flat_facts T L c; obtain ⟨s, room, fits⟩ := h
  refine ⟨fun d ⟨_, H⟩ y => ?_, fun W k => ?_⟩ <;> dsimp only
  · have m := List.mem_of_getElem? y
    obtain ⟨S, k, rfl⟩ := honesty_mem T L m; obtain ⟨r, t⟩ := honesty_total T L s _ m; obtain ⟨x, w, o⟩ := z.2.1 _ (model_mem T L k)
    have tot := flat_total T L c s room k m
    have h := (congr (congr (congrArg _ x) n) w).mp ((Lineup.agrees S k).total o (fits _ m) (forced S k).1 tot.1 ⟨r.worked, tot.2⟩ (flat_limited T L z.1 ok S k))
    rw [honests, List.getElem?_append_left (by simpa [honesty] using (List.getElem?_eq_some_iff.1 y).1), List.getElem?_map, honesty, y]
    refine ⟨(owes S k).one, ?_⟩
    have all := (forced S k).2.2
    revert all; unfold kept; split <;> exact fun all => ⟨h.once, fun _ w g texts a b c f => (h.batch w g texts a b c f).imp fun W k D x y own asks => k (all _ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩
  rw [honests, honesty, honesty_nil T L k, Option.mem_def.1 k]
  rcases Lineup.late_cases k with ⟨W, j, rfl⟩ | ⟨X, j, rfl⟩ | ⟨X, j, rfl⟩ <;> replace k := j
  rotate_right
  · obtain ⟨⟨e, o, x, y⟩, f⟩ := blend_sized T L z k; obtain ⟨u, v, t⟩ := Lineup.late_blend k
    have h := (congr (congr (congrArg _ x) (show _ = T.slots by rw [e]; exact n)) y).mp (Bf16.Mix.Whole.total o (t s z.1 f) (e ▸ rfl))
    have all := blend_flat T L k
    rw [u, v]
    exact ⟨⟨fun _ t k => Bf16.Mix.Whole.tabs_one o t k, fun _ => And.left, fun _ => ⟨fun _ => And.left, fun t m => (Bf16.Mix.Whole.plates_wide o t m).on, nofun⟩⟩, h.once, fun _ w g texts a b c f => (h.batch w g texts a b c f).mono (fun _ => id) fun V k W B D x y own asks => k W B (all _ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩
  · obtain ⟨e, o, x, y⟩ := whole_sized T L z k
    have h := (congr (congr (congrArg _ x) (show _ = T.slots by rw [e]; exact n)) y).mp (Bf16.Whole.total o (Lineup.few (three := true) s k).1 (e ▸ rfl))
    have all := whole_flat T L k
    rw [(Lineup.late_whole k).2.1, (Lineup.late_whole k).2.2]
    exact ⟨⟨fun _ t k => Bf16.Whole.late_tabs t k _, fun _ => And.left, fun _ => ⟨fun _ => And.left, (Bf16.Whole.late_forced o (e ▸ rfl)).2.1 _ all, nofun⟩⟩, h.once, fun _ w g texts a b c f => (h.batch w g texts a b c f).mono (fun _ => id) fun V k W B D x y own asks => k W B (all _ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩
  obtain ⟨⟨r, p, sp, c⟩, o, x, y, all⟩ := distant_sized T L z k
  have h := (congr (congr (congrArg _ x) (show _ = T.slots by rw [r, ← n, c, one_mul])) y).mp (Far.Whole.total o ((Lineup.late_distant k).2.2.2 s) p)
  have all W (D : Spec.Based ((keptLate L (unshared T L) X.late).data ++ (flatMaps T L).map (·.datum)) W) : Spec.Based X.late.data W :=
    List.append_nil X.late.data ▸ all.based (b := X.late.toBranch) (E := []) (by simpa [keptLate, kept, flatMaps, (Lineup.leans_of (B := oneSlot) (q := 0)).1 sp] using D)
  rw [(Lineup.late_distant k).2.1, (Lineup.late_distant k).2.2.1]
  exact ⟨⟨fun _ t k => Far.Whole.tabs_one t k, fun _ => And.left, fun _ => ⟨fun _ => And.left, Far.Whole.lawful o p _ all⟩⟩, h.once,
    fun _ w g texts a b c f => (h.batch w g texts a b c f).mono (fun _ => id) fun V k W B D x y own asks => k W B (all _ D) x y own (.inr asks), fun _ _ _ _ _ => h.verdict ..⟩
theorem pair_total {P once batch} (c : pairFaults T L once batch = []) (c' : pairBack T L P once batch = []) : let S := T.guarded (pairMeaning T L); S.Settled ∧ ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ ∀ r ∈ requests, (request r.prompt r.output).Valid T.terms) ∧
      ∀ mode x texts slot, ∃ h ∈ (honests T L)[L.branch x.1.1]?, W.verdict mode x texts slot = h.verdict (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) (texts.getD slot ([], [])) := by
  by_cases shut : T.part.door.lets True; · exact ⟨(pair_debts T L c).1, back_open T L shut c'⟩
  obtain ⟨z, c, side⟩ := pair_parts T L c; have maps := (flat_facts T L z).2.1 shut
  have f := @flat_fulfils T L z _ rfl (of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c').1).1).1))
  rw [pairMeaning, ← kept_meaning L (unshared T L)]
  have len : ((pair T L).map (kept L (unshared T L) ·.branch)).length = (honests T L).length := by simp [pair, ← honesty_fst, honests, honesty]
  refine And.imp_right (fun k x => (k x).imp fun W a => ⟨a.1, fun m r => (a.2.1 m r).trans (and_congr_right' List.forall_mem_map), fun m x _ _ => have k := List.getElem?_eq_getElem ((a.2.2 m x).1.trans_eq len)
    ⟨_, k, (congrFun₂ (a.2.2 m x).2 _ _).trans (congrArg (Option.elim · 0 _) k)⟩⟩) <| rules_back T L (h := (T.guarded (pairMeaning T L)).prime) (Gr := (T.guarded (pairMeaning T L)).toGround)
    (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩) (places := fun _ texts => ∀ t ∈ texts, (request t.1 t.2).Valid T.terms)
    (said := fun d _ w g texts i => (honests T L)[d]?.elim 0 (·.verdict w g (texts.getD i ([], [])))) shut c side c' (fun _ => ⟨pub_leaves _ _, maps⟩) (fun _ _ _ _ _ => rfl) nofun (by simp +contextual [Lineup.cards]) f.1 f.2
end KL.Bridge
