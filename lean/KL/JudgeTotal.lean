-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/JudgeTotal.lean: the third debt for a judge, and cards 8 and 9 for it. The texts, plans and fills are untrusted. -/
import KL.CardsJudge
import KL.CardsSigns
namespace KL.Judge
open Finset Function Spec Ends Model Bridge
variable (S : Model) (n : ℕ)
/-- The text with the prompt in its room. -/
def after (g : Tensors) (t : List ℕ × List ℕ) : List ℕ × List ℕ := (Behind.joined (prompt S n g) (t.1.take 10 ++ t.1.drop (10 + n)), t.2)
noncomputable def honest (H : Body.Honest) : Branch.Honest := { @Model.honest ⟨n⟩ S H with Shaped g := S.Shaped g ∧ Prompted S n g }
variable {S n}
theorem roomy {p r l : List ℕ} (far : n < (request p r).promptLength) (h : (request p r).text.take n = l) : 10 < (p.take 10 ++ p.drop (10 + n)).length ∧ p = Behind.joined l (p.take 10 ++ p.drop (10 + n)) := by
  simp only [request] at far h; have ten : (p.take 10).length = 10 := by simp; omega
  rw [List.take_append_of_le_length (by simp; omega)] at h
  exact ⟨by simp; omega, by rw [Behind.joined, List.take_left' ten, List.drop_left' ten, ← h, ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]⟩
theorem fulfils {p x y most places} {claim : Request → Prop} {H : Body.Honest} {b : Branch} {X : Data} (k : ok S n) (F : S.fits H most) (f : S.body.ForcedOn S.toBatch S.Lined) (T : S.body.TotalOn H S.toBatch S.Lined)
    (reach : S.Reaches H most ∧ (S.gauged → S.bears S.rows)) (lim : S.Limited) (e : (b.onceData, b.once, b.rules) = (S.branch.onceData, S.branch.once, S.rules)) (given : ∀ W, Spec.Based (b.data ++ X) W → Spec.Based S.branch.data W)
    (quiet : (H.promised S.toBatch).only (· ≠ sent)) (asks : ∀ r, claim r → r.scoreClass = 20 ∧ r.Valid S.toTerms ∧ n < r.promptLength ∧ r.text.take n = room S.start n) :
    Fulfils (p := p) (onto S n claim b, honest S n H) ⟨Unit, x, y, fun _ => (·.own S.toTerms)⟩ (fun _ => X) places (fun _ w g t i => (honest S n H).verdict w g ((t.map (after S n g)).getD i ([], []))) S.toTerms (S.cards * S.slots) (2 ^ S.flags) := by
  obtain ⟨_, _, _, D₀, _, _, _, _⟩ := b; obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  let _ : Hush := ⟨n⟩; have ⟨so, q, cold, _⟩ := k.1
  refine ⟨(Model.total so F f T reach lim).once, fun _ w g texts v sh _ _ => ?_, fun _ _ _ _ _ => verdict_lt (H := H) ..⟩
  obtain ⟨V, small, fill⟩ := filling so F f T reach lim v sh.1 (texts.map (after S n g))
  refine ⟨V, small, ?_⟩; rintro W cells D rfl rfl own ask O
  let u l := own "token" l + extra S n W.guard (l.headD 0); let U : World := update W sent u
  have other (m : Nm) (y : m ≠ sent) : U m = W m := update_of_ne y ..
  have w : U.weights = W.weights ∧ U.guard = W.guard := ⟨funext₂ fun _ _ => other _ nofun, funext₂ fun _ _ => other _ nofun⟩
  have B := given W (D.mono fun _ m => by simp only [onto, List.mem_append] at m ⊢; tauto)
  have low (l) : 0 ≤ own "token" l ∧ own "token" l ≤ S.vocabulary := by
    obtain ⟨i, t, -, c, rfl⟩ | ⟨i, -, rfl⟩ := ask; swap; · simp [unveilOwn]
    have V := (asks _ c).2.1; have := Request.token_lt (Nat.zero_lt_of_lt (V.2.2.2.1 _ (List.getElem_mem (V.1.trans V.2.1)))) V.2.2.2.1 (l.headD 0); simp [Request.own] at this ⊢; omega
  have B' : Spec.Based S.branch.data U := ⟨fun m l => by
      by_cases y : m = sent; swap; · exact other m y ▸ B.1 m l
      have := low l; have := so.2.2.1; have := sh.2.1 (l.headD 0); simp only [U, y, update_self, u, extra]; rw [abs_of_nonneg (by split <;> omega), Spec.prime_val]; split <;> omega,
    fun d m l y => (congrFun (other _ fun z => k.2.2.2.1 (List.mem_append_right _ (List.mem_map.2 ⟨d, m, z⟩))) l).trans (B.2 d m l y)⟩
  obtain ⟨A, body, promised⟩ := fill U (fun m y => (other m (by rintro rfl; cases y)).trans (cells m y)) B' w.1 w.2
  refine ⟨(rules_iff k (based_append (based_append D).1).2 (u := u) fun t => by simpa [u] using dvd_sub_comm.1 (O "token" (by simp [Terms.keys, q]) [t])).2 ⟨A.rules body (fun c hc s => ?_) fun _ => A.common.unveilRule fun c hc s hs => ?_,
    fun e _ => List.forall_mem_map.2 fun x m => zero_dvd (by rw [Ex.val_sub, numberEx_val, sh.2.2 x (Option.mem_toList.1 m)]; simp)⟩, promised.alike (fun m y => (other m (of_decide_eq_true y)).symm) quiet⟩
  · have num := O "number" (by simp [Terms.keys, q]) [S.cards * s + c]; rw [other _ (by decide)]
    obtain ⟨i, ⟨p, r⟩, m, c', rfl⟩ | ⟨i, -, rfl⟩ := ask; swap; · exact .inl (by simpa [unveilOwn] using num)
    by_cases y : S.cards * s + c = i; swap; · exact .inl (by simpa [Request.own, y] using num)
    obtain ⟨cl, V, far, shape⟩ := asks _ c'; obtain ⟨ten, e⟩ := roomy far shape
    obtain ⟨valid, eq, len, -, tok, nx⟩ := filled (r := r) k.2.1.1 sh.2 ten; rw [← e] at valid eq len tok nx; replace valid := valid V
    right; simp only [y, List.getD_eq_getElem?_getD, List.getElem?_map, Option.mem_def.1 m, Option.map_some, Option.getD_some, served, after, if_pos valid]
    refine ⟨⟨valid, ?_⟩, fun key o l => ?_⟩
    · obtain _ | ⟨c, p⟩ := p; · cases cl
      cases cl; exact Behind.twenty valid _
    generalize request (Behind.joined ..) r = b at *
    rw [hushed_own]; by_cases z : key = "token"; · simp [z, U, u, Request.own, tok]
    rw [other _ (by simpa using z)]; refine (O key o l).trans (dvd_of_eq (congrArg _ ?_)); split; swap; · exact own_eq cold eq len far nx z (.inl ‹_›)
    subst key; rw [following, show min Hush.rows b.promptLength = n from eq ▸ min_eq_left far.le, ← nx]; rfl
  have rd := O "reveal" (by simp [Terms.keys, q]) [S.cards * s + c]; rw [other _ (by decide), other _ (by decide)]
  obtain ⟨i, t, -, -, rfl⟩ | ⟨i, -, rfl⟩ := ask; · exact .inl (by simpa [Request.own] using rd)
  by_cases y : S.cards * s + c = i; swap; · exact .inl (by simpa [unveilOwn, y] using rd)
  subst y; rw [A.verdict q hc hs rfl, w.1, w.2]; exact .inr (dvd_sub_comm.1 (O "verdict" (by simp [Terms.keys, q]) []))
end KL.Judge
namespace KL.Says.Judging
open KL.Klv KL.Bridge KL.Ends Spec _root_.KL.Even KL.Cards KL.Cards.Thin FlashProve FlashProve.Compiler VerifiableInference HashCore.F128
variable (J : Judging) (T : Papers) (L : Bridge.Setup) (P : PairPlans) (once batch : List Bridge.Named)
/-- The shown bits of the verdict on the slot's text with the prompt in its room; an empty slot has the empty text. -/
noncomputable def said (d : ℕ) (w g : Tensors) (texts : List (List ℕ × List ℕ)) (i : ℕ) : ℕ := (honestyAt T L (unshared T L))[d]?.elim 0 fun q =>
  (J.plain T L).share (J.plain T L).place ((Judge.honest q.1 J.length q.2.toHonest).verdict w g ((texts.map (Judge.after q.1 J.length g)).getD i ([], [])))
def JudgeTotal : Prop := ∀ places : List (List ℕ × List ℕ) → Prop, places [] → let S := T.guarded (J.meaning T L (J.Asks T)); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ places (System.texts requests)) ∧
      ∀ mode x, W.verdict mode x = J.said T L (L.branch x.1.1) (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1)
def back : List String := let B := unshared T L; let X := J.plain T L; let m := T.pair.modulus; let h := J.told T L once batch
  let bs := (honestyAt T L B).map fun q => (X.tell q.1.player (J.laid T L (fun _ => True) q.1.player), q.2.promised q.1.toBatch)
  need ((L.lineup.served ∧ L.lineup.roomy B) ∧ ∀ q ∈ honestyAt T L B, q.1.fits q.2.toHonest q.2.most ∧ X.apart q.1 X.place (J.laid T L (fun _ => True) q.1.player) ∧
      (q.2.promised q.1.toBatch).only (X.spare q.1 X.place) ∧ (q.2.promised q.1.toBatch).only (· ≠ Judge.sent)) (fun _ => "the honest sizes") ++
    T.part.door.spares (J.JudgeTotal T L P) (totalFaults guide (flatFiles T L) P T.terms bs h.1 h.2 (backs ⟨T.model.part, Bridge.listed T.model.data, once⟩ m h.1 (bs[·]?.elim {} (·.1.once))) (backs ⟨T.part, Bridge.listed T.data, batch⟩ m h.2 (bs[·]?.elim {} fun q => q.1.rules ++ q.2 ++ holder T.slots)) false) ++
    T.part.door.spares True (X.rawBack (J.up T) L P once (X.raw (J.up T) L)) ++ T.part.door.spares True (emptyFaults L.toLayout T.pair.toPrograms P.toPlans (pair T L).length) ++ X.blankFaults (J.up T) L P once
variable {J T L P once batch}
theorem total (c : J.allFaults T L once batch = []) (c' : J.back T L P once batch = []) (places : List (List ℕ × List ℕ) → Prop) (none : places []) : let S := T.guarded (J.meaning T L (J.Asks T)); ∀ _ : S.Secrets,
    ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ places (System.texts requests)) ∧
      ∀ mode x, W.verdict mode x = J.said T L (L.branch x.1.1) (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) := by
  by_cases shut : T.part.door.lets True; · exact (Door.spares_open shut).1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c').1).1).1).2 places none
  simp only [allFaults, guardSide, back, Door.spares_shut shut, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c c'
  obtain ⟨⟨⟨flat, ⟨ten, one, ⟨four, free⟩, -⟩, ks⟩, c⟩, -, -, rows⟩ := c; obtain ⟨⟨⟨⟨⟨⟨s, room⟩, each⟩, c'⟩, g⟩, u⟩, -⟩ := c'; obtain ⟨⟨n, z, ok⟩, maps, forced⟩ := flat_facts _ L flat; replace maps := maps shut
  obtain ⟨D, H, j, e, e'⟩ : ∃ D H, D ∈ L.models ∧ honestyAt T L (unshared T L) = [(D.at (unshared T L) T.terms.toManner, H)] ∧ pair T L = [(D.at (unshared T L) T.terms.toManner).player] := by
    revert ten; unfold honestyAt pair pairAt Setup.members Setup.models; cases L.lineup <;> rintro ⟨⟩; exact ⟨_, _, .head _, rfl, rfl⟩
  have m : (D.at (unshared T L) T.terms.toManner, H) ∈ honestyAt T L (unshared T L) := e ▸ .head _
  obtain ⟨k, tells⟩ := ks _ (model_mem T L j); obtain ⟨x, y, -⟩ := z.2.1 _ (model_mem _ L j); obtain ⟨F, apart, spare, quiet⟩ := each _ m
  obtain ⟨f, -, all⟩ := forced D j; have tot := flat_total (Further.full T) L flat s room j m; have serves := (honesty_total T L s _ m).1
  have lim := flat_limited T L z.1 ok D j; erw [Model.worked_eq (.inl ((congrArg (·.shut) x).trans free))] at f lim tot
  have one' := (pair_owes _ L flat (x := fun _ => []) (y := fun _ => 0) D j).one ()
  let N := J.meaning T L (J.Asks T); let Gr := (Klv.pairOf T L).toGround
  have shaped s (h : N.Shaped s) : Bridge.Shaped L.toLayout [Judge.honest (D.at (unshared T L) T.terms.toManner) J.length H.toHonest] s := by
    rintro (_ | _) _ ⟨⟩; refine ⟨?_, prompted (c := J.Asks T) ⟨ten, one⟩ h 0 (D.at (unshared T L) T.terms.toManner).player (by rw [e']; rfl)⟩
    have := h.1.2 0 (by omega); clear * - this j ten; revert this j ten; unfold guarding pairAt Setup.members Setup.models; cases L.lineup <;> rintro ⟨⟩ (_ | ⟨_, ⟨⟩⟩) this; exact (this _ rfl :)
  have safe s (h : N.Shaped s) := Further.raw_back (Gr := { Gr with Format := N.Shaped }) rows g unfiled s h.2.2.2
  rw [meaning_eq, branches, e']; simp only [branches, e, e', List.map] at c c' u; set S := D.at (unshared T L) T.terms.toManner
  have h := Judge.fulfils (p := p128) (x := fun _ => T.describe) (y := fun _ => T.data.leaves T.part) (places := fun _ => places) (claim := J.Asks T) (b := kept L (unshared T L) S.branch) k F f tot.1 ⟨serves.reach, tot.2⟩
    lim (by unfold kept; split <;> rfl) all quiet (by rw [show S.player.ends.toTerms = T.terms from x]; exact fun _ => id)
  rw [← Further.wide_of k.1.2.2.2 rfl] at h
  replace h := Telling.fulfils (K := (J.plain T L).toTelling) (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own S.toTerms)⟩) (b := J.laid T L (J.Asks T) S.player) (H := Judge.honest S J.length H.toHonest) (few := T.verdicts) (place_lt (J := J) (L := L) (Nat.pow_right_injective le_rfl y)) ⟨(one_mul _).symm, four.ge⟩ (fun _ => ⟨fun q k => (maps.1 q k).1, by simp [Request.own]⟩) tells apart spare h
  erw [Telling.shareAt_none k.1.2.2.2, show _ = T.terms from x, show _ * _ = T.slots from n] at h
  refine fun x => ((totalWith (h := (Klv.pairOf T L).prime) (Gr := Gr) (M := ⟨Unit, fun _ => T.describe, fun _ => T.data.leaves T.part, fun _ => (·.own T.terms)⟩) (E := fun _ => (flatMaps T L).map Maps.Pick.datum) (places := fun _ => places)
    (bs := [((J.plain T L).tell S.player (J.laid T L (J.Asks T) S.player), Judge.honest S J.length H.toHonest)]) (said := fun d _ => J.said T L d) c c' (pub_leaves _ _) (fun _ => ⟨pub_leaves _ _, maps⟩) (pub_leaves _ _) (fun _ _ _ => ⟨_, le_rfl, fun _ _ => rfl⟩) (fun _ => none)
    (List.forall_mem_singleton.2 fun _ t i W W' e o D D' => ?_) (by rintro (_ | _) _ ⟨⟩; unfold said; rw [e]; exact h) (whole_valid (bs := [(_, _)]) u (List.forall_mem_singleton.2 fun w h => ?_)) shaped fun _ => safe).2 x).imp fun W a => ⟨a.1, a.2.1, fun m x => (a.2.2 m x).2⟩
  · refine one' t i W W' e o (D.mono ?_) (D'.mono ?_) <;> exact fun _ m => (List.mem_append.1 m).elim (List.mem_append_left _ <| List.mem_append_left _ ·) (List.mem_append_right _)
  · exact have f := (congrFun (kept_format L (b := S.branch)) w).mp h; ⟨serves.valid w f.1, f⟩
variable (J T L once batch) (whole : String) (proofs : Run.Proofs) (X : Scrolls)
/-- The plans pass, the tables meet what they ask, and there is a safeguard. -/
def planned (most : ℕ) : Bool := honest T X proofs most && (((X.core T.pair).fills T.pair X.fills && 2 ^ 13 ≤ X.serves T.pair) && (J.back T.unfed L (X.core T.pair) once batch ++ pairBlank T L).isEmpty)
noncomputable abbrev spunOf : Spun p128 := T.guarded (J.meaning T L (J.Asks T))
variable {J T L once batch whole proofs X} (yes : (J.ahead T L once batch whole proofs ()).isSome) {most} (ok : J.planned T L once batch proofs X most)
include yes ok
local notation "S" => spunOf J T L
local notation "H" => Scrolls.plans X (Papers.pair T)
/-- **8 and 9.** There are weights and safeguards, and tables for them. -/
theorem provides (places : List (List ℕ × List ℕ) → Prop) (none : places []) : Nonempty (S).Secrets ∧ ∀ _ : (S).Secrets, ∃ W, (S).Meets H W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ places (System.texts requests)) ∧
    (∀ mode x, W.verdict mode x = J.said T L (L.branch x.1.1) (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1)) ∧ (S).AnyIndex H X.fills W := by
  simp only [planned, Bool.and_eq_true, List.isEmpty_iff, List.append_eq_nil_iff] at ok
  obtain ⟨a, ⟨fills, -⟩, b, blank⟩ := ok; obtain ⟨few, -, r⟩ := parts yes; have c := (checked yes).1
  refine ⟨?_, fun y => ?_⟩
  · obtain ⟨w, -⟩ := pair_blank T L blank 0 Lineup.length_members.1
    obtain ⟨s⟩ := Further.some_guard (T := J.up T.unfed) (debts r).2.2.1 (fun s => (List.append_eq_nil_iff.1 ((Door.spares_shut s ..).symm.trans (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 r).2).2)).2) (fun _ => unfiled) (List.append_eq_nil_iff.1 b).2
    exact ⟨w.1, _, clip_clip _ _, (c.blind _ s.2.1).1.2 (by rw [← unfed_meaning]; exact s.2.2)⟩
  have way := total r b places none; rw [unfed_meaning] at way
  obtain ⟨V, meets, takes, tells⟩ := way (y.1, (S).pad y.2)
  obtain ⟨W, u, v, w, z⟩ := Spun.anyIndex <| Spun.meets_of_index («S» := S) c.passes (fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩) c.granted c.blind () fills (of_decide_eq_true (honest_plain («S» := S) a rfl rfl rfl).1.1).2.1
    (A := T.unfed.part.data) (A' := T.unfed.guard.part.data) (B := T.unfed.pair.guard.batch) (D := (Klv.pairOf T.unfed L).batchData) (D' := (Klv.pairOf T.unfed L).guardData) (I := {}) (V := V) meets
    (fun i n => ⟨(unfed_base n).imp_right fun e _ => e _, (unfed_base n).imp_right (· _)⟩) fun m w r r' e =>
      (tells m (w, r)).trans (.trans (congrArg (J.said _ L _ _) ((guard_clip (of_decide_eq_true few).2.2 _ _ r.2.1).symm.trans (congrArg _ e))) (tells m (w, r')).symm)
  exact ⟨W, u, by rw [v]; exact takes, fun m x => by rw [w]; exact tells m (x.1, (S).pad x.2), z⟩
/-- What such tables offer, as in Spun.offered. -/
theorem offered {W : (S).Witnesses} (meets : (S).Meets H W) :
    (∀ batches ≤ X.serves T.pair, ∀ queries bitChecks, (S).Offers H W () (KL.up X.tails.count) batches queries bitChecks (fun _ => False) ∧ ∀ q, (S).leakError H (KL.up X.tails.count) batches q ≤ closedError (1 / 2 ^ 180) (2 ^ 24) most batches q) ∧
    (honestLinks T X → ∀ budget : LinkBudget, budget.links * Scrolls.reads T.pair ≤ X.spare T.pair → budget.batches ≤ X.serves T.pair → ∀ turns queries bitChecks,
      (S).OffersLinks H W () (1 / 2 ^ 180) turns queries bitChecks (X.links T.pair) budget ∧ (S).linkError H (1 / 2 ^ 180) budget turns queries ≤ linkBound budget.links turns queries most) := by
  have h := (Bool.and_eq_true_iff.1 ok).1; have c := (checked yes).1
  obtain ⟨⟨a, b, d, e⟩, rare, guess, u, v, x, y⟩ := honest_plain («S» := S) h rfl rfl rfl
  have k := h; simp only [Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at k
  have plan : (S).Planned H W X.certs X.tails := ⟨a, b, ⟨k.2.1.1, d⟩, meets, e⟩
  have right : (S).Rights := ⟨fun s => (c.forces s).2.2, c.blind⟩; have one : (S).Settled := fun s => ⟨c.settled s, ⟨(Spun.settled c s).2.1⟩⟩
  exact ⟨fun n few _ _ => ⟨Spun.offers («S» := S) () _ _ _ c.passes one right plan k.1.2.1 nofun, fun q => leak_closed (System.overload_zero («H» := (H).toPlans) n few) v (x.trans k.1.2.2.2.2) q rare guess u y⟩,
    fun more _ room few turns queries bitChecks => (links_plain («S» := S) h more rfl rfl rfl few turns queries).imp_left fun ⟨a, b, d, e, f⟩ => Spun.offersLinks («S» := S) () turns queries bitChecks c.passes one right plan a b d e f room⟩
end KL.Says.Judging
