-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgePackedBack.lean: the third debt for each line-up at every layout. -/
import KL.BridgePacked
import KL.BridgeKlvBack
namespace KL.Bridge
open _root_.KL.Even Spec Ends Klv
variable (T : Papers) (L : Setup)
/-- By branch, the verdict at each number. -/
noncomputable def saids := (honestyAt T L (packedBatch T)).map (fun q => q.1.worked.said q.2.toHonest) ++ ((L.lineup.whole (packedBatch T) T.terms.toManner).toList.map (·.said) ++ (L.lineup.blend (packedBatch T) T.terms.toManner).toList.map (·.said))
def PackedTotal (P : PairPlans) : Prop := let S := T.packed (pairMeaning T L)
    ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ (packedBatch T).places (starts T mode.1) T.terms (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (saids T L)[L.branch x.1.1]?, W.verdict mode x = said (starts T mode.1) (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1)
def packedBack := backAt T L (packedBatch T) (packedFiles T L) (PackedTotal T L)
theorem packed_total {P once batch} (c : packedFaults T L once batch = []) (c' : packedBack T L P once batch = []) :
    let S := T.packed (pairMeaning T L)
    S.Settled ∧ ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ T.slots ∧ (packedBatch T).places (starts T mode.1) T.terms (System.texts requests)) ∧
      ∀ mode x, ∃ said ∈ (saids T L)[L.branch x.1.1]?, W.verdict mode x = said (starts T mode.1) (L.at .weight x.1.1 x.1.1) (L.at .guard x.1.1 x.2.1) := by
  by_cases shut : T.part.door.lets True; · exact ⟨(shared_debts T L c).1, back_open T L shut c'⟩
  obtain ⟨⟨sp, ok, n, v, z, ad⟩, hb, owes⟩ := packed_facts T L c; replace hb := hb shut
  obtain ⟨c, side⟩ := List.append_eq_nil_iff.1 c
  obtain ⟨s, -, fits⟩ := of_decide_eq_true (need_nil.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c').1).1).1)
  have fit := Lineup.suits_ok z.1 (.inr rfl)
  have len : ((packedPair T L).map (leaner T L)).length = (saids T L).length := by have := z.near; simp only [packedPair, ← honesty_fst, saids, List.length_map, List.length_append]; revert this; cases L.lineup <;> first | exact fun _ => rfl | nofun
  rw [← packed_meaning T L sp z.near]
  refine (rules_back T L (h := (T.packed (packedMeaning T L)).prime) (Gr := (T.packed (packedMeaning T L)).toGround) (M := layouts T) (places := fun m => (packedBatch T).places (starts T m.1) T.terms)
    (said := fun d m => (saids T L)[d]?.elim 0 (· (starts T m.1))) shut (List.append_eq_nil_iff.1 c).2 side c' hb (by simp [funext_iff, Request.ownIn, Request.ownAt, Request.own, Ends.seated, show T.spans ≠ 0 by omega]) (fun _ _ => nofun) (fun _ => rfl) (fun d ⟨_, H⟩ y => ?_) fun W k => ?_).imp_right
    fun h x => (h x).imp fun W => .imp_right (.imp_right fun h m x => let ⟨q, k⟩ : ∃ q, (saids T L)[L.branch x.1.1]? = some q := ⟨_, List.getElem?_eq_getElem ((h m x).1.trans_eq len)⟩; ⟨q, k, (h m x).2.trans (by erw [k]; rfl)⟩)
  · have m := List.mem_of_getElem? y
    obtain ⟨S, j, rfl⟩ := honesty_mem T L m; obtain ⟨r, t⟩ := honesty_total T L s _ m; obtain ⟨x, w, o⟩ := z.2.1 _ (model_mem T L j)
    have h := (congr (congrArg _ x) w).mp ((Lineup.agrees S j).packsTotal o (fits _ m) (Lineup.packs ok fit S j) (t _ ok fit rfl) ⟨r.worked, Lineup.gauged ok fit S j⟩ (Lineup.limited _ (fun _ => ⟨ok, fit⟩) nofun S j))
    rw [saids, List.getElem?_append_left (by simpa [packedBatch] using (List.getElem?_eq_some_iff.1 y).1), List.getElem?_map, show (honestyAt T L (packedBatch T))[d]? = _ from y]
    refine ⟨(owes S j).one, ?_⟩
    exact ⟨h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).imp fun W k D x y own ask => k ((Lineup.covers (B := packedBatch T) (q := T.terms.toManner) z.1 S j).based D) x y own (.inr (n.symm ▸ (ask.imp_left (Exists.imp fun _ => Exists.imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T (by omega) ..) _))))))), fun _ => h.verdict _⟩
  rw [saids, honesty_nil T L (B := packedBatch T) k]
  obtain ⟨W, j, rfl⟩ | ⟨X, j, rfl⟩ := Lineup.late_near k z.near <;> replace k := j; swap
  · obtain ⟨⟨e, o, x, y⟩, f⟩ := blend_sized T L z k; obtain ⟨u, v, t⟩ := Lineup.late_blend k
    have h := (congr (congr (congrArg _ e) x) y).mp (Bf16.Mix.Whole.packsTotal o (t s z.1 f) (e ▸ rfl))
    erw [(Lineup.blend_is (three := false) k).2.2.2.2.2.1, Option.mem_def.1 k, u, v]
    exact ⟨⟨fun _ t k => Bf16.Mix.Whole.tabs_one o t k, fun _ => And.left, fun _ => ⟨fun _ => And.left, fun t m => (Bf16.Mix.Whole.plates_wide o t m).on, nofun⟩⟩, h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).mono (fun _ => id) fun V j W B D x y own ask => j W B (blend_all T L k _ _ D) x y own (.inr (n.symm ▸ (ask.imp_left (Exists.imp fun _ => Exists.imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T (by omega) ..) _))))))), fun _ => h.verdict _⟩
  obtain ⟨e, o, x, y⟩ := whole_sized T L z k
  have h := (congr (congr (congrArg _ e) x) y).mp (Bf16.Whole.packsTotal o (Lineup.few (three := true) s k).1 (e ▸ rfl))
  rw [show L.lineup.whole (packedBatch T) _ = _ from k]
  erw [(Lineup.late_whole k).2.1, (Lineup.late_whole k).2.2]
  exact ⟨⟨fun _ t k => Bf16.Whole.late_tabs t k _, fun _ => And.left, fun _ => whole_lawful_kept T L k _⟩, h.once, fun m w g t a b _ p => (h.batch _ w g t (ad m) a b p).mono (fun _ => id) fun V j W B D x y own ask => j W B (whole_all T L k _ _ D) x y own (.inr (n.symm ▸ (ask.imp_left (Exists.imp fun _ => Exists.imp fun _ => .imp_right (.imp_right (·.trans (congrFun (own_old T (by omega) ..) _))))))), fun _ => h.verdict _⟩
/-- Some layout has room for any one request that has a true claim. -/
theorem packed_room (c : packedSizes T L = []) : T.classes = 42 ∧ ∃ m : (layouts T).Mode, ∀ w prompt reply, (pairMeaning T L).claim w prompt reply → (packedBatch T).places (starts T m.1) T.terms [(prompt, reply)] := by
  obtain ⟨⟨sp, ok, n, q, z, -⟩, -⟩ := packed_sizes T L c
  simp only [packedSizes, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨all, fits, zero⟩, a, b, -⟩ := c
  refine ⟨all, ⟨_, fits⟩, fun w p r ⟨_, m, k⟩ i x y _ => ?_⟩
  obtain ⟨S, g, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? m)
  rw [S.claims] at k
  have : (request p r).length + T.terms.question ≤ 32 * reach T L + if T.terms.question = 0 then 1 else 0 := by
    rcases List.mem_append.1 g with g | g <;> obtain ⟨S, j, rfl⟩ := List.mem_map.1 g; · exact k.1.2.2.2.2.2.1.trans (Nat.add_le_add_right (min_le_left ..) _)
    obtain ⟨W, o, rfl⟩ | ⟨W, o, rfl⟩ := Lineup.late_near (Option.mem_toList.1 j) z.near <;>
    cases e : L.lineup <;> simp only [e, Lineup.whole, Lineup.blend, Option.mem_def, Option.some.injEq, reduceCtorEq] at o <;> subst o <;> exact k.1.2.2.2.2.2.1.trans (Nat.add_le_add_right (min_le_left ..) _)
  have : reach T L ≤ T.spans := by simp only [reach, z.near, Bool.false_eq_true, false_or]; split_ifs <;> omega
  have : 0 < T.slots / T.spans / 8 := ok.2.2.1
  have := Nat.le_of_dvd a (Nat.dvd_of_mod_eq_zero b)
  rcases i with _ | i; swap; · cases y
  cases y; simp only [if_neg q, Batch.holds, Nat.zero_mod, Nat.zero_div, zero_add, n] at *
  have u : ((request p r).length + T.terms.question - 1) / 32 < reach T L := by omega
  exact ⟨a, by simp only [packedBatch]; omega, by rw [first_entry T fits _ (by omega)]; simp only [mul_zero, zero_add]; rw [if_pos (by omega), zero _ u]⟩
end KL.Bridge
