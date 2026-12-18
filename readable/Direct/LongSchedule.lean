-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The schedule of a batch of long requests. -/
import Direct.ScheduleBatch
import Direct.LongHalved
import Direct.LongFit
import Protocol.Long.Batch
import Direct.LongAttention
noncomputable section
namespace Readable.Direct
open KL KL.Spec Model Long List
open Ten (gA hA)
open Llama (pA cA)
variable [Setting] [Booked] [M : Model]
def backOf (i : ℕ) : Spec.Ex := Ints.held i "o/back" (Nemotron.tok wholeBatch [gA, hA, pA, cA]) + 128
variable {S : Ten.Settings} {P : Every.Plan} {n : ℕ} [T : LongSuits S P n]
local notation "𝐄" => spreadEnds S P n
@[reducible] def longTimed (P : Every.Plan) : Timed := ⟨fun i => aheadOf P (i + 1), Every.byHeads M.settings P⟩
variable (S P n) in
def longBase (x : Both) : Prop := Based (spreadEnds S P n).branch.data x.W
omit [Booked] in
theorem longBase.data {x} (h : longBase S P n x) : Based (Every.data M.settings P wholeBatch) x.W := spread_data (T :=
    T) ▸ h.mono (subset_append_left ..)
omit [Setting] [Booked] T in
theorem last_eq [T : Widened P] {i} (le : i ≤ layers) : Every.last M.settings P i = M.settings.outer i := by
  unfold Every.last Ten.Settings.outer; split; exacts [rfl, by rw [T.laid i (by omega) le]]
omit [Setting] [Booked] in
theorem long_tabs {i} (le : i ≤ layers) : Every.tables M.settings P wholeBatch i ⊆ (𝐄).branch.tabs := fun _ m =>
  mem_append_left _ ((congrArg (_ ∈ ·) (spread_tabs (T := T))).mpr (mem_flatMap.2 ⟨i, mem_range.2 (Nat.lt_succ_of_le le), m⟩))
theorem stacked_long (h : Long.timed P) : letI := longTimed P
    LayerRules 𝐄 (longBase S P n) (Every.layer M.settings P wholeBatch) (longRules P) backOf := by
  letI := longTimed P; have := T.parted; have ok : M.settings.ok := (of_decide_eq_true T.ok).1.1
  refine ⟨ok, (of_decide_eq_true T.sane).1.2.2.2.2, T.turned, fun on => ?_, fun x a =>
    a.mono (subset_append_right ..), ?_, fun _ => headed_spread,
    spread_rules, rfl, fun i lt W => ?_, ⟨long_tabs zero_le, fun i lt _ m => long_tabs lt ?_⟩, ⟨spread_capped 0, fun i _ =>
      spread_capped (i + 1)⟩,
    fun i lt _ _ _ b => .layerOn _ _ _ ok ⟨i.succ_pos, lt⟩ rfl b (Dict.valid _) fun x k => ⟨fun q m => k.data.mono fun a u => ?_,
      fun j le => k.data.data _ mem_cons_self [j] (.cons le .nil)⟩⟩
  · have words (k) : (range k).countP (· ∈ ((Ten.sites M.settings).filter counts).map stageOf) = wordsTo k :=
      countP_congr fun j _ => by simp only [active, decide_eq_true_eq, mem_map, mem_filter, and_assoc, and_comm (a := _ = j)]
    obtain ⟨a, b⟩ := of_decide_eq_true h; obtain ⟨c, d⟩ := spread_limits (T := T) on
    exact ⟨c.trans (a.trans (words _)), P.taker, fun q m u => (b q (mem_filter.2 ⟨m, u⟩)).trans (words _), fun j => by
      rw [d]; rfl⟩
  · rintro i le _ (rfl | ⟨rfl, p⟩) <;> show Every.byHeads _ _ _ = _ <;> simp only [Every.byHeads, siteWidth, T.rows]
    exacts [by rw [last_eq (T := T.toWidened) le]; rfl, by rw [T.laid i p le]; rfl]
  · simp only [Every.layer, last_eq (T := T.toWidened) lt, T.laid _ i.succ_pos lt, Ten.source, i.succ_ne_zero, if_false,
      longRules, tailRulesOn, middleOf,
      Every.output, backOf, hold_all, forall_mem_cons]
    exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨c, d, nofun⟩, a, b, e⟩, fun ⟨⟨c, d, _⟩, a, b, e⟩ => ⟨a, b, c, d, e⟩⟩
  · simp only [Every.tables, last_eq (T := T.toWidened) lt, T.laid _ i.succ_pos lt, Ten.source, i.succ_ne_zero, if_false,
      tailTabs, mem_cons, mem_append] at m ⊢
    tauto
  · refine mem_append_left _ (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨i, mem_range.2 lt, ?_⟩)))
    rcases mem_cons.1 m with rfl | m
    · exact mem_append_left _ (mem_append_right _ u)
    · obtain ⟨R, r, rfl⟩ := mem_map.1 m
      exact mem_append_right _ (by rwa [Option.mem_toList.1 r])
theorem LongAttends.attending {i stream A l} (lt : i < layers) (h : LongAttends P (i + 1) stream A l) : letI := longTimed P
    Attending 𝐄 (longBase S P n) (longRules P) backOf i stream A l := by
  letI := longTimed P
  obtain ⟨t, a, idle, keys, ⟨m, K, up, C⟩, closes⟩ := h
  refine ⟨⟨_, _, t.mono (fun x k => ⟨k.1.data, k.2⟩) .rfl (fun _ _ => .rfl) fun _ => id, fun _ u =>
    long_tabs lt ?_, ?_⟩, a, idle, keys, _, ⟨_, m, ?_⟩, C, closes⟩
  · simp only [Every.tables, i.succ_ne_zero, if_false, longTabs, mem_cons, mem_append] at u ⊢; tauto
  · have rows := Direct.timed (E := 𝐄) (Every.frontKeys ++ Every.rowKeys) 1 (i + 1)
    have tiles (k) := Direct.timed (E := 𝐄) (["piece/scores", "piece/coarse", "piece/fine",
      "piece/P"] ++ Every.lineKeys) 10 ((i + 1).pair k)
    simp only [timeOf, Nat.unpair_pair, map_append (l₁ := [_, _, _, _])] at rows tiles
    let f k := tileNames (i + 1) k ++ Every.lineKeys.map (cellName ((i + 1).pair k))
    have sub (k) : (longNames P (i + 1)).Sublist (_ ++ (k :: range k).flatMap f) → _ := fun s =>
      And.intro (s.nodup (nodup_append.2 ⟨rows.1,
      nodup_flatMap.2 ⟨fun k _ => (tiles k).1, (nodup_cons.2 ⟨by simp, nodup_range⟩).imp fun ne a u v => ne ?_⟩, ?_⟩))
      fun a u => forall_mem_append.2 ⟨rows.2, forall_mem_flatMap.2 fun k _ => (tiles k).2⟩ a (s.subset u)
    · simp only [f, tileNames, ← map_append, mem_map] at u v
      obtain ⟨_, -, rfl⟩ := u; obtain ⟨_, -, v⟩ := v; exact (Nat.pair_eq_pair.1 (congrArg (·.layer) v)).2.symm
    · simp only [f, tileNames, ← map_append, forall_mem_map, forall_mem_flatMap]
      exact fun a u _ _ b v e => (by decide +kernel : ∀ a ∈ _, ∀ b ∈ _, a ≠ b) a u b v (congrArg (·.key) e)
    · exact sub _ (by rw [longNames, append_assoc]; exact (((sublist_append_left ..).append_right _).append_left _))
  · set L := M.settings.block (i + 1)
    have top : L.v.top ≤ L.v.bits :=
      (of_decide_eq_true (of_decide_eq_true (M.settings.block_ok (of_decide_eq_true T.ok).1.1 lt)).1.2.2.2.1).2.2.2.2.1
    have c : @Clamped _ byHeads keys (ownHeads ++ pair :: coordinate) (Ten.site M.settings (i + 1) 1).base (siteCount (i + 1) 1)
      (keyClamp L keys) := by
      convert @ByToken.clamped _ _ byHeads (valueNorm L.v) _ (L.k.shift + L.v.shift + (L.v.bits - L.v.top))
        (L.k.shift + L.v.shift + L.v.bits) _ _ K
        (by simp [(@ByToken.toFields _ byHeads _ _ _ _ _ K).width, keyFields, valueNorm]; omega) using 1
      · simp [Ten.site, L, Ten.onEntries, Ten.Norm.base, valueNorm]
      · funext c; simp [siteCount, L, Ten.Norm.counting, valueNorm]
      · rfl
    have := @Clamped.marks _ byHeads _ _ _ _ _ c; split at this
    · rwa [if_pos ‹_›]
    · obtain ⟨planes, e, -⟩ := this; rw [if_neg ‹_›]
      refine ⟨_, e, halves_keys P ?_ (decide_eq_true ‹_›) (e ▸ c)⟩
      show Every.byHeads _ _ _ = _; simp only [Every.byHeads, Ten.entries, T.heads]; exact laidOrder_two _
/-- What Long.batchText hands to its stages. -/
abbrev longSchedule (P : Every.Plan) (n : ℕ) (Q : Seating.V) : RV (List Planned.V) := do
  schedule.V Q (Long.attention.V longer P (← @shared.V _ byHeads longer P)) n
theorem runs_long (book : ∀ q ∈ booking, Booked.has q.1 q.2.1 q.2.2) (timing : Long.timed P) {Q} :
    Scheduled Q (longBase S P n) 𝐄 (longSchedule P n Q) :=
  fun W _ _ e => letI := longTimed P; .does (@Does.shared _ _ byHeads P T.byHeads) fun _ _ _ ⟨u, A⟩ ⟨_, _, s⟩ => by
    subst u; cases s
    exact .schedule book W (stacked_long timing) (fun i _ lt _ =>
      (Does.longAttention P i A lt (layerBooked book lt).heads).mono fun _ _ h => h.attending lt)
      (fun _ => rfl) e
end Readable.Direct
