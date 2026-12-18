-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EveryTotal.lean: under settings and a plan that pass the checks, the function is total on weights that pass the one-time proof. After KL/TenTotal. -/
import KL.EveryFill
namespace KL.Every
open Finset Function Spec Ten
open Ints hiding Norm Input sixteenths Heads
open Nemotron (tok row each)
open Llama (made pA cA halfKeys innerKeys)
def layerKeys : List String := Ten.streamKeys ++ (frontKeys ++ (innerKeys ++ (halfKeys "" ++ halfKeys "routed_")))
def honest (S : Settings) (P : Plan) : Body.Honest := ⟨(body S P).Format, layerKeys ++ (rowKeys ++ (tileKeys ++ lineKeys)), onceKeys, (Ten.honest S).promised, ((3 * Dims.width).sqrt + 1) * 128⟩
variable {B : Batch} {S : Settings} {P : Plan} {x : ℤ}
attribute [local irreducible] line Ints.round logit Capped Half.adds Device.attend Settings.full Device.reach in
theorem total_by (k : ok S P B) (f : full S) (r : roomyBy S P B x) : (body S P).Total (honest S P) B where
  format _ := id
  once _ h := once_fill (S.passes_of (of_full f).2) h
  short _ _ _ _ _ _ := by simp only [body, flat, Ten.body, honest]; exact S.code.short _
  batch T u h hu := by
    obtain ⟨⟨o, -, z, -⟩, dv⟩ := of_decide_eq_true k
    let X (i a s) := chunked S (longer S) T (u a s) (i - 1)
    let V (i a s t) := mid S P i T (u a s) t
    let E (i a s t) := entering S P i T (u a s) t
    let L := laid S P
    let R (i) := (L i).router.getD default
    have G (i) (hi : i < S.layers.size) (a s t ht) := ((rows_le k f r h i hi.le).choose_spec.2 (u a s) (hu a s) t ht).2
    have half (i F n name under) (nd : (halfKeys name).Nodup) : Fills (KeyedAt i (halfKeys name)) (HalfMade F (S.bound F) (T i) n name under · i) := made i _ _ rfl nd
    have att (i) (hi : i < S.layers.size) := have K := sound k f r h hi; have q := (of_decide_eq_true ((of_decide_eq_true r).2.2 i hi)).2.2
      Device.attention_fill (G := seen S (i + 1) (T (i + 1)) (X (i + 1))) (peak := peak S (i + 1)) (dv i hi).2.2.1 q.1 (cover k hi) ⟨fun a s g hg j hj t ht d hd => K.score (G i hi a s t ht) (G i hi a s d hd) hg hj,
        fun _ _ _ _ _ _ => (Value.abs_of (of_decide_eq_true K.ten.ok).1.2.2.2.1 _).1, fun g hg j hj => (q.2 g hg j hj).1⟩ (i + 1) (Ten.given (i + 1) "o" (each [gA, hA]))
    refine ((Fills.layers fun i => (made (keys := Ten.streamKeys) i (streamTables S (last S P i) (E i)) (streamStores S (last S P i) (E i)) rfl).appendAt
      ((made (keys := frontKeys) i (frontTables S i (T i) (X i)) (frontStores S i (T i) (X i)) rfl).appendAt
      ((made (keys := innerKeys) i (innerTables (L i) (R i) (T i) (V i)) (innerStores (L i) (R i) (T i) (V i)) rfl).appendAt
      ((half i (L i).plain (fun a s t => line (L i).code ((L i).input (V i a s t))) "" (fun _ _ _ => []) (by decide)).appendAt
      (half i (R i).half (fun a s t => (R i).sum (L i).code ((R i).input (L i).code (T i) ((L i).x (V i a s t)))) "routed_" (fun a s t => [best (L i) (T i) (V i a s t)]) (by decide)))))).append
      (attends_layers (Q := fun j W => ∀ i (hi : i < S.layers.size), j = i + 1 → ∀ n, Attends j n → W n = (att i hi).choose n) fun j => if c : 0 < j ∧ j - 1 < S.layers.size then
        ⟨_, (att _ c.2).choose_spec.1, fun W a i _ q => by subst q; exact a⟩ else .none fun _ _ _ _ => by omega)).imp ?_
    rintro W ⟨M, M'⟩ hW rfl given
    have st (i) (hi : i ≤ S.layers.size) := (rows_le k f r h i hi).elim fun _ y => stream_fill (B := B) (n := 32 * B.spans) (key := source i) (M i).1 (last_ok k hi) y.1 fun a s t ht => (y.2 _ (hu a s) t ht).1
    have here {e} (he : Ok e) : Here B _ _ _ e := ⟨he, rfl, rfl, rfl⟩
    have one (i) (hi : i < S.layers.size) (e) (he : Ok e) : (layer S P B (i + 1)).At W e ∧ (promised S B (i + 1)).At W e := by
      have K := sound k f r h hi; have tl := told (numbers_based hW hi)
      have y := (st i hi.le).1; simp only [E, ← chunked_eq P, ← K.ten.less] at y
      obtain ⟨hd, pr⟩ := front_fill (X := X (i + 1)) k hi K (facts o h hi) hW (M _).2.1 (G i hi) y
      obtain ⟨a1, a2⟩ := (att i hi).choose_spec.2 W (M' _ i hi rfl) (site_data k hi hW) hd fun e he => by
        values [val_given]; exact (tl.1 _ (gA_lt he) _ (hA_lt he)).1
      have H := here he; have ht := (here_row z H).2.2; have hc : e channel < Dims.width := channel_lt he
      have hV := mid_le k f r h hi ht (G i hi (e B.card) (e B.slot) _ ht); obtain ⟨-, -, s1, -, -, s3⟩ := of_decide_eq_true K.ten.fits; have oo := last_ok k (i := i + 1) hi
      obtain ⟨⟨p1, p2, p3, p4, p5, p6⟩, v, d, p7⟩ := block_parts K.ten.rear rfl H (hW.mono fun _ m => List.mem_singleton.1 m ▸ .head _) tl.2.1 tl.2.2 rfl
        ⟨(M _).2.2.1.1, fun q m => (M _).2.2.1.2 q (List.mem_of_mem_take m)⟩ (M _).2.2.2.1 (M _).2.2.2.2 (Norm.fits_of K.ten.rear.inner s1 hV.2)
      have en (c) (hc : c < Dims.width) : W ⟨.cell, i + 1, "end"⟩ [e B.card, e B.slot, row B e, c] = ending (L (i + 1)) (W.weights (i + 1)) (V (i + 1) (e B.card) (e B.slot) (row B e)) c :=
        (M _).2.2.1.2 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) _ (Norm.entry_le oo (Norm.closes_of oo s3 (K.ten.ending hV)).1 hc)
      have sm : (((held (i + 1) "o/back" (tok B [gA, hA, pA, cA]) + 128) * weight (i + 1) "o" (each [channel, gA, hA, pA, cA])).sums [gA, hA, pA, cA]).val W e = ∑ g ∈ range Dims.queries, ∑ h ∈ range Dims.heads, ∑ p ∈ range 2, ∑ k ∈ range 64,
          attended S (longer S) (L (i + 1)) ((longer S).join (i + 1)) (W.weights (i + 1)) (X (i + 1) (e B.card) (e B.slot)) (row B e) g h p k * W.weights (i + 1) "o" [e channel, g, h, p, k] :=
        H.sum gA gA_size fun g hg H => H.sum hA hA_size fun j hj H => H.sum pA rfl fun q _ H => H.sum cA rfl fun d _ H => by
          have : W ⟨.cell, i + 1, "o/back"⟩ _ + 128 = _ := (a2 (e B.card) (e B.slot) _ ht g hg j hj q d).trans (attended_eq k hi ht ..).symm
          values [List.foldr_nil, H.tok]
          simp [this, L]
      refine ⟨.all ?_, nofun, nofun, List.forall_mem_cons.2 ⟨abs_le.1 (pr e he).2.1, List.forall_mem_cons.2 ⟨abs_le.1 (pr e he).2.2, List.forall_mem_map.2 fun q m => abs_le.1 (p7 q m)⟩⟩⟩
      simp only [i.succ_ne_zero, if_false, List.forall_mem_cons]
      refine ⟨((st _ hi).2 H ht).1 en, ⟨List.forall_mem_singleton.2 ((st _ hi).2 H ht).2, nofun, nofun⟩, (pr e he).1, a1 e he, ⟨List.forall_mem_singleton.2 ?_, nofun, nofun⟩, .all ?_, nofun⟩
      · values [output, sm, H.tok, Nat.add_sub_cancel, (y _ _ _ ht).1, (y _ _ _ ht).2.1, v _ hc]
        exact dvd_eq rfl
      simp only [List.forall_mem_cons]
      refine ⟨p1, p2, p3, p4, ⟨zero_cons.2 ⟨p5, zero_cons.2 ⟨p6, ?_⟩⟩, nofun, nofun⟩, nofun⟩
      values [H.tok, v _ hc, en _ hc, d]
      exact dvd_eq rfl
    refine ⟨fun e he => .all (List.forall_mem_map.2 fun i m => ?_), fun e he => .all (List.forall_mem_map.2 fun i m => (one i (List.mem_range.1 m) e he).2)⟩
    cases i with
    | zero =>
      have H := here he; have ht := (here_row z H).2.2; have y := (st 0 (by omega)).2 H ht
      exact .all (List.forall_mem_cons.2 ⟨y.1 fun d hd => given _ (Nat.lt_of_le_sub_one z.1.1 (he B.card)) _ (Nat.lt_of_le_sub_one z.2.1 (he B.slot)) _ ht d (Nat.le_sub_one_of_lt hd),
        List.forall_mem_singleton.2 ⟨List.forall_mem_singleton.2 y.2, nofun, nofun⟩⟩)
    | succ i => exact (one i (Nat.lt_of_succ_lt_succ (List.mem_range.1 m)) e he).1
/-- **The function's debts for completeness.** -/
theorem total (k : ok S P B) (f : full S) (r : roomy S P B) : (body S P).Total (honest S P) B := total_by k f r
end KL.Every
