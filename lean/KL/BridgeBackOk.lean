-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BridgeBackOk.lean: both checks' yes and total branches give the third debt, at valid weights. -/
import KL.BridgeBackKit
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends
variable {p : ℕ} [Big p] {Gr : Ground p} {G : Guide}

/-- The same verifier, for these weights and safeguards alone. -/
def narrowed (S : Guarded p) (V V' : (List ℕ → ZMod p) → Prop) : Guarded p := { S with Format w := S.Format w ∧ V w, Shaped s := S.Shaped s ∧ V' s }
theorem filled_eq {A own} {V : World} {σ : Leaves (ZMod p)} (pr : (p : ℤ) = prime) (small : ∀ n l, n.kind ≠ .long → 2 * |V n l| < prime) (n : Nm) (h : n.kind = .cell) : least (filling A own V σ) n = V n :=
  funext fun l => by simp only [least, filling, if_pos h]; exact least_cast (pr ▸ small n l (by simp [h]))
theorem filling_reads {A own V} {σ : Leaves (ZMod p)} : Stage.Reads A σ (filling A own V σ) := fun n h => by rw [filling, if_neg (by simp [h]), values, h]
theorem hold_append {A B : Rules} {W} (y : A.Hold W) (z : B.Hold W) : (A ++ B).Hold W := fun e he => ⟨List.forall_mem_append.2 ⟨(y e he).zero, (z e he).zero⟩,
  List.forall_mem_append.2 ⟨(y e he).bits, (z e he).bits⟩, List.forall_mem_append.2 ⟨(y e he).within, (z e he).within⟩⟩
theorem holder_hold {Z : Terms} {W own slots} (pr : (p : ℤ) = prime) (q : Z.question ≠ 0) (h : Owns Z W own) (k : ∃ s < slots, (∃ r : Request, ∀ key ∈ ["number", "reveal", "verdict"], own key = r.own Z s key) ∨ ∃ v, own = unveilOwn s v) :
    (holder slots).Hold W := fun e he => by
  have c (key) (m : key ∈ ["number", "reveal", "verdict"]) (l) : (W ⟨.own, 0, key⟩ l : ZMod p) = own key l := by
    rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, pr]; exact h key (by simp only [Terms.keys, if_neg q]; revert key; decide) l
  refine ⟨?_, nofun, nofun⟩
  obtain ⟨s, hs, k⟩ := k
  have hs : s ≤ slots - 1 := by omega
  refine List.forall_mem_append.2 ⟨?_, ?_⟩; swap
  · split; swap; · nofun
    have one : (∑ x ∈ Finset.range (slots - 1 + 1), ∑ y ∈ Finset.range (slots - 9 + 1), if x = 8 + y then if 8 + y = s then (1 : ZMod p) else 0 else 0) = if s ≤ 7 then 0 else 1 := by
      split; · exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by rw [if_neg (c := 8 + _ = s) (by omega), ite_self]
      rw [Finset.sum_eq_single_of_mem s (Finset.mem_range.2 (by omega)) fun _ _ _ => Finset.sum_eq_zero fun _ _ => by split_ifs <;> first | rfl | omega,
        Finset.sum_eq_single_of_mem (s - 8) (Finset.mem_range.2 (by omega)) fun _ _ _ => if_neg (by omega), if_pos (by omega), if_pos (by omega)]
    simp only [List.forall_mem_singleton, ← pr, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    rcases k with ⟨r, k⟩ | ⟨v, rfl⟩ <;> simp [*, Request.own, unveilOwn, Nat.lt_succ_iff] <;> split_ifs <;> simp_all
  simp only [List.forall_mem_cons, ← pr, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  rcases k with ⟨r, k⟩ | ⟨v, rfl⟩ <;> simp [*, Request.own, unveilOwn] <;> split_ifs <;> simp_all
/-- What a branch owes for completeness in all modes. -/
structure Fulfils (q : Branch × Branch.Honest) (M : Modes p) (E : M.Mode → Data) (places : M.Mode → Texts → Prop) (said : M.Mode → Tensors → Tensors → Texts → ℕ → ℕ) (Z : Terms) (slots verdicts : ℕ) : Prop where
  once : ∀ w, q.2.Valid w → Fills (·.kind = .cell) fun W => Spec.Based q.1.onceData W → W.weights = w → q.1.once.Hold W
  batch : ∀ L w g texts, q.2.Valid w → q.2.Shaped g → texts.length ≤ slots → places L texts → Fills (·.kind = .cell) fun W => Spec.Based (q.1.data ++ E L) W → W.weights = w → W.guard = g → ∀ own,
    ((∃ i, ∃ text ∈ texts[i]?, q.1.claim w text.1 text.2 ∧ own = M.own L (request text.1 text.2) i) ∨ ∃ i < slots, own = unveilOwn i (said L w g texts i)) → Owns Z W own → q.1.rules.Hold W ∧ q.2.promised.Hold W
  verdict : ∀ L w g texts i, said L w g texts i < verdicts
/-- The way back, with some laws and the leaves of both programs shown apart. -/
theorem totalIf {keep} {X : Files} {h : X.modulus = p} {o g : Leaves (ZMod p)} {M : Modes p} {E : M.Mode → Data} {places : M.Mode → Texts → Prop} {Z} {bs : List (Branch × Branch.Honest)} {h₁ h₂ h₃} {P : PairPlans} {bare : Bool}
    (c : faults G (X.lawful keep) Z (bs.map (·.1)) h₁ h₂ h₃ = []) (c' : plansForm X P Z bs.length bare)
    (ho : Even.Pub o X.onceData) (hb : ∀ L, Even.Pub (M.data L) X.batchData ∧ Gives (M.data L) X.free (E L)) (hg : Even.Pub g X.guardData)
    (held : ∀ L r i, ∃ j ≤ i, ∀ key ∈ ["number", "reveal", "verdict"], M.own L r i key = r.own Z j key) (none : ∀ L, places L [])
    (forced : ∀ q ∈ bs, ∀ L, ∀ t ∈ q.1.tabs, t.One (q.1.data ++ E L) q.1.Format) {said : ℕ → M.Mode → Tensors → Tensors → Texts → ℕ → ℕ} (few : ∀ d < bs.length, ∀ L w g texts i, said d L w g texts i < X.verdicts)
    {Fm Sh : (List ℕ → ZMod p) → Prop} (narrow : ∀ w, Fm w → Format X.layout (bs.map (·.1)) w ∧ Valid X.layout (bs.map (·.2)) X.toPrograms P.toPlans w) (shaped : ∀ s, Sh s → Shaped X.layout (bs.map (·.2)) s)
    (safe : ¬bare → ∀ s, Sh s → ∃ ω : Leaves (ZMod p), ∀ σ : Leaves (ZMod p), σ wts = s → (∀ j ∈ X.guard.once.book.base, j ≠ wts → σ j = g j) → (∀ j ∉ wts :: X.guard.once.book.base, σ j = ω j) →
      (P.guard.owed X.guard false 0).Holds { Gr with Format := Sh } σ 0 0)
    (laws : ∀ L (σ : Leaves (ZMod p)), (∀ j ∈ X.batch.book.base, σ j = M.data L j) → ∀ x ∈ X.batch.laws, ¬ keep x → x.needs.Holds { Gr with Format := Fm } σ 0 0 → x.gives.Holds { Gr with Format := Fm } σ 0 0)
    (hO : ∀ (β : Leaves (ZMod p)) w, β wts = w → Fm w → ∀ q ∈ bs[X.layout.branch w]?, q.2.Valid (X.layout.at .weight w w) → ∃ ω : Leaves (ZMod p), (∀ j ∈ wts :: guardWts :: X.once.book.base, ω j = β j) ∧
      ((∀ j ∈ X.once.book.base, ω j = o j) → (P.owed X.toPrograms false (X.layout.branch w)).Holds { Gr with Format := Fm } ω 0 0))
    (hB : ∀ L (β : Leaves (ZMod p)) w s texts, Fm w → ∀ q ∈ bs[X.layout.branch w]?, q.2.Valid (X.layout.at .weight w w) → q.2.Shaped (X.layout.at .guard w s) → texts.length ≤ X.slots → places L texts →
      ∃ ω : Leaves (ZMod p), (∀ j ∈ wts :: guardWts :: X.batch.book.base, ω j = β j) ∧ ∀ (σ : Leaves (ZMod p)) own, (∀ j ∉ mask :: X.ownIds, σ j = ω j) → σ wts = w → σ guardWts = s → (∀ j ∈ X.batch.book.base, σ j = M.data L j) →
        ((∃ i : ℕ, ∃ text ∈ texts[i]?, q.1.claim (X.layout.at .weight w w) text.1 text.2 ∧ own = M.own L (request text.1 text.2) i) ∨ ∃ i < X.slots, own = unveilOwn i (said (X.layout.branch w) L (X.layout.at .weight w w) (X.layout.at .guard w s) texts i)) →
        (∀ U : Nm → List ℕ → ZMod p, (∀ key, U ⟨.own, 0, key⟩ = σ (X.ownIds.getD (Z.keys.idxOf key) mask)) → Owns Z (least U) own ∧ (holder X.slots).Hold (least U)) →
        (P.owed X.toPrograms true (X.layout.branch w)).Holds { Gr with Format := Fm } σ 0 0) :
    let S : Guarded p := { systemAt X h Gr o g M Z (bs.map (·.1)) with Format := Fm, Shaped := Sh }
    S.Settled ∧ ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ X.slots ∧ places mode (System.texts requests)) ∧
      ∀ mode x, X.layout.branch x.1.1 < bs.length ∧ W.verdict mode x = said (X.layout.branch x.1.1) mode (X.layout.at .weight x.1.1 x.1.1) (X.layout.at .guard x.1.1 x.2.1) := by
  intro S
  classical
  simp only [faults, plansForm, show (X.lawful keep).modulus = p from h, List.append_eq_nil_iff, tag_nil, need_nil, decide_eq_true_eq, List.forall_mem_cons, List.flatten_eq_nil_iff, List.map_map, List.length_map] at c c'
  obtain ⟨⟨⟨⟨pr, len, hw, ⟨nd, -⟩, ol, ⟨cw, cg, cb⟩, told, nt, fr⟩, c1⟩, c2⟩, c3⟩ := c
  obtain ⟨n1, n2, n3, n4, n5, n5', n6, n7⟩ := c'
  rw [← List.map_map] at c1 c2; rw [← List.length_map (·.1)] at len
  refine ⟨⟨⟨(part_ok c1 ho pr len hw (fun w k => (narrow w k).1.imp_right fun t _ => t) (E := []) nofun ⟨nofun, nofun⟩ nofun).1, fun L σ k => ((part_ok c2 (hb L).1 pr len hw (fun w k => (narrow w k).1.imp_right fun t _ => t) (fun q m => (fr q m).2) (hb L).2 (List.forall_mem_map.2 (forced · · L))).1 σ k).imp_right fun a x m => if y : keep x then a x (List.mem_filter.2 ⟨m, y⟩) else laws L σ k x m y⟩,
      fun σ k => ⟨fun t m => absurd (show t ∈ (X.lawful keep).guard.once.tables from m) (by simp [nt]), ((laws_ok (laid := []) c3 hg).2 σ k).2 nofun Defs.hold_empty fun _ _ => nofun⟩, nofun⟩, fun x₀ => ?_⟩
  have pick (w : S.model.Weights) : ∃ q, bs[X.layout.branch w.1]? = some q ∧ q.2.Valid (X.layout.at .weight w.1 w.1) := by
    obtain ⟨_, a, v⟩ := (narrow _ w.2.2).2.1
    obtain ⟨q, a', rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map ▸ a); exact ⟨q, a', v⟩
  choose q hq valid using pick
  have first (w) : (bs.map (·.1))[X.layout.branch w.1]? = some (q w).1 := by rw [List.getElem?_map, hq]; rfl
  have T (w) := few _ (List.getElem?_eq_some_iff.1 (hq w)).1
  have once (w : S.model.Weights) : ∃ ω, (P.owed X.toPrograms false (X.layout.branch w.1)).Holds S.toGround (S.model.beside false o w ω) 0 0 := by
    obtain ⟨ω, fix, k⟩ := hO (S.model.beside false o w 0) _ rfl w.2.2 _ (hq w) (valid w)
    have data (ω) : ∀ j ∈ X.once.book.base, S.model.beside false o w ω j = o j := fun j m => (if_neg fun a : j = wts => n5 (a ▸ m)).trans (if_pos m)
    refine ⟨ω, (show S.model.beside false o w ω = ω from funext fun j => ?_).symm ▸ k fun j m => (fix j (by simp [m])).trans (data _ j m)⟩
    by_cases a : j = wts
    · rw [fix j (by simp [a]), a]; rfl
    by_cases m : j ∈ X.once.book.base
    exacts [by rw [fix j (by simp [m]), data _ j m, data _ j m], (if_neg a).trans (if_neg m)]
  have batch (L : M.Mode) (x : S.Secrets) (texts : Texts) : ∃ ω, texts.length ≤ X.slots → places L texts → ∀ own mine,
      ((∃ i, ∃ text ∈ texts[i]?, (q x.1).1.claim (X.layout.at .weight x.1.1 x.1.1) text.1 text.2 ∧ own = M.own L (request text.1 text.2) i) ∨
        ∃ i < X.slots, own = unveilOwn i (said (X.layout.branch x.1.1) L (X.layout.at .weight x.1.1 x.1.1) (X.layout.at .guard x.1.1 x.2.1) texts i)) → (∀ j ∈ X.ownIds, mine j = Z.leaves X.ownIds own j) →
      (P.owed X.toPrograms true (X.layout.branch x.1.1)).Holds S.toGround (withOwn S.config (S.beside true (M.data L) x.1 (update ω guardWts x.2.1)) mine) 0 0 := by
    by_cases ok : texts.length ≤ X.slots ∧ places L texts
    swap; · exact ⟨0, fun a b => absurd ⟨a, b⟩ ok⟩
    obtain ⟨ω, fix, k⟩ := hB L (S.beside true (M.data L) x.1 (update 0 guardWts x.2.1)) _ _ texts x.1.2.2 _ (hq x.1) (valid x.1) (shaped _ x.2.2.2 _ _ (by rw [List.getElem?_map, hq]; rfl)) ok.1 ok.2
    refine ⟨ω, fun _ _ own mine asks eq => ?_⟩
    have out (j) (m : j ∉ mask :: X.ownIds) : withOwn S.config (S.beside true (M.data L) x.1 (update ω guardWts x.2.1)) mine j = S.beside true (M.data L) x.1 (update ω guardWts x.2.1) j := if_neg m
    have ins : ∀ j ∈ X.ownIds, withOwn S.config (S.beside true (M.data L) x.1 (update ω guardWts x.2.1)) mine j = Z.leaves X.ownIds own j := fun j m => (if_pos (.tail _ m)).trans (eq j m)
    have w := out _ cw; have s := out _ cg
    replace w : _ = x.1.1 := w
    replace s : _ = x.2.1 := s.trans ((if_neg (by decide)).trans ((if_neg n4).trans (update_self ..)))
    have same (j) (m : j ∉ mask :: X.ownIds) : withOwn S.config (S.beside true (M.data L) x.1 (update ω guardWts x.2.1)) mine j = ω j := by
      rw [out j m]
      by_cases a : j ∈ wts :: guardWts :: X.batch.book.base
      · rw [fix j a]; unfold System.beside; split_ifs with y z; rfl; rfl
        rw [show j = guardWts by simpa [y, show j ∉ X.batch.book.base from z] using a]; simp
      · simp only [List.mem_cons, not_or] at a; exact (if_neg a.1).trans ((if_neg a.2.2).trans (update_of_ne a.2.1 ..))
    have data := fun j m => (out j (cb j m)).trans (show S.beside true (M.data L) x.1 _ j = M.data L j from (if_neg fun a : j = wts => n5' (a ▸ m)).trans (if_pos m))
    have one : ∃ s < X.slots, (∃ r : Request, ∀ key ∈ ["number", "reveal", "verdict"], own key = r.own Z s key) ∨ ∃ v, own = unveilOwn s v :=
      asks.elim (fun ⟨i, t, m, _, k⟩ => let ⟨j, le, e⟩ := held L (request t.1 t.2) i; ⟨j, le.trans_lt ((List.getElem?_eq_some_iff.1 m).1.trans_le ok.1), .inl ⟨_, k ▸ e⟩⟩) fun ⟨i, a, k⟩ => ⟨i, a, .inr ⟨_, k⟩⟩
    exact k _ own same w s data asks fun U u => ⟨owns pr nd ol ins u, holder_hold pr n7 (owns pr nd ol ins u) one⟩
  have guard (s : S.safe.Weights) : ∃ ω, (P.guard.owed X.guard false 0).Holds S.safe.toGround (S.safe.beside false g s ω) 0 0 := by
    cases bare
    · exact (safe nofun s.1 s.2.2).imp fun ω k => k _ rfl (fun j m a => (if_neg a).trans (if_pos m)) fun j m => (if_neg fun a => m (by simp [a])).trans (if_neg fun a => m (.tail _ a))
    · exact ⟨0, n3 rfl ▸ ⟨nofun, nofun⟩⟩
  choose ω₀ guard using guard
  choose ω₁ once using once
  choose ω₂ batch using batch
  refine ⟨⟨{ branch w := X.layout.branch w.1, once := ω₁, batch := Empty.rec _, admits := Empty.rec _, blank := x₀.1 }, { branch _ := 0, once := ω₀, batch := Empty.rec _, admits := Empty.rec _, blank := x₀.2 },
    ω₂, fun L requests => requests.length ≤ X.slots ∧ places L (System.texts requests),
    fun L x => said (X.layout.branch x.1.1) L (X.layout.at .weight x.1.1 x.1.1) (X.layout.at .guard x.1.1 x.2.1)⟩, ⟨fun w => ⟨?_, once w, Empty.rec _⟩, fun s => ⟨?_, guard s, Empty.rec _⟩, fun x L requests a => ?_⟩, fun _ _ => .rfl, fun _ x => ⟨(List.getElem?_eq_some_iff.1 (hq x.1)).1, rfl⟩⟩
  · exact (List.getElem?_eq_some_iff.1 (hq w)).1.trans_eq (n1.symm.trans (List.length_map _).symm)
  · exact (List.length_pos_iff.2 n2).trans_eq (List.length_map _).symm
  have a : requests.length ≤ X.slots ∧ places L (System.texts requests) := a.elim id (by rintro rfl; exact ⟨Nat.zero_le _, none L⟩)
  have B := batch L x (System.texts requests) (by simpa [System.texts] using a.1) a.2
  refine ⟨a.1, fun R sub free => ?_, fun slot text m rel mine i => ?_, fun slot s => ⟨T x.1 .., ?_⟩⟩
  · have := B _ _ (.inr ⟨0, n6, rfl⟩) fun j _ => rfl
    exact (Props.congr _ fun j m => if_neg (free j m)).1 ⟨fun c m => this.1 c (sub.1 m), fun d m => this.2 d (sub.2 m)⟩
  · obtain ⟨b', y, z⟩ := rel.1
    cases Option.mem_unique y (first x.1)
    have : (request text.1 text.2).Valid Z ∧ Z.leaves X.ownIds (M.own L (request text.1 text.2) slot) = mine := by simpa [System.input, S, systemAt] using i
    exact B _ _ (.inl ⟨slot, text, m, z, rfl⟩) fun j _ => by rw [this.2]
  · exact B _ _ (.inr ⟨slot, s, rfl⟩) (reading_eq ol (told.resolve_left (Nat.ne_zero_of_lt (T x.1 L 0 0 [] 0))) slot _)
/-- **The way back.** -/
theorem untidy_ok {σ : Leaves (ZMod p)} {pub laid} {P : Props} (hp : Even.Pub σ pub) (f : Gr.Format (σ wts)) (t : Tidy (neat laid) (σ wts)) (h : (untidy pub (neat laid) P).Holds Gr σ 0 0) : P.Holds Gr σ 0 0 := by
  unfold untidy at h; split at h; · exact h
  have k {L : Law} (c : ¬ !tidyLaw pub (neat laid) L) := tidyLaw_ok (Gr := Gr) hp (by simpa using c) fun _ => t
  have a c (m : c ∈ P.claims) := (em _).elim (fun x => h.1 c (List.mem_filter.2 ⟨m, x⟩)) fun x => (k (L := ⟨⟨[], [.format]⟩, ⟨[c], []⟩⟩) (fun y => x (by simp [Bool.not_eq_true' .. ▸ y])) ⟨nofun, List.forall_mem_singleton.2 f⟩).1 c (.head _)
  exact ⟨a, fun d m => (em _).elim (fun x => h.2 d (List.mem_filter.2 ⟨m, x⟩)) fun x => (k x ⟨fun c m => a c (List.mem_filter.1 m).1, List.forall_mem_singleton.2 f⟩).2 d (.head _)⟩
theorem blanks_untidy {pub tidy P} : blanks (untidy pub tidy P) ⊆ blanks P := by unfold untidy; split; exacts [List.Subset.refl _, List.filterMap_subset _ (List.filter_subset' _)]
theorem totalWith {X : Files} {h : X.modulus = p} {o g : Leaves (ZMod p)} {M : Modes p} {E places Z} {bs : List (Branch × Branch.Honest)} {h₁ h₂ h₃ b₁ b₂ P bare}
    (c : faults G X Z (bs.map (·.1)) h₁ h₂ h₃ = []) (c' : totalFaults G X P Z (bs.map fun q => (q.1, q.2.promised)) h₁ h₂ b₁ b₂ bare = [])
    (ho : Even.Pub o X.onceData) (hb : ∀ L, Even.Pub (M.data L) X.batchData ∧ Gives (M.data L) X.free (E L)) (hg : Even.Pub g X.guardData)
    (held : ∀ L r i, ∃ j ≤ i, ∀ key ∈ ["number", "reveal", "verdict"], M.own L r i key = r.own Z j key) (none : ∀ L, places L [])
    (forced : ∀ q ∈ bs, ∀ L, ∀ t ∈ q.1.tabs, t.One (q.1.data ++ E L) q.1.Format) {said : ℕ → _} (tot : ∀ d, ∀ q ∈ bs[d]?, Fulfils q M E places (said d) Z X.slots X.verdicts)
    {Fm Sh : (List ℕ → ZMod p) → Prop} (narrow : ∀ w, Fm w → Format X.layout (bs.map (·.1)) w ∧ Valid X.layout (bs.map (·.2)) X.toPrograms P.toPlans w) (shaped : ∀ s, Sh s → Shaped X.layout (bs.map (·.2)) s)
    (safe : ¬bare → ∀ s, Sh s → ∃ ω : Leaves (ZMod p), ∀ σ : Leaves (ZMod p), σ wts = s → (∀ j ∈ X.guard.once.book.base, j ≠ wts → σ j = g j) → (∀ j ∉ wts :: X.guard.once.book.base, σ j = ω j) →
      (P.guard.owed X.guard false 0).Holds { Gr with Format := Sh } σ 0 0) :
    let S : Guarded p := { systemAt X h Gr o g M Z (bs.map (·.1)) with Format := Fm, Shaped := Sh }
    S.Settled ∧ ∀ _ : S.Secrets, ∃ W : S.Witnesses, S.Meets P W ∧ (∀ mode requests, W.admits mode requests ↔ requests.length ≤ X.slots ∧ places mode (System.texts requests)) ∧
      ∀ mode x, X.layout.branch x.1.1 < bs.length ∧ W.verdict mode x = said (X.layout.branch x.1.1) mode (X.layout.at .weight x.1.1 x.1.1) (X.layout.at .guard x.1.1 x.2.1) := by
  have c₀ := c
  simp only [faults, totalFaults, partBack, h, List.append_eq_nil_iff, tag_nil, need_nil, decide_eq_true_eq, List.forall_mem_cons, List.flatten_eq_nil_iff, List.map_map, List.length_map] at c₀ c'
  obtain ⟨⟨⟨⟨pr, len, hw, -, -, ⟨cw, cg, -⟩, -, -, fr⟩, c1⟩, c2⟩, -⟩ := c₀
  rw [← List.map_map] at c1 c2; rw [← List.length_map (·.1)] at len
  have first {d : ℕ} {q} (k : q ∈ bs[d]?) : (bs.map (·.1))[d]? = some q.1 := by rw [List.getElem?_map, k]; rfl
  refine totalIf (keep := fun _ => true) (by rwa [Files.lawful, List.filter_true]) c'.1.1 ho hb hg held none forced (fun d lt => (tot d _ (List.getElem?_eq_getElem lt)).verdict) narrow shaped safe
    (fun _ _ _ _ _ a => absurd rfl a) (fun β w hw' F q m valid => ?_) fun L β w s texts F q m valid shape few ok => ?_
  · obtain ⟨⟨k1, p1⟩, f1⟩ := part_fine c1 ho pr len hw
    obtain ⟨V, small, fill⟩ := (tot _ q m).once _ valid
    obtain ⟨ω, fix, k⟩ := back_ok (Gr := { Gr with Format := Fm }) (f1 (first m)) (tag_nil.1 (c'.1.2 _ (List.mem_of_getElem? (i := X.layout.branch w) (by rw [List.getElem?_mapIdx, List.getElem?_map, m]; rfl))))
      k1 List.not_mem_nil List.not_mem_nil V β
    obtain rfl := (fix _ (.head _)).trans hw'
    exact ⟨ω, fix, fun data => untidy_ok (p1 _ data) F (narrow _ F).1.2 <| k _ (fun _ _ => rfl) (p1 _ data) (fill _ (filled_eq pr fun n l _ => small n l) ((f1 (first m)).basedPlain filling_reads) rfl) (fun e he => ((narrow _ F).2.2 e he).1) (fun e he a m => ((narrow _ F).2.2 e he).2 false a (blanks_untidy m)) F⟩
  · obtain ⟨⟨k2, p2⟩, f2⟩ := part_fine c2 (hb L).1 pr len hw
    obtain ⟨V, small, fill⟩ := (tot _ q m).batch L _ _ texts valid shape few ok
    obtain ⟨ω, fix, k⟩ := back_ok (Gr := { Gr with Format := Fm }) (f2 (first m)) (tag_nil.1 (c'.2 _ (List.mem_of_getElem? (i := X.layout.branch w) (by rw [List.getElem?_mapIdx, List.getElem?_map, m]; rfl)))) k2 cw cg V β
    refine ⟨ω, fix, fun σ own same a b data asks held => ?_⟩
    subst a b
    obtain ⟨u, v⟩ := held (filling _ (fun key => X.ownIds.getD (Z.keys.idxOf key) mask) V σ) fun _ => rfl
    obtain ⟨y, z⟩ := fill _ (filled_eq pr fun n l _ => small n l) ((f2 (first m)).basedOn filling_reads ((hb L).2.congr fun q m => data _ (fr q m).2).1) rfl rfl own asks u
    exact k σ same (p2 _ data) (hold_append (hold_append y z) v) (fun e he => ((narrow _ F).2.2 e he).1) (fun e he => ((narrow _ F).2.2 e he).2 true) F
end KL.Bridge
