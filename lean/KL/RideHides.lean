-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RideHides.lean: the wider honest side meets the premises of the compiler's theorem. -/
import KL.RidePlay
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Ride
open VerifiableInference Counted Twin
open HashCore.Hide.Twin2 (lawOf_then)
section
variable {X Y V P : Type} {p : PMF X} {q : PMF Y}
theorem dominated_more {kept : X → Prop} {v : X → V} {S} (h : Dominated p kept v S) (q : PMF Y) : Dominated (both p q) (kept ·.1) (fun z => (v z.1, z.2)) (both S q) := by
  have := dominated_both (L := fun _ => q) (q := q) (kept' := fun _ _ => True) (w := fun _ => id) h fun _ _ _ => by have := dominated_self q id; rwa [PMF.map_id] at this
  simp only [and_true] at this; exact this
theorem tsum_both (f : X × Y → ℝ≥0∞) : ∑' z, both p q z * f z = ∑' a, p a * ∑' b, q b * f (a, b) := by simp only [both, tsum_bind, tsum_map]
theorem tsum_fst (f : X → ℝ≥0∞) : ∑' z, both p q z * f z.1 = ∑' a, p a * f a := by simp only [tsum_both, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem le_snd {E : Set (X × Y)} {δ} (h : ∀ a, eventProbability q {b | (a, b) ∈ E} ≤ δ) : eventProbability (both p q) E ≤ δ := bind_le_on fun a _ => (event_map' ..).trans_le (h a)
theorem le_fst {E : Set (X × Y)} {δ} (h : ∀ b, eventProbability p {a | (a, b) ∈ E} ≤ δ) : eventProbability (both p q) E ≤ δ := by
  rw [show both p q = q.bind fun b => p.map (·, b) from PMF.bind_comm ..]
  exact bind_le_on fun a _ => (event_map' ..).trans_le (h a)
variable {kept : X × Y → Prop} {view : X × Y → V} {part : X × Y → P → Option Bytes} {Opens ε}
theorem shut_snd (h : ∀ a, Unguessable q (kept ⟨a, ·⟩) (view ⟨a, ·⟩) (part ⟨a, ·⟩) (Opens ⟨a, ·⟩) ε) : Unguessable (both p q) kept view part Opens ε :=
  ⟨fun _ _ => le_snd fun a => (h a).new .., fun _ _ ne => le_snd fun a => (h a).apart _ _ ne, fun _ _ => le_snd fun a => (h a).shut ..⟩
theorem shut_fst (h : ∀ b, Unguessable p (kept ⟨·, b⟩) (view ⟨·, b⟩) (part ⟨·, b⟩) (Opens ⟨·, b⟩) ε) : Unguessable (both p q) kept view part Opens ε :=
  ⟨fun _ _ => le_fst fun a => (h a).new .., fun _ _ ne => le_fst fun a => (h a).apart _ _ ne, fun _ _ => le_fst fun a => (h a).shut ..⟩
theorem law_pair (a : RandomizedOracleAlgorithm X) (b : RandomizedOracleAlgorithm Y) : lawOf (a.bind fun x => b.bind fun y => .done (x, y)) = both (lawOf a) (lawOf b) := by
  simp only [lawOf_then]; rfl
theorem mean_under {L : Type} {names : List L} {a : List Bytes → ℝ≥0∞} {c} (h : ∀ f : {n // n ∈ names} → Digest, a (names.attach.map fun n => digestBytes (f n)) ≤ c) : mean names a ≤ c := by
  rw [← mean_const' names c]; exact ENNReal.tsum_le_tsum fun f => mul_le_mul' le_rfl (h f)
theorem quiet_pair {a : RandomizedOracleAlgorithm X} {b : RandomizedOracleAlgorithm Y} (u : a.QueryBound 0) (v : b.QueryBound 0) : (a.bind fun x => b.bind fun y => .done (x, y)).QueryBound 0 :=
  Twin2.quiet_bind (fun _ => qb_done v _) _ u
theorem fresh_to {Ω W : Type} {law : PMF Ω} {value : Ω → V} {value' : Ω → W} {n replace} (fresh : FreshIn law value n replace) (f : V → W) {replace' : Bytes → W → W}
    (same : ∀ ω, value' ω = f (value ω)) (k : ∀ salt v, f (replace salt v) = replace' salt (f v)) : FreshIn law value' n replace' := funext same ▸ Iop.Proof.freshIn_map f k fresh
theorem part_salted {N α : Type} {play : Play N α} {c w} (e : play.sent[c]? = some w) (salted : w.2.1.rule.saltLength ≠ 0) (y) : play.part (c, y) = none := by
  simp only [Play.part, e]
  revert salted; cases h : w.2.1.rule <;> simp [LeafRule.saltLength, h]
theorem meanOf_salted {N α : Type} (g : α → ℝ≥0∞) (s : Strategy N α) : ∀ σ, (s.salted σ).meanOf g = s.meanOf g := by
  induction s <;> simp_all [Strategy.salted, Strategy.meanOf]
end
variable {T : ServiceTypes} {Safeguard Verdict Secrets Report ι : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights Safeguard Verdict}
  {honest : Honest protocol Secrets Tape Report} {R : ι → Rider (protocol honest.first).Name Secrets T.Randomness} {G has leak admits bounds sizes abort moves asks}
def widerLeak (leak : Secrets → VerifiableInference.Batch T.Mode → PMF (BatchLeak Report)) (x : Secrets) : VerifiableInference.Batch (T.Mode ⊕ ι) → PMF (BatchLeak Report)
  | ⟨.inl m, members⟩ => leak x ⟨m, members⟩ | ⟨.inr _, _⟩ => PMF.pure (([], []), [])
def widerAdmits (admits : T.Mode → List ClientRequest → Prop) : T.Mode ⊕ ι → List ClientRequest → Prop | .inl m => admits m | .inr _ => (· = [])
theorem law_reel (i) : lawOf ((wider honest R).seededTape (.inr i)) =
    both (both (both (both (both (lawOf (R i).draw) (lawOf (R i).tape)) (saltLaw (R i).trees (R i).leaves 32)) (saltLaw (R i).trees (R i).leaves 40)) (lawOf (drawList 3 32))) (saltLaw 2 2 40) := by
  simp only [wider, Rider.own, drawn_withSalts, law_pair]; rfl
variable (honest G has) in
abbrev pair (x s) (coins : ℕ → SetupCoins) (r) := let c := honest.committers honest.first x r; ((c.model.held s (coins 0), (coins 0).tosses), ((c.safeguard G has).held s (coins 1), (coins 1).tosses))
variable (G has) in
theorem held_two (x s coins r) : honest.held honest.first x s coins r = [(pair honest G has x s coins r).1.1, (pair honest G has x s coins r).2.1] :=
  congrArg (_ :: ·) (Iop.Proof.pelim_of_some has _ _)
section
variable (g : Given honest R G has leak admits bounds sizes abort moves asks) {i : ι} {x : Secrets} {s : List Bytes} {members : List (ClientRequest × Bool)} {coins : ℕ → SetupCoins} {r : T.Randomness} (t : Reel honest R (.inr i))
local notation "𝐛" => (Before.mk x s (VerifiableInference.Batch.mk (Sum.inr i) members) coins r : Before (types T ι) Secrets)
local notation "𝐇" => Rider.shared (R i) (pair honest G has x s coins r)
variable (G has) in
theorem attempts_eq : (wider honest R).attempts 𝐛 t = fun second => if second then ([], .done ((), true)) else ([0, 0], (R i).wide x r t.1.1 s t.1.2 (((𝐇).1.offline (𝐇).2).data 1)) := by
  have : (wider honest R).held (.inr i) x s coins r = _ := held_two G has x s coins r
  simp only [Honest.attempts, Honest.offline, this]
  simp only [Rider.shared, Honest.prover, wider, wideProver]
  cases (R i).front <;> rfl
variable (G has) in
theorem copies_eq : (wider honest R).copies 𝐛 t = [(pair honest G has x s coins r).1.1.copy 1, (pair honest G has x s coins r).2.1.copy 1] :=
  congrArg (List.map _) (held_two G has x s coins r)
include g
def tossesOf (i : ι) : ℕ := (g.shape i).once.choose_spec.choose_spec.choose
theorem counted (i : ι) : ∃ o, ∀ x d s point, ((R i).behind x d s point false).Counts o (tossesOf g i) := ⟨_, fun x d s p => ((g.shape i).once.choose_spec.choose_spec.choose_spec.2 x d s p).2⟩
theorem play_eq (τ) : let c := Rider.coinsAt τ; let h := (R i).held x t.1.1.1.1.1 s c; let one := h.play c.tosses; let τ' := τ.from (1 + tossesOf g i); let two := (R i).play x r t.1.1.1.1.1 s c 𝐇 τ' t.1.1.1.1.2
    ((wider honest R).play 𝐛 t τ).Alike ⟨(R i).joined one.moves ((R i).view x r t.1.1.1.1.1 s c 𝐇 τ' t.1.1.1.1.2) t.1.1.1.2 t.1.1.2 t.1.2, ((), one.result.2 && two.result.2),
      [Prod.map (R i).once id h.anchor, Prod.map (R i).later id (h.copy 1)] ++ one.sent.map (Prod.map (R i).once id) ++ two.sent.map (Prod.map (R i).later id)⟩ := by
  rw [Honest.play, Honest.attempt, attempts_eq G has, copies_eq G has]
  exact Rider.wide_play (g.shape i) (counted g i).choose_spec x r t.1.1 s t.1.2 τ (by simp only [Rider.shared]; cases (R i).front <;> rfl)
omit g in
theorem ready (run : (wider honest R).Runs 𝐛 (widerAdmits admits)) : members = [] ∧ honest.Starts x s ∧ Ready honest R G has i x s r 𝐇 :=
  have a : honest.Starts x s := ⟨run.1.imp And.left And.left, run.2.1⟩
  ⟨run.1.elim (fun h => List.map_eq_nil_iff.1 h.2) And.right, a, coins, a, run.2.2.1, run.2.2.2, rfl⟩
/-- The law of the wider moves. -/
def lawAt (i : ι) (s : List Bytes) (τ : Tosses) (shared : (Bytes × Bytes) × (ℕ → Bytes)) : PMF (List (Move (protocol honest.first).Name)) :=
  let h := g.rides i; let τ' := τ.from (1 + tossesOf g i); let at' := (h.places s τ').1
  (both (both (both (both (((h.offline s (Rider.coinsAt τ)).map (·.at (Rider.only at'))).bind fun one => (h.online s τ' (Rider.seen one at') shared).map (one, ·))
    (saltLaw (R i).trees (R i).leaves 32)) (saltLaw (R i).trees (R i).leaves 40)) (lawOf (drawList 3 32))) (saltLaw 2 2 40)).map fun z => (R i).joined z.1.1.1.1.1.moves z.1.1.1.1.2 z.1.1.1.2 z.1.1.2 z.1.2
theorem moves_law (run : (wider honest R).Runs 𝐛 (widerAdmits admits)) (τ) : Dominated (lawOf ((wider honest R).seededTape (.inr i))) (fun t => ((wider honest R).play 𝐛 t τ).result.2)
    (fun t => ((wider honest R).play 𝐛 t τ).moves) (lawAt g i s τ (Rider.seen ((𝐇).1.offline (𝐇).2) ((g.rides i).places s (τ.from (1 + tossesOf g i))).2)) := by
  obtain ⟨-, starts, ready⟩ := ready (G := G) (has := has) run
  rw [law_reel]
  refine dominated_on _ (dominated_more (dominated_more (dominated_more (dominated_more (dominated_both (kept' := fun d t => ((R i).play x r d s (Rider.coinsAt τ) 𝐇 (τ.from (1 + tossesOf g i)) t).result.2)
    (w := fun d => (R i).view x r d s (Rider.coinsAt τ) 𝐇 (τ.from (1 + tossesOf g i))) ((g.rides i).root x s (Rider.coinsAt τ) _ starts) fun d _ k => ?_) _) _) _) _) fun t _ k => ?_
  · have := ((g.rides i).batch x r d s _ _ (τ.from (1 + tossesOf g i)) ready k).1
    have e (one : Offline (protocol honest.first).Name) (p) : Rider.seen (one.at (Rider.only p)) p = Rider.seen one p := Prod.ext rfl (funext fun n => by
      simp only [Rider.seen, Offline.at, Rider.only, one_ne_zero, if_false]; split <;> rfl)
    rwa [e]
  · obtain ⟨a, b, -⟩ := play_eq (members := members) g t τ
    rw [b] at k
    exact ⟨Bool.and_eq_true_iff.1 k, a⟩
theorem leaves_wide (run : (wider honest R).Runs 𝐛 (widerAdmits admits)) (τ) : Unguessable (lawOf ((wider honest R).seededTape (.inr i))) (fun t => ((wider honest R).play 𝐛 t τ).result.2)
    (fun t => ((wider honest R).play 𝐛 t τ).moves) (fun t => ((wider honest R).play 𝐛 t τ).part) (fun t => ((wider honest R).play 𝐛 t τ).Opens) bounds.guess := by
  obtain ⟨-, -, ready⟩ := ready (G := G) (has := has) run
  obtain ⟨o, counts⟩ := counted g i
  have alike (t : Reel honest R (.inr i)) := play_eq (members := members) (x := x) (s := s) (coins := coins) (r := r) g t τ
  rw [law_reel]
  generalize saltLaw = L, lawOf (drawList 3 32) = Q
  obtain ⟨P, hP⟩ : ∃ P : Reel honest R (.inr i) → Play (protocol honest.first).Name (Unit × Bool), ∀ t, (wider honest R).play 𝐛 t τ = P t := ⟨_, fun _ => rfl⟩
  simp only [hP] at alike ⊢
  refine shut_fst fun ρ => shut_fst fun gh => shut_fst fun σ' => shut_fst fun σ => shut_snd fun d => ?_
  replace alike t := alike (((((d, t), σ), σ'), gh), ρ)
  by_cases k : (((R i).held x d s (Rider.coinsAt τ)).play (Rider.coinsAt τ).tosses).result.2
  swap
  · have no t (h : (P (((((d, t), σ), σ'), gh), ρ)).result.2) : False := k (Bool.and_eq_true_iff.1 ((congrArg (·.2) (alike t).2.1).symm.trans h)).1
    exact ⟨fun _ _ => event_none fun t _ h => no t h.1, fun _ _ _ => event_none fun t _ h => no t h.1, fun _ _ => event_none fun t _ h => no t h.1⟩
  refine unguessable_from ((g.rides i).batch x r d s _ _ (τ.from (1 + tossesOf g i)) ready k).2.1 (fun v => (R i).joined (((R i).held x d s (Rider.coinsAt τ)).play (Rider.coinsAt τ).tosses).moves v σ σ' gh) (fun z : ℕ × ℕ × ℕ => if z.1 < 2 + o then none else some (z.1 - (2 + o), z.2))
    (fun a b _ e e' => by split_ifs at e e'; cases e; obtain ⟨p, q⟩ := Prod.mk.inj (Option.some.inj e'); exact Prod.ext (by omega) q.symm) fun t _ kept =>
    ⟨(Bool.and_eq_true_iff.1 ((congrArg (·.2) (alike t).2.1).symm.trans kept)).2, (alike t).1, fun ⟨c, y⟩ => ?_⟩
  have len : (((R i).held x d s (Rider.coinsAt τ)).play (Rider.coinsAt τ).tosses).sent.length = o := by rw [Rider.held_play (g.shape i)]; exact ((counts ..).play ..).2.trans (Nat.zero_add _)
  have e := (alike t).leaves
  dsimp only at e ⊢
  rw [e.1, e.2]
  split_ifs with lt
  · refine ⟨?_, nofun⟩
    have a := ((g.shape i).words x d ((R i).pick s)).1.1; have b := ((g.shape i).words x d ((R i).pick s)).2.1
    match c with
    | 0 => exact part_salted (w := (_, _, _)) rfl (by exact a) y
    | 1 => exact part_salted (w := (_, _, _)) rfl (by exact b) y
    | c + 2 =>
      refine (part_at (c := c) (f := (R i).once) ?_ y).trans ((g.rides i).salted x d s (Rider.coinsAt τ) _)
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by rw [List.length_map, len]; omega), List.getElem?_map]
  · have at' {A : Type} (l l' : List A) (e : l.length = 2 + o) : (l ++ l')[c]? = l'[c - (2 + o)]? := by rw [List.getElem?_append_right (by omega), e]
    refine ⟨part_at (f := (R i).later) ((at' _ _ (by simp [len]; omega)).trans List.getElem?_map) y, ?_⟩
    rintro _ ⟨⟩ ⟨oracle, a, b⟩
    obtain ⟨names, places, marked, found, m, n, p⟩ := Iop.Proof.mem_opened.1 b
    exact ⟨Prod.map (R i).later id oracle, (at' _ _ (by simp [len]; omega)).trans (List.getElem?_map.trans (congrArg _ a)),
      Iop.Proof.mem_opened.2 ⟨_, places, marked, found, List.mem_append_right _ (List.mem_map_of_mem m), List.mem_map_of_mem n, p⟩⟩
theorem drops_wide (run : (wider honest R).Runs 𝐛 (widerAdmits admits)) : ∑' t, lawOf ((wider honest R).seededTape (.inr i)) t * ((wider honest R).attempt 𝐛 t).2.dropped ≤ 2 * abort := by
  obtain ⟨-, starts, ready⟩ := ready (G := G) (has := has) run
  let D d t (a : (Bytes × (ℕ → Bytes)) × Bool) := let o := (R i).order (a.1.1, a.1.2 1) (((𝐇).1.offline (𝐇).2).data 1); if a.2 then ((R i).attempts x r d t ((R i).pick s) o.1 o.2 false).2.dropped else 1
  have each t : ((wider honest R).attempt 𝐛 t).2.dropped = mean (List.range 1) fun v => ((R i).behind x t.1.1.1.1.1 ((R i).pick s) (v.headD []) false).meanOf (D t.1.1.1.1.1 t.1.1.1.1.2) := by
    rw [Honest.attempt, attempts_eq G has]
    simp only [Bool.false_eq_true, if_false, Strategy.dropped_eq, Rider.wide, Strategy.meanOf, Strategy.meanOf_andThen, Strategy.meanOf_rename, Rider.first, Rider.tries, Attempts.salted, meanOf_salted, D]
    refine congrArg _ (funext fun v => congrArg (Strategy.meanOf · _) (funext fun a => ?_))
    cases a.2 <;> simp [Strategy.meanOf_const]
  simp only [each]
  rw [law_reel]
  generalize saltLaw = L, lawOf (drawList 3 32) = Q
  let F (z : (R i).Drawn × (R i).Tape) := mean (List.range 1) fun v => ((R i).behind x z.1 ((R i).pick s) (v.headD []) false).meanOf (D z.1 z.2)
  show ∑' t : ((R i).Own × (ℕ → Bytes)) × Salts, _ * F t.1.1.1.1 ≤ _
  rw [tsum_fst fun t : (R i).Own × (ℕ → Bytes) => F t.1.1.1, tsum_fst fun t : (R i).Own => F t.1.1, tsum_fst fun t : _ × Salts => F t.1, tsum_fst F, tsum_both F]
  simp only [F, mean_tsum, Strategy.meanOf_tsum]
  refine mean_under fun f => ?_
  have drop := (g.rides i).drops x s (f ⟨0, by simp⟩) starts
  refine le_trans (ENNReal.tsum_le_tsum fun d => mul_le_mul_right (Strategy.meanOf_plays (g' := fun a => (if a.2 then 0 else 1) + abort) [((R i).held x d s ⟨default, f ⟨0, by simp⟩, default⟩).anchor] _ [] [] fun τ => ?_) _) ?_
  · have e := congrArg (·.result) (Rider.held_play (g.shape i) x d s ⟨default, f ⟨0, by simp⟩, τ⟩)
    erw [← e]
    simp only [D]
    split
    · next k =>
      have := ((g.rides i).batch x r d s ⟨default, f ⟨0, by simp⟩, τ⟩ _ τ ready k).2.2
      simp only [Rider.attempt, Rider.held_data (g.shape i)] at this
      rwa [zero_add]
    · simp [PMF.tsum_coe]
  · simp only [Strategy.meanOf_add, Strategy.meanOf_const, ← Strategy.dropped_eq, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, two_mul]
    exact add_le_add drop le_rfl
end
variable (g : Given honest R G has leak admits bounds sizes abort moves asks)
def widerHides : (wider honest R).Hides (widerLeak leak) (widerAdmits admits) (widerBounds bounds abort) where
  offline := g.hides.offline
  places | .inl m => g.hides.places m | .inr i => fun s τ _ => ((g.rides i).places s (τ.from (1 + tossesOf g i))).2
  online | .inl m => g.hides.online m | .inr i => fun s τ _ data tables => (lawAt g i s τ ((R i).shared ((data.getD 0 default, tables.getD 0 default), (data.getD 1 default, tables.getD 1 default)))).map (zeros, [0, 0], ·, ())
  abort s := g.hides.abort s + 2 * abort
  commitments := g.hides.commitments
  batch
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => g.hides.batch ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
  | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, τ, run => by
    obtain rfl := (ready (G := G) (has := has) run).1
    have := Iop.Proof.dominated_map (fun m => ((1, (zeros, [0, 0], m, ()), ([], []), []) : ℕ × Shared (oneSlot (protocol honest.first)) × BatchLeak Report)) (moves_law g run τ) (fun _ => id)
      (view' := ((wider honest R).view ⟨x, s, ⟨.inr i, []⟩, coins, r⟩ · τ)) fun t => rfl
    refine cast (congrArg _ ?_) this
    have one : (PMF.uniformOfFintype (Fin ((protocol honest.first).model.copies - 1 + 1))).map (·.val + 1) = PMF.pure 1 :=
      (congrArg (PMF.map · _) (funext fun j => by have := j.2; have := g.one.1; show _ = 1; omega)).trans (PMF.map_const _ 1)
    have two : (wider honest R).held (.inr i) x s coins r = _ := held_two G has x s coins r
    erw [one]
    simp only [bind, pure, PMF.pure_bind, widerLeak, PMF.bind_map, Honest.offline, two, Function.comp_def]
    refine congrArg (fun v => PMF.map _ (lawAt g i s τ v)) ?_
    simp only [Rider.shared]; cases (R i).front <;> rfl
  few | .inl m => g.hides.few m | .inr i => fun _ _ _ => (g.rides i).few ..
  masks
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => g.hides.masks ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
  | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, τ, run => by
    obtain rfl := (ready (G := G) (has := has) run).1
    exact fun _ _ _ _ => ⟨nofun, fun _ _ _ => rfl⟩
  rare := by rw [mean_add', mean_const']; exact add_le_add g.hides.rare le_rfl
  abortOffline x s c k := (g.hides.abortOffline x s c k).trans le_self_add
  abortOnline
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run => (g.hides.abortOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ run).trans le_self_add
  | ⟨_, _, ⟨.inr _, _⟩, _, _⟩, run => (drops_wide g run).trans le_add_self
  leavesOffline := g.hides.leavesOffline
  leavesOnline
  | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, τ, run => g.hides.leavesOnline ⟨x, s, ⟨m, members⟩, coins, r⟩ τ run
  | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, τ, run => by
    obtain rfl := (ready (G := G) (has := has) run).1
    exact Iop.Proof.unguessable_of (fun m => ((1, (zeros, [0, 0], m, ()), ([], []), []) : ℕ × Shared (oneSlot (protocol honest.first)) × BatchLeak Report)) (leaves_wide g run τ) (fun _ => id) (fun _ => rfl) (fun _ => rfl) fun _ _ _ => id
include g in
theorem quiet_own (i) : (R i).own.QueryBound 0 := withSalts_noQuery (withSalts_noQuery (quiet_pair (g.shape i).draws.1 (g.shape i).draws.2) ..) ..
include g in
theorem fresh_reel (i x r length replace) (kind : Protocol.Prover.Resalts length replace) : FreshIn (lawOf ((wider honest R).seededTape (.inr i))) (fun t => (wideProver honest R i x r t, fun n : ℕ => n))
    length fun salt both => (replace salt both.1, both.2) := by
  cases kind with
  | seat slot low _ put mem =>
    obtain rfl : slot = 0 := Nat.lt_one_iff.1 low
    refine freshIn_withSalts fun z => .inl ?_
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [refine ⟨0, by omega, 0, by omega, 0, by omega, rfl, ?_⟩; refine ⟨0, by omega, 0, by omega, 1, by omega, rfl, ?_⟩;
      refine ⟨1, by omega, 0, by omega, 0, by omega, rfl, ?_⟩; refine ⟨1, by omega, 0, by omega, 1, by omega, rfl, ?_⟩] <;>
    · refine fun ρ salt => Prod.ext (congrArg (Protocol.Prover.mk _ _ · _) (funext fun n => ?_)) rfl
      by_cases e : n = 0 <;> simp [e, wider, wideProver, blankSeat]
  | proof oracle place =>
    erw [drawn_withSalts, law_pair]
    refine Rider.fresh_fst fun ρ => Rider.fresh_fst fun gh => ?_
    exact fresh_to (Rider.wide_fresh (g.shape i) x r gh oracle place) (fun v => ((⟨1, zeros, blankSeat ρ, fun s a b second => if second then ([], .done ((), true)) else ([0, 0], v s ((R i).shared (a, b)))⟩ : (oneSlot (protocol honest.first)).Prover), fun n : ℕ => n)) (fun _ => rfl)
      (fun salt v => Prod.ext (congrArg (Protocol.Prover.mk _ _ _) (funext fun s => funext fun a => funext fun b => funext fun second => by cases second <;> simp [Attempts.withSalt])) rfl)
include g in
theorem widerForm : (wider honest R).Form (widerAdmits admits) (widerSizes sizes moves asks) :=
  have more {α : Type} {N : Type} [DecidableEq N] {a : Attempts N α} {o} (h : a.Small o sizes) : a.Small o (widerSizes sizes moves asks) :=
    ⟨h.1, h.2.1, fun τ => ⟨(h.2.2 τ).1.trans (Nat.le_add_right ..), (h.2.2 τ).2.1.trans (Nat.le_add_right ..), (h.2.2 τ).2.2.trans (Nat.le_add_right ..)⟩⟩
  { draws := ⟨g.form.draws.1, fun
      | .inl m => g.form.draws.2 m
      | .inr i => withSalts_noQuery (quiet_pair (quiet_own g i) (Twin2.drawList_quiet ..)) ..⟩
    oneRelease := fun | .inl m => g.form.oneRelease m | .inr _ => fun _ _ => rfl
    slots := fun | .inl m => g.form.slots m | .inr _ => ⟨Nat.one_pos, (g.form.slots honest.first).1.trans_le (g.form.slots _).2⟩
    offline := fun x s c k r m => ⟨(g.form.offline x s c k r m).1, fun h e => ((g.form.offline x s c k r m).2 h e).imp_left more⟩
    online := fun
      | ⟨x, s, ⟨.inl m, members⟩, coins, r⟩, run, t, e => (g.form.online ⟨x, s, ⟨m, members⟩, coins, r⟩ run t e).imp more fun h a b => qb_mono _ (h a b) (Nat.le_add_right ..)
      | ⟨x, s, ⟨.inr i, members⟩, coins, r⟩, run, t, _ => by
        obtain ⟨_, _, _, -, one⟩ := (g.shape i).once; obtain ⟨_, -, two⟩ := (g.shape i).batch
        refine ⟨⟨rfl, ?_, fun τ => ?_⟩, fun _ _ => ?_⟩
        · rw [attempts_eq G has, copies_eq G has]; exact Rider.wide_regular (g.shape i) ..
        · obtain ⟨a, -, b⟩ := play_eq (members := members) (x := x) (s := s) (coins := coins) (r := r) g t τ
          replace a := congrArg List.length a; replace b := congrArg List.length b
          simp only [Rider.held_play (g.shape i), Rider.joined, bareOracles, List.length_map, List.length_append, List.length_cons, List.length_nil, List.tail_cons, Rider.view] at a b
          have c := (one x t.1.1.1.1.1 ((R i).pick s) (digestBytes (Rider.coinsAt τ).point)).1.short (Rider.coinsAt τ).tosses [((R i).held x t.1.1.1.1.1 s (Rider.coinsAt τ)).anchor]
          have d : let p := (R i).play x r t.1.1.1.1.1 s (Rider.coinsAt τ) ((R i).shared (pair honest G has x s coins r)) (τ.from (1 + tossesOf g i)) t.1.1.1.1.2; p.moves.length ≤ moves ∧ p.sent.length ≤ moves := (two ..).2.short ..
          refine ⟨a.trans_le ?_, (KL.states_le _ _).trans ((congrArg (2 * ·) a).trans_le ?_), b.trans_le ?_⟩ <;> simp only [widerSizes] at * <;> omega
        · rw [attempts_eq G has]
          refine FewAlg.queryBound (Q := Any) (step (m := DeterministicOracleAlgorithm) (a := 4 * asks + 12) (P := Any) (step (few_chain ..) (fun _ _ => step (Rider.wide_asks (g.shape i) ..) (fun _ _ => done trivial) (by omega)) (by omega))
            (fun _ _ => ?_) (Nat.le_add_left ..))
          rw [if_neg fun c => Bool.false_ne_true c.1]; exact done trivial
    saltsOffline := fun x s coins j replace kind => fresh_to (g.salts x s coins j replace kind) (fun v => (v.1, fun m : T.Mode ⊕ ι => match m with
      | .inl m => v.2.1 m
      | .inr i => fun t _ => wideProver honest (fun i => { R i with attempts := fun _ _ => v.2.2 i }) i x (lawOf honest.sample).support_nonempty.choose t))
      (fun r => Prod.ext rfl (funext fun | .inl _ => rfl | .inr _ => rfl)) fun _ _ => rfl
    saltsOnline := fun
      | .inl m => g.form.saltsOnline m
      | .inr i => fun x r _ => fresh_reel g i x r }
end FlashProve.Compiler.Ride
