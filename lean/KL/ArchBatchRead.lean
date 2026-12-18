-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ArchBatchRead.lean: an argument of KL/ArchNotion that is asked for some of another's requests, and shows an image of its proofs. All properties carry over at the same errors. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.ArchNotion
import KL.KeyedCore
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Architecture
open Preprocessing.Proof (bind_assoc pure_bind withTrace_map queryBound_map Pr_map PrCoins_map prob_map)
variable {lam blocks : ℕ} {Key X X' P' Told : Type} {Data : Part blocks → Type} (A : Argument lam Key Data X)
/-- The same keys and commitments, with other steps 6 and 7. -/
abbrev Argument.proving (prove : A.ProverKey → A.State → X' → OracleAlgorithm lam (Option P' × A.State)) (verify : A.VerifierKey → (Part blocks → A.Commitment) → X' → P' → OracleAlgorithm lam Bool) : Argument lam Key Data X' :=
  { A with Proof := P', prove, verify }
namespace Reading
variable {A} {prove : A.ProverKey → A.State → X' → OracleAlgorithm lam (Option P' × A.State)} {verify : A.VerifierKey → (Part blocks → A.Commitment) → X' → P' → OracleAlgorithm lam Bool}
theorem withKeys_eq {α} (rest : A.Keys → Trace lam → OracleAlgorithm lam α) : (A.proving prove verify).withKeys rest = A.withKeys rest :=
  congrArg (OracleAlgorithm.bind _) (funext fun | (none, _) => rfl | (some _, _) => rfl)
theorem commitAll_eq (ck data) : (A.proving prove verify).commitAll ck data = A.commitAll ck data :=
  congrArg (OracleAlgorithm.bind _) (funext fun _ => congrArg (OracleAlgorithm.bind _) (funext fun _ => congrArg (fun x => OracleAlgorithm.pure (x, _)) (funext fun | none => rfl | some _ => rfl)))
theorem cheats {E : Extractor A} {Answer Answer' : Type} {judge Wrong judge' Wrong' ε} (g : Answer' → Answer) (same : ∀ keys cm x, judge' keys cm x = judge keys cm (g x))
    (wrong : ∀ found x, Wrong' found x → Wrong found (g x)) (h : CheatsAtMost A E judge Wrong ε) : CheatsAtMost (A.proving prove verify) E judge' Wrong' ε := by
  intro tC tP St committer prover hC hP
  refine le_trans ?_ (h tC tP St committer (fun st => (prover st).bind fun x => .pure (g x)) hC fun st => queryBound_map _ _ _ (hP st))
  rw [withKeys_eq]
  refine MeasureTheory.lintegral_mono fun f => ?_
  simp only [PrCoins, Argument.withKeys, run_bind, prob_bind]
  refine expect_mono _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (.some keys, first) => ?_
  simp only [bind_eq, pure_eq, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind, same]
  refine expect_mono _ fun c => expect_mono _ fun x => expect_mono _ fun yes => ?_
  simp only [prob_pure]; split_ifs with u v
  exacts [le_rfl, absurd (by obtain ⟨_, ⟨⟩, p, q⟩ := u; exact ⟨_, rfl, p, wrong _ _ q⟩) v, zero_le, le_rfl]
variable (up : X' → X) (back : X → Option X') (down : A.Proof → P')
def watcher : AdvVerifier lam (Key × X') (Option P') → AdvVerifier lam (Key × X) (Option A.Proof)
  | .halt => .halt
  | .query q k => .query q fun r => watcher (k r)
  | .sample m k => .sample m fun r => watcher (k r)
  | .request k => .request fun x π => match back x.2 with
    | none => .halt
    | some x' => watcher (k (x.1, x') (π.map down))
def seen (v : A.View) : (A.proving prove verify).View := ⟨v.ivk, v.sessions.filterMap fun s => (back s.1.2).map fun x' => ((s.1.1, x'), s.2.map down), v.trace, v.coins⟩
def asker (Z : (A.proving prove verify).Environment) : A.Environment := fun v => (Z (seen back down v)).map (Prod.map id up)
def simulator (S : Simulator A Told) : Simulator (A.proving prove verify) Told :=
  { S with prove := fun st x told => (S.prove st (x.1, up x.2) told).map fun out => (out.1.map down, out.2) }
variable {up back down} (inverse : ∀ x, back (up x) = some x)
theorem watcher_bound (V : AdvVerifier lam (Key × X') (Option P')) : ∀ t, V.QueryBound t → (watcher back down V).QueryBound t := by
  induction V with
  | halt => exact fun _ _ => by cases ‹ℕ› <;> trivial
  | query q k ih => exact fun | 0, h => h | t + 1, h => fun r => ih r t (h r)
  | sample n k ih => intro t h; cases t <;> exact fun r => ih r _ (h r)
  | request k ih =>
    intro t h
    have h : ∀ x π, (k x π).QueryBound t := by cases t <;> exact h
    rw [watcher, AdvVerifier.QueryBound]; intro x π
    split; exacts [by cases t <;> trivial, ih _ _ _ (h ..)]
include inverse
theorem seen_more (v : A.View) (x : Key × X') (π) : seen (prove := prove) (verify := verify) back down { v with sessions := v.sessions ++ [((x.1, up x.2), π)] } =
    { seen (prove := prove) (verify := verify) back down v with sessions := (seen (prove := prove) (verify := verify) back down v).sessions ++ [(x, π.map down)] } := by simp [seen, inverse]
variable (Z : (A.proving prove verify).Environment)
theorem realLoop_eq (proves : ∀ pk st x, prove pk st x = (A.prove pk st (up x)).bind fun out => .pure (out.1.map down, out.2)) (V : AdvVerifier lam (Key × X') (Option P')) : ∀ (v : A.View) st,
    realLoop (A.proving prove verify) Z V (seen back down v) st = (realLoop A (asker up back down Z) (watcher back down V) v st).bind fun w => .pure (seen back down w) := by
  induction V with
  | halt => exact fun _ _ => rfl
  | query q k ih => exact fun v st => congrArg (OracleAlgorithm.query q) (funext fun r => ih r { v with trace := v.trace ++ [(q, r)] } st)
  | sample m k ih => exact fun v st => congrArg (OracleAlgorithm.sample m) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)
  | request k ih =>
    intro v st
    rw [watcher, realLoop, realLoop, asker]
    cases Z (seen back down v) with
    | none => rfl
    | some x =>
      refine (congrArg (OracleAlgorithm.bind · _) (proves ..)).trans ((bind_assoc ..).trans (Eq.trans ?_ (bind_assoc ..).symm))
      refine congrArg _ (funext fun out => ?_)
      simp only [Prod.map_snd, inverse, pure_bind, Prod.map_fst, id]
      rw [← seen_more inverse]; exact ih ..
theorem idealLoop_eq (S : Simulator A Told) (shown shown') (same : ∀ x, shown' x = shown (x.1, up x.2)) (V : AdvVerifier lam (Key × X') (Option P')) : ∀ (v : A.View) st,
    idealLoop (A.proving prove verify) (simulator up down S) shown' Z V (seen back down v) st = (idealLoop A S shown (asker up back down Z) (watcher back down V) v st).map (seen back down) := by
  induction V with
  | halt => exact fun _ _ => (PMF.pure_map ..).symm
  | query q k ih => exact fun v st => Eq.trans (congrArg (PMF.bind _) (funext fun out => ih out.1 { v with trace := v.trace ++ [(q, out.1)] } out.2)) (PMF.map_bind ..).symm
  | sample m k ih => exact fun v st => Eq.trans (congrArg (PMF.bind _) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st)) (PMF.map_bind ..).symm
  | request k ih =>
    intro v st
    rw [watcher, idealLoop, idealLoop, asker]
    cases Z (seen back down v) with
    | none => exact (PMF.pure_map ..).symm
    | some x =>
      refine (PMF.bind_map ..).trans (Eq.trans ?_ (PMF.map_bind ..).symm)
      rw [same]
      refine congrArg _ (funext fun out => ?_)
      simp only [Prod.map_snd, inverse, Prod.map_fst, id, Function.comp]
      rw [← seen_more inverse]; exact ih ..
omit inverse in
theorem asked (f) (V : AdvVerifier lam (Key × X) (Option A.Proof)) : ∀ (v : A.View) st, (∀ s ∈ v.sessions, ∃ x, s.1.2 = up x) → ∀ w ∈ ((realLoop A (asker up back down Z) V v st).run f).support, ∀ s ∈ w.sessions, ∃ x, s.1.2 = up x := by
  induction V with
  | halt => intro v st k w m; cases (PMF.mem_support_pure_iff ..).1 m; exact k
  | query q next ih => exact fun v st k w m => ih _ _ st (by exact k) w m
  | sample n next ih => intro v st k w m; obtain ⟨r, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih _ _ st (by exact k) w m
  | request next ih =>
    intro v st k w m
    rw [realLoop] at m
    split at m
    · cases (PMF.mem_support_pure_iff ..).1 m; exact k
    · rename_i x hx
      rw [run_bind] at m; obtain ⟨out, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx
      exact ih _ _ _ _ (fun s h => (List.mem_append.1 h).elim (k s) fun h => ⟨y.2, by cases List.mem_singleton.1 h; rfl⟩) w m
omit Z
/-- **All properties**, if steps 6 and 7, relation and budget are those of A at the asked requests. -/
theorem isArgument {R : Relation Key Data X Told} {R' : Relation Key Data X' Told} {budget budget' E S α β ε ζ}
    (proves : ∀ pk st x, prove pk st x = (A.prove pk st (up x)).bind fun out => .pure (out.1.map down, out.2))
    (passes : ∀ f vk cm x π, Passes f (A.verify vk cm (up x) π) → Passes f (verify vk cm x (down π))) (lift : X' → P' → A.Proof) (lifts : ∀ vk cm x π, verify vk cm x π = A.verify vk cm (up x) (lift x π))
    (holds : ∀ key data x, R'.holds key data x ↔ R.holds key data (up x)) (takes : ∀ key x, R'.takes key x → R.takes key (up x)) (shown : ∀ key data x, R'.shown key data x = R.shown key data (up x))
    (same : ∀ served x, budget (served.map (Prod.map id up)) (x.1, up x.2) ↔ budget' served x) (secure : IsArgument R A budget E S α β ε ζ) :
    IsArgument R' (A.proving prove verify) budget' E (simulator up down S) α β ε ζ := by
  have fair {data Z} (k : Fair R' (A.proving prove verify) data Z) : Fair R A data (asker up back down Z) := fun v x e => by
    obtain ⟨y, a, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨(holds ..).1 (k _ y a).1, takes _ _ (k _ y a).2⟩
  have real data V Z : realExp (A.proving prove verify) data V Z = (realExp A data (watcher back down <| V ·) (asker up back down Z)).bind fun o => .pure (o.map (seen back down)) := by
    unfold realExp; rw [withKeys_eq, Argument.withKeys, Argument.withKeys, bind_assoc]
    refine congrArg _ (funext fun | (none, _) => rfl | (.some keys, _) => ?_)
    simp only [commitAll_eq, bind_assoc, pure_bind, Option.map_some]
    exact congrArg _ (funext fun made => (congrArg (OracleAlgorithm.bind · _) (realLoop_eq inverse Z proves _ ⟨_, [], [], []⟩ _)).trans (bind_assoc ..))
  have ideal data V Z : idealExp R' (A.proving prove verify) (simulator up down S) data V Z = (idealExp R A S data (watcher back down <| V ·) (asker up back down Z)).map (Option.map (seen back down)) := by
    refine Eq.trans ?_ (PMF.map_bind ..).symm
    refine congrArg (PMF.bind S.start) (funext fun o => ?_)
    obtain _ | ⟨start, st⟩ := o; · exact Eq.symm (PMF.pure_map ..)
    exact (congrArg (PMF.map some) (idealLoop_eq inverse Z S _ _ (fun _ => shown ..) _ ⟨start, [], [], []⟩ st)).trans ((PMF.map_comp ..).trans (PMF.map_comp some _ (Option.map (seen back down))).symm)
  refine ⟨secure.keys, ⟨fun data => ?_, fun data V Z k f => ?_⟩, ⟨fun part => cheats id (fun _ _ _ => rfl) (fun _ _ => id) (secure.binding.member part), fun part => cheats id (fun _ _ _ => rfl) (fun _ _ => id) (secure.binding.one part)⟩,
    cheats (fun x => (x.1, x.2.1, up x.2.2.1, lift x.2.2.1 x.2.2.2)) (fun _ _ _ => by simp only [Argument.accepts, lifts]) (fun _ _ bad ⟨d, a, b⟩ => bad ⟨d, a, (holds ..).2 b⟩) secure.soundness, fun data t V Z k bound => ?_⟩
  · have e : openExp (A.proving prove verify) data = openExp A data := by unfold openExp; rw [withKeys_eq]; simp only [commitAll_eq]
    exact e ▸ secure.completeness.opens data
  · refine le_trans ?_ (secure.completeness.serves data (watcher back down <| V ·) _ (fair k) f)
    rw [real, PrCoins_map]
    refine PMF.toOuterMeasure_mono _ ?_
    rintro (_ | w) ⟨⟨v, ⟨⟩, bad⟩, m⟩
    refine ⟨w, rfl, fun ok => bad ⟨ok.1, fun earlier session h => ?_⟩⟩
    have all : ∀ s ∈ w.sessions, ∃ x, s.1.2 = up x := by
      simp only [realExp, Argument.withKeys, run_bind, PMF.mem_support_bind_iff] at m
      obtain ⟨⟨_ | keys, _⟩, -, m⟩ := m; · cases (PMF.mem_support_pure_iff ..).1 m
      simp only [run_bind, PMF.mem_support_bind_iff] at m
      obtain ⟨_, ⟨_, -, m⟩, e⟩ := m; cases (PMF.mem_support_pure_iff ..).1 e
      exact asked Z f _ _ _ (fun _ h => (List.not_mem_nil h).elim) _ m
    obtain ⟨ivk, ss, tr, cs⟩ := w
    obtain ⟨l, rfl⟩ : ∃ l : List ((Key × X') × Option A.Proof), ss = l.map fun s => ((s.1.1, up s.1.2), s.2) := by
      clear ok h m bad; dsimp only at all
      induction ss with
      | nil => exact ⟨[], rfl⟩
      | cons s ss ih =>
        obtain ⟨l, rfl⟩ := ih fun s h => all s (.tail _ h); obtain ⟨x, e⟩ := all s (.head _)
        exact ⟨((s.1.1, x), s.2) :: l, by rw [List.map_cons, ← e]⟩
    simp only [seen, List.filterMap_map, Function.comp_def, inverse, Option.map_some, List.filterMap_eq_map'] at h
    obtain ⟨l', pre, e⟩ := List.prefix_map_iff.1 h
    obtain ⟨a, b, rfl, rfl, e'⟩ := List.map_eq_append_iff.1 e.symm
    obtain ⟨s, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e'
    have k := ok.2 (a.map _) _ (List.map_append ▸ pre.map fun s : (Key × X') × Option A.Proof => ((s.1.1, up s.1.2), s.2))
    have u : served (a.map fun s : (Key × X') × Option A.Proof => ((s.1.1, up s.1.2), s.2)) = (served (a.map fun s => ((s.1.1, s.1.2), s.2.map down))).map (Prod.map id up) := by
      simp [served, List.filter_map, Function.comp_def]
    rw [u, same _ s.1] at k
    split_ifs at k ⊢
    · obtain ⟨p, m, k⟩ := k; exact ⟨down p, congrArg (Option.map down) m, passes _ _ _ _ _ k⟩
    · exact congrArg (Option.map down) k
  · obtain ⟨near, once⟩ := secure.zeroKnowledge data t (watcher back down <| V ·) _ (fair k) fun _ => watcher_bound _ _ (bound _)
    rw [real, ideal]
    refine ⟨le_trans (iSup_le fun T => le_iSup_of_le (Option.map (seen back down) ⁻¹' T) (le_of_eq ?_)) near, le_antisymm (le_trans ((prob_map ..).trans_le (prob_mono _ ?_)) once.le) zero_le⟩
    · simp only [Pr_map, prob_map]
    · rintro (_ | w) ⟨v, ⟨⟩, bad⟩
      exact ⟨w, rfl, bad⟩
end Reading
end CommitAndProve.Architecture
