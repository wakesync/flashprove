-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/KeyedGCountCore.lean: an argument of KL/KeyedNotion stays one, at the same errors, when the provider counts (KL/KeyedGCount). Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.KeyedGCount
noncomputable section
set_option autoImplicit false
open scoped ENNReal Classical
namespace CommitAndProve.Preprocessing
variable {lam : ℕ} {Key Model Safeguards Request Shown : Type}
variable {R : Relation Key Model Safeguards Request Shown} {A : Argument lam Key Model Safeguards Request} {budget : Budget Key Request}
namespace Proof.Counting
section
variable {X Pf : Type}
theorem proved_more (l : List (X × Option Pf)) (x : X) : (∀ π, proved (l ++ [(x, some π)]) = proved l ++ [(x, π)]) ∧ proved (l ++ [(x, none)]) = proved l := by simp [proved]
/-- A session has a proof just if the budget allows it after the earlier proofs. -/
def InTurn (allows : List X → X → Prop) (l : List (X × Option Pf)) : Prop := ∀ earlier s, earlier ++ [s] <+: l → (s.2.isSome ↔ allows ((proved earlier).map (·.1)) s.1)
theorem prefix_more {α : Type} {a l : List α} {s y : α} (h : a ++ [s] <+: l ++ [y]) : a ++ [s] <+: l ∨ a = l ∧ s = y :=
  (List.prefix_concat_iff.1 h).elim (fun e => .inr (by simpa using e)) .inl
theorem InTurn.more {allows : List X → X → Prop} {l : List (X × Option Pf)} (k : InTurn allows l) {s : X × Option Pf} (now : s.2.isSome ↔ allows ((proved l).map (·.1)) s.1) : InTurn allows (l ++ [s]) := fun a y h =>
  (prefix_more h).elim (k a y) fun e => e.1 ▸ e.2 ▸ now
end
variable (A budget) in
abbrev Seen : Type := View lam ((A.counting budget).Keys × (A.counting budget).Published) (Key × Request) (Option A.Proof)
def more (u : Seen A budget) (x : Key × Request) (π : Option A.Proof) : Seen A budget := { u with sessions := u.sessions ++ [(x, π)] }
def served (u : Seen A budget) : List (Key × Request) := (proved u.sessions).map (·.1)
variable (Z : (A.counting budget).Environment)
/-- The watcher carries its view, and plays the declined turns by itself. -/
def down : AdvVerifier lam (Key × Request) (Option A.Proof) → Seen A budget → AdvVerifier lam (Key × Request) A.Proof
  | .halt, _ => .halt
  | .query q k, u => .query q fun r => down (k r) { u with trace := u.trace ++ [(q, r)] }
  | .sample m k, u => .sample m fun r => down (k r) { u with coins := u.coins ++ [r.val] }
  | .request k, u => match Z u with
    | none => .halt
    | some x => if budget (served u) x then .request fun _ π => down (k x (some π)) (more u x (some π)) else down (k x none) (more u x none)
/-- Its view, rebuilt by running it again. -/
def replay : AdvVerifier lam (Key × Request) (Option A.Proof) → Seen A budget → List ((Key × Request) × A.Proof) → Trace lam → List ℕ → Seen A budget
  | .halt, u, _, _, _ => u
  | .query _ _, u, _, [], _ => u
  | .query q k, u, ss, e :: tr, cs => replay (k e.2) { u with trace := u.trace ++ [(q, e.2)] } ss tr cs
  | .sample _ _, u, _, _, [] => u
  | .sample _ k, u, ss, tr, c :: cs => replay (k (Fin.ofNat _ c)) { u with coins := u.coins ++ [c] } ss tr cs
  | .request k, u, ss, tr, cs => match Z u with
    | none => u
    | some x => if budget (served u) x then match ss with
        | [] => u
        | s :: ss => replay (k x (some s.2)) (more u x (some s.2)) ss tr cs
      else replay (k x none) (more u x none) ss tr cs
theorem down_bound (V : AdvVerifier lam (Key × Request) (Option A.Proof)) : ∀ t u, V.QueryBound t → (down Z V u).QueryBound t := by
  induction V with
  | halt => exact fun _ _ _ => trivial
  | query q k ih => exact fun | 0, _, h => h | t + 1, _, h => fun r => ih r t _ (h r)
  | sample n k ih => intro t u h; cases t <;> exact fun r => ih r _ _ (h r)
  | request k ih =>
    intro t u h
    have h : ∀ x π, (k x π).QueryBound t := by cases t <;> exact h
    rw [down]; split
    · cases t <;> trivial
    split
    · cases t <;> exact fun _ _ => ih _ _ _ _ (h ..)
    · exact ih _ _ _ _ (h ..)
def up (start : A.Keys × A.Published) : (A.counting budget).Keys × (A.counting budget).Published := (start.1.withNames, start.2)
def asker (back : A.View → Seen A budget) : A.Environment := fun v => (Z (back v)).filter (budget (v.sessions.map (·.1)) ·)
structure Fits (v : A.View) (u : Seen A budget) : Prop where
  ivk : u.ivk = up v.ivk
  trace : u.trace = v.trace
  sessions : proved u.sessions = v.sessions
  turns : InTurn budget u.sessions
theorem loop_eq (S : Simulator A Shown) (shown) (back : A.View → Seen A budget) (V : AdvVerifier lam (Key × Request) (Option A.Proof)) : ∀ (u : Seen A budget) (v : A.View) s, Fits v u →
    (∀ ss tr cs, back ⟨v.ivk, v.sessions ++ ss, v.trace ++ tr, v.coins ++ cs⟩ = replay Z V u ss tr cs) → let run := idealLoop A S shown (asker Z back) (down Z V u) v s
    idealLoop (A.counting budget) (S.counting budget) shown Z V u (served u, s) = run.map back ∧ ∀ w ∈ run.support, Fits w (back w) := by
  have stop {u : Seen A budget} {v : A.View} (fits : Fits v u) (e : back v = u) : PMF.pure u = (PMF.pure v).map back ∧ ∀ w ∈ (PMF.pure v).support, Fits w (back w) :=
    ⟨by rw [PMF.pure_map, e], fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; rwa [e]⟩
  have both {γ} (p : PMF γ) {f : γ → PMF (Seen A budget)} {g : γ → PMF A.View} (h : ∀ a, f a = (g a).map back ∧ ∀ w ∈ (g a).support, Fits w (back w)) : p.bind f = (p.bind g).map back ∧ ∀ w ∈ (p.bind g).support, Fits w (back w) :=
    ⟨by rw [PMF.map_bind]; exact congrArg _ (funext fun a => (h a).1), fun w m => let ⟨a, _, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a).2 w y⟩
  induction V with
  | halt => exact fun u v s fits e => stop fits (by simpa [replay] using e [] [] [])
  | query q k ih =>
    intro u v s fits e
    have k := both (S.answer s q) fun o => ih o.1 { u with trace := u.trace ++ [(q, o.1)] } { v with trace := v.trace ++ [(q, o.1)] } o.2 ⟨fits.1, congrArg (· ++ _) fits.2, fits.3, fits.4⟩
      fun ss tr cs => by simpa [replay] using e ss ((q, o.1) :: tr) cs
    exact ⟨(PMF.bind_map ..).trans k.1, k.2⟩
  | sample m k ih =>
    intro u v s fits e
    exact both _ fun r => ih r { u with coins := u.coins ++ [r.val] } { v with coins := v.coins ++ [r.val] } s ⟨fits.1, fits.2, fits.3, fits.4⟩
      fun ss tr cs => by simpa [replay] using e ss tr (r.val :: cs)
  | request k ih =>
    intro u v s fits e
    have now := e [] [] []
    simp only [List.append_nil, replay] at now
    have left : idealLoop (A.counting budget) (S.counting budget) shown Z (.request k) u (served u, s) = match Z u with
      | none => PMF.pure u
      | some x => ((S.counting budget).prove (served u, s) x (shown x)).bind fun out => idealLoop (A.counting budget) (S.counting budget) shown Z (k x out.1) (more u x out.1) out.2 := by
      erw [idealLoop]; cases Z u <;> rfl
    erw [left]; rw [down]
    cases chosen : Z u with
    | none => rw [chosen] at now; exact stop fits now
    | some x =>
      rw [chosen] at now
      by_cases allowed : budget (served u) x
      · simp only [if_pos allowed] at now ⊢
        have asked : asker Z back v = some x := by
          rw [asker, show back v = u from now, chosen, ← fits.3]; exact Option.filter_eq_some_iff.2 ⟨rfl, decide_eq_true allowed⟩
        rw [idealLoop, asked]
        have k := both (S.prove s x (shown x)) fun o => ih x (some o.1) (more u x (some o.1)) { v with sessions := v.sessions ++ [(x, o.1)] } o.2
          ⟨fits.1, fits.2, ((proved_more ..).1 _).trans (congrArg (· ++ _) fits.3), fits.4.more (iff_of_true rfl allowed)⟩
          fun ss tr cs => by simpa [replay, chosen, allowed] using e ((x, o.1) :: ss) tr cs
        refine ⟨Eq.trans ?_ k.1, k.2⟩
        refine (congrArg (PMF.bind · _) (if_pos allowed)).trans ((PMF.bind_map ..).trans (congrArg _ (funext fun o => ?_)))
        rw [show served (more u x (some o.1)) = served u ++ [x] by simp [served, more, (proved_more _ _).1]]; rfl
      · simp only [if_neg allowed] at now ⊢
        have k := ih x none (more u x none) v s ⟨fits.1, fits.2, (proved_more ..).2.trans fits.3, fits.4.more (iff_of_false nofun allowed)⟩ fun ss tr cs => by simpa [replay, chosen, allowed] using e ss tr cs
        refine ⟨Eq.trans ?_ k.1, k.2⟩
        refine (congrArg (PMF.bind · _) (if_neg allowed)).trans ((PMF.pure_bind ..).trans ?_)
        rw [show served (more u x none) = served u from congrArg (List.map _) (proved_more ..).2]
variable (V : (A.counting budget).Watcher)
def watcher : A.Watcher := fun start => down Z (V (up start)) ⟨up start, [], [], []⟩
def back (v : A.View) : Seen A budget := replay Z (V (up v.ivk)) ⟨up v.ivk, [], [], []⟩ v.sessions v.trace v.coins
theorem start_eq (S : Simulator A Shown) (shown start s) : let run := idealLoop A S shown (asker Z (back Z V)) (watcher Z V start) ⟨start, [], [], []⟩ s
    idealLoop (A.counting budget) (S.counting budget) shown Z (V (up start)) ⟨up start, [], [], []⟩ ([], s) = run.map (back Z V) ∧ ∀ w ∈ run.support, Fits w (back Z V w) :=
  loop_eq Z S shown (back Z V) _ ⟨up start, [], [], []⟩ ⟨start, [], [], []⟩ s ⟨rfl, rfl, rfl, fun a _ h => by simp at h⟩ fun _ _ _ => rfl
/-- The honest provider at one oracle, in the form of a simulator. -/
def honest (keys : A.Keys) (f : Oracle lam) : Simulator A Unit := ⟨A.State, .pure none, fun st q => .pure (f q, st), fun st x _ => (A.prove (keys.2 x.1).1 st x.2).run f⟩
theorem real_loop {B : Argument lam Key Model Safeguards Request} (f) (S : Simulator B Unit) (ψ : B.State → S.State) (keys : B.Keys) (answer : ∀ st q, S.answer (ψ st) q = .pure (f q, ψ st))
    (prove : ∀ st x, S.prove (ψ st) x () = ((B.prove (keys.2 x.1).1 st x.2).run f).map fun o => (o.1, ψ o.2)) (Z : B.Environment) (V : AdvVerifier lam (Key × Request) B.Proof) :
    ∀ (v : B.View) st, v.ivk.1 = keys → (realLoop B Z V v st).run f = idealLoop B S (fun _ => ()) Z V v (ψ st) := by
  induction V with
  | halt => exact fun _ _ _ => rfl
  | query q k ih => exact fun v st e => (ih _ { v with trace := v.trace ++ [(q, f q)] } st e).trans (by rw [idealLoop, answer, PMF.pure_bind])
  | sample m k ih => exact fun v st e => congrArg (PMF.bind _) (funext fun r => ih r { v with coins := v.coins ++ [r.val] } st e)
  | request k ih =>
    intro v st e
    rw [realLoop, idealLoop]
    cases Z v with
    | none => rfl
    | some x =>
      dsimp only; rw [prove, PMF.bind_map, run_bind, e]
      exact congrArg (PMF.bind _) (funext fun out => ih x out.1 { v with sessions := v.sessions ++ [(x, out.1)] } out.2 e)
theorem withKeys_eq {α} (rest : (A.counting budget).Keys → OracleAlgorithm lam α) : (A.counting budget).withKeys rest = A.withKeys fun keys => rest keys.withNames :=
  (bind_assoc A.index _ _).trans (congrArg A.index.bind (funext fun o => by cases o <;> rfl))
theorem withKeysAndTrace_eq {α} (rest : (A.counting budget).Keys → Trace lam → OracleAlgorithm lam α) :
    (A.counting budget).withKeysAndTrace rest = A.withKeysAndTrace fun keys => rest keys.withNames := by
  have e : (A.counting budget).index.withTrace = _ := withTrace_map A.index _
  unfold Argument.withKeysAndTrace; rw [e]
  exact (bind_assoc A.index.withTrace _ _).trans (congrArg A.index.withTrace.bind (funext fun o => by rcases o with ⟨_ | keys, first⟩ <;> rfl))
theorem real_eq (model safeguards f) : let run := (realExp A model safeguards (watcher Z V) (asker Z (back Z V))).run f
    (realExp (A.counting budget) model safeguards V Z).run f = run.map (Option.map (back Z V)) ∧ ∀ w, some w ∈ run.support → Fits w (back Z V w) := by
  have a (keys : A.Keys) Z V v st := real_loop f (honest keys f) id keys (fun _ _ => rfl) (fun _ _ => (PMF.map_id _).symm) Z V v st
  have b (keys : A.Keys) v st := real_loop (B := A.counting budget) f ((honest keys f).counting budget) id keys.withNames (fun _ _ => PMF.pure_map ..) (fun st x => by
    refine Eq.trans ?_ (PMF.map_id _).symm
    by_cases allowed : budget st.1 x
    · exact (if_pos allowed).trans (Eq.symm ((congrArg (OracleAlgorithm.run f) (if_pos allowed)).trans (run_bind ..)))
    · exact (if_neg allowed).trans (Eq.symm ((congrArg (OracleAlgorithm.run f) (if_neg allowed)).trans rfl))) Z (V v) ⟨v, [], [], []⟩ st
  unfold realExp; rw [withKeys_eq]
  simp only [Argument.withKeys, bind_eq, run_bind, PMF.map_bind]
  refine ⟨congrArg _ (funext fun | none => (PMF.pure_map (Option.map (back Z V)) none).symm | some keys => ?_), fun w m => ?_⟩
  · simp only [run_bind, PMF.map_bind, PMF.bind_bind]
    refine congrArg _ (funext fun x => ?_)
    refine ((congrArg (PMF.bind · _) (run_bind ..)).trans (PMF.bind_bind ..)).trans (congrArg _ (funext fun y => (PMF.pure_bind ..).trans ?_))
    rw [a keys _ _ _ _ rfl]
    refine (congrArg (PMF.bind · _) ((b keys (up (keys, (x.1, x.2.1), y.1, y.2.1)) ([], y.2.2) rfl).trans (start_eq Z V (honest keys f) _ _ y.2.2).1)).trans ((PMF.bind_map ..).trans ?_)
    exact congrArg _ (funext fun w => (PMF.pure_map (Option.map (back Z V)) (some w)).symm)
  · obtain ⟨_ | keys, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    simp only [run_bind, PMF.mem_support_bind_iff] at m
    obtain ⟨_, ⟨x, -, y, -, m⟩, e⟩ := m
    cases (PMF.mem_support_pure_iff ..).1 e
    rw [a keys _ _ _ _ rfl] at m
    exact (start_eq Z V (honest keys f) _ _ y.2.2).2 _ m
theorem ideal_eq (S : Simulator A Shown) (model safeguards) : let run := idealExp R A S model safeguards (watcher Z V) (asker Z (back Z V))
    idealExp R (A.counting budget) (S.counting budget) model safeguards V Z = run.map (Option.map (back Z V)) ∧ ∀ w, some w ∈ run.support → Fits w (back Z V w) := by
  refine ⟨(PMF.bind_map S.start _ _).trans (Eq.trans ?_ (PMF.map_bind ..).symm), fun w m => ?_⟩
  · refine congrArg _ (funext fun | none => (PMF.pure_map (Option.map (back Z V)) none).symm | some (start, st) => ?_)
    exact (congrArg (PMF.map some) (start_eq Z V S _ start st).1).trans ((PMF.map_comp ..).trans (PMF.map_comp some _ (Option.map (back Z V))).symm)
  · obtain ⟨_ | ⟨start, st⟩, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (start_eq Z V S _ start st).2 _ y
variable {Z}
theorem fair_asker {model safeguards} (fair : Fair R (A.counting budget) anyNumber model safeguards Z) (back) : Fair R A budget model safeguards (asker Z back) := fun _ x e =>
  have e := Option.filter_eq_some_iff.1 e; ⟨(fair _ x e.1).1, (fair _ x e.1).2.1, of_decide_eq_true e.2⟩
theorem prob_on {α} {p : PMF α} {E F : Set α} (h : ∀ a ∈ p.support, a ∈ E → a ∈ F) : prob p E ≤ prob p F := p.toOuterMeasure_mono fun a m => h a m.2 m.1
theorem counted {f} {v : A.View} {u : Seen A budget} (fits : Fits v u) (ok : Served A f v) : ServedOrDeclined A budget f u := by
  obtain ⟨⟨keys, ⟨cm, π⟩, cm', π'⟩, ss, tr, cs⟩ := v
  unfold ServedOrDeclined; rw [fits.1]
  refine ⟨ok.1, fun earlier ⟨x, p⟩ h => ?_⟩
  have now := fits.4 earlier _ h
  split_ifs with allowed
  · obtain ⟨p, rfl⟩ := Option.isSome_iff_exists.1 (now.2 allowed)
    exact ⟨p, rfl, ok.2 (x, p) (fits.3 ▸ List.mem_filterMap.2 ⟨_, h.subset (List.mem_append_right _ (.head _)), rfl⟩)⟩
  · exact Option.not_isSome_iff_eq_none.1 (mt now.1 allowed)
theorem openExp_eq (model safeguards) : openExp (A.counting budget) model safeguards = openExp A model safeguards := by
  unfold openExp
  rw [withKeys_eq]
  refine congrArg A.withKeys (funext fun keys => ?_)
  refine congrArg (A.commitModel keys.1.1 model).bind (funext fun a => ?_)
  exact bind_assoc (A.commitSafeguards keys.1.2 a.2.2 safeguards) _ _
theorem cheats {E : Extractor A} {Answer : Type} {judge : (A.counting budget).Keys → A.Commitment → A.Commitment → Answer → OracleAlgorithm lam Bool} {Wrong ε}
    (h : CheatsAtMost A E (fun keys => judge keys.withNames) Wrong ε) : CheatsAtMost (A.counting budget) (E.counting budget) judge Wrong ε := by
  intro tC tP St committer prover hC hP
  rw [withKeysAndTrace_eq]
  exact h tC tP St (fun keys => committer keys.withNames) prover (fun _ => hC _) hP
/-- Answers that the judge never takes may be left out. -/
theorem cheats_some {E : Extractor A} {Answer Answer' : Type} {judge Wrong judge' Wrong' ε} (g : Answer → Option Answer') (same : ∀ keys cm cm' x, ∀ y ∈ g x, judge keys cm cm' x = judge' keys cm cm' y)
    (never : ∀ keys cm cm' x f, g x = none → true ∉ ((judge keys cm cm' x).run f).support) (wrong : ∀ m s x, ∀ y ∈ g x, Wrong m s x → Wrong' m s y) (h : CheatsAtMost A E judge' Wrong' ε) : CheatsAtMost A E judge Wrong ε := by
  intro tC tP St committer prover hC hP
  have none' {keys cm cm' x f m s} (e : g x = none) : (expect ((judge keys cm cm' x).run f) fun yes => prob (PMF.pure (some (yes, m, s, x))) {out | ∃ o ∈ out, o.1 = true ∧ Wrong o.2.1 o.2.2.1 o.2.2.2}) = 0 := by
    rw [← prob_bind]
    refine (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out mem ⟨o, is, yes, _⟩ => ?_)
    obtain ⟨b, drawn, e'⟩ := (PMF.mem_support_bind_iff ..).1 mem
    have z : o = (b, m, s, x) := Option.some.inj (is.symm.trans ((PMF.mem_support_pure_iff ..).1 e'))
    exact never _ _ _ _ _ e ((show b = true from (congrArg Prod.fst z).symm.trans yes) ▸ drawn)
  by_cases some : Nonempty Answer'
  · refine le_trans (MeasureTheory.lintegral_mono fun f => ?_) (h tC tP St committer (fun st => (prover st).bind fun x => .pure ((g x).getD some.some)) hC fun st => queryBound_map _ _ _ (hP st))
    simp only [PrCoins, Argument.withKeysAndTrace, run_bind, prob_bind]
    refine expect_mono _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (.some keys, first) => ?_
    simp only [bind_eq, pure_eq, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    refine expect_mono _ fun c => expect_mono _ fun x => ?_
    cases e : g x with
    | none => exact (none' e).trans_le zero_le
    | some y =>
      rw [same _ _ _ x y e, Option.getD_some]
      refine expect_mono _ fun yes => ?_
      simp only [prob_pure]; split_ifs with u v
      exacts [le_rfl, absurd (by obtain ⟨_, ⟨⟩, p, q⟩ := u; exact ⟨_, rfl, p, wrong _ _ _ y e q⟩) v, zero_le, le_rfl]
  · refine le_trans (le_of_eq ((MeasureTheory.lintegral_congr fun f => ?_).trans MeasureTheory.lintegral_zero)) zero_le
    simp only [PrCoins, Argument.withKeysAndTrace, run_bind, prob_bind]
    refine (expect_congr _ fun | (none, _) => by simp [OracleAlgorithm.run, prob_pure] | (.some keys, first) => ?_).trans (expect_const _ 0)
    simp only [bind_eq, pure_eq, run_bind, prob_bind, OracleAlgorithm.run, PMF.bind_bind, PMF.pure_bind]
    exact (expect_congr _ fun c => (expect_congr _ fun x => none' (Option.eq_none_iff_forall_ne_some.2 fun y _ => some ⟨y⟩)).trans (expect_const _ 0)).trans (expect_const _ 0)
end Proof.Counting
open Proof Proof.Counting
/-- **Counting costs nothing.** -/
theorem IsArgument.counting {E S α β ε ζ} (secure : IsArgument R A budget E S α β ε ζ) : IsCountingArgument R A budget E S α β ε ζ := by
  refine ⟨fun model safeguards => (congrArg (Pr · _) (openExp_eq model safeguards)).trans_le (secure.completeness.opens model safeguards), fun model safeguards V Z fair f => ?_,
    ⟨cheats secure.binding.1, cheats secure.binding.2, cheats secure.binding.3, cheats secure.binding.4⟩, cheats ?_, fun model safeguards t V Z fair bound => ?_⟩
  · refine le_trans ?_ (secure.completeness.serves model safeguards (watcher Z V) _ (fair_asker fair (back Z V)) f)
    obtain ⟨e, k⟩ := real_eq Z V model safeguards f
    unfold PrCoins; rw [e]; refine (prob_map ..).trans_le (prob_on ?_)
    rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, fun ok => bad (counted (k w m) ok)⟩
  · refine cheats_some (fun x => x.2.2.2.map fun π => (x.1, x.2.1, x.2.2.1, π)) ?_ ?_ ?_ secure.soundness
    · rintro keys cm cm' ⟨key, πs, request, _ | π⟩ _ ⟨⟩; rfl
    · rintro keys cm cm' ⟨key, πs, request, _ | π⟩ f ⟨⟩ m
      simp only [Argument.acceptsAll, bind_eq, pure_eq, run_bind, PMF.mem_support_bind_iff] at m
      obtain ⟨a, -, b, -, c, y, m⟩ := m
      cases (PMF.mem_support_pure_iff ..).1 y
      simp [OracleAlgorithm.run] at m
    · rintro m s ⟨key, πs, request, _ | π⟩ _ ⟨⟩; exact id
  · obtain ⟨near, once⟩ := secure.zeroKnowledge model safeguards t (watcher Z V) _ (fair_asker fair (back Z V)) fun _ => down_bound Z _ _ _ (bound _)
    obtain ⟨e, k⟩ := ideal_eq (R := R) Z V S model safeguards
    rw [e]; refine ⟨le_trans (iSup_le fun T => le_iSup_of_le (Option.map (back Z V) ⁻¹' T) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
    · have : Pr (realExp (A.counting budget) model safeguards V Z) (fun _ => T) = Pr (realExp A model safeguards (watcher Z V) (asker Z (back Z V))) fun _ => Option.map (back Z V) ⁻¹' T :=
        MeasureTheory.lintegral_congr fun f => (congrArg (prob · _) (real_eq Z V model safeguards f).1).trans (prob_map ..)
      exact congrArg₂ (fun a b => max (a - b) (b - a)) this (prob_map ..)
    · refine (prob_map ..).trans_le (prob_on ?_)
      rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
      exact ⟨w, rfl, fun ok => bad ((k w m).2 ▸ ok)⟩
theorem Argument.GivesKeys.counting (keys : A.GivesKeys) : (A.counting budget).GivesKeys := fun f =>
  (PrCoins_map f A.index _ _).trans ((congrArg _ (Set.ext fun o => by cases o; exacts [iff_of_true rfl rfl, iff_of_false nofun nofun])).trans (keys f))
/-- **The verifier is unchanged**, so its ties to programs stand. It says no where the request was declined. -/
theorem Argument.counting_acceptsAll (keys : A.Keys) (cm cm' key π request) : (∀ proof, (A.counting budget).acceptsAll keys.withNames cm cm' (key, π, request, some proof) = A.acceptsAll keys cm cm' (key, π, request, proof)) ∧
    ∀ f, PrCoins f ((A.counting budget).acceptsAll keys.withNames cm cm' (key, π, request, none)) {true} = 0 := by
  refine ⟨fun _ => rfl, fun f => (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun out m yes => ?_)⟩
  simp only [Argument.acceptsAll, Argument.counting, bind_eq, pure_eq, run_bind, Option.elim_none, OracleAlgorithm.run, PMF.pure_bind, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Bool.and_false] at m
  obtain ⟨_, -, _, -, rfl⟩ := m; cases yes
end CommitAndProve.Preprocessing
