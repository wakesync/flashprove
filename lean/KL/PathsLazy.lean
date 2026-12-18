-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/PathsLazy.lean: as KL/PathsWrap, but the prover indexes when a request comes, so keys may be added at any time. Cf. VCV-io (Copyright (c) 2024 Devon Tuma; Apache-2.0) for a part. -/
import KL.PathsWrap
noncomputable section
namespace CommitAndProve.Preprocessing
open Wrap Proof
open scoped ENNReal Classical
namespace Wrap
variable {X X' Pf Pf' IVK IVK' H : Type} (Z' : View 256 IVK' X' Pf' → Option X') (pre : X' → Det H) (up : H → X' → X) (paste : H → X' → Pf → Det Pf')
/-- The verifier that knows what is asked next, indexes for it, and rewrites the proof. -/
def ahead : AdvVerifier 256 X' Pf' → View 256 IVK' X' Pf' → ℕ → AdvVerifier 256 X Pf
  | .halt, _, _ => .halt
  | .query q k, u, n => .query q fun r => ahead (k r) { u with trace := u.trace ++ [(q, r)] } n
  | .sample m k, u, n => .sample m fun r => ahead (k r) { u with coins := u.coins ++ [r.val] } n
  | .request _, _, 0 => .halt
  | .request k, u, n + 1 => (Z' u).elim .halt fun x => watch (pre x) fun h => .request fun _ π => watch (paste h x π) fun π' => ahead (k x π') { u with sessions := u.sessions ++ [(x, π')] } n
/-- What the watching verifier has seen, and the request that is due. -/
def retrace : AdvVerifier 256 X' Pf' → View 256 IVK' X' Pf' → List (X × Pf) → Trace 256 → List ℕ → View 256 IVK' X' Pf' × Option X
  | .query q k, u, ss, e :: tr, cs => retrace (k e.2) { u with trace := u.trace ++ [(q, e.2)] } ss tr cs
  | .sample m k, u, ss, tr, c :: cs => if h : c < m + 1 then retrace (k ⟨c, h⟩) { u with coins := u.coins ++ [c] } ss tr cs else (u, none)
  | .request k, u, ss, tr, cs => (Z' u).elim (u, none) fun x => (reread (pre x) tr).elim (u, none) fun a => match ss with
    | [] => (u, some (up a.1 x))
    | y :: ss => (reread (paste a.1 x y.2) a.2).elim (u, none) fun r => retrace (k x r.1) { u with sessions := u.sessions ++ [(x, r.1)] } ss r.2 cs
  | _, u, _, _, _ => (u, none)
variable {Z' pre up paste}
theorem retrace_due (V : AdvVerifier 256 X' Pf') : ∀ u ss tr cs y, (retrace Z' pre up paste V u ss tr cs).2 = some y → ∃ h x, Z' (retrace Z' pre up paste V u ss tr cs).1 = some x ∧ y = up h x := by
  induction V with
  | halt => intro _ _ _ _ _ e; cases e
  | query q k ih => rintro u ss (_ | _) cs y e; cases e; exact ih _ _ _ _ _ _ e
  | sample m k ih => rintro u ss tr (_ | ⟨c, _⟩) y e; cases e; simp only [retrace] at e ⊢; split at e <;> rename_i h; · rw [dif_pos h]; exact ih _ _ _ _ _ _ e
                     cases e
  | request k ih =>
    intro u ss tr cs y e; simp only [retrace] at e ⊢
    cases z : Z' u <;> rw [z] at e; · cases e
    dsimp only [Option.elim] at e ⊢
    cases a : reread (pre _) tr <;> rw [a] at e; · cases e
    dsimp only at e ⊢
    cases ss; · exact ⟨_, _, z, (Option.some.inj e).symm⟩
    dsimp only at e ⊢
    revert e; rename_i x a' y ss; cases reread (paste a'.1 x y.2) a'.2; exacts [nofun, ih _ _ _ _ _ _ _]
theorem ahead_bound {a b} (few : (∀ x, Few (pre x) a) ∧ ∀ h x π, Few (paste h x π) b) (V : AdvVerifier 256 X' Pf') : ∀ u n t, V.QueryBound t → (ahead (X := X) Z' pre paste V u n).QueryBound (t + n * (b + a)) := by
  induction V with
  | halt => exact fun _ _ _ _ => bound_halt _
  | query q k ih =>
    rintro u n (_ | t) h; exact h.elim
    rw [Nat.add_right_comm]; exact fun r => ih r _ n t (h r)
  | sample m k ih => exact fun _ n t h => bound_sample.2 fun r => ih r _ n t (bound_sample.1 h r)
  | request k ih =>
    rintro u (_ | n) t h; exact bound_halt _
    rw [ahead]; cases Z' u; exact bound_halt _
    rw [Nat.succ_mul, ← Nat.add_assoc, ← Nat.add_assoc]
    exact watch_bound (fun _ => bound_request.2 fun _ _ => watch_bound (fun π' => ih _ π' _ n t (bound_request.1 h _ _)) _ b (few.2 ..)) _ a (few.1 _)
variable {W : World X Pf} {W' : World X' Pf'} (ψ : W.State → W'.State) {down : X → X'} (same : ∀ h x, down (up h x) = x) {back : View 256 IVK X Pf → View 256 IVK' X' Pf' × Option X}
  {Z : View 256 IVK X Pf → Option X} {turns : ℕ} {Rel : View 256 IVK X Pf → View 256 IVK' X' Pf' → Prop}
  (answer : ∀ s q, W'.answer (ψ s) q = (W.answer s q).map fun o => (o.1, ψ o.2))
  (prove : ∀ s x, W'.prove (ψ s) x = (on W.answer (pre x) s).bind fun a => (W.prove a.2.2 (up a.1 x)).bind fun o => (on W.answer (paste a.1 x o.1) o.2).map fun r => (r.1, ψ r.2.2))
  (few : ∀ u x, Z' u = some x → u.sessions.length < turns) (asks : ∀ v, (back v).1.sessions.map (·.1) = v.sessions.map (down ·.1) → Z v = (back v).2)
  (asked : ∀ v u e, Rel v u → Rel { v with trace := v.trace ++ [e] } { u with trace := u.trace ++ [e] }) (drawn : ∀ v u c, Rel v u → Rel { v with coins := v.coins ++ [c] } { u with coins := u.coins ++ [c] })
  (served : ∀ v u x π s s', ∀ a ∈ (on W.answer (pre x) s).support, ∀ r ∈ (on W.answer (paste a.1 x π) s').support, Rel v u →
    Rel { v with sessions := v.sessions ++ [(up a.1 x, π)], trace := v.trace ++ a.2.1 ++ r.2.1 } { u with sessions := u.sessions ++ [(x, r.1)] })
include same answer prove few asks asked drawn served in
theorem ahead_eq (V : AdvVerifier 256 X' Pf') : ∀ n u v s, turns ≤ n + u.sessions.length → u.sessions.map (·.1) = v.sessions.map (down ·.1) → Rel v u →
    (∀ ss tr cs, back ⟨v.ivk, v.sessions ++ ss, v.trace ++ tr, v.coins ++ cs⟩ = retrace Z' pre up paste V u ss tr cs) →
    loop W' Z' V u (ψ s) = (loop W Z (ahead Z' pre paste V u n) v s).map (back · |>.1) ∧ ∀ w ∈ (loop W Z (ahead Z' pre paste V u n) v s).support, Rel w (back w).1 := by
  have stop {u v} (e : (back v).1 = u) (r : Rel v u) : PMF.pure u = (PMF.pure v).map (back · |>.1) ∧ ∀ w ∈ (PMF.pure v).support, Rel w (back w).1 :=
    ⟨by rw [PMF.pure_map, e], fun w m => by cases (PMF.mem_support_pure_iff ..).1 m; exact e ▸ r⟩
  have both {γ} (p : PMF γ) {f : γ → PMF _} {g : γ → PMF _} (h : ∀ a ∈ p.support, f a = (g a).map (back · |>.1) ∧ ∀ w ∈ (g a).support, Rel w (back w).1) :
      p.bind f = (p.bind g).map (back · |>.1) ∧ ∀ w ∈ (p.bind g).support, Rel w (back w).1 :=
    ⟨by rw [PMF.map_bind]; exact bind_same fun a m => (h a m).1, fun w m => let ⟨a, x, y⟩ := (PMF.mem_support_bind_iff ..).1 m; (h a x).2 w y⟩
  induction V with
  | halt => exact fun _ _ _ _ _ _ r h => stop (by have := h [] [] []; simp only [List.append_nil] at this; exact congrArg (·.1) this) r
  | query q k ih =>
    intro n u v s le e r h
    simp only [ahead, loop, answer, PMF.bind_map, Function.comp_def]
    exact both _ fun o _ => ih _ _ _ _ _ le e (asked _ _ _ r) fun ss tr cs => by rw [List.append_assoc]; exact h ..
  | sample m k ih =>
    intro n u v s le e r h
    simp only [ahead, loop]
    exact both _ fun o _ => ih _ _ _ _ _ le e (drawn _ _ _ r) fun ss tr cs => by rw [List.append_assoc]; exact (h ..).trans (dif_pos o.2)
  | request k ih =>
    intro n u v s le e r h
    cases c : Z' u with
    | none =>
      have b : (back v).1 = u := by have := h [] [] []; simp only [List.append_nil, retrace, c, Option.elim] at this; exact congrArg (·.1) this
      cases n <;> simp only [ahead, loop, c, Option.elim] <;> exact stop b r
    | some x =>
      obtain _ | n := n; · have := few u x c; omega
      simp only [ahead, c, Option.elim, loop_watch]; rw [loop]; simp only [c, prove, PMF.bind_bind, PMF.bind_map, Function.comp_def]
      refine both _ fun a ma => ?_
      have b : back { v with trace := v.trace ++ a.2.1 } = (u, some (up a.1 x)) := by
        have := h [] a.2.1 []; have t := reread_on _ _ a ma []; simp only [List.append_nil] at this t; simp only [retrace, c, t, Option.elim] at this; exact this
      rw [loop, asks _ (b ▸ e), b]; simp only [loop_watch]
      refine both _ fun o _ => both _ fun y m => ih _ _ _ _ _ _ (by simp; omega) (by simp [e, same]) (served _ _ _ _ _ _ a ma y m r) fun ss tr cs => ?_
      simp only [List.append_assoc]; refine (h ..).trans ?_
      simp only [List.singleton_append, retrace, c, Option.elim, reread_on _ _ a ma, reread_on _ _ y m]
end Wrap
variable {K K' M G Rq Sh : Type} (B : Argument 256 K M G Rq) (B' : Argument 256 K' M G Rq)
/-- The keys of both are names. For each request B' indexes, asks B under the key that this gives, and rewrites the proof. -/
structure Lazily where
  Held : Type
  names : B.Keys
  names' : B'.Keys
  published : B.Published → B'.Published
  index : K' × Rq → Det Held
  up : Held → K' → K
  down : K → K'
  paste : B'.Published → Held → K' × Rq → B.Proof → Det B'.Proof
  state : B.Published → B.State → B'.State
  (first each turns : ℕ)
  named : B.index = .pure (some names) ∧ B'.index = .pure (some names')
  same : ∀ held key, down (up held key) = key
  few : (∀ x, Few (index x) first) ∧ ∀ p held x π, Few (paste p held x π) each
  commits : ∀ f model guard, (B'.commits names'.1 model guard).run f = ((B.commits names.1 model guard).run f).map fun o => (published o.1, state o.1 o.2)
  proves : ∀ f p s key request, (B'.prove (names'.2 key).1 (state p s) request).run f = let held := (index (key, request)).evaluate f
    ((B.prove (names.2 (up held key)).1 s request).run f).map fun o => ((paste (published p) held (key, request) o.1).evaluate f, state p o.2)
namespace Lazily
variable {B B'} (X : Lazily B B') {R : Relation K M G Rq Sh} {R' : Relation K' M G Rq Sh} {budget : Budget K Rq} {budget' : Budget K' Rq}
structure Carries (R : Relation K M G Rq Sh) (R' : Relation K' M G Rq Sh) (budget : Budget K Rq) (budget' : Budget K' Rq) : Prop where
  holds : ∀ held key m g r, R'.holds key m g r → R.holds (X.up held key) m g r
  takes : ∀ held key r, R'.takes key r → R.takes (X.up held key) r
  shown : ∀ held key m g r, R.shown (X.up held key) m g r = R'.shown key m g r
  serves : ∀ held served x, budget' (List.map (Prod.map X.down id) served) x → budget served (X.up held x.1, x.2)
  ends : ∀ served x, budget' served x → served.length < X.turns
structure Simulates (R' : Relation K' M G Rq Sh) (S : Simulator B Sh) (S' : Simulator B' Sh) where
  state : B.Published → S.State → S'.State
  start : S'.start = S.start.map (Option.map fun a => ((X.names', X.published a.1.2), state a.1.2 a.2))
  answer : ∀ p s q, S'.answer (state p s) q = (S.answer s q).map fun o => (o.1, state p o.2)
  prove : ∀ p s x m g, let shown := R'.shown x.1 m g x.2; S'.prove (state p s) x shown = (on S.answer (X.index x) s).bind fun a => (S.prove a.2.2 (X.up a.1 x.1, x.2) shown).bind fun o =>
    (on S.answer (X.paste (X.published p) a.1 x o.1) o.2).map fun r => (r.1, state p r.2.2)
variable (V : B'.Watcher) (Z : B'.Environment)
def watcher : B.Watcher := fun start => let i := (X.names', X.published start.2); ahead Z X.index (X.paste i.2) (V i) ⟨i, [], [], []⟩ X.turns
def back (v : B.View) : B'.View × Option (K × Rq) := let i := (X.names', X.published v.ivk.2); retrace Z X.index (fun held x => (X.up held x.1, x.2)) (X.paste i.2) (V i) ⟨i, [], [], []⟩ v.sessions v.trace v.coins
def asker : B.Environment := fun v => let u := X.back V Z v; if u.1.sessions.map (·.1) = v.sessions.map (Prod.map X.down id ·.1) then u.2 else none
variable {X V Z} (C : X.Carries R R' budget budget') {model : M} {guard : G} (fair : Fair R' B' budget' model guard Z)
include C fair
theorem asker_fair : Fair R B budget model guard (X.asker V Z) := fun v x e => by
  simp only [asker, Option.ite_none_right_eq_some] at e
  obtain ⟨h, y, b, rfl⟩ := retrace_due _ _ _ _ _ _ e.2; obtain ⟨c, t, d⟩ := fair _ _ b
  exact ⟨C.holds _ _ _ _ _ c, C.takes _ _ _ t, C.serves _ _ y (by rw [List.map_map]; exact e.1 ▸ d)⟩
theorem start_eq {W : World (K × Rq) B.Proof} {W' : World (K' × Rq) B'.Proof} (start : B.Keys × B.Published) (ψ : W.State → W'.State) {Rel : B.View → B'.View → Prop}
    (answer : ∀ s q, W'.answer (ψ s) q = (W.answer s q).map fun o => (o.1, ψ o.2))
    (prove : ∀ s x, W'.prove (ψ s) x = (on W.answer (X.index x) s).bind fun a => (W.prove a.2.2 (X.up a.1 x.1, x.2)).bind fun o => (on W.answer (X.paste (X.published start.2) a.1 x o.1) o.2).map fun r => (r.1, ψ r.2.2))
    (begun : Rel ⟨start, [], [], []⟩ ⟨(X.names', X.published start.2), [], [], []⟩)
    (asked : ∀ v u e, Rel v u → Rel { v with trace := v.trace ++ [e] } { u with trace := u.trace ++ [e] }) (drawn : ∀ v u c, Rel v u → Rel { v with coins := v.coins ++ [c] } { u with coins := u.coins ++ [c] })
    (served : ∀ v u x π s s', ∀ a ∈ (on W.answer (X.index x) s).support, ∀ r ∈ (on W.answer (X.paste (X.published start.2) a.1 x π) s').support, Rel v u →
      Rel { v with sessions := v.sessions ++ [((X.up a.1 x.1, x.2), π)], trace := v.trace ++ a.2.1 ++ r.2.1 } { u with sessions := u.sessions ++ [(x, r.1)] }) (s) :
    let run := loop W (X.asker V Z) (X.watcher V Z start) ⟨start, [], [], []⟩ s; let i := (X.names', X.published start.2)
    loop W' Z (V i) ⟨i, [], [], []⟩ (ψ s) = run.map (X.back V Z · |>.1) ∧ ∀ w ∈ run.support, Rel w (X.back V Z w).1 :=
  ahead_eq ψ (up := fun held (x : K' × Rq) => (X.up held x.1, x.2)) (down := Prod.map X.down id) (back := X.back V Z) (turns := X.turns) (fun h x => congrArg (·, x.2) (X.same h x.1)) answer prove
    (fun u x e => by simpa using C.ends _ _ (fair _ _ e).2.2) (fun _ b => if_pos b) asked drawn served _ X.turns _ ⟨start, [], [], []⟩ s (Nat.le_add_right ..) rfl begun fun _ _ _ => rfl
theorem real_eq (f) {Rel : B.Published → B.View → B'.View → Prop} (begun : ∀ p, Rel p ⟨(X.names, p), [], [], []⟩ ⟨(X.names', X.published p), [], [], []⟩)
    (asked : ∀ p v u e, Rel p v u → Rel p { v with trace := v.trace ++ [e] } { u with trace := u.trace ++ [e] }) (drawn : ∀ p v u c, Rel p v u → Rel p { v with coins := v.coins ++ [c] } { u with coins := u.coins ++ [c] })
    (served : ∀ p v u x π tr, let held := (X.index x).evaluate f; Rel p v u →
      Rel p { v with sessions := v.sessions ++ [((X.up held x.1, x.2), π)], trace := tr } { u with sessions := u.sessions ++ [(x, (X.paste (X.published p) held x π).evaluate f)] }) :
    let run := (realExp B model guard (X.watcher V Z) (X.asker V Z)).run f
    (realExp B' model guard V Z).run f = run.map (Option.map (X.back V Z · |>.1)) ∧ ∀ w, some w ∈ run.support → ∃ p, Rel p w (X.back V Z w).1 := by
  have k (p : B.Published × B.State) := start_eq (V := V) C fair (W := Wraps.honest B X.names f) (W' := Wraps.honest B' X.names' f) (X.names, p.1) (X.state p.1) (Rel := Rel p.1)
    (fun s q => (PMF.pure_map (fun o : _ × B.State => (o.1, X.state p.1 o.2)) (f q, s)).symm)
    (fun s x => by
      obtain ⟨_, e⟩ := on_fixed f (X.index x) s; erw [e, PMF.pure_bind]
      exact (X.proves ..).trans (congrArg (PMF.bind _) (funext fun a : B.Proof × B.State => by obtain ⟨_, e⟩ := on_fixed f (X.paste (X.published p.1) ((X.index x).evaluate f) x a.1) a.2; erw [e, PMF.pure_map]; rfl)))
    (begun _) (asked _) (drawn _) (fun _ _ x π s s' a m r n y => by
      obtain ⟨_, z⟩ := on_fixed f (X.index x) s; erw [z] at m; cases (PMF.mem_support_pure_iff ..).1 m
      obtain ⟨_, z⟩ := on_fixed f (X.paste (X.published p.1) ((X.index x).evaluate f) x π) s'; erw [z] at n; cases (PMF.mem_support_pure_iff ..).1 n; exact served _ _ _ _ _ _ y) p.2
  simp only [Wraps.real_run (congrArg (·.run f) X.named.2), Wraps.real_run (congrArg (·.run f) X.named.1), X.commits, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Option.map_some]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · erw [(k o).1, PMF.map_comp]; rfl
  · obtain ⟨o, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    exact ⟨_, (k o).2 w y⟩
theorem ideal_eq {S S'} (T : X.Simulates R' S S') : let run := idealExp R B S model guard (X.watcher V Z) (X.asker V Z)
    idealExp R' B' S' model guard V Z = run.map (Option.map (X.back V Z · |>.1)) ∧ ∀ w, some w ∈ run.support → (X.back V Z w).1.trace ⊆ w.trace := by
  have k (a : (B.Keys × B.Published) × S.State) := start_eq (V := V) C fair (W := ⟨S.State, S.answer, fun s x => S.prove s x (R.shown x.1 model guard x.2)⟩)
    (W' := ⟨S'.State, S'.answer, fun s x => S'.prove s x (R'.shown x.1 model guard x.2)⟩) a.1 (T.state a.1.2) (Rel := fun v u => u.trace ⊆ v.trace) (T.answer _)
    (fun s x => (T.prove ..).trans (by simp only [C.shown])) (List.nil_subset _) (fun _ _ _ r => List.append_subset.2 ⟨List.subset_append_of_subset_left _ r, List.subset_append_right ..⟩)
    (fun _ _ _ => id) (fun _ _ _ _ _ _ _ _ _ _ r => List.subset_append_of_subset_left _ (List.subset_append_of_subset_left _ r)) a.2
  simp only [idealExp, T.start, Wraps.ideal_loop, PMF.bind_map, PMF.map_bind, Function.comp_def]
  refine ⟨congrArg _ (funext fun o => ?_), fun w m => ?_⟩
  · obtain _ | a := o; · simp only [Option.map_none, PMF.pure_map]
    simp only [Option.map_some]; erw [(k a).1, PMF.map_comp, PMF.map_comp]; rfl
  · obtain ⟨_ | a, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; · cases (PMF.mem_support_pure_iff ..).1 m
    obtain ⟨_, y, ⟨⟩⟩ := (PMF.mem_support_map_iff ..).1 m
    exact (k a).2 w y
omit C fair
/-- **Zero knowledge**, for as many more queries as indexing and rewriting ask in all turns. -/
theorem zeroKnowledge (C : X.Carries R R' budget budget') {S S' ζ} (T : X.Simulates R' S S') (h : ZeroKnowledge R B budget S ζ) : ZeroKnowledge R' B' budget' S' fun t => ζ (t + X.turns * (X.each + X.first)) := by
  intro model guard t V Z fair bound
  obtain ⟨near, once⟩ := h model guard _ (X.watcher V Z) _ (asker_fair (V := V) C fair) fun _ => ahead_bound ⟨X.few.1, X.few.2 _⟩ _ _ _ _ (bound _)
  obtain ⟨e, sub⟩ := ideal_eq (V := V) C fair T
  rw [e]; refine ⟨le_trans (iSup_le fun E => le_iSup_of_le (Option.map (X.back V Z · |>.1) ⁻¹' E) (le_of_eq ?_)) near, le_antisymm (le_trans ?_ once.le) zero_le⟩
  · have : Pr (realExp B' model guard V Z) (fun _ => E) = Pr (realExp B model guard (X.watcher V Z) (X.asker V Z)) fun _ => Option.map (X.back V Z · |>.1) ⁻¹' E := MeasureTheory.lintegral_congr fun f => by
      unfold PrCoins; rw [(real_eq (Rel := fun _ _ _ => True) C fair f (fun _ => trivial) (fun _ _ _ _ => id) (fun _ _ _ _ => id) fun _ _ _ _ _ _ => id).1, prob_map]
    simp only [this, prob_map]
  · rw [prob_map]; refine Wraps.prob_on ?_
    rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
    exact ⟨w, rfl, fun k => bad fun q r r' a b => k q r r' (sub w m a) (sub w m b)⟩
/-- **Completeness**, if what passes under B passes, rewritten. -/
theorem completeness (C : X.Carries R R' budget budget') {α} (h : Completeness R B budget α) (opens : ∀ f model guard, (B'.opens X.names'.1 model guard).run f = (B.opens X.names.1 model guard).run f)
    (passes : ∀ f p, let q := X.published p
      (Passes f (B.verifyModel X.names.1.1 p.1.1 p.1.2) → Passes f (B'.verifyModel X.names'.1.1 q.1.1 q.1.2)) ∧ (Passes f (B.verifySafeguards X.names.1.2 p.2.1 p.2.2) → Passes f (B'.verifySafeguards X.names'.1.2 q.2.1 q.2.2)) ∧
      ∀ key request π, let held := (X.index (key, request)).evaluate f
        Passes f (B.verify (X.names.2 (X.up held key)).2 p.1.1 p.2.1 request π) → Passes f (B'.verify (X.names'.2 key).2 q.1.1 q.2.1 request ((X.paste q held (key, request) π).evaluate f))) :
    Completeness R' B' budget' α := by
  refine ⟨fun model guard => le_trans (le_of_eq (MeasureTheory.lintegral_congr fun f => congrArg (prob · _) ?_)) (h.opens model guard), fun model guard V Z fair f => ?_⟩
  · simp only [openExp, Argument.withKeys, run_bind, X.named.1, X.named.2, OracleAlgorithm.run, PMF.pure_bind]
    exact congrArg (PMF.bind · fun a => .pure (some a)) (opens ..)
  refine le_trans ?_ (h.serves model guard (X.watcher V Z) _ (asker_fair (V := V) C fair) f)
  obtain ⟨e, k⟩ := real_eq (V := V) C fair f (Rel := fun p v u => (v.ivk = (X.names, p) ∧ u.ivk = (X.names', X.published p)) ∧ ((∀ s ∈ v.sessions, Passes f (B.verify (X.names.2 s.1.1).2 p.1.1 p.2.1 s.1.2 s.2)) →
      ∀ s ∈ u.sessions, Passes f (B'.verify (X.names'.2 s.1.1).2 (X.published p).1.1 (X.published p).2.1 s.1.2 s.2))) (fun _ => ⟨⟨rfl, rfl⟩, fun _ => nofun⟩) (fun _ _ _ _ => id) (fun _ _ _ _ => id)
    fun p _ _ x π _ r => ⟨r.1, fun a => List.forall_mem_append.2 ⟨r.2 fun s m => a s (List.mem_append_left _ m), List.forall_mem_singleton.2 ((passes f p).2.2 _ _ _ (a _ (List.mem_append_right _ (.head _))))⟩⟩
  unfold PrCoins; rw [e, prob_map]; refine Wraps.prob_on ?_
  rintro (_ | w) m ⟨v, ⟨⟩, bad⟩
  obtain ⟨p, ⟨a, b⟩, c⟩ := k w m
  refine ⟨w, rfl, fun g => bad ?_⟩
  unfold Served at g ⊢; rw [a] at g; rw [b]
  exact ⟨⟨(passes f p).1 g.1.1, (passes f p).2.1 g.1.2⟩, c g.2⟩
end Lazily
end CommitAndProve.Preprocessing
