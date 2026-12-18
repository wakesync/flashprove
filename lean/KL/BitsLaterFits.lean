-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsLaterFits.lean: the compiler's simulators, and those built on them, open slots alike before and after the clients' values are set. After KL/BitsCores and KL/LaterCompiled. -/
import KL.BitsLater
import KL.BitsCores
import KL.AheadLater
import KL.BitsSkip
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Later
open VerifiableInference Prob Star OwnSlot Function Kits
open Bits (Laid raise setting slotOf turnOf)
local notation "Table" => VerifiableInference.Table
variable {I J : Interface} {A B N C D X L L' σ σ' Report : Type}
theorem Keeps.raise {R : L → σ → σ → Prop} {R' : L' → σ' → σ' → Prop} {a b : Option (Bytes → X × (σ → σ))} (k : Keeps R a b) {up up' : (σ → σ) → σ' → σ'}
    (lift : ∀ m m', (∀ l u v, R l u v → R l (m u) (m' v)) → ∀ l u v, R' l u v → R' l (up m u) (up' m' v)) : Keeps R' (raise up a) (raise up' b) := by
  obtain e | _ := k; exacts [.some fun x => ⟨(e x).1, lift _ _ (e x).2⟩, .none]
theorem Keeps.bind {α : Type} {R : L → σ → σ → Prop} (o : Option α) {f g : α → Option (Bytes → X × (σ → σ))} (k : ∀ x, Keeps R (f x) (g x)) : Keeps R (o.bind f) (o.bind g) := by cases o; exacts [.none, k _]
section
variable {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ} {join : I.Mode → N → List D → A}
theorem Fits.among {κ : Type} {L σ : κ → Type} {R : ∀ c, List (L c) → σ c → σ c → Prop} {opens : ∀ c, σ c → ℕ → ℕ → C → Option (Bytes → X × (σ c → σ c))} (f : ∀ c, Fits (R c) (opens c)) :
    Fits (fun (l : List (Σ c, L c)) (u v : Σ c, σ c) => ∃ c l' u' v', l = l'.map (⟨c, ·⟩) ∧ u = ⟨c, u'⟩ ∧ v = ⟨c, v'⟩ ∧ R c l' u' v')
      fun τ k s c => raise (fun m (u : Σ c, σ c) => if h : u.1 = τ.1 then ⟨τ.1, m (h ▸ u.2)⟩ else u) (opens _ τ.2 k s c) := by
  rintro _ _ _ ⟨c, l, u, v, rfl, rfl, rfl, r⟩ k s b
  refine (f c l u v r k s b).raise ?_
  rintro m m' e _ _ _ ⟨c', l', u', v', rfl, rfl, rfl, r'⟩
  by_cases h : c' = c
  · subst h; exact ⟨_, l', m u', m' v', rfl, dif_pos rfl, dif_pos rfl, e _ _ _ r'⟩
  · exact ⟨_, l', u', v', rfl, dif_neg h, dif_neg h, r'⟩
theorem Fits.after {Y : Type} {first : RandomizedOracleAlgorithm Y} {S : Y → Table → ServiceSimulator I A B} {Q : ∀ x T, Opening (S x T) N D} {g : ∀ x T, Good (Q x T) join} {k : ∀ x T, Bits.Sealed (S x T) ask piece seat ok served bit most}
    (f : ∀ x T, Fits (g x T).Ahead (k x T).opens) : Fits (Good.after (first := first) g).Ahead (Bits.Sealed.after (first := first) k).opens := Fits.among (κ := Y × Table) fun c => f c.1 c.2
theorem Fits.beside {Y : Type} {R : L → σ → σ → Prop} {opens : σ → ℕ → ℕ → C → Option (Bytes → X × (σ → σ))} (f : Fits R opens) (live : Y → ℕ → Prop) :
    Fits (fun l (u v : Y × σ) => u.1 = v.1 ∧ R l u.2 v.2) fun τ k s c => if live τ.1 k then raise (fun m u => (u.1, m u.2)) (opens τ.2 k s c) else none := by
  rintro l ⟨y, u⟩ ⟨_, v⟩ ⟨⟨⟩, r⟩ k s c
  dsimp only; split; exacts [(f l u v r k s c).raise fun _ _ e _ _ _ r => ⟨r.1, e _ _ _ r.2⟩, .none]
section
variable {S : ServiceSimulator I A B} {O : Opening S N D} {g : Good O join} {k : Bits.Sealed S ask piece seat ok served bit most}
theorem Fits.begun {Y start} {o : S.State → ℕ → ℕ → C → Option (Bytes → X × (S.State → S.State))} (f : Fits g.Ahead o) : Fits (g.begun (X := Y) (start := start)).Ahead o := f
theorem Fits.via {F P A' N' D' start batch mode one file join' same} {o : S.State → ℕ → ℕ → C → Option (Bytes → X × (S.State → S.State))} (f : Fits g.Ahead o) :
    Fits (Good.via (F := F) (P := P) (A' := A') (N' := N') (C' := D') (start := start) (batch := batch) (mode := mode) (one := one) (file := file) g (join' := join') same).Ahead o := f
theorem Fits.via' {A' M P F start batch ok' served' first same} {R : L → S.State → S.State → Prop} (f : Fits R k.opens) :
    Fits R (Bits.Sealed.via (A' := A') k (M := M) (P := P) (F := F) (start := start) (batch := batch) (ok' := ok') (served' := served') first same).opens := f
end
variable [Inhabited I.Package] {S : ServiceSimulator I A B} {O : Opening S N D} {g : Good O join} {k : Bits.Sealed S ask piece seat ok served bit most} (f : Fits g.Ahead k.opens)
include f
theorem Fits.kept {blank} : Fits g.kept.Ahead (k.kept blank).opens := f.beside fun _ _ => True
theorem Fits.recast {M P F : Type} {R : Recast I M P F} {blind join' same leaves blank} : Fits (g.recast (R := R) blind (join' := join') same).Ahead (k.recast (R := R) leaves blank).opens := fun l u v r t s c => by
  refine (f.beside (Y := R.extension.remembering.State) (fun σ k => k < σ.2.2.length) l u.2 v.2 r.2 t s c).raise (up := fun m (σ : (R.simulator S).State) => (σ.1, m σ.2)) (up' := fun m σ => (σ.1, m σ.2)) ?_
  exact fun _ _ e _ _ _ r => ⟨r.1, e _ _ _ r.2⟩
theorem Fits.coming {ι Y : Type} [Nonempty Y] {see : I.Published → List I.BatchFile → ι → Y} {blank} : Fits (Coming.opening_good (see := see) g).Ahead (k.coming see blank).opens := by
  rintro l ⟨p, old, u⟩ ⟨_, _, v⟩ ⟨⟨⟩, ⟨⟩, r⟩ t s c
  refine .bind _ fun j => .bind _ fun c => (f _ u v r j s c).raise ?_
  exact fun _ _ e _ _ _ r => ⟨r.1, r.2.1, e _ _ _ r.2.2⟩
omit f
theorem Fits.ahead {W E Y : Type} {jobs : E → List (Ahead.Job W)} {made : E → List (W × Ahead.Mark) → Y} {read : I.Published → E} {n} {S : Ahead.Labels → ServiceSimulator I A B} {Q : ∀ L, Opening (S L) N D} {g : ∀ L, Good (Q L) join}
    {k : ∀ L, Bits.Sealed (S L) ask piece seat ok served bit most} (f : ∀ L, Fits (g L).Ahead (k L).opens) {blank} : Fits (Good.ahead (jobs := jobs) (made := made) (read := read) (n := n) g).Ahead (Bits.Sealed.ahead (jobs := jobs) (made := made) (read := read) (n := n) k blank).opens :=
  (Fits.among fun L => (f L).beside fun _ _ => True).beside fun _ _ => True
end

/-! ## The compiler's simulators -/
section
variable {T : ServiceTypes} {G V Secrets : Type} {Tape : T.Mode → Type} {protocol : T.Mode → Protocol T.Weights G V} (honest : Honest protocol Secrets Tape Report) {R : L → σ → σ → Prop} {set : Bytes × Digest → σ → σ}
  (lift : ∀ p, (∀ y ∈ ins [p], HasUse [24, 26] y) → ∀ l u v, R l u v → R l (set p u) (set p v))
include lift
theorem drafts_keep {a b : Bits.Drafts (protocol := protocol)} (e : Like a b) (j : ℕ) (s c) : Keeps R (a[j]?.bind fun d => setting set (slotOf honest d.1 s c)) (b[j]?.bind fun d => setting set (slotOf honest d.1 s c)) := by
  obtain ⟨u, v⟩ | ⟨d, d', x, u, v, same⟩ := e.at j <;> rw [u, v]; · exact .none
  rw [Option.bind_some, Option.bind_some, show slotOf honest d' s c = slotOf honest d s c from (congrArg (slotOf honest · s c) same.symm :)]
  simp only [setting, slotOf]; split; swap; · exact .none
  exact .some fun x => ⟨rfl, lift _ (List.forall_mem_singleton.2 ⟨24, by decide, _, rfl⟩)⟩
omit lift
theorem Fits.alone {h most small table} : Fits (alone_good honest h).Ahead (Bits.alone honest (most := most) small table).opens := fun l u v r k s c => by
  refine drafts_keep honest ?_ r.2.2 k s c
  exact fun p n _ _ _ r => ⟨r.1.other n, r.2⟩
end
section
variable (Y : Node Report) {R : L → σ → σ → Prop} {set : Bytes × Digest → σ → σ}
theorem turn_keeps (lift : ∀ p, (∀ y ∈ ins [p], HasUse [24, 26] y) → ∀ l u v, R l u v → R l (set p u) (set p v)) {u v} (e : Near Y u v) (k s c) : Keeps R (turnOf Y set u k s c) (turnOf Y set v k s c) := by
  rw [turnOf, turnOf, e.1]; exact .bind _ fun j => .bind _ fun c => drafts_keep Y.honest lift e.2.2 j s c
theorem Fits.linked {h most small table} : Fits (linked_good Y h).Ahead (Bits.linked Y.honest Y.later table Y.budget (most := most) small).opens := fun l u v r k s c => by
  refine turn_keeps Y ?_ r.2 k s c
  exact fun p n _ _ _ r => ⟨r.1.other n, r.2⟩
/-- For programs, beside the table of drawn answers. -/
abbrev tabled {P : Program I A B} (opens : P.State → ℕ → ℕ → C → Option (Bytes → X × (P.State → P.State))) (τ : P.State × Table) (k s c) := raise (fun m (u : P.State × Table) => (m u.1, u.2)) (opens τ.1 k s c)
theorem Fits.sealed {P : Program I A B} {ask} {piece : I.Part → ℕ → Option X} {seat ok served} {bit : B → ℕ → C} {most} {k : Laid P ask piece seat ok served bit most} {starts table} {R : L → P.State × Table → P.State × Table → Prop}
    (f : Fits R (tabled k.opens)) : Fits R (k.sealedFrom starts table).opens := f
theorem Fits.node {most small} : Fits (fun l (u v : Y.program.State) => Above l u.1 v.1 ∧ Near Y u.2 v.2) (Bits.node Y (most := most) small).opens := fun l u v r k s c => by
  refine turn_keeps Y ?_ r.2 k s c
  exact fun p n _ _ _ r => ⟨r.1.other n, r.2⟩
theorem Fits.program {h most small} : Fits (program_good Y h).Ahead (tabled (Bits.node Y (most := most) small).opens) := fun l u v r k s c => by
  refine (Fits.node Y l u.1 v.1 r.2 k s c).raise ?_
  exact fun _ _ e _ _ _ r => ⟨r.1, e _ _ _ r.2⟩
end
theorem Fits.all {n} {M : Fin n → Type} {P : ∀ i, Program (I.moded (M i)) A B} {Q : ∀ i, Opening (P i).simulator N D} {join : ∀ i, M i → N → List D → A} {g : ∀ i, Good (Q i) (join i)} {apart}
    {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ} {ok served} {bit : B → ℕ → C} {most} {k : ∀ i, Laid (P i) ask piece seat ok served bit most} (f : ∀ i, Fits (g i).Ahead (tabled (k i).opens)) : Fits (Good.all g apart).Ahead (tabled (Laid.all (I := I) k).opens) := by
  rintro l ⟨⟨u, who⟩, T⟩ ⟨⟨v, _⟩, _⟩ ⟨⟨⟩, ⟨⟩, r⟩ t s c
  simp only [tabled, Laid.all]
  obtain _ | i := who[t]?; · exact .none
  have := f i _ _ _ (r i) ((who.take t).count i) s c
  simp only [tabled, Option.bind_some] at this ⊢
  revert this; generalize (k i).opens (u i) _ s c = a; generalize (k i).opens (v i) _ s c = b
  cases a <;> cases b <;> rintro (e | _); · exact .none
  refine .some fun x => ⟨(e x).1, fun l u v r => ⟨r.1, r.2.1, fun j => ?_⟩⟩
  by_cases c : j = i
  · subst c; simp only [update_self]; exact (e x).2 _ _ _ (r.2.2 j)
  · simp only [update_of_ne c]; exact r.2.2 j
variable {Tail : Type}
theorem Fits.life (A : Life Report Tail) (y : A.Begun) {most small} : Fits (Beyond A y) (Bits.life A y (most := most) small).opens := fun l u v r k s c => by
  refine (Fits.node A.node (small := small) l u.2 v.2 ⟨r.1, r.2.2⟩ k s c).raise (up := fun m (σ : (A.program y).State) => (σ.1, m σ.2)) (up' := fun m σ => (σ.1, m σ.2)) ?_
  exact fun _ _ e _ _ _ r => let z := e _ _ _ ⟨r.1, r.2.2⟩; ⟨z.1, r.2.1, z.2⟩
variable [Fintype Tail] [Nonempty Tail] (S : Sites Report Tail)
theorem Fits.copies {most small Y start} : Fits (fun (l : List (ℕ × Points)) u v => u.2 = v.2 ∧ ∀ e, Beyond (S.life e) (S.life e).any (l.map (only e)) (u.1 e) (v.1 e)) (Bits.copies S (most := most) small (X := Y) start).opens := by
  rintro l ⟨u, who⟩ ⟨v, _⟩ ⟨⟨⟩, r⟩ k s c
  refine .bind _ fun e => (Fits.life _ _ _ _ _ (r e) _ s c).raise fun m m' k l u v r => ⟨r.1, fun i => ?_⟩
  by_cases c : i = e
  · subst c; simp only [update_self]; exact k _ _ _ (r.2 i)
  · simp only [update_of_ne c]; exact r.2 i
theorem Fits.sites {h most small} : Fits (sites_good S h).Ahead (tabled (Bits.sites S (most := most) small).opens) := by
  rintro l ⟨⟨w, u⟩, T⟩ ⟨⟨_, v⟩, _⟩ ⟨⟨⟨⟩, e, ⟨⟩⟩, -, r⟩ k s c
  refine Keeps.raise (R := fun (l : List (ℕ × Points)) (u v : S.program.State) => u.1 = v.1 ∧ u.2.2 = v.2.2 ∧ ∀ e, Beyond (S.life e) (S.life e).any (l.map (only e)) (u.2.1 e) (v.2.1 e))
    (.bind _ fun j => (Fits.copies S l u v ⟨e, r⟩ j s c).raise ?_) ?_
  exacts [fun _ _ k _ _ _ r => ⟨r.1, k _ _ _ r.2⟩, fun _ _ k _ _ _ r => let z := k _ _ _ ⟨r.1.1, r.1.2.1, r.2.2⟩; ⟨⟨z.1, z.2.1, r.1.2.2⟩, r.2.1, z.2.2⟩]
theorem Fits.joint {h most small Y first} {more : _ → RandomizedOracleAlgorithm Y} : Fits (sites_good S h).Ahead (tabled (Bits.joint S (most := most) small first more).opens) := Fits.sites S
end FlashProve.Compiler.Later
