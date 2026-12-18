-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsSkip.lean: parties that pass some turns on, or work before and after a turn, can open slot by slot if the one below can. After KL/BitsLifts. -/
import KL.BitsLifts
import KL.FinalRingBegunGame
import KL.AgainHeld
import KL.Tries
import KL.YardFront
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Bits
open VerifiableInference Prob Later OwnSlot Function Star
local notation "RA" => RandomizedOracleAlgorithm
variable {I : Interface} {A A' B B' X C C' E M P F Q : Type} {ask : I.Ask} {piece : I.Part → ℕ → Option X} {seat : I.Package → Option ℕ} {ok : A → Prop} {served : A → List ℕ} {bit : B → ℕ → C} {most : ℕ}
/-- Which turn below a turn stands for; no two stand for one. -/
structure Book (E : Type) where
  place : E → ℕ → Option ℕ
  Fine : E → Prop
  one : ∀ {e t t' j}, Fine e → place e t = some j → place e t' = some j → t = t'
namespace Book
variable (c : Book E)
def Next (e e' : E) : Prop := c.Fine e → c.Fine e' ∧ ∀ t j, c.place e t = some j → c.place e' t = some j
def turns (e : E) (K : Set ℕ) : Set ℕ := {j | ∃ t ∈ K, c.place e t = some j}
variable {c} {e e' : E} {K K' : Set ℕ}
theorem mono (le : K ⊆ K') : c.turns e K ⊆ c.turns e K' := fun _ ⟨t, m, u⟩ => ⟨t, le m, u⟩
theorem more (n : c.Next e e') (f : c.Fine e) : c.turns e K ⊆ c.turns e' K := fun _ ⟨t, m, u⟩ => ⟨t, m, (n f).2 _ _ u⟩
theorem new {t j} (f : c.Fine e) (u : c.place e t = some j) (n : t ∉ K) : j ∉ c.turns e K ∧ insert j (c.turns e K) ⊆ c.turns e (insert t K) :=
  ⟨fun ⟨_, m, v⟩ => n (c.one f v u ▸ m), Set.insert_subset ⟨t, .inl rfl, u⟩ (mono (Set.subset_insert ..))⟩
def same (E : Type) : Book E := ⟨fun _ => some, fun _ => True, fun _ a b => Option.some.inj (a.trans b.symm)⟩
theorem same_next : (same E).Next e e' := fun _ => ⟨trivial, fun _ _ => id⟩
def log {κ : Type} [DecidableEq κ] (i : κ) (who : E → List κ) : Book E where
  place e t := if (who e)[t]? = some i then some (((who e).take t).count i) else none
  Fine _ := True
  one _ a b := let ⟨a, a'⟩ := Option.ite_none_right_eq_some.1 a; let ⟨b, b'⟩ := Option.ite_none_right_eq_some.1 b; Laid.count_ne a b (Option.some.inj (a'.trans b'.symm))
theorem log_next {κ : Type} [DecidableEq κ] {i x : κ} {who : E → List κ} (u : who e' = who e ++ [x]) : (log i who).Next e e' := fun _ => ⟨trivial, fun t j a => by
  obtain ⟨a, a'⟩ := Option.ite_none_right_eq_some.1 a; have lt := (List.getElem?_eq_some_iff.1 a).1
  simp only [log, u, List.getElem?_append_left lt, List.take_append_of_le_length lt.le, a, if_true, a']⟩
def tries : Book KL.TryBook := ⟨fun l t => l.getD t none, fun l => KL.Tried.Low l ∧ ∀ t t' j, l.getD t none = some j → l.getD t' none = some j → t = t', fun f => f.2 _ _ _⟩
theorem tries_next (l : KL.TryBook) (k) : tries.Next l (l.enter k) := fun f => by
  have low t j (a : l.getD t none = some j) : t < l.length := by_contra fun c => by rw [List.getD_eq_default _ _ (not_lt.1 c)] at a; cases a
  have at' t j (a : (l.enter k).getD t none = some j) : (l.getD t none = some j ∧ j < l.left) ∨ t = l.length ∧ j = l.left := by
    by_cases lt : t < l.length
    · rw [KL.TryBook.enter, List.getD_append _ _ _ _ lt] at a; exact .inl ⟨a, f.1 j (by rw [← a, List.getD_eq_getElem _ _ lt]; exact List.getElem_mem _)⟩
    rw [KL.TryBook.enter, List.getD_append_right _ _ _ _ (not_lt.1 lt)] at a
    rcases e : t - l.length with _ | n <;> rw [e] at a; swap; · cases a
    cases k <;> cases a; exact .inr ⟨by omega, rfl⟩
  refine ⟨⟨f.1.enter k, fun t t' j a b => ?_⟩, fun t j a => (List.getD_append _ _ _ _ (low t j a)).trans a⟩
  obtain a | a := at' t j a <;> obtain b | b := at' t' j b
  exacts [f.2 _ _ _ a.1 b.1, by omega, by omega, by omega]
end Book
abbrev atop (I : Interface) (M P F Q : Type) : Interface := ⟨M, P, F, Q, I.Ask, I.Part⟩
theorem Above.idle {α β : Type} {up : (α → α) → β → β} {H H₀} (k : Above up H H₀) {x : List Bytes} {o : ℕ → Option (Bytes → X × (β → β))} (no : ∀ s, o s = none) :
    Above up ({e ∈ H | e.1 ∉ x} ∪ {e | ∃ s, ∃ f ∈ o s, e = (x.getD s [], (f (x.getD s [])).2)}) H₀ := by rintro e (m | ⟨s, _, m, _⟩); exacts [k e m.1, by rw [no] at m; cases m]
namespace Sealed
variable {S : ServiceSimulator I A B} (g : Sealed S ask piece seat ok served bit most)
/-- **A party that passes some turns on** and answers the others itself. -/
def skipping {U : ServiceSimulator (atop I M P F Q) (Option A) (Option B)} {seat'} (c : Book E) (mk : E × S.State ≃ U.State)
    (start : ∀ n, ∃ n', ∃ f : _ → _ → P × E, U.start n = ((S.start n').map fun x => (x.1, (f x.1 x.2.1).1, mk ((f x.1 x.2.1).2, x.2.2))) ∧ ∀ a b, c.Fine (f a b).2)
    (query : ∀ e σ y, U.query (mk (e, σ)) y = (S.query σ y).map fun x => (x.1, mk (e, x.2)))
    (batch : ∀ e m l a, (∃ m', ∃ a' ∈ a, ∃ (f : _ → F × E) (pack : _ → Q), (∀ σ, U.batch (mk (e, σ)) m l a = (S.batch σ m' l a').map fun x => ((f x.1).1, pack ∘ x.2.1, mk ((f x.1).2, x.2.2))) ∧ (∀ y, c.Next e (f y).2) ∧ ∀ p, seat' (pack p) = seat p) ∨
      ∃ f p e', (∀ σ, U.batch (mk (e, σ)) m l a = .pure (f, p, mk (e', σ))) ∧ c.Next e e' ∧ ∀ i, seat' (p i) = none)
    (part : ∀ e σ k b, U.part (mk (e, σ)) k ask b = let no := .pure (none, mk (e, σ)); (c.place e k).elim no fun j => b.elim no fun b => (S.part σ j ask b).map fun x => (x.1, mk (e, x.2))) :
    Sealed U ask piece seat' (∀ a ∈ ·, ok a) (·.elim [] served) (fun b s => b.map (bit · s)) most :=
  let up (m : S.State → S.State) (σ : U.State) := mk ((mk.symm σ).1, m (mk.symm σ).2)
  { opens τ k s b := (c.place (mk.symm τ).1 k).bind fun j => b.bind fun b => raise up (g.opens (mk.symm τ).2 j s b)
    Ahead K Z H σ τ := ∃ e σ' τ' H₀, σ = mk (e, σ') ∧ τ = mk (e, τ') ∧ c.Fine e ∧ Above up H H₀ ∧ g.Ahead (c.turns e K) Z H₀ σ' τ'
    mono := fun ⟨e, σ, τ, H₀, a, b, f, u, r⟩ x y z => ⟨e, σ, τ, H₀, a, b, f, fun e m => u e (z m), g.mono r (Book.mono x) y .rfl⟩
    start n := let ⟨n', f, e, v⟩ := start n; .of ((g.start n').map (by
      rintro ⟨_, _, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩; exact ⟨rfl, rfl, _, σ, τ, ∅, rfl, rfl, v .., nofun, g.mono r (Set.empty_subset _) .rfl .rfl⟩)) e e
    query := by rintro K Z H _ _ y ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩ n; rw [query, query]; exact (g.query y r n).map fun _ _ k => ⟨k.1, e, _, _, H₀, rfl, rfl, f, u, k.2⟩
    batch := by
      rintro K Z H _ _ m l a ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩
      obtain ⟨m', a', -, w, pack, v, n, -⟩ | ⟨w, p, e', v, n, -⟩ := batch e m l a <;> rw [v, v]
      · refine (g.batch m' l a' r).map ?_
        rintro ⟨y, _, _⟩ ⟨_, _, _⟩ ⟨⟨⟩, ⟨⟩, r⟩; exact ⟨rfl, rfl, _, _, _, H₀, rfl, rfl, (n y f).1, u, g.mono r (Book.more (n y) f) .rfl .rfl⟩
      · exact .pure ⟨rfl, rfl, _, _, _, H₀, rfl, rfl, (n f).1, u, g.mono r (Book.more n f) .rfl .rfl⟩
    seats τ m l a fine y u i s w := by
      obtain ⟨⟨e, τ⟩, rfl⟩ := mk.surjective τ
      obtain ⟨m', a', ⟨⟩, _, pack, v, -, n⟩ | ⟨_, p, e', v, -, n⟩ := batch e m l a <;> rw [v] at u
      · obtain ⟨y, u₀, rfl⟩ := (PMF.mem_support_map_iff ..).1 u; exact g.seats _ _ _ _ (fine _ rfl) y u₀ i s ((n _).symm.trans w)
      · cases (PMF.mem_support_pure_iff ..).1 u; cases (n i).symm.trans w
    part := by
      rintro K Z H _ _ k b ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩ n
      simp only [part, Equiv.symm_apply_apply]
      have r' x := g.mono r (Book.mono (Set.subset_insert k K)) (Set.subset_union_left (t := x)) .rfl
      rcases p : c.place e k with _ | j; · exact idle fun x _ => ⟨fun _ => rfl, e, σ, τ, H₀, rfl, rfl, f, u.idle fun _ => rfl, r' _⟩
      obtain _ | b := b; · exact idle fun x _ => ⟨fun _ => rfl, e, σ, τ, H₀, rfl, rfl, f, u.idle fun _ => rfl, r' _⟩
      refine .of ((g.part j b r (Book.new f p n).1).map (g := id) fun _ x k a => ?_) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k a).1 s).trans (raise_fst ..).symm, e, _, _, _, rfl, rfl, f, u.more fun _ => .inl rfl, g.mono (k a).2 (Book.new f p n).2 .rfl .rfl⟩
    few τ k s b v := by
      obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; obtain ⟨i, -, v⟩ := Option.bind_eq_some_iff.1 v; obtain ⟨b, -, v⟩ := Option.bind_eq_some_iff.1 v
      exact g.few _ _ s b (by simpa using Option.isSome_of_mem v)
    lay := by rintro K Z H _ _ x m ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩ v; obtain ⟨m₀, v, ⟨⟩⟩ := u _ v; exact ⟨e, _, _, H₀, rfl, by simp only [up, Equiv.symm_apply_apply], f, u, g.lay r v⟩ }
def coming [Inhabited I.Package] {ι Y : Type} [Nonempty Y] (see : I.Published → List I.BatchFile → ι → Y) (blank : seat default = none := by rfl) :
    Sealed (S.coming see) ask piece seat (∀ a ∈ ·, ok a) (·.elim [] served) (fun b s => b.map (bit · s)) most :=
  g.skipping (.log true (·.2)) (Equiv.prodAssoc ..) (fun n => ⟨n, fun _ p => ((), (p, []), []), rfl, fun _ _ => trivial⟩) (fun _ _ _ => rfl)
    (fun e => fun
      | .inl m, _, some a => .inl ⟨m, a, rfl, fun y => (.inl y, (e.1.1, e.1.2 ++ [y]), e.2 ++ [true]), id, fun _ => rfl, fun _ => Book.log_next rfl, fun _ => rfl⟩
      | .inl _, _, none => .inr ⟨.inr Classical.ofNonempty, default, (e.1, e.2 ++ [false]), fun _ => rfl, Book.log_next rfl, fun _ => blank⟩
      | .inr i, _, _ => .inr ⟨.inr (see e.1.1 e.1.2 i), default, (e.1, e.2 ++ [false]), fun _ => rfl, Book.log_next rfl, fun _ => blank⟩)
    fun e σ k b => by show (match Kits.placed e.2 k, b with | some _, some _ => _ | _, _ => _) = (Kits.placed e.2 k).elim _ _; cases Kits.placed e.2 k <;> cases b <;> rfl
def waiting (W : Type) (n : ℕ) : Sealed (KL.Withheld.waiting W n S) ask piece (·.bind seat) (∀ a ∈ ·, ok a) (·.elim [] served) (fun b s => b.map (bit · s)) most :=
  g.skipping (.log true id) (Equiv.refl _) (fun _ => ⟨n, fun _ p => (p, []), rfl, fun _ _ => trivial⟩) (fun _ _ _ => rfl)
    (fun e => fun
      | .release m _, _, some a => if c : e.count true < n then .inl ⟨m, a, rfl, fun y => (.inl y, e ++ [true]), some, fun _ => if_pos c, fun _ => Book.log_next rfl, fun _ => rfl⟩
        else .inr ⟨_, _, e ++ [false], fun _ => if_neg c, Book.log_next rfl, fun _ => rfl⟩
      | .release .., _, none | .prove _, _, _ | .trial _, _, _ | .lose _, _, _ | .work _, _, _ => .inr ⟨_, _, e ++ [false], fun _ => rfl, Book.log_next rfl, fun _ => rfl⟩)
    fun e σ k b => by show (match KL.Withheld.leftAt e k, b with | some _, some _ => _ | _, _ => _) = (KL.Withheld.leftAt e k).elim _ _; cases KL.Withheld.leftAt e k <;> cases b <;> rfl
def tried : Sealed (KL.triedSimulator S) ask piece (·.bind seat) (∀ a ∈ ·, ok a) (·.elim [] served) (fun b s => b.map (bit · s)) most :=
  g.skipping .tries (Equiv.prodComm ..) (fun n => ⟨n, fun _ p => (p, []), rfl, fun _ _ => ⟨nofun, nofun⟩⟩) (fun _ _ _ => rfl)
    (fun e m _ => fun
      | some a => .inl ⟨m.1, a, rfl, fun y => (some y, e.enter true), some, fun _ => rfl, fun _ => Book.tries_next _ _, fun _ => rfl⟩
      | none => .inr ⟨_, _, e.enter false, fun _ => rfl, Book.tries_next _ _, fun _ => rfl⟩)
    fun e σ k b => by show (match e.getD k none, b with | some _, some _ => _ | _, _ => _) = (e.getD k none).elim _ _; cases e.getD k none <;> cases b <;> rfl
omit g in
def begun [Inhabited I.Package] {n} {M : Fin n → Type} {S : ServiceSimulator (I.kits M) A B} (g : Sealed S ask piece seat ok served bit most) (blank : seat default = none := by rfl) :
    Sealed S.begun ask piece seat (∀ a ∈ ·, ok a) (·.elim [] served) (fun b s => b.map (bit · s)) most :=
  g.skipping (.log true (·.2)) (Equiv.prodAssoc ..) (fun n => ⟨n, fun _ p => ((), p, []), rfl, fun _ _ => trivial⟩) (fun _ _ _ => rfl)
    (fun e => fun
      | .inl m, _, some a => .inl ⟨m, a, rfl, fun y => (.inl y, e.1, e.2 ++ [true]), id, fun _ => rfl, fun _ => Book.log_next rfl, fun _ => rfl⟩
      | .inl ⟨i, _⟩, _, none | .inr i, _, _ => .inr ⟨.inr (e.1 i), default, (e.1, e.2 ++ [false]), fun _ => rfl, Book.log_next rfl, fun _ => blank⟩)
    fun e σ k b => by show (match Kits.placed e.2 k, b with | some _, some _ => _ | _, _ => _) = (Kits.placed e.2 k).elim _ _; cases Kits.placed e.2 k <;> cases b <;> rfl
/-- The programs in front ask for no seal of bits, and leave slots and openings as they are. -/
structure _root_.VerifiableInference.Front.Leaves (w : Front I M P F) (piece : I.Part → ℕ → Option X) (seat : I.Package → Option ℕ) : Prop where
  call : ∀ σ m, (w.call σ m).asExperimentStep.AsksOnly (¬ HasUse [24, 26] ·)
  file : ∀ σ m f, (w.file σ m f).asExperimentStep.AsksOnly (¬ HasUse [24, 26] ·) ∧ (w.file σ m f).asExperimentStep.Always fun z => ∀ p, seat (z.2.1 p) = seat p
  part : ∀ f p, piece (w.part f p) = piece p
def fronted {w : Front I M P F} (leaves : w.Leaves piece seat) : Sealed (w.bare S) ask piece seat ok served bit most :=
  let up (m : S.State → S.State) (σ : (w.bare S).State) : (w.bare S).State := (σ.1, σ.2.1, m σ.2.2)
  have off {α K Z H σ τ} {a : RA α} (u : a.AsksOnly (¬ HasUse [24, 26] ·)) := answered (R := g.Ahead K Z H) (fun σ τ y r v => g.query y r (miss_of v)) a σ τ u
  { opens τ k s c := τ.2.1[k]?.bind fun _ => raise up (g.opens τ.2.2 k s c)
    Ahead K Z H σ τ := σ.1 = τ.1 ∧ σ.2.1 = τ.2.1 ∧ ∃ H₀, Above up H H₀ ∧ g.Ahead K Z H₀ σ.2.2 τ.2.2
    mono := fun ⟨a, b, H₀, u, r⟩ x y z => ⟨a, b, H₀, fun e m => u e (z m), g.mono r x y .rfl⟩
    start n := (g.start n).map (by rintro ⟨_, _, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩; exact ⟨rfl, rfl, rfl, rfl, ∅, nofun, r⟩)
    query := fun y ⟨a, b, H₀, u, r⟩ n => (g.query y r n).map fun _ _ k => ⟨k.1, a, b, H₀, u, k.2⟩
    batch := by
      rintro K Z H ⟨s, f, σ⟩ ⟨_, _, τ⟩ m l a ⟨⟨⟩, ⟨⟩, H₀, u, r⟩
      refine (off (leaves.call s m) r).bind ?_
      rintro ⟨c, σ⟩ ⟨_, τ⟩ ⟨⟨⟩, r⟩
      refine (g.batch _ l a r).bind ?_
      rintro ⟨y, p, σ⟩ ⟨_, _, τ⟩ ⟨⟨⟩, ⟨⟩, r⟩
      refine (off (leaves.file ..).1 r).map ?_
      rintro ⟨c, σ⟩ ⟨_, τ⟩ ⟨⟨⟩, r⟩
      exact ⟨rfl, rfl, rfl, rfl, H₀, u, r⟩
    seats τ m l a fine v u i s e := by
      obtain ⟨_, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨y, u₀, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨z, u₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 u
      exact g.seats _ _ _ _ fine y u₀ i s ((always_answered (leaves.file ..).2 z u₁ _).symm.trans e)
    part := by
      rintro K Z H ⟨s, f, σ⟩ ⟨_, _, τ⟩ k b ⟨⟨⟩, ⟨⟩, H₀, u, r⟩ n
      refine .of ((g.part k b r n).map (g := id) fun y x v a => ?_) rfl (PMF.map_id _).symm
      refine ⟨fun t => ?_, rfl, rfl, _, u.more fun _ => ?_, (v a).2⟩ <;> dsimp only <;> cases f[k]?
      exacts [rfl, .trans (by cases y.1; exacts [rfl, congrFun (leaves.part ..) t]) (((v a).1 t).trans (raise_fst ..).symm), .inr rfl, .inl rfl]
    few τ k s c v := by obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; obtain ⟨i, -, v⟩ := Option.bind_eq_some_iff.1 v; exact g.few _ _ s c (by simpa using Option.isSome_of_mem v)
    lay := by rintro K Z H σ τ x m ⟨a, b, H₀, u, r⟩ e; obtain ⟨m₀, v, ⟨⟩⟩ := u _ e; exact ⟨a, b, H₀, u, g.lay r v⟩ }
def front [Inhabited I.Package] {w : Front I M P F} (leaves : w.Leaves piece seat) (blank : seat default = none := by rfl) : Sealed (w.simulator S) ask piece seat ok served bit most := kept (I := I.as M P F) (g.fronted leaves) blank
end Sealed
namespace Laid
variable {D : Program I A B} (g : Laid D ask piece seat ok served bit most) {U : Program (atop I M P F Q) A' B'} {seat' : Q → Option ℕ} {ok' : A' → Prop} {served' : A' → List ℕ} {bit' : B' → ℕ → C'} {W : Type}
/-- A program that works before and after a turn of the one below, or in its place, and reads of it only what openings leave alone. -/
structure Around (U : Program (atop I M P F Q) A' B') (seat' : Q → Option ℕ) (ok' : A' → Prop) (served' : A' → List ℕ) (bit' : B' → ℕ → C') (E W : Type) where
  book : Book E
  mk' : E × D.State ≃ U.State
  see : D.State → W
  sees : ∀ {K Z H σ τ}, g.Ahead K Z H σ τ → see σ = see τ
  down : B' → Option B
  drop : C' → Option C
  downs : ∀ b s, drop (bit' b s) = (down b).map (bit · s)
  laid : ∀ e σ, U.laid (mk' (e, σ)) = D.laid σ
  batch : ∀ e m l a, (∃ (α : Type) (pre : RA α) (m' : α → I.Mode) (a' : A) (post : α → W → W → I.BatchFile → RA (F × E)) (pack : _ → Q),
      (∀ σ, U.batch (mk' (e, σ)) m l a = pre.bind fun c => (D.batch σ (m' c) l a').bind fun y => (post c (see σ) (see y.2.2) y.1).bind fun z => .done (z.1, pack ∘ y.2.1, mk' (z.2, y.2.2))) ∧
      (∀ c w w' y, (post c w w' y).Always fun z => book.Next e z.2) ∧ (∀ p, seat' (pack p) = seat p) ∧ (ok' a → ok a' ∧ served a' ⊆ served' a)) ∨
    ∃ (pre : RA (F × E)) (p : Q), (∀ σ, U.batch (mk' (e, σ)) m l a = pre.bind fun z => .done (z.1, fun _ => p, mk' (z.2, σ))) ∧ (pre.Always fun z => book.Next e z.2) ∧ seat' p = none
  part : ∀ e σ k b, U.part (mk' (e, σ)) k ask b = let no := .done (none, mk' (e, σ)); (book.place e k).elim no fun j => (down b).elim no fun b => (D.part σ j ask b).bind fun x => .done (x.1, mk' (e, x.2))
variable {g} (c : g.Around U seat' ok' served' bit' E W)
def Around.above : Laid U ask piece seat' ok' served' bit' most :=
  let up (m : D.State → D.State) (σ : U.State) := c.mk' ((c.mk'.symm σ).1, m (c.mk'.symm σ).2)
  { opens τ k s b := (c.book.place (c.mk'.symm τ).1 k).bind fun j => (c.drop b).bind fun b => raise up (g.opens (c.mk'.symm τ).2 j s b)
    Ahead K Z H σ τ := ∃ e σ' τ' H₀, σ = c.mk' (e, σ') ∧ τ = c.mk' (e, τ') ∧ c.book.Fine e ∧ Above up H H₀ ∧ g.Ahead (c.book.turns e K) Z H₀ σ' τ'
    mono := fun ⟨e, σ, τ, H₀, a, b, f, u, r⟩ x y z => ⟨e, σ, τ, H₀, a, b, f, fun e m => u e (z m), g.mono r (Book.mono x) y .rfl⟩
    laid := by rintro K Z H _ _ y ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩ n; rw [c.laid, c.laid]; exact g.laid y r n
    batch := by
      rintro K Z H _ _ m l a T ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩
      obtain ⟨_, pre, m', a', post, pack, v, n, -⟩ | ⟨pre, p, v, n, -⟩ := c.batch e m l a <;> simp only [v, lazily, answeredBy_map'] <;> try simp only [answeredBy_bind]
      · refine .both fun z => (g.batch _ l a' _ r).bind ?_
        rintro ⟨⟨y, _, σ'⟩, _⟩ ⟨⟨_, _, τ'⟩, _⟩ ⟨⟨⟩, ⟨⟩, ⟨⟩, r'⟩
        rw [c.sees r, c.sees r']
        refine (supported _).bind ?_
        rintro w _ ⟨rfl, s⟩; have n := always_answered (n ..) w s
        exact .pure ⟨rfl, rfl, rfl, _, _, _, H₀, rfl, rfl, (n f).1, u, g.mono r' (Book.more n f) .rfl .rfl⟩
      · refine (supported _).map ?_
        rintro w _ ⟨rfl, s⟩; have n := always_answered n w s
        exact ⟨rfl, rfl, rfl, _, _, _, H₀, rfl, rfl, (n f).1, u, g.mono r (Book.more n f) .rfl .rfl⟩
    seats τ m l a fine := by
      obtain ⟨⟨e, τ⟩, rfl⟩ := c.mk'.surjective τ
      obtain ⟨_, pre, m', a', post, pack, v, -, n, k⟩ | ⟨pre, p, v, -, n⟩ := c.batch e m l a <;> rw [v]
      · exact always_then _ fun _ => always_bind (fun y u => always_then _ fun _ => by exact fun i s w => (k fine).2 (u i s ((n _).symm.trans w))) (g.seats _ _ _ _ (k fine).1)
      · exact always_then _ fun _ => by exact fun i s w => nomatch n.symm.trans w
    part := by
      rintro K Z H _ _ k b T ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩ n
      simp only [c.part, c.downs, Equiv.symm_apply_apply]
      have r' x := g.mono r (Book.mono (Set.subset_insert k K)) (Set.subset_union_left (t := x)) .rfl
      rcases p : c.book.place e k with _ | j; · exact idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, e, σ, τ, H₀, rfl, rfl, f, u.idle fun _ => rfl, r' _⟩⟩
      obtain _ | b := c.down b; · exact idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, e, σ, τ, H₀, rfl, rfl, f, u.idle fun _ => rfl, r' _⟩⟩
      simp only [Option.elim_some, lazily, answeredBy_map']
      refine .of ((g.part j b T r (Book.new f p n).1).map (g := id) fun _ x k => ⟨k.1, fun a => ?_⟩) rfl (PMF.map_id _).symm
      exact ⟨fun s => ((k.2 a).1 s).trans (raise_fst ..).symm, e, _, _, _, rfl, rfl, f, u.more fun _ => .inl rfl, g.mono (k.2 a).2 (Book.new f p n).2 .rfl .rfl⟩
    few τ k s b v := by
      obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; obtain ⟨i, -, v⟩ := Option.bind_eq_some_iff.1 v; obtain ⟨b, -, v⟩ := Option.bind_eq_some_iff.1 v
      exact g.few _ _ s b (by simpa using Option.isSome_of_mem v)
    lay := by rintro K Z H _ _ x m ⟨e, σ, τ, H₀, rfl, rfl, f, u, r⟩ v; obtain ⟨m₀, v, ⟨⟩⟩ := u _ v; exact ⟨e, _, _, H₀, rfl, by simp only [up, Equiv.symm_apply_apply], f, u, g.lay r v⟩ }
theorem Around.fresh (e σ) (f : c.book.Fine e) (k : g.Ahead ∅ ∅ ∅ σ σ) : c.above.Ahead ∅ ∅ ∅ (c.mk' (e, σ)) (c.mk' (e, σ)) := ⟨e, σ, σ, ∅, rfl, rfl, f, nofun, g.mono k (Set.empty_subset _) .rfl .rfl⟩
end Laid
end FlashProve.Compiler.Bits
