-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/BitsYard.lean: the programs for sites that join on the way can open slot by slot, also beside roots. After KL/BitsKeys. -/
import KL.BitsKeys
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Bits
open VerifiableInference Prob Later OwnSlot Function Star Yard
local notation "RA" => RandomizedOracleAlgorithm
local notation "Table" => VerifiableInference.Table
section
variable {ι : Type} {α β γ : ι → Type} {δ : Type} {K K' : Set ℕ} {who : List (Option (ι × ℕ))} {joined joined' : List ι}
/-- A site has the same drafts on both sides; the open ones belong to turns in K. -/
def Both (K : Set ℕ) (who : List (Option (ι × ℕ))) (joined : List ι) (i : ι) (a b : Option (α i × β i × List (γ i × Option δ))) : Prop := (a = none ∧ b = none ∧ ∀ n, some (i, n) ∉ who) ∨
  ∃ t y l l', a = some (t, y, l) ∧ b = some (t, y, l') ∧ i ∈ joined ∧ Shut {n | ∃ k ∈ K, who[k]? = some (some (i, n))} l l' ∧ ∀ n, some (i, n) ∈ who → n < l.length
def Sites (K : Set ℕ) (who : List (Option (ι × ℕ))) (joined : List ι) (s s' : ∀ i, Option (α i × β i × List (γ i × Option δ))) : Prop :=
  (∀ (t t' : ℕ) w, who[t]? = some (some w) → who[t']? = some (some w) → t = t') ∧ ∀ i, Both K who joined i (s i) (s' i)
theorem Shut.mono {α β : Type} {a b : List (α × Option β)} (k : Shut K a b) (le : K ⊆ K') : Shut K' a b := ⟨k.1, fun j e m u => le (k.2 j e m u)⟩
theorem Shut.longer {α β : Type} {a b : List (α × Option β)} {i x} (k : Shut {n | ∃ k ∈ K, who[k]? = some (some (i, n))} a b) : Shut {n | ∃ k ∈ K, (who ++ [x])[k]? = some (some (i, n))} a b :=
  k.mono fun _ ⟨t, m, e⟩ => ⟨t, m, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e⟩
theorem Both.mono {i} {a b : Option (α i × β i × List (γ i × Option δ))} (k : Both K who joined i a b) (le : K ⊆ K') : Both K' who joined i a b :=
  k.imp_right fun ⟨t, y, l, l', p, q, r, u, v⟩ => ⟨t, y, l, l', p, q, r, u.mono fun _ ⟨t, m, e⟩ => ⟨t, le m, e⟩, v⟩
theorem Both.more {i} {a b : Option (α i × β i × List (γ i × Option δ))} (k : Both K who joined i a b) {x} (no : ∀ n, some (i, n) ≠ x) (sub : joined ⊆ joined') : Both K (who ++ [x]) joined' i a b :=
  k.imp (fun ⟨p, q, r⟩ => ⟨p, q, fun n => by simp [r n, no n]⟩) fun ⟨t, y, l, l', p, q, r, u, v⟩ => ⟨t, y, l, l', p, q, sub r, u.longer, fun n m => v n (by simpa [no n] using m)⟩
variable {s s' : ∀ i, Option (α i × β i × List (γ i × Option δ))} (k : Sites K who joined s s')
include k
theorem Sites.once {x} (new : x.isSome → x ∉ who) (t t' : ℕ) (w) (a : (who ++ [x])[t]? = some (some w)) (b : (who ++ [x])[t']? = some (some w)) : t = t' := by
  have one t (a : (who ++ [x])[t]? = some (some w)) : who[t]? = some (some w) ∨ t = who.length ∧ some w ∉ who := by
    by_cases lt : t < who.length; · exact .inl ((List.getElem?_append_left lt).symm.trans a)
    have := (List.getElem?_eq_some_iff.1 a).1; rw [List.getElem?_append_right (not_lt.1 lt)] at a
    cases List.mem_singleton.1 (List.mem_of_getElem? a); exact .inr ⟨by simp at this; omega, new rfl⟩
  obtain a | a := one t a <;> obtain b | b := one t' b
  exacts [k.1 _ _ _ a b, absurd (List.mem_of_getElem? a) b.2, absurd (List.mem_of_getElem? b) a.2, a.1.trans b.1.symm]
theorem Sites.pass : Sites K (who ++ [none]) joined s s' := ⟨k.once nofun, fun i => (k.2 i).more nofun (List.Subset.refl _)⟩
theorem Sites.step {i x} (own : ∀ w ∈ x, w.1 = i ∧ x ∉ who) (sub : joined ⊆ joined') {a b} (new : Both K (who ++ [x]) joined' i a b) : Sites K (who ++ [x]) joined' (update s i a) (update s' i b) :=
  ⟨k.once fun u => let ⟨w, e⟩ := Option.isSome_iff_exists.1 u; (own w e).2, fun j => by
    by_cases c : j = i; · subst c; simpa only [update_self] using new
    simp only [update_of_ne c]; exact (k.2 j).more (fun n e => c (own _ e.symm).1) sub⟩
end
section
variable {σ : Type} {set : ℕ → Bytes × Digest → σ → σ} {Z Z' H H'} {L L' : ℕ → Table}
/-- Several tables, each with salts of its own. -/
def Many (set : ℕ → Bytes × Digest → σ → σ) (Z : Set Bytes) (H : Set (Bytes × (σ → σ))) (L L' : ℕ → Table) : Prop := ∃ (Z₀ : ℕ → Set Bytes) (G : ℕ → Set (Bytes × (σ → σ))),
  (∀ e, Z₀ e ⊆ Z ∧ ∃ H₀, Sets (set e) (G e) H₀ ∧ Under (Z₀ e) H₀ (L e) (L' e)) ∧ ∀ h ∈ H, ∃ e, h ∈ G e ∧ ∀ e' ≠ e, h.1 ∉ Z₀ e'
theorem Many.mono (k : Many set Z H L L') (a : Z ⊆ Z') (b : H' ⊆ H) : Many set Z' H' L L' := let ⟨Z₀, G, r, v⟩ := k; ⟨Z₀, G, fun e => ⟨(r e).1.trans a, (r e).2⟩, fun h m => v h (b m)⟩
theorem Many.other (k : Many set Z H L L') {e T T'} (u : ∀ Z H, Under Z H (L e) (L' e) → Under Z H T T') : Many set Z H (update L e T) (update L' e T') := let ⟨Z₀, G, r, v⟩ := k; ⟨Z₀, G, fun j => ⟨(r j).1, by
  by_cases c : j = e; · subst c; simp only [update_self]; exact (r j).2.imp fun _ => And.imp_right (u _ _)
  simp only [update_of_ne c]; exact (r j).2⟩, v⟩
theorem Many.more (k : Many set Z H L L') {e T most x} {N : Set (Bytes × (σ → σ))} {Q : Prop} (new : Unused most Z x) (own : ∀ h ∈ N, h.1 ∈ x)
    (u : ∀ Z H H₀ L', Under Z H₀ (L e) L' → Sets (set e) H H₀ → Unused most Z x → Q ∧ ∃ H₁, Under (Z ∪ {a | a ∈ x}) H₁ T L' ∧ Sets (set e) ({e ∈ H | e.1 ∉ x} ∪ N) H₁) :
    Q ∧ Many set (Z ∪ {a | a ∈ x}) ({e ∈ H | e.1 ∉ x} ∪ N) (update L e T) L' := by
  obtain ⟨Z₀, G, r, v⟩ := k; obtain ⟨H₀, a, b⟩ := (r e).2
  obtain ⟨q, H₁, a, b⟩ := u _ _ _ _ b a ⟨new.1, new.2.1, fun y m z => new.2.2.1 y m ((r e).1 z), new.2.2.2⟩
  refine ⟨q, update Z₀ e (Z₀ e ∪ {a | a ∈ x}), update G e ({h ∈ G e | h.1 ∉ x} ∪ N), fun j => ?_, ?_⟩
  · by_cases c : j = e; · subst c; simp only [update_self]; exact ⟨Set.union_subset_union_left _ (r j).1, H₁, b, a⟩
    simp only [update_of_ne c]; exact ⟨(r j).1.trans Set.subset_union_left, (r j).2⟩
  rintro y (⟨m, no⟩ | m)
  · obtain ⟨j, p, t⟩ := v y m
    refine ⟨j, ?_, fun j' ne => ?_⟩
    · by_cases c : j = e; exacts [by subst c; rw [update_self]; exact .inl ⟨p, no⟩, by rwa [update_of_ne c]]
    · by_cases c : j' = e; exacts [by subst c; rw [update_self]; exact fun z => z.elim (t _ ne) no, by rw [update_of_ne c]; exact t _ ne]
  exact ⟨e, by rw [update_self]; exact .inr m, fun j ne z => by rw [update_of_ne ne] at z; exact new.2.2.1 _ (own y m) ((r j).1 z)⟩
theorem Many.lay (k : Many set Z H L L') {x m} (e : (x, m) ∈ H) : ∃ i p, m = set i p ∧ Many set (Z \ {x}) H L (update L' i (programAll (L' i) [p])) := by
  obtain ⟨Z₀, G, r, v⟩ := k; obtain ⟨i, a, t⟩ := v _ e; obtain ⟨H₀, b, d⟩ := (r i).2; obtain ⟨p, u, w⟩ := b _ a
  refine ⟨i, p, w, update Z₀ i (Z₀ i \ {x}), G, fun j => ?_, fun y z => let ⟨j, a, c⟩ := v y z; ⟨j, a, fun j' ne => ?_⟩⟩
  · by_cases c : j = i; · subst c; simp only [update_self]; exact ⟨Set.diff_subset_diff_left (r j).1, H₀, b, d.lay u⟩
    simp only [update_of_ne c]; exact ⟨fun y m => ⟨(r j).1 m, fun z => t j c (z ▸ m)⟩, (r j).2⟩
  · by_cases d : j' = i; exacts [by subst d; rw [update_self]; exact fun z => c _ ne z.1, by rw [update_of_ne d]; exact c _ ne]
end
theorem first_both {α β : Type} {a : RA α} {k k' : α → RA β} {T R} (v : ∀ x T, Over (OwnSlot.lazily (k x) T) (OwnSlot.lazily (k' x) T) R) : Over (OwnSlot.lazily (a.bind k) T) (OwnSlot.lazily (a.bind k') T) R := by
  simp only [OwnSlot.lazily, answeredBy_bind]; exact .both fun x => v x.1 x.2
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {most : ℕ}
section
variable {Y : Yard V Report Tail} (z : Y.Secrets) (small : ∀ i m, ((Y.desk i).Q m).slots ≤ most)
/-- The sites' program, where a turn says how copies of the weights are made. -/
def ground : Program { Y.face with Mode := (Kits.Master Tail → Bool → ℕ → RA Y.Print) × Y.face.Mode } (Option (List Bool × List ℕ)) (Option (List Report)) :=
  { Y.program z with batch σ m l told := σ.1.turnWith z.2 (m.1 σ.1.first) (fun _ => []) (fun _ => List.length) σ.2 (fun i y own m => ((Y.keys i).draft (Y.at' z i) y ⟨0, m⟩).bind fun d =>
      let u := (Y.keys i).fitting (σ.2 (σ.1.copy i), own) ⟨0, m⟩ d l (told.getD default); .done (u.1, u.2.1, u.2.2.2, update σ.2 (σ.1.copy i) u.2.2.1)) m.2 }
def grounds : Laid (ground z) () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  let set e (p : Bytes × Digest) (σ : (ground z).State) : (ground z).State := (σ.1, update σ.2 e (programAll (σ.2 e) [p]))
  { opens τ k s c := τ.1.who[k]?.join.bind fun w => c.bind fun c => (τ.1.site w.1).bind fun o => slotIn (Y.keys w.1) (set (τ.1.upon.getD k 0)) o.2.2 w.2 s c
    Ahead K Z H σ τ := (∃ s, τ.1 = { σ.1 with site := s } ∧ Sites K σ.1.who σ.1.joined σ.1.site s) ∧ Many set Z H σ.2 τ.2
    mono := fun ⟨⟨s, a, b⟩, c⟩ x y z => ⟨⟨s, a, b.1, fun i => (b.2 i).mono x⟩, c.mono y z⟩
    laid := fun y ⟨_, _, _, r, _⟩ n => congrArg (List.findSome? · _) (funext fun i => let ⟨a, _, _, d⟩ := r i; d.at' fun x m => n x (a m))
    batch := by
      rintro K Z H ⟨σ, L⟩ ⟨_, L'⟩ ⟨mk, ⟨i, move⟩ | i⟩ l told T ⟨⟨s, ⟨⟩, k⟩, u⟩ <;> simp only [ground, Ground.turnWith]
      · obtain ⟨e, e', -⟩ | ⟨t, y, a, b, e, e', j, v, few⟩ := k.2 i <;> dsimp only at e <;> simp only [e, e']; · exact .pure ⟨rfl, rfl, rfl, ⟨s, rfl, k.pass⟩, u⟩
        cases σ.late (Y.ward i); · exact .pure ⟨rfl, rfl, rfl, ⟨s, rfl, k.pass⟩, u⟩
        have rest t y := k.step (x := none) nofun (List.Subset.refl _) (.inr ⟨t, y, a, b, rfl, rfl, j, v.longer, fun n m => few n (by simpa using m)⟩)
        dsimp only; split; swap; · exact .pure ⟨rfl, rfl, rfl, ⟨_, rfl, rest ..⟩, u⟩
        obtain _ | m := move; · exact first_both fun _ _ => .pure ⟨rfl, rfl, rfl, ⟨_, rfl, rest ..⟩, u⟩
        simp only [Ride.assoc]; refine first_both fun d _ => .pure ?_
        have same : b.length = a.length := by simpa using congrArg List.length v.1
        refine ⟨rfl, rfl, rfl, ⟨_, by rw [same]; rfl, k.step (x := some (i, a.length)) (by rintro _ ⟨⟩; exact ⟨rfl, fun m => lt_irrefl _ (few _ m)⟩) (List.Subset.refl _) (.inr ⟨_, y, _, _, rfl, rfl, j, v.longer.more _, fun n m => ?_⟩)⟩, u.other fun _ _ r => fitting_under r ..⟩
        obtain m | m := List.mem_append.1 m; exacts [by have := few n m; simp [Keys.fitting]; omega, by cases List.mem_singleton.1 m; simp [Keys.fitting]]
      split; swap; · exact .pure ⟨rfl, rfl, rfl, ⟨s, rfl, k.pass⟩, u⟩
      refine first_both fun ν _ => first_both fun y _ => .pure ?_
      refine ⟨rfl, rfl, rfl, ⟨_, rfl, k.step (x := none) nofun (List.subset_append_left ..) (.inr ⟨_, _, [], [], rfl, rfl, by simp, ⟨rfl, nofun⟩, fun n m => ?_⟩)⟩, u⟩
      obtain ⟨-, -, no⟩ | ⟨_, _, _, _, -, -, j, -⟩ := k.2 i
      exacts [absurd (by simpa using m) (no n), absurd rfl ((List.nodup_append.1 ‹Y.Fits _›.1).2.2 i j i (.head _))]
    seats := by
      rintro ⟨σ, L⟩ ⟨mk, ⟨i, move⟩ | i⟩ l told up <;> simp only [ground, Ground.turnWith]
      · split; swap; · exact fun _ => nofun
        split; swap; · exact fun _ => nofun
        obtain _ | m := move; · exact always_then _ fun _ _ => nofun
        refine always_bind (fun _ k => by exact k) (always_then _ fun d => ?_)
        cases told; exacts [fitting_seats (L 0, []) _ d l (told := ([], [])) .nil, fitting_seats (L 0, []) _ d l (up _ rfl)]
      split; exacts [always_then _ fun _ => always_then _ fun _ _ => nofun, fun _ => nofun]
    part := by
      rintro K Z H ⟨σ, L⟩ ⟨_, L'⟩ t told T ⟨⟨s, ⟨⟩, k⟩, u⟩ no
      have k' i := (k.2 i).mono (Set.subset_insert t K)
      have u' (x : List Bytes) (N) (e : N = ∅) : Many set (Z ∪ {a | a ∈ x}) ({e ∈ H | e.1 ∉ x} ∪ N) L L' := u.mono Set.subset_union_left (by rw [e, Set.union_empty]; exact fun _ m => m.1)
      simp only [ground, Yard.program]
      rcases p : σ.who[t]?.join with _ | ⟨i, n⟩; · exact idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, ⟨s, rfl, k.1, k'⟩, u' _ _ (Set.eq_empty_of_forall_notMem nofun)⟩⟩
      obtain _ | reports := told; · exact idle fun x => ⟨rfl, fun _ => ⟨fun _ => rfl, ⟨s, rfl, k.1, k'⟩, u' _ _ (Set.eq_empty_of_forall_notMem nofun)⟩⟩
      have p := Option.join_eq_some_iff.1 p
      obtain ⟨-, -, e⟩ | ⟨r, y, a, b, e, e', j, v, few⟩ := k.2 i; · exact absurd (List.mem_of_getElem? p) (e n)
      dsimp only at e
      simp only [e, e', Option.elim_some, Option.bind_some, Option.map_some]
      refine .of ((opening_over (fun m => small i m.2) (set := set (σ.upon.getD t 0)) v (j := n) (fun ⟨_, m, q⟩ => no (k.1 _ _ _ q p ▸ m)) _ reports T).map (g := id) fun w x g => ?_) (answeredBy_map' ..) (PMF.map_id _).symm
      refine ⟨g.1, fun new => ?_⟩
      have := u.more new (by
        rintro _ ⟨s, f, m, rfl⟩; have := slotIn_few (fun m => small i m.2) (Option.isSome_of_mem m)
        show x.getD s [] ∈ x; rw [List.getD_eq_getElem _ _ (by have := new.1; dsimp only [id] at this; omega)]; exact List.getElem_mem _) g.2.2.2
      refine ⟨this.1, ⟨s, rfl, k.1, fun j' => ?_⟩, this.2⟩
      by_cases c : j' = i; swap; · simp only [update_of_ne c]; exact k' j'
      subst c; simp only [update_self]
      exact .inr ⟨r, y, _, b, rfl, e', j, g.2.1.mono (Set.insert_subset ⟨t, .inl rfl, p⟩ fun _ ⟨t, m, e⟩ => ⟨t, .inr m, e⟩), g.2.2.1 ▸ few⟩
    few τ k s c v := by
      obtain ⟨f, v⟩ := Option.isSome_iff_exists.1 v; simp only [Option.bind_eq_some_iff] at v; obtain ⟨w, -, _, -, _, -, v⟩ := v
      exact slotIn_few (fun m => small w.1 m.2) (Option.isSome_of_mem v)
    lay := by rintro K Z H σ τ x _ ⟨a, u⟩ m; obtain ⟨i, p, rfl, v⟩ := u.lay m; exact ⟨a, v⟩ }
theorem grounds_fresh (μ L) : (grounds z small).Ahead ∅ ∅ ∅ (bare μ, L) (bare μ, L) :=
  ⟨⟨_, rfl, nofun, fun _ => .inl ⟨rfl, rfl, nofun⟩⟩, fun _ => ∅, fun _ => ∅, fun _ => ⟨.rfl, ∅, fun _ m => m.elim, .refl⟩, nofun⟩
theorem bind_done {α} : ∀ a : RA α, a.bind .done = a := fun a => by induction a <;> simp_all [RandomizedOracleAlgorithm.bind]
def yardAround : (grounds z small).Around (Y.program z) seatInTurn InOrder servedSlots bitsInTurn Unit Unit :=
  ⟨.same _, Equiv.punitProd _, fun _ => (), fun _ => rfl, some, some, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => .inl ⟨Unit, .done (), fun _ => (fun μ link _ => Y.model.make Y.trees Y.leaves link z.1 μ, m), a, fun _ _ _ y => .done (y, ()), id, fun σ => (turn_eq z.2 σ.1 z.1 ..).trans (bind_done _).symm,
      fun _ _ _ _ => Book.same_next, fun _ => rfl, fun k => ⟨k, List.Subset.refl _⟩⟩, fun _ _ _ _ => (bind_done _).symm⟩
def earlyAround (any) : (grounds z small).Around (earlyProgram z any) seatInTurn InOrder servedSlots bitsInTurn (Fin Y.size → Y.Print) Unit :=
  ⟨.same _, Equiv.prodComm .., fun _ => (), fun _ => rfl, some, some, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => .inl ⟨Unit, .done (), fun _ => (fun _ _ n => .done (wide any e n), m), a, fun _ _ _ y => .done (y, e), id, fun σ => rfl, fun _ _ _ _ => Book.same_next, fun _ => rfl, fun k => ⟨k, List.Subset.refl _⟩⟩, fun _ _ _ _ => rfl⟩
def rootsAround {R : Y.Roots} (s : R.Secrets) : (grounds z small).Around (Yard.Roots.program s z) seatInTurn InOrder servedSlots bitsInTurn R.Made (List Y.Site × (Y.Site → Option Y.Print)) :=
  ⟨.same _, Equiv.prodComm .., fun σ => (σ.1.joined, fun i => (σ.1.site i).map (·.2.1.2.1)), by
      rintro K Z H ⟨σ, L⟩ ⟨_, L'⟩ ⟨⟨s, ⟨⟩, k⟩, -⟩
      refine congrArg (σ.joined, ·) (funext fun i => ?_)
      obtain ⟨e, e', -⟩ | ⟨t, y, a, b, e, e', -⟩ := k.2 i <;> dsimp only at e ⊢ <;> rw [e, e'] <;> rfl,
    some, some, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => .inl ⟨Unit, .done (), fun _ => (fun μ link _ => Y.model.make Y.trees Y.leaves link z.1 μ, m), a,
      fun _ w w' y => ((w'.1[w.1.length]?.bind w'.2).elim (.done fun _ => none) (Yard.Roots.ties s e w.1.length)).bind fun f => .done ((y, f), e), id,
      fun σ => congrArg₂ RandomizedOracleAlgorithm.bind (turn_eq z.2 σ.1 z.1 ..) (funext fun _ => by rw [Ride.assoc]; rfl), fun _ _ _ _ => always_then _ fun _ => by exact Book.same_next, fun _ => rfl, fun k => ⟨k, List.Subset.refl _⟩⟩, fun _ _ _ _ => rfl⟩
/-- **Sites that join**, alone and beside roots. -/
def yard : Sealed (Y.program z).simulator () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  (yardAround z small).above.sealed (always_bind (fun _ k => by exact k) (always_then _ fun μ => by exact (yardAround z small).fresh () _ trivial (grounds_fresh z small μ _)))
def yardRoots {R : Y.Roots} (s : R.Secrets) : Sealed (Yard.Roots.program s z).simulator () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  (rootsAround z small s).above.sealed (always_bind (P := fun a => (grounds z small).Ahead ∅ ∅ ∅ a.2.2 a.2.2) (fun _ k => always_then _ fun e => by exact (rootsAround z small s).fresh e _ trivial k)
    (always_bind (fun _ k => by exact k) (always_then _ fun μ => by exact grounds_fresh z small μ _)))
end
section
variable {n : ℕ} {V Tail : Fin n → Type} [∀ j, Fintype (Tail j)] [∀ j, Nonempty (Tail j)] {Y : ∀ j, Yard (V j) Report (Tail j)} {R : Yards.Roots Y} (s : R.Secrets) (any : ∀ j, (Y j).Print) (small : ∀ j i m, (((Y j).desk i).Q m).slots ≤ most)
abbrev lanes := Laid.all (I := Yards.lane Report) fun j => (earlyAround (Y j).blank (small j) (any j)).above
def yardsAround : (lanes any small).Around (Yards.Roots.program s any) seatInTurn InOrder servedSlots bitsInTurn ((Fin R.k → List Bytes) × (Fin n → ℕ)) Unit :=
  ⟨.same _, .refl _, fun _ => (), fun _ => rfl, some, some, fun _ _ => rfl, fun _ _ => rfl,
    fun e m l a => .inl ⟨Unit, .done (), fun _ => m, a, fun _ _ _ y => .done ((y, Yards.Roots.due e.1 e.2 m.1 y), e.1, update e.2 m.1 (e.2 m.1 + (Yard.Roots.joins y).toNat)), id, fun σ => rfl,
      fun _ _ _ _ => Book.same_next, fun _ => rfl, fun k => ⟨k, List.Subset.refl _⟩⟩, fun _ _ _ _ => rfl⟩
/-- **Several such groups under common roots.** -/
def yards : Sealed (Yards.Roots.program s any).simulator () openingAt seatInTurn InOrder servedSlots bitsInTurn most :=
  (yardsAround s any small).above.sealed (always_bind (fun _ k => always_then _ fun _ => always_then _ fun F => by exact (yardsAround s any small).fresh (F, fun _ => 0) _ trivial k)
    (Laid.all_starts (I := Yards.lane Report) fun j => always_then _ fun u => by exact (earlyAround (Y j).blank (small j) (any j)).fresh u.2 _ trivial (grounds_fresh _ (small j) ..)))
end
end FlashProve.Compiler.Bits
