-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import KL.BitsLater
import KL.KeyedGRunServes
import KL.Marked
import Proofs.Services.Records
import Proofs.Services.Step

/-! The step for requests with score and bits, and through tries, held work and late starts. -/

noncomputable section
open scoped ENNReal Classical
namespace TwoParty.Carry
open KL KL.Klv KL.Paths KL.Final KL.Withheld FlashProve FlashProve.Compiler VerifiableInference
open Kits (placed)
local notation "Batch" => VerifiableInference.Batch
variable {I J : Interface} {A B C D N W X ι α β : Type}

/-! ## Files name what is declared -/
section
variable {s : Service I} {P P' : I.Mode → List ClientRequest → I.BatchFile → Prop}
theorem mem_bind {h} {a : RandomizedOracleAlgorithm α} {f : α → RandomizedOracleAlgorithm β} {y} (m : y ∈ ((a.bind f).run h).support) : ∃ x ∈ (a.run h).support, y ∈ ((f x).run h).support := by
  rw [Ride.run_bind] at m; exact (PMF.mem_support_bind_iff ..).1 m
theorem mem_then {h} {a : RandomizedOracleAlgorithm α} {f : α → β} {y} (m : y ∈ ((a.bind fun x => .done (f x)).run h).support) : ∃ x ∈ (a.run h).support, f x = y :=
  let ⟨x, u, v⟩ := mem_bind m; ⟨x, u, ((PMF.mem_support_pure_iff ..).1 v).symm⟩
/-- From all states. -/
def FilesAll (s : Service I) (P : I.Mode → List ClientRequest → I.BatchFile → Prop) : Prop := ∀ h σ m l, ∀ y ∈ ((s.batch σ m l).run h).support, P m l y.1
theorem FilesAll.files (k : FilesAll s P) : Files s P := fun h => ⟨fun _ => True, fun _ _ => trivial, fun σ m l _ y u => ⟨k h σ m l y u, trivial⟩, fun _ _ _ _ _ _ => trivial⟩
theorem FilesAll.mono (k : FilesAll s P) (imp : ∀ m l f, P m l f → P' m l f) : FilesAll s P' := fun h σ m l y u => imp _ _ _ (k h σ m l y u)
theorem FilesAll.routed (route) : FilesAll (routed route s) fun m l f => f.1 = route m l := fun _ _ _ _ _ u => by obtain ⟨_, -, rfl⟩ := mem_then u; rfl
theorem FilesAll.withBits (k : FilesAll s P) {ask} {piece : I.Part → ℕ → Option X} {seat} : FilesAll (s.withBits ask piece seat) P := fun _ _ _ _ _ u => by
  obtain ⟨x, a, u⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_then u; exact k _ _ _ _ x a
theorem FilesAll.putBack (k : FilesAll s P) {marks back} : FilesAll (putBack s marks back) P := fun _ _ _ _ _ u => by obtain ⟨x, a, rfl⟩ := mem_then u; exact k _ _ _ _ x a
theorem FilesAll.coming [Inhabited I.Package] {core : Service { I with Published := Unit }} (k : FilesAll core P) {make : _ → ι → RandomizedOracleAlgorithm (X × _)} :
    FilesAll (Service.coming (I := I) core make) fun m l f => ∀ g ∈ f.getLeft?, ∃ m' ∈ m.getLeft?, P m' l g := by
  rintro _ _ (m | i) _ _ u <;> obtain ⟨x, a, rfl⟩ := mem_then u <;> rintro _ ⟨⟩; exact ⟨_, rfl, k _ _ _ _ x a⟩
theorem FilesAll.begun [Inhabited I.Package] {n} {M : Fin n → Type} {route} {draw : RandomizedOracleAlgorithm X} {kit : ∀ i, Service (I.moded (M i))} {outset} :
    FilesAll (Service.begun route draw kit outset) fun m l f => ∀ g ∈ f.getLeft?, ∃ m' ∈ m.getLeft?, g.1 = route m' l := by
  rintro _ _ (m | i) _ _ u
  · obtain ⟨_, -, u⟩ := mem_bind u; obtain ⟨_, -, rfl⟩ := mem_then u; rintro _ ⟨⟩; exact ⟨_, rfl, rfl⟩
  · obtain ⟨_, -, rfl⟩ := mem_then u; nofun
theorem Files.mono (k : Files s P) (imp : ∀ m l f, P m l f → P' m l f) : Files s P' := fun h => let ⟨K, a, b, c⟩ := k h; ⟨K, a, fun σ m l r y u => (b σ m l r y u).imp_left (imp _ _ _), c⟩
theorem Files.withBits (k : Files s P) {ask} {piece : I.Part → ℕ → Option X} {seat} : Files (s.withBits ask piece seat) P := fun h => by
  obtain ⟨K, a, b, c⟩ := k h
  refine ⟨(K ·.1), fun _ u => ?_, fun σ m l r _ u => ?_, fun σ t w r _ u => (PMF.mem_support_pure_iff ..).1 u ▸ r⟩
  · obtain ⟨x, v, rfl⟩ := mem_then u; exact a x v
  · obtain ⟨x, v, u⟩ := mem_bind u; obtain ⟨y, w, rfl⟩ := mem_then u; exact (b _ _ _ r x v).imp_right (c _ _ _ · y w)
theorem Files.underRule (k : Files s P) (rule) : Files (s.underRule rule) P := fun h => let ⟨K, a, b, c⟩ := k (rule.on h)
  ⟨K, fun y u => a y (run_underRule (rule := rule) h _ ▸ u), fun _ _ _ r y u => b _ _ _ r y (run_underRule (rule := rule) h _ ▸ u), fun _ _ _ r y u => c _ _ _ r y (run_underRule (rule := rule) h _ ▸ u)⟩
theorem Files.fromKeys (k : Files s P) (keys) : Files (fromKeys keys s) P := by
  obtain _ | keys := keys; · exact k
  intro h; obtain ⟨K, a, b, c⟩ := k h
  refine ⟨(K ·.1), fun _ u => ?_, fun σ m l r _ u => ?_, fun σ t w r _ u => ?_⟩ <;> obtain ⟨x, v, rfl⟩ := mem_then u <;> have := Keyed.AsRun.Proof.derive_support _ _ _ _ _ x v
  exacts [a _ this, b _ _ _ r _ this, c _ _ _ r _ this]
theorem Files.drawn {n} {s : Fin (n + 1) → Service I} (k : ∀ i, Files (s i) P) : Files (drawnService s) P := fun h => by
  choose K a using fun i => k i h
  refine ⟨fun σ => K σ.1 σ.2, fun _ u => ?_, fun σ m l r _ u => ?_, fun σ t w r _ u => ?_⟩
  · obtain ⟨i, -, u⟩ := (PMF.mem_support_bind_iff ..).1 u; obtain ⟨x, v, rfl⟩ := mem_then u; exact (a i).start x v
  · obtain ⟨x, v, rfl⟩ := mem_then u; exact (a _).batch _ _ _ r x v
  · obtain ⟨x, v, rfl⟩ := mem_then u; exact (a _).part _ _ _ r x v
theorem Files.keyed {n} {s : Fin (n + 1) → Service I} (k : ∀ i, Files (s i) P) (keys) : Files (Service.underRule endRule <| Final.fromKeys keys <| drawnService s) P := ((drawn k).fromKeys keys).underRule _
theorem FilesAll.withheld (k : FilesAll s P) {most} {work : W → _} : Files (withheld s most work) fun m l f => ∀ g ∈ f.getLeft?, ∃ m' i, m = .release m' i ∧ P m' l g := fun h => by
  refine ⟨fun σ => ∀ y ∈ σ.2.2.1, P y.1.mode y.1.requests y.2.1.1, fun _ u => ?_, ?_, ?_⟩
  · obtain ⟨x, v, rfl⟩ := mem_then u; nofun
  · rintro ⟨σ, first, held, turns⟩ (⟨m, i⟩ | m | i | i | w) l r _ u <;> simp only [Withheld.withheld] at u
    · split at u; swap; · cases (PMF.mem_support_pure_iff ..).1 u; exact ⟨nofun, r⟩
      split at u <;> obtain ⟨x, v, rfl⟩ := mem_then u
      · rename_i y e; obtain ⟨a, b⟩ := Option.filter_eq_some_iff.1 e; obtain ⟨rfl, rfl, -⟩ := of_decide_eq_true b
        exact ⟨by rintro _ ⟨⟩; exact ⟨_, _, rfl, r y (List.mem_of_getElem? a)⟩, fun y m => r y (List.mem_of_mem_eraseIdx m)⟩
      · exact ⟨by rintro _ ⟨⟩; exact ⟨_, _, rfl, k _ _ _ _ x v⟩, r⟩
    · obtain ⟨x, v, rfl⟩ := mem_then u
      obtain ⟨y, c, e⟩ := mem_then (replay_law (h := h) (Withheld.filesOf s σ m l) ▸ (PMF.mem_support_map_iff ..).2 ⟨x, v, rfl⟩ :)
      exact ⟨nofun, List.forall_mem_append.2 ⟨r, List.forall_mem_singleton.2 (by rw [← e]; exact k _ _ _ _ y c)⟩⟩
    · cases e : held[i]? <;> rw [e] at u
      · cases (PMF.mem_support_pure_iff ..).1 u; exact ⟨nofun, r⟩
      · obtain ⟨x, v, rfl⟩ := mem_then u; exact ⟨nofun, r⟩
    · cases (PMF.mem_support_pure_iff ..).1 u; exact ⟨nofun, fun y m => r y (List.mem_of_mem_eraseIdx m)⟩
    · obtain ⟨x, v, rfl⟩ := mem_then u; exact ⟨nofun, r⟩
  · rintro ⟨σ, first, held, turns⟩ t a r _ u; simp only [Withheld.withheld] at u
    cases e : leftAt turns t <;> rw [e] at u
    · cases (PMF.mem_support_pure_iff ..).1 u; exact r
    · obtain ⟨x, v, rfl⟩ := mem_then u; exact r
end
variable (claims : Claims I D) (admits : I.Mode → List ClientRequest → Prop)
abbrev Named (m : I.Mode) (l : List ClientRequest) (f : I.BatchFile) : Prop := admits m l → claims.Names (claims.declared m l) f
section
variable {claims admits} {s : Service I} (k : FilesAll s (Named claims admits))
include k
theorem FilesAll.tried {attempt keeps} (t : Tries s attempt admits keeps) : FilesAll (byTries s attempt) (Named (claims.tried keeps) (admits ·.1)) := by
  rintro h σ ⟨m, lost⟩ l y u a
  obtain ⟨x, v, u⟩ := mem_bind u; rw [t h _ _ _ a] at v
  simp only [Claims.tried]
  split at v
  · obtain ⟨x, w, rfl⟩ := (PMF.mem_support_map_iff ..).1 v
    cases lost <;> cases (PMF.mem_support_pure_iff ..).1 u
    · rw [if_pos ⟨rfl, ‹_›⟩]; exact ⟨rfl, by rintro _ ⟨⟩ _ ⟨⟩; exact k _ _ _ _ x w a⟩
    · rw [if_neg (by simp)]; exact ⟨rfl, nofun⟩
  · cases (PMF.mem_support_pure_iff ..).1 v; cases (PMF.mem_support_pure_iff ..).1 u; rw [if_neg (by simp [*])]; exact ⟨rfl, nofun⟩
theorem FilesAll.held {most} {work : W → _} : Files (Withheld.withheld s most work) (Named (claims.held W) (heldLimits W ⟨admits, 0, 0, 0⟩ 0).admits) :=
  k.withheld.mono fun m l f u a g e => by obtain ⟨_, _, rfl, w⟩ := u g e; exact ⟨_, rfl, w a⟩
end

/-! ## Zero knowledge -/
structure Reads (M D A C : Type) where
  now : M → D → List (Option Revealed) → A
  bit : M → D → Option ℕ → C
abbrev owns (m : I.Mode) (members : List (ClientRequest × Bool)) : List (Option Revealed) := (claims.values.own m members).map (·.2)
variable (g : Reads I.Mode D A C) (served : A → List ℕ) (bit : B → ℕ → C) (leak : Batch I.Mode → PMF (A × B))
/-- The old leak is read off the instances. -/
def Tells : Prop := ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let d := claims.declared m l; let a := g.now m d (owns claims m members)
  ∃ b, leak ⟨m, members⟩ = .pure (a, b) ∧ (∀ slot, bit b slot = g.bit m d (claims.bits m l slot)) ∧ ∀ slot ∈ served a, ∃ c, some c ∈ owns claims m members ∧ c.number = slot ∧ c.served
def Reads.reading : Reading (I.withBits SlotOpening) D (Option Revealed) (Option ℕ) (A × (ℕ → Option C)) (ℕ → C) :=
  ⟨fun m d own => (g.now m d own, fun slot => if slot ∈ served (g.now m d own) then some (g.bit m d ((own.reduceOption.find? fun c => c.number = slot ∧ c.served).bind (·.bits))) else none), fun m d _ v _ => g.bit m d v⟩
abbrev bitsSimulator (S : ServiceSimulator (I.withBits SlotOpening) (A × (ℕ → Option C)) (ℕ → C)) (count : ℕ) (N : Type) : BitsSimulator I N D := simulator S (g.reading served) count N
variable {claims g served bit leak admits}
theorem mem_owns {m members c} (u : some c ∈ owns claims m members) (yes : c.served) : c.bits = claims.bits m (members.map (·.1)) c.number := by
  obtain ⟨_, u, e⟩ := List.mem_map.1 u; obtain ⟨y, -, rfl⟩ := List.mem_map.1 u
  obtain ⟨b, v, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (if_pos yes).trans (by rw [Claims.bits, v]; rfl)
theorem Tells.told (tells : Tells claims g served bit leak) (m members) : let l := members.map (·.1); let d := claims.declared m l
    bitsLeak served bit leak ⟨m, members⟩ = .pure ((g.reading served).now m d (owns claims m members), fun slot => g.bit m d (claims.bits m l slot)) := by
  obtain ⟨b, e, u, v⟩ := tells m members
  simp only [bitsLeak, e, PMF.pure_map, Reads.reading, funext u]
  refine congrArg (fun f => PMF.pure ((_, f), _)) (funext fun slot => ?_)
  split; swap; · rfl
  obtain ⟨c, x, y⟩ := v slot ‹_›
  cases z : (owns claims m members).reduceOption.find? fun c => c.number = slot ∧ c.served
  · exact absurd (decide_eq_true y) (List.find?_eq_none.1 z c (List.reduceOption_mem_iff.2 x))
  · have := List.find?_some z; obtain ⟨rfl, w⟩ := of_decide_eq_true this
    rw [Option.bind_some, mem_owns (List.reduceOption_mem_iff.1 (List.mem_of_find?_eq_some z)) w]
/-- **Zero knowledge with bits.** -/
theorem hidesBy {S : ServiceSimulator (I.withBits SlotOpening) _ _} {s} {limits : Limits I.Mode} {ε count} (old : ZeroKnowledgeBy S s (bitsLeak served bit leak) limits ε) (tells : Tells claims g served bit leak) (same : limits.batches = count := by rfl)
    (perSlot : ∀ σ t a b, S.part σ t a b = S.part σ t a fun _ => b a := by exact fun _ _ _ _ => rfl) : HidesBy s limits claims (bitsSimulator g served S count N) ε :=
  hides old (fun m members _ => ⟨_, tells.told m members, fun _ _ _ => perSlot ..⟩) same
theorem _root_.TwoParty.HidesBy.alike {s s'} {limits : Limits I.Mode} {claims' ε ε'} {S : BitsSimulator I N D} (a : HidesBy s limits claims S ε) (b : HidesBy s' limits claims' S ε') : Alike s s' limits claims claims' N (ε + ε') := Hides.lookAlike a b
def Reads.passed {M' : Type} (g : Reads I.Mode D A C) (mode : M' → Option I.Mode) : Reads M' (Option D) (Option A) (Option C) :=
  ⟨fun m d own => (mode m).bind fun m => d.map (g.now m · own), fun m d v => (mode m).bind fun m => d.map (g.bit m · v)⟩
section
variable (tells : Tells claims g served bit leak)
include tells
theorem Tells.tried (keeps) : Tells (claims.tried keeps) (g.passed (some ·.1)) (slotsIf served) (bitsIf bit) (triedLeak keeps leak) := fun m members => by
  obtain ⟨b, e, u, v⟩ := tells m.1 members
  by_cases c : m.2 = false ∧ keeps m.1 (members.map (·.1))
  · have w : owns (claims.tried keeps) m members = owns claims m.1 members := by simp only [owns, Values.own, Claims.values, Claims.revealed, Claims.tried, if_pos c]
    simp only [w, triedLeak, e, PMF.pure_map]; simp only [Claims.tried, Claims.bits, if_pos c]
    exact ⟨some b, rfl, fun slot => congrArg some (u slot), v⟩
  · simp only [triedLeak, if_neg c, show (claims.tried keeps).declared m _ = none from if_neg c]; exact ⟨none, rfl, fun _ => rfl, nofun⟩
theorem Tells.held : Tells (claims.held W) (g.passed fun | .release m _ => some m | _ => none) (slotsIf served) (bitsIf bit) (leakAtRelease leak)
  | .release m _, members => let ⟨b, e, u, v⟩ := tells m members; ⟨some b, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), fun slot => congrArg some (u slot), v⟩
  | .prove _, _ | .trial _, _ | .lose _, _ | .work _, _ => ⟨none, rfl, fun _ => rfl, nofun⟩
theorem Tells.coming : Tells (claims.coming ι X) (g.passed Sum.getLeft?) (slotsIf served) (bitsIf bit) (leakBegun leak)
  | .inl m, members => let ⟨b, e, u, v⟩ := tells m members; ⟨some b, (congrArg (PMF.map _) e).trans (PMF.pure_map ..), fun slot => congrArg some (u slot), v⟩
  | .inr _, _ => ⟨none, rfl, fun _ => rfl, nofun⟩
end
def scoresOf (own : List (Option Revealed)) : List (Option ℕ) := own.map (·.bind (·.score))
def flagsOf (own : List (Option Revealed)) : List Bool × List ℕ := (own.map (·.any (·.served)), own.map (·.elim 0 (·.number)))
theorem served_flags {own slot} (m : slot ∈ servedSlots (some (flagsOf own))) : ∃ c, some c ∈ own ∧ c.number = slot ∧ c.served := by
  obtain ⟨y, u, rfl⟩ := List.mem_map.1 m; obtain ⟨u, v⟩ := List.mem_filter.1 u
  rw [flagsOf, List.zip_map'] at u; obtain ⟨_ | c, w, rfl⟩ := List.mem_map.1 u; exacts [(nomatch v), ⟨c, w, rfl, v⟩]
theorem corrupted_map (m : I.Mode) (members) (f : ClientRequest → α) : (Batch.corrupted ⟨m, members⟩).map f = (members.zipIdx.filter (·.1.2)).map (f ·.1.1) := by
  rw [← own_fst (values := (⟨fun _ _ => (), fun _ _ _ _ => (), fun _ _ _ => ()⟩ : Values I _ _ _)), Values.own, List.map_map, List.map_map]; rfl
theorem scores_own (m members) : scoresOf (owns claims m members) = (Batch.corrupted ⟨m, members⟩).map fun r => (claims.batch m (members.map (·.1))).bind (·.score r) := by
  simp only [corrupted_map, scoresOf, owns, Values.own, List.map_map, Claims.values, Claims.revealed]; cases claims.batch m _ <;> rfl
theorem flags_own {m members c} (e : claims.batch m (members.map (·.1)) = some c) : flagsOf (owns claims m members) = ((Batch.corrupted ⟨m, members⟩).map c.served, Provider.numbers ⟨m, members⟩) := by
  simp only [corrupted_map, flagsOf, owns, Values.own, List.map_map, Claims.values, Claims.revealed, e]; rfl
/-- The usual leak of turns. -/
def inTurnsReads {M : Type} (isBatch : M → D → Bool) (pack : M → D → List (Option ℕ) × Option (List Bool × List ℕ) → A) : Reads M D A (Option (Option ℕ)) :=
  ⟨fun m d own => pack m d (scoresOf own, if isBatch m d then some (flagsOf own) else none), fun m d v => if isBatch m d then some v else none⟩
theorem tellsInTurns {isBatch pack} {told : A → Option (List Bool × List ℕ)} {leak : Batch I.Mode → PMF (A × Option (List ℕ))} (back : ∀ m d x, told (pack m d x) = x.2)
    (k : ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let b : Batch _ := ⟨m, members⟩; let c := claims.batch m l; isBatch m (claims.declared m l) = c.isSome ∧
      ∃ y, leak b = .pure (pack m (claims.declared m l) (b.corrupted.map fun r => c.bind (·.score r), c.map fun c => (b.corrupted.map c.served, Provider.numbers b)), y) ∧ ∀ slot, bitsInTurn y slot = c.map (·.bits slot)) :
    Tells claims (inTurnsReads isBatch pack) (fun a => servedSlots (told a)) bitsInTurn leak := fun m members => by
  obtain ⟨a, y, e, u⟩ := k m members
  simp only [inTurnsReads, a, back, scores_own, Claims.bits]
  refine ⟨y, e.trans ?_, fun slot => (u slot).trans ?_, fun slot v => ?_⟩
  · cases c : claims.batch m _; exacts [rfl, by rw [flags_own c]; rfl]
  · cases claims.batch m _ <;> rfl
  · split at v; exacts [served_flags v, nomatch v]
/-- On one copy. -/
def aloneReads {M : Type} (pack : M → D → List (Option ℕ) × List Bool × List ℕ → A) : Reads M D A (Option ℕ) := ⟨fun m d own => pack m d (scoresOf own, flagsOf own), fun _ _ v => v⟩
theorem tellsAlone {pack} {told : A → List Bool × List ℕ} {leak : Batch I.Mode → PMF (A × List ℕ)}
    (k : ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let b : Batch _ := ⟨m, members⟩; ∃ c ∈ claims.batch m l, let x := (b.corrupted.map c.score, b.corrupted.map c.served, Provider.numbers b)
      told (pack m (claims.declared m l) x) = x.2 ∧ ∃ y, leak b = .pure (pack m (claims.declared m l) x, y) ∧ ∀ slot, y[slot]? = c.bits slot) :
    Tells claims (aloneReads pack) (fun a => servedSlots (some (told a))) bitsAt leak := fun m members => by
  obtain ⟨c, a, back, y, e, u⟩ := k m members
  have w := flags_own a
  simp only [aloneReads, scores_own, Claims.bits, w, show claims.batch m _ = some c from a, Option.bind_some]
  exact ⟨y, e, u, fun slot v => served_flags (by rw [back] at v; rwa [w])⟩
theorem range_at {n : ℕ} (f : ℕ → α) (slot) : ((List.range n).map f)[slot]? = if slot < n then some (f slot) else none := by split <;> simp_all
/-- **Requests that are shown later.** -/
theorem hidesLaterBy {M' E : Type} {S s now bits own passes} {limits : Limits I.Mode} {ε count} (old : ZeroKnowledgeLaterWithBits (N := M') (C := C) (D := E) S s now bits own passes limits ε) (first : I.Mode → D → M') (bit : I.Mode → D → Option ℕ → C) (value : Option Revealed → E)
    (k : ∀ m (members : List (ClientRequest × Bool)), let l := members.map (·.1); let d := claims.declared m l; limits.admits m l → now ⟨m, members⟩ = first m d ∧ (∀ slot, bits ⟨m, members⟩ slot = bit m d (claims.bits m l slot)) ∧
      ∀ i, ∀ r ∈ l[i]?, own ⟨m, members⟩ r = value (claims.revealed m l i r) ∧ (passes (own ⟨m, members⟩ r) → (claims.revealed m l i r).any (·.served))) (same : limits.batches = count := by rfl) :
    HidesLaterBy s limits claims (simulator S.byAsk ⟨fun m d _ => first m d, fun m d _ v _ => v.map (bit m d) (·.map fun x => (x.1, value x.2, if passes (value x.2) then some (bit m d (x.2.bind (·.bits))) else none))⟩ count N) ε := by
  refine hides old (fun m members a => ?_) same
  obtain ⟨x, y, z⟩ := k m members a
  refine ⟨_, congrArg (fun u => PMF.pure (u, _)) x, fun σ t w => congrArg (S.part σ t w) ?_⟩
  obtain slot | i := w; · exact congrArg Sum.inl (y slot)
  simp only [Batch.toldWithBits, Claims.shownLater, Sum.map_inr, List.getElem?_map]
  rcases e : members[i]? with _ | r; · rfl
  obtain ⟨u, v⟩ := z i r.1 (by simp [e])
  simp only [Option.map_some, ← u, y]
  split; swap; · rfl
  have := v ‹_›; revert this; rw [Claims.revealed, Claims.bits]; cases claims.batch m _; · nofun
  exact fun c => by simp only [Option.map_some, Option.any_some] at c; simp only [Option.map_some, Option.bind_some, if_pos c]
end TwoParty.Carry
