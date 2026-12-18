-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/RootTurnsKeys.lean: members under all keys that share their one-time programs, in the games of KL/RootTurns. After KL/AnySome and KL/OnceRoster. -/
import KL.RootTurns
import KL.RootNames
import KL.BondOnceSound
set_option linter.unusedSectionVars false
noncomputable section
namespace KL.AnyFiles
open KL.Visit KL.Bond FlashProve FlashProve.Compiler VerifiableInference HashCore HashCore.Game MeasureTheory
open scoped Classical ENNReal
local notation "Bytes" => Compiler.Bytes
variable {N O V I F : Type} [DecidableEq N] {M : I → Member N O V} {round total : ℝ≥0∞} {fine more} (R : Roster M round total fine more fun _ _ _ => True)
/-- What the games ask beside the roster. -/
structure Close (M : I → Member N O V) (round : ℝ≥0∞) (fine : (Bytes → Dig) → Prop) (more : Bytes → List Dig) : Prop where
  some : Nonempty I
  small : round ≤ 1 / 2 ^ 128
  narrow : ∀ x, (more x).length ≤ 22
  level : ∀ σ i j l, (((M i).side σ false).price round fine σ).cost + (((M j).side σ true).price round fine σ).cost + most (((M l).top σ).price round fine σ) ≤ 369 / 2 ^ 128
  rare : ∫⁻ h, (if ¬ fine (pieceOf (short (fn h))) then 1 else 0) ∂μ ≤ stringError
  leafy : ∀ i, Leafy (M i).protocol
  few : ∀ i c files links, Counted.Few ((M i).batch c files links) (2 ^ 48 + 2 ^ 47 + 2 ^ 46 + 103) Any
abbrev book (M : I → Member N O V) (round : ℝ≥0∞) (fine : (Bytes → Dig) → Prop) (more : Bytes → List Dig) : Visit.Book := ⟨N, family M round fine more fun _ _ _ => True, fun _ => ⊤, fun _ _ _ _ _ => le_top⟩
theorem then_costs {W G : Type} {P : Protocol W G V} {check : Check (Bytes × P.Outcome)} {ps o files evidence h H} (l : Logged h H (Compiler.asks h (P.thenAll check false ps o files evidence))) {A} [DecidableEq A] {Z : Family A} {g B} (k : Check.Costs h H (Z.weight g H) check B) :
    ((Compiler.asks h (P.thenAll check false ps o files evidence)).map (Z.weight g H)).sum ≤ B := by
  rw [thenAll_asks] at l ⊢
  rw [List.map_append, List.sum_append, Family.weight_silent _ _ H (qs := Option.elim ..) ?_, add_zero]; · exact k (logged_append.1 l).1
  cases Check.at h check with
  | none => exact silent_nil
  | some b =>
    refine silent_append.2 ⟨fun y hy => let ⟨p, _, hy⟩ := List.mem_flatMap.1 hy; rest_silent P false p _ _ b h y hy, ?_⟩
    split; exacts [fun y hy => let ⟨file, _, hy⟩ := List.mem_flatMap.1 hy; slotRead_silent P b file h y hy, silent_nil]
variable (close : Close M round fine more)
include R close
/-- One-time proof and link on the same first bytes are those of one member, so a check starts no more errors than one member's. -/
theorem Roster.mild : (book M round fine more).Mild := by
  have := close.some
  let Z := family M round fine more fun _ _ _ => True
  refine ⟨fun x => by have := close.narrow x; simp only [family, places, List.length_append, List.length_map, List.length_cons, List.length_nil]; omega, close.small, ?_⟩
  rintro α x ⟨first, k⟩ h H good - lg
  let g := short (fn h); let w j b := ((M j).side (pieceOf g) b).price round fine (pieceOf g)
  let P b := ⨆ j, (w j b).cost; let top := ⨆ j, most (((M j).top (pieceOf g)).price round fine (pieceOf g))
  let E l st d L : ℝ≥0∞ := if On first l st ∧ (firstInput l st, d) :: L <:+ H then (Z.start g ((firstInput l st, d) :: L)).errors.sum else 0
  let T l := ⨆ st, ⨆ d, ⨆ L, E l st d L
  refine (k _ Z g h H T good (fun l st d L a b => le_iSup_of_le st (le_iSup_of_le d (le_iSup_of_le L (if_pos ⟨a, b⟩).ge))) lg).trans ?_
  have all : P false + P true + top ≤ 369 / 2 ^ 128 := by
    simp only [P, top, ENNReal.add_iSup, ENNReal.iSup_add]; exact iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => close.level ..
  have up (e : Bytes → List ℝ≥0∞) (o) : (e o).sum ≤ most e := le_iSup (fun o => (e o).sum) o
  have cap k st d L : E (label k) st d L = 0 ∨ ∃ j, E (label k) st d L ≤ k.elim top (fun q => q.2.elim round fun l => most (bif l then (w j q.1).2.1 else (w j q.1).1)) ∧
      ∀ b l, k = some (b, some l) → ((M j).side (pieceOf g) b).part.configuration = first b ∧ ∀ x ∈ (M j).onceKey b, x.Under H := by
    unfold E; split; swap; · exact .inl rfl
    rename_i on
    show (dite .. : Spot N).errors.sum = _ ∨ ∃ j, (dite .. : Spot N).errors.sum ≤ _ ∧ _
    split; swap
    · split; swap; · exact .inl rfl
      rename_i e; obtain ⟨-, -, _, -, a⟩ := e.choose_spec; exact (label_ne a.symm).elim
    rename_i e; obtain ⟨⟨r, a⟩, -⟩ := e.choose_spec; generalize e.choose.1 = j, e.choose.2 = k' at a
    refine .inr ⟨j, ?_⟩
    rcases k' with _ | ⟨s, _ | l⟩
    · cases (first_inj a.2.1).1; exact ⟨(up ..).trans (le_iSup (fun j => most (((M j).top (pieceOf g)).price round fine (pieceOf g))) j), nofun⟩
    · cases (first_inj a.2).1; exact ⟨(add_zero _).le, nofun⟩
    obtain ⟨rfl, z⟩ := first_inj a.2.1
    refine ⟨by cases l <;> exact up .., ?_⟩
    rintro _ _ ⟨⟩; obtain ⟨r', n, z'⟩ := on.1 _ _ rfl
    exact ⟨(List.append_inj' (z.symm.trans z') (a.1.trans n.symm)).1, fun x m => let ⟨u, d, c, v, y, y'⟩ := a.2.2 x m; ⟨u, d, c, v, on.2.subset y, on.2.subset y'⟩⟩
  have one k (no : ∀ b l, k ≠ some (b, some l)) : T (label k) ≤ k.elim top fun _ => round := iSup_le fun st => iSup_le fun d => iSup_le fun L => (cap k st d L).elim (·.le.trans zero_le) fun ⟨_, u, _⟩ => by
    rcases k with _ | ⟨_, _ | _⟩; exacts [u, u, (no _ _ rfl).elim]
  have pair b : T (label (some (b, some false))) + T (label (some (b, some true))) ≤ P b := by
    simp only [T, ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => iSup_le fun _ => ?_
    have le j : (w j b).cost ≤ P b := le_iSup (fun j => (w j b).cost) j
    obtain u | ⟨i, u, x⟩ := cap (some (b, some false)) .. <;> obtain v | ⟨j, v, y⟩ := cap (some (b, some true)) ..
    · rw [u, v, add_zero]; exact zero_le
    · rw [u, zero_add]; exact v.trans (le_add_self.trans (le j))
    · rw [v, add_zero]; exact u.trans (le_self_add.trans (le i))
    have same := R.sides i j (pieceOf g) b false H good trivial trivial ((x _ _ rfl).1.trans (y _ _ rfl).1.symm) (x _ _ rfl).2 (y _ _ rfl).2
    have e : w i b = w j b := congrArg (·.price round fine (pieceOf g)) same
    exact (add_le_add (u.trans_eq (congrArg (fun z : Prices => most z.1) e)) v).trans (le j)
  have three : T "sample3" ≤ round := iSup_le fun st => iSup_le fun d => iSup_le fun L => by
    unfold E; split; swap; · exact zero_le
    show (dite .. : Spot N).errors.sum ≤ _
    split
    · rename_i e; obtain ⟨⟨r, a⟩, -⟩ := e.choose_spec; generalize e.choose.1 = j, e.choose.2 = k' at a
      rcases k' with _ | ⟨s, _ | l⟩; exacts [(label_ne a.2.1).elim, (label_ne a.2).elim, (label_ne a.2.1).elim]
    split; swap; · exact zero_le
    rename_i e; exact (add_zero _).le.trans (R.keysAt _ _ _ e.choose_spec.1).1.2.1
  have b : T "sample" ≤ _ := (one (some (false, none)) nofun).trans close.small; have c : T "sample2" ≤ _ := (one (some (true, none)) nofun).trans close.small
  have d : T "weights" + T "link" + (T "safeguard" + T "link2") + T "batch" ≤ _ := (add_le_add (add_le_add (pair false) (pair true)) (one none nofun)).trans all
  replace three := three.trans close.small
  simp only [checkLabels, List.map, List.sum_cons, List.sum_nil, div_eq_mul_inv] at b c three d ⊢; generalize ((2 : ℝ≥0∞) ^ 128)⁻¹ = z at b c three d ⊢
  refine le_of_eq_of_le (b := T "weights" + T "link" + (T "safeguard" + T "link2") + T "batch" + (3 * T "sample3" + 2 * T "sample" + 2 * T "sample2")) (by ring) ?_
  exact (add_le_add d (add_le_add (add_le_add (mul_le_mul_right three 3) (mul_le_mul_right b 2)) (mul_le_mul_right c 2))).trans (le_self_add.trans_eq (b := _ + 8 * z) (by push_cast; ring))
variable {variants : List Token → List (List Token)} (wide : ∀ prompt, (variants prompt).length ≤ 42) (who : F → I) (files : F → ProofFiles × LinkFiles)
omit R close in
/-- A client's decisions, and the verdicts in the files of some slots if the safeguard's commitment is the told one. -/
def heard (M : I → Member N O V) (variants : List Token → List (List Token)) (who : F → I) (files : F → ProofFiles × LinkFiles) (c : Ids) (x : List Token × List Token × F × List Bytes) :
    DeterministicOracleAlgorithm (List (List Token × Bool) × Option (List (ℕ × V))) := let π := x.2.2.1; do
  let each ← checkEach (fun p => do pure (← ((M (who π)).client c.1 p x.2.1 (files π)).run).isSome) (variants x.1)
  let r ← ((M (who π)).opened c (files π) x.2.2.2).run
  pure (each, if (files π).1.safeguardCommitment = c.2 then some (r.getD []) else none)
include wide in
theorem Roster.bench : Bench (heard M variants who files) fun log l => ∃ y ∈ l, let π := y.2.1.2.2.1; let m := M (who π); ∃ p, (p, true) ∈ y.2.2.1 ∧ ¬ ∃ w ∈ m.model.extractor m.extract y.1.1 log, m.claim w p y.2.1.2.1 ∧
    ∀ u ∈ y.2.2.2, ∃ g ∈ m.guard.extractor m.extract' y.1.2 log, ∀ v, (number (((files π).1.client.drop 1).take 4), v) ∈ u → m.IsRight w g p y.2.1.2.1 v := by
  let batch (c : Ids) (π : F) := (M (who π)).batch (c.1, (files π).1.safeguardCommitment) (files π).1 (files π).2
  let once (c : Ids) (v : List Token × List Token × F × List Bytes) := (M (who v.2.2.1)).protocol.thenAll (batch c v.2.2.1) false (variants v.1) v.2.1 (files v.2.2.1).1 (v.2.2.2 ++ .replicate ((M (who v.2.2.1)).slots - v.2.2.2.length) [])
  let seen (c : Ids) (π : F) (y : List Bytes) (r : List (Option (ℕ × V))) := if (files π).1.safeguardCommitment = c.2 then some (if y.length ≤ (M (who π)).slots then ((r.take y.length).mapM id).getD [] else []) else none
  have full {y : List Bytes} {s} (le : y.length ≤ s) : (y ++ List.replicate (s - y.length) []).length = s := by simp; omega
  have stop c π : Counted.Few (batch c π >>= fun _ => (failure : Check Unit)) (2 ^ 48 + 2 ^ 47 + 2 ^ 46 + 103) Any := Counted.step (close.few ..) (fun _ _ => failC) le_rfl
  have few c v : FewAlg (once c v) _ Any := few_of_bound (thenAll_bound (FewAlg.queryBound (stop c _)) ⟨R.slots _, le_rfl⟩ (wide _))
  have tread c v : Paced (once c v) := ⟨_, fun _ _ Z g h H T good caps l => then_costs l (walks_on R (close.leafy _) _ _ _ good caps)⟩
  refine ⟨book M round fine more, fun g => fine (pieceOf g), fun c v => once c v >>= fun r => pure ((variants v.1).map fun p => (p, decide ((p, true) ∈ r.1)), seen c v.2.2.1 v.2.2.2 r.2), R.mild close, close.rare,
    fun c ⟨p, o, π, evidence⟩ => ⟨fun h _ => ?_, (few c _).bind (fun _ _ => trivial) (by norm_num), (tread c _).map _⟩, ?_⟩
  · simp only [heard, evaluate_bind, evaluate_pure, FlashProve.Proof.TryingEach.evaluate_checkEach]
    refine Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) (Bool.eq_iff_iff.2 ?_)) ?_
    · rw [decide_eq_true_iff, thenAll_yes h vm, ← Check.at_bind]; rfl
    dsimp only [seen, once]
    by_cases z : (files π).1.safeguardCommitment = c.2; swap; · rw [if_neg z, if_neg z]
    rw [if_pos z, if_pos z, thenAll_evaluate]; change some (Option.getD (Check.at h _) _) = _; rw [Member.opened, Check.at_bind]
    simp only [batch, z, Check.at_bind, Check.at_guard, Check.at_mapM]
    cases Check.at h ((M (who π)).batch c (files π).1 (files π).2); · simp only [Option.elim_none, List.take_nil, List.mapM_nil, Option.bind_none, Option.getD_none, Option.pure_def, Option.getD_some, ite_self]
    simp only [Option.elim_some, Option.bind_some]
    split; swap; · rfl
    rw [if_pos (full ‹_›), List.map_append, List.take_left' (List.length_map ..), option_mapM_id]; rfl
  rintro h log q H sent ended ok lg ⟨_, m, p', mem, no⟩ nb
  obtain ⟨⟨c, p, o, π, evidence⟩, m', rfl⟩ := List.mem_map.1 m
  have l₀ := lg _ m'; have good := (ended c.1).good
  simp only [asks_bind, asks_pure, List.append_nil, evaluate_bind, evaluate_pure] at l₀ mem no
  obtain ⟨_, -, z⟩ := List.mem_map.1 mem; obtain ⟨rfl, z'⟩ := Prod.mk.inj z; replace mem := of_decide_eq_true z'; clear z z'
  dsimp only [once, seen] at mem no l₀
  rw [thenAll_evaluate] at mem no; rw [thenAll_asks] at l₀
  rcases eb : Check.at h (batch c π) with _ | ⟨root, outcome⟩ <;> rw [eb] at mem no l₀; · cases mem
  rw [Option.elim_some] at mem no l₀; rw [logged_append, logged_append] at l₀
  obtain ⟨q', hq, z⟩ := List.mem_map.1 mem; obtain ⟨rfl, pass⟩ := Prod.mk.inj z; obtain ⟨⟨⟩, pass⟩ := Option.isSome_iff_exists.1 pass
  obtain ⟨-, lt, masks, mask, reply, verdict, holds, -, sealed⟩ := rest_sealed (protocol := (M (who π)).protocol.toProtocol) good (Check.does_of_at pass) fun y hy => l₀.2.1 y (List.mem_flatMap.2 ⟨q', hq, hy⟩)
  obtain ⟨-, y, y', ⟨my, my'⟩, w, ew, all⟩ := R.shows (who π) good (fun _ => trivial) (ended c.1).of ok nb (Check.does_of_at eb) l₀.1
  have s := sealed (Fits := fun _ => True) ⟨⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, trivial, R.words _ _ _ _ _ _ holds⟩
  obtain ⟨g, eg, right⟩ := all _ lt _ s q' rfl holds
  have k := (R.priced (who π) (pieceOf (short (fn h)))).1
  refine no ⟨w, ((ended c.1).extractor _ _ (k false).1.1 my.1 my.2).trans ew, right.1, fun l hl => ?_⟩
  obtain ⟨z, hl⟩ := Option.ite_none_right_eq_some.1 hl; obtain rfl := Option.some.inj hl
  refine ⟨g, ((ended c.2).extractor _ _ (k true).1.1 (z ▸ my'.1) my'.2).trans eg, fun u mem' => right.2 u ?_⟩
  split at mem'; swap; · cases mem'
  rename_i le; dsimp only at mem'
  rw [if_pos (full le), List.map_append, List.take_left' (List.length_map ..), option_mapM_id] at mem'
  rw [if_pos (full le)] at l₀
  generalize hm : List.mapM (m := Option) _ evidence = vs at mem'; cases vs; · cases mem'
  obtain ⟨file, mf, ef⟩ := (mem_of_mapM hm).2 _ mem'
  exact ((slot_read (protocol := (M (who π)).protocol.toProtocol) (Check.does_of_at ef)).2 _ H good fun y hy => l₀.2.2 y (List.mem_flatMap.2 ⟨file, List.mem_append_left _ mf, hy⟩)).2 _ _ s
open ByName in
include wide in
/-- By name. Equal names mean equal commitments. -/
theorem Roster.names (tests : ∀ i j, (M i).configuration = (M j).configuration → (M i).model.frame = (M j).model.frame → (M i).guard.frame = (M j).guard.frame → ∀ o s x p y, (M i).holds o s x p y → (M j).holds o s x p y) {A : BitCheck} {naming : Naming A} {W G : Type} {e : Reader W} {e' : Reader G} {Right}
    (who : A.Shared → I) (files : A.Shared → ProofFiles × LinkFiles) (own : A.ClientFiles → Bytes) (shown : A.Evidence → List Bytes) (mark : A.Shared → V → A.Reading)
    (brought : ∀ π, naming.brought π = (files (A.shared π)).1.safeguardCommitment ∧ A.slot π = number (((own π).drop 1).take 4))
    (ruled : ∀ h, endRule.on h = h → (∀ c p o π, let x := A.shared π; (A.check (c, naming.brought π) p o π).evaluate h = (Check.at h ((M (who x)).client c p o ({ (files x).1 with client := own π }, (files x).2))).isSome) ∧
      ∀ c x, (∀ y slot, (A.read c x y).evaluate h slot = (((M (who x)).unveil c (files x) (shown y)).evaluate h slot).map (mark x)) ∧ (naming.name c x).evaluate h = ((M (who x)).name c (files x)).evaluate h)
    (gives : ∀ (c : Ids) log x p o v, ∀ w ∈ (M (who x)).model.extractor (M (who x)).extract c.1 log, ∀ g ∈ (M (who x)).guard.extractor (M (who x)).extract' c.2 log, (M (who x)).IsRight w g p o v → ∃ w ∈ e c.1 log, ∃ g ∈ e' c.2 log, Right w g p o (mark x v)) :
    Bench (naming.answer variants) fun log l => ∃ x ∈ l, ∃ y ∈ l, x.1.2 = y.1.2 ∧ Fooled Right (e y.1.1 log) (e' y.1.2 log) [x.2, y.2] := by
  let held (c : Ids) : Handed A → A.Shared × ProofFiles | .client _ _ π _ => (A.shared π, { (files (A.shared π)).1 with client := own π }) | .bitsRead x _ _ => (x, (files x).1.under c.2)
  let asked : Handed A → List (List Token) × List Token × List Bytes × Bytes | .client p o _ f => (variants p, o, [], f) | .bitsRead _ y f => ([], [], shown y, f)
  let run (c) (x) := (M (who (held c x).1)).once c.1 (held c x).2 (files (held c x).1).2 (asked x).1 (asked x).2.1 (asked x).2.2.1 (asked x).2.2.2
  let tell : Handed A → Option (Bool × Bytes) × List (List Token × Bool) × List (Option (ℕ × V)) → ByName.Seen A
    | .client p _ _ _, r => (r.1, (variants p).map fun v => (v, decide ((v, true) ∈ r.2.1)), fun _ => none)
    | .bitsRead x _ _, r => (r.1, [], fun slot => (((M (who x)).protocol.together r.2.2).bind (·.lookup slot)).map (mark x))
  have few c x : FewAlg (run c x) _ Any := few_of_bound (by_bound (Member.split ..) (FewAlg.queryBound (close.few ..)) ⟨R.slots _, le_rfl⟩ (n := 42) (by cases x; exacts [wide _, Nat.zero_le _]))
  have tread c x : Paced (run c x) := ⟨_, fun _ _ Z g h H T good caps l => by_costs (Member.split ..) l (walks_on R (close.leafy _) _ _ _ good caps)⟩
  refine ⟨book M round fine more, fun g => fine (pieceOf g), fun c x => run c x >>= fun r => pure (tell x r), R.mild close, close.rare, fun c x => ⟨fun h k => ?_, (few c x).bind (fun _ _ => trivial) (by norm_num), (tread c x).map _⟩, ?_⟩
  · obtain ⟨checks, rest⟩ := ruled h k
    obtain ⟨p, o, π, f⟩ | ⟨s, y, f⟩ := x <;> simp only [Naming.answer, Naming.line, (rest _ _).2, checks, Member.name, evaluate_bind, evaluate_pure, FlashProve.Proof.TryingEach.evaluate_checkEach, tell, run, held, asked]
    · refine Prod.ext (.trans ?_ (congrArg Prod.fst (by_eq (Member.split ..)).1).symm) (Prod.ext (List.map_congr_left fun v vm => congrArg (Prod.mk v) (Bool.eq_iff_iff.2 ?_)) rfl)
      · rw [(brought _).1]; exact congrArg (fun x => (ByName.listed (ByName.named (Check.at h x)) f).evaluate h) (Member.ended_files ..).symm
      · rw [decide_eq_true_iff, (by_eq (Member.split ..)).1, thenAll_yes h vm, Member.client, Check.at_bind]
    · refine Prod.ext (.trans ?_ (congrArg Prod.fst (by_eq (Member.split ..)).1).symm) (Prod.ext rfl (funext fun slot => ((rest c s).1 y slot).trans (congrArg (Option.map _) (Member.unveil_eq ..))))
      exact congrArg (fun x => (ByName.listed (ByName.named (Check.at h x)) f).evaluate h) (Member.ended_files ..).symm
  rintro h log q H sent ended ok lg ⟨_, a, _, a', second, p, o, π, f, x, y, f', _, _, v, m, m', yes, has, eq, no⟩ nb
  simp only [asks_bind, asks_pure, List.append_nil] at lg
  have core c c' (a : (c, .client p o π f) ∈ sent) (a' : (c', .bitsRead x y f') ∈ sent) : let s := tell (.client p o π f) ((run c (.client p o π f)).evaluate h); let s' := tell (.bitsRead x y f') ((run c' (.bitsRead x y f')).evaluate h)
      (v, true) ∈ s.2.1 → s.1.isSome → s.1 = s'.1 → c.1 = c'.1 ∧ f = f' ∧ ∀ r ∈ s'.2.2 (A.slot π), ∃ w ∈ e c'.1 log, ∃ g ∈ e' c'.2 log, Right w g v o r := by
    replace a := lg _ a; replace a' := lg _ a'
    dsimp only [tell, run, held, asked] at a a' ⊢
    intro yes has eq
    obtain ⟨_, -, z⟩ := List.mem_map.1 yes; obtain ⟨rfl, z'⟩ := Prod.mk.inj z
    have same := (oneCommitment R (ended c.1).good a a' has eq).1
    rw [same] at a z' has eq
    obtain ⟨k, -, w, i, g, j, right⟩ := caughtKeys R (fun i j _ _ _ _ => tests i j) (files' := (files x).1.under c'.2) (ended _) (ended c'.2) ok nb (fun _ => trivial) (fun _ => trivial) a a' (of_decide_eq_true z') has eq
    refine ⟨same, k, fun _ got => ?_⟩
    obtain ⟨n, d, rfl⟩ := Option.map_eq_some_iff.1 got
    exact gives c' log x _ o n w i g j (right.2 n ((brought π).2 ▸ d))
  obtain ⟨⟨c, z⟩, b, rfl⟩ := List.mem_map.1 a; obtain ⟨⟨c', z'⟩, b', rfl⟩ := List.mem_map.1 a'
  obtain i | i := List.mem_pair.1 m <;> obtain j | j := List.mem_pair.1 m' <;> cases i <;> cases j <;> simp only [evaluate_bind, evaluate_pure] at yes has eq no
  · have k := core _ _ b b' yes has eq; exact no.elim (· k.2.1) fun ⟨r, got, no⟩ => no (k.2.2 r got)
  · have k := core _ _ b' b yes has eq; obtain rfl : c' = c := Prod.ext k.1 second.symm; exact no.elim (· k.2.1) fun ⟨r, got, no⟩ => no (k.2.2 r got)
end KL.AnyFiles
theorem KL.AnyFiles.Member.whole {N O V : Type} [DecidableEq N] (m : KL.AnyFiles.Member N O V) (h c π y) : FlashProve.Compiler.Check.at h (m.batch c π.1 π.2 >>= m.protocol.bitCheckRest y) =
    (FlashProve.Compiler.Check.at h (m.opened c π y)).filter fun l => (l.map (·.1)).Perm (List.range m.slots) := by
  open FlashProve.Compiler in
  rw [KL.AnyFiles.Member.opened, Check.at_bind, Check.at_bind]
  cases Check.at h (m.batch c π.1 π.2); · rfl
  show Check.at h (Protocol.bitCheckRest ..) = _
  simp only [Protocol.bitCheckRest, Check.at_bind, Check.at_guard, Check.at_pure, Check.at_mapM, Option.bind_some]
  cases e : List.mapM (m := Option) _ y; · split <;> rfl
  rename_i l
  by_cases k : (l.map (·.1)).Perm (List.range m.slots)
  · rw [if_pos (by rw [← (mem_of_mapM e).1]; simpa using k.length_eq.le)]; simp [k, Option.filter]
  · split <;> simp [k, Option.filter]
namespace KL.Guarded
open FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open scoped ENNReal NNRat Classical
variable {p : ℕ} [Big p] {I : Type} {S : I → Guarded p} {m wide z Knows y Sees more} {round total : ℚ≥0} (T : ServiceTypes) (proof : T.Package → ProofFiles) (c : ∀ i, (S i).Vouched round total)
  (k : Alike S m wide more fun _ _ _ => True) (o : OnceStamps S z Knows y Sees more fun _ _ _ => True)
include c o in
theorem sealedOnce_leafy (batch : ∀ i, ∀ t ∈ z i, (S i).Formed) (i) : Leafy (sealedOnce S m wide z Knows y Sees i).protocol := by
  have r := Guarded.Vouched.regular (bitCheckTypes Unit Unit Unit Unit) (fun _ => CodeToy.Argument.noFiles) (m i) (c i)
  have a := r.model.rounds; have b := (r.safeguard _ rfl).rounds
  have one g direct (old : ∀ s o, Rounds.RegularTrees (direct s o)) s u : (roundsBy ((S i).halfAt g) (y i g) direct s u).RegularTrees := by
    cases e : y i g; · exact old s u
    show Rounds.RegularTrees (ite ..); split; swap; · trivial
    unfold System.onceRounds; split; swap; · trivial
    intro found
    obtain ⟨-, v, e, c, -⟩ := Programs.FormedOnce.calm (S := (S i).halfAt g s) (by have := (o.formed i g _ e).1; cases g <;> exact this) _ (Iop.isSecond u) _
    dsimp only; rw [e]; exact (c.regular (bound := ⊤) (errors := []) (System.low _ _ _) nofun).trees
  refine ⟨⟨⟨(a false).1, (a false).2.1, one false _ (a false).trees.2.2⟩, by rintro _ ⟨⟩; exact ⟨(b false).1, (b false).2.1, one true _ (b false).trees.2.2⟩, fun s u x w => ?_⟩, (a true).trees, by rintro _ ⟨⟩; exact (b true).trees⟩
  show Rounds.RegularTrees (Option.elim (z i) _ _)
  cases e : z i; · exact ((r.online u).2 ..).trees
  show Rounds.RegularTrees (ite ..); split; swap; · trivial
  obtain ⟨-, v, e, c, w⟩ := (batch i _ e).calm _ (Iop.isSecond u) _
  exact e ▸ (c.regular' (bound := ⊤) (errors := []) (fun j => (Pair.work_le _ _ j).1.trans (by omega)) w nofun).trees
include c k o in
/-- Members with one program for a side pay no more for it than any of them. -/
theorem once_level {fine} (top : ∀ i σ, ((stamped S m wide z Knows i).top σ).Sound (up round) (fine σ) fun o => ((S i).batchLayout (Iop.isSecond o)).credit ((S i).chances.online o))
    (like : ∀ i l b, ∃ j, (∀ σ, (half S i σ b).bound ++ (half S i σ b).frame = (half S j σ b).bound ++ (half S j σ b).frame) ∧ (y i b).map (fun t => (t.tag, t.sealed)) = (y j b).map (fun t => (t.tag, t.sealed)) ∧
      ∀ σ, ((half S j σ b).schemeLayout.credit (half S j σ b).errors.model) = (half S l σ b).schemeLayout.credit (half S l σ b).errors.model) (σ i j l) : let M := sealedOnce S m wide z Knows y Sees
    (((M i).side σ false).price (up round) fine σ).cost + (((M j).side σ true).price (up round) fine σ).cost + AnyFiles.most (((M l).top σ).price (up round) fine σ) ≤ up total + 3 * (1 / 2 ^ 256) := by
  intro M
  have one i b : (((M i).side σ b).price (up round) fine σ).cost ≤ AnyFiles.most ((half S l σ b).schemeLayout.credit (half S l σ b).errors.model false) + AnyFiles.most ((half S l σ b).schemeLayout.credit (half S l σ b).errors.model true) + 1 / 2 ^ 256 := by
    obtain ⟨j, e, tag, same⟩ := like i l b
    have q := k.once i j σ b false [] trivial trivial trivial (e σ); have q' := k.once j i σ b false [] trivial trivial trivial (e σ).symm
    have sizes i : (half S i σ b).onceSizes = ((S i).stack b).onceSizes := by cases b <;> rfl
    have tied : (member S m wide i).tied σ b = (member S m wide j).tied σ b := by
      have r := q.eq (half_ok i σ c b).1.1 (half_ok j σ c b).1.1
      exact funext₃ fun _ _ _ => propext ⟨fun h x => h ⟨x.1, q.trans x.2⟩, fun h x => h ⟨x.1, q'.trans x.2⟩⟩
    have w := q.under (half_ok i σ c b).1.1 (half_ok j σ c b).1.1
    have sz := (q.keyed (half_ok i σ c b).1.1 (half_ok j σ c b).1.1).2.2.1; rw [sizes, sizes] at sz
    have r := q.eq (half_ok i σ c b).1.1 (half_ok j σ c b).1.1
    have zs := q.sizes; simp only [Prod.mk.injEq] at zs
    have rw' : raw (half S i σ b) b = raw (half S j σ b) b := by simp only [raw, System.scheme, Programs.codeAt, r.1, q.pt, zs]
    have side : (M i).side σ b = (M j).side σ b := by
      rw [side_once, side_once, rw', r.2.1, tied, w.1, w.2]
      simp only [sealedOnce]
      cases f : y i b <;> cases g : y j b <;> simp only [f, g, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq, Option.mem_def, forall_eq', Prod.mk.injEq] at tag ⊢
      simp only [rootOf, Option.map_some, Option.elim_some, Key.root, Key.sample, sz, tag.1, tag.2]
    obtain ⟨est, s⟩ := side_under (m := m) (wide := wide) (z := z) (Knows := Knows) c o j σ b (fine σ)
    rw [side, ← same σ]; exact (cheap_ok _ s).2.trans_eq (by cases b <;> rfl)
  have sum {a b t e u : ℝ≥0∞} (h : a + b + t ≤ u) : a + e + (b + e) + (t + e) ≤ u + 3 * e := le_of_eq_of_le (by ring) (add_le_add h le_rfl)
  exact (add_le_add (add_le_add (one i false) (one j true)) (cheap_ok AnyFiles.most (top l σ)).2).trans (sum (priced c l))
omit c k o
variable {front : ℕ} {frame : I → Bytes} {frames : I → Bool → Bytes} {fronts : Bool → ℕ} (K : OnceKin S frame frames fronts) (plain : Alike S m wide (fun _ => []) fun _ _ _ => True)
  (shared : ∀ i j b, ((S i).stack b).bound = ((S j).stack b).bound ∧ ((S i).stack b).frame = ((S j).stack b).frame)
include K shared in
theorem like (i l : I) (t : Seals) (b) : ((S i).stack b).bound ++ (S i).tagsBy t b ++ ((S i).stack b).frame = ((S l).stack b).bound ++ (S l).tagsBy t b ++ ((S l).stack b).frame ∧
    ((S i).stampBy (frames i) t b).map (fun t => (t.tag, t.sealed)) = ((S l).stampBy (frames l) t b).map fun t => (t.tag, t.sealed) := by
  rw [(shared i l b).1, (shared i l b).2, tagsBy, tagsBy, stampBy, stampBy, K.has i l b]; exact ⟨rfl, by split <;> rfl⟩
include T proof K plain shared
theorem underAll_close (c : ∀ i, (S i).Vouched round total) (F : ∀ i, (S i).Formed) (long : ∀ i, front ≤ ((S i).describe (m i)).length)
    (one : ∀ i j, frame i = frame j → ((S i).indexSizes, (S i).index.words, (S i).pt) = ((S j).indexSizes, (S j).index.words, (S j).pt) ∧ ∀ σ, (strungAt S i σ).trueRows (m i) = (strungAt S j σ).trueRows (m j))
    {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) : let M := underAll S m wide front frame frames
    (∀ q, Leafy (M q).protocol) ∧ ∀ σ i j l, (((M i).side σ false).price (up round) fine σ).cost + (((M j).side σ true).price (up round) fine σ).cost + AnyFiles.most (((M l).top σ).price (up round) fine σ) ≤ up total + 3 * (1 / 2 ^ 256) :=
  let ⟨a, b, d, e, f⟩ := all_parts c F K long plain one
  ⟨sealedOnce_leafy a e fun q t x => (d.formed q t x).1, once_level a b e (fun q σ => top_stamped T proof a b d q σ fun ok => f q σ (told _ σ ok)) fun i l b =>
    have u := like K shared i.1.1 l.1.1 i.1.2 b; ⟨((l.1.1, i.1.2), l.2), fun _ => by cases b <;> exact u.1, u.2, fun _ => by cases b <;> rfl⟩⟩
theorem underOnce_close (c : ∀ i, (S i).Vouched round total) {fine} (told : ∀ i σ, fine σ → ∀ F, let A := strungAt S i σ; ∀ f ∈ A.index.sure ++ A.index.far, f.Says { A.toGround with Format := F } (A.batchData (m i)) 0) : let M := underOnce S m wide frames
    (∀ q, Leafy (M q).protocol) ∧ ∀ σ i j l, (((M i).side σ false).price (up round) fine σ).cost + (((M j).side σ true).price (up round) fine σ).cost + AnyFiles.most (((M l).top σ).price (up round) fine σ) ≤ up total + 3 * (1 / 2 ^ 256) := by
  suffices parts : Alike (taggedBy S) (m ·.1) (wide ·.1) (allPlace 0 fronts) (fun _ _ _ => True) ∧ OnceStamps (taggedBy S) (fun _ => none) (fun _ _ => True) (fun q => (S q.1).stampBy (frames q.1) q.2) (fun _ _ _ => True) (allPlace 0 fronts) fun _ _ _ => True by
    have v (q : I × Seals) := (c q.1).onceTagged ((S q.1).tagsBy q.2)
    have same i σ : (stamped (taggedBy S) (m ·.1) (wide ·.1) (fun _ => none) (fun _ _ => True) i).top σ = (member (taggedBy S) (m ·.1) (wide ·.1) i).top σ := by unfold AnyFiles.Member.top stamped; simp only []; congr 1; exact funext fun _ => propext ⟨fun _ => nofun, fun _ => nofun⟩
    exact ⟨sealedOnce_leafy v parts.2 fun _ => nofun, once_level v parts.1 parts.2 (fun q σ => same q σ ▸ top_plain q σ T proof v parts.1 (told q.1 σ)) fun i l b =>
      have u := like K shared i.1 l.1 i.2 b; ⟨(l.1, i.2), fun _ => by cases b <;> exact u.1, u.2, fun _ => by cases b <;> rfl⟩⟩
  have a := plain.onceTagged K
  have stamp {q : I × Seals} {b t} (e : t ∈ (S q.1).stampBy (frames q.1) q.2 b) : (S q.1).hasIndex b ∧ t = ⟨frames q.1 b, (q.2 b).1.1, (q.2 b).2⟩ := by
    unfold stampBy at e; split at e; exacts [⟨‹_›, (Option.some.inj e).symm⟩, nomatch e]
  refine ⟨⟨a.wider, fun _ _ _ _ _ _ _ _ _ => id, fun i j σ b l _ _ _ _ => a.once i j σ b l [] trivial trivial trivial, fun i j σ b _ _ _ _ => a.point i j σ b [] trivial trivial trivial,
    fun i j σ _ _ _ _ => a.batch i j σ [] trivial trivial trivial⟩, ⟨fun q b t e => ?_, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial, fun i j b l _ _ _ _ e => ?_, fun i j b b' _ _ _ _ t e t' e' f => ?_, fun _ _ _ _ _ _ _ _ _ => nofun⟩⟩
  · obtain ⟨has, rfl⟩ := stamp e
    rw [stack_tagged, tagsBy, if_pos has]
    refine ⟨(K.formed _).1 b has, System.points_tagged _ (q.2 b).1.2, fun l r _ => HashCore.Game.extra_mem (List.mem_append_right _ (List.mem_singleton.2 (.symm ?_)))⟩
    rw [placeOf_once]
    show HashCore.Game.digAt (firstInput _ (_ ++ (q.2 b).1.1 ++ _ ++ r)) _ = _
    rw [← List.take_append_drop 32 (q.2 b).1.1, List.append_assoc, List.append_assoc, List.append_assoc, List.take_append_drop]
    exact first_digAt _ _ _ _ (by rw [K.long _ _ has]) (List.length_take_of_le (by rw [(q.2 b).1.2]; decide))
  · have := (K.cut (i := i) (j := j) (b := b) (by cases b <;> exact e)).2
    unfold tagsBy at this; unfold stampBy; rw [← K.has i.1 j.1 b] at this ⊢
    split <;> rename_i has; exacts [by simpa [has] using this, rfl]
  · obtain ⟨has, rfl⟩ := stamp e; obtain ⟨has', rfl⟩ := stamp e'
    have q := K.index _ _ _ _ has has' f
    have rows (q : I × Seals) b (has : (S q.1).hasIndex b) σ : (half (taggedBy S) q σ b).onceRows = ((S q.1).stack b).onceRows := by
      have u := (halfAt_once (((K.formed q.1).onceTagged ((S q.1).tagsBy q.2))) (b := b) (by cases b <;> exact has) ((S q.1).index.pieces.map (σ · |>.bytes))).2
      rw [stack_tagged, ((K.formed _).1 b has).rows_tagged] at u; cases b <;> exact u
    exact ⟨by cases b <;> cases b' <;> exact q.1, fun σ => (rows i b has σ).trans (q.2.trans (rows j b' has' σ).symm)⟩
omit K plain shared T proof
open KL.Klv KL.Bond KL.Visit HashCore.F128 Counted in
/-- A twin under a key, in the games on one log. -/
theorem twinBench {S : Guarded p128} (c : S.Vouched (1 / 2 ^ 128) perCheck) (few : S.calls ≤ 2 ^ 48) (G : S.FormedOnce) (other : ¬ S.hasIndex true) (U : ServiceTypes) (proof : U.Package → ProofFiles) (m : S.Mode) (frame : Bytes)
    (told : ∀ F mode s, ∀ f ∈ S.index.granted, f.Says { S.toGround with Format := F } (S.feed s (S.batchData mode)) 0) (small : up perCheck + 3 * (1 / 2 ^ 256) ≤ 369 / 2 ^ 128) :
    Bench (fun cs (x : List Token × List Token × ((ProofFiles × LinkFiles) × Tag × Bytes) × List Bytes) => Bond.passes ((Paths.bitCheckOnce (S.relinked U proof m) (S.takeOnce (fun _ => frame) false) fun stamp => (S.onceKey false stamp, none)).underRule endRule) cs x)
      fun log l => ∃ y ∈ l, y.2.2 = true ∧ ¬ ∃ w ∈ S.weightsOf U proof y.1.1 log, ∃ s ∈ S.bareOf U proof y.1.2 log, ∃ p o v, S.IsRight m w.1 s.1 p o v := by
  have K : OnceKin (fun _ : Unit => S) (fun _ => 0 :: frame) (fun _ _ => frame) fun b => (S.stack b).bound.length :=
    ⟨fun _ => G, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ b b' u v _ => by cases b <;> cases b' <;> first | exact ⟨rfl, rfl⟩ | exact (other u).elim | exact (other v).elim, fun _ _ _ _ e => by simpa using congrArg List.length e⟩
  have k : Alike (fun _ : Unit => S) (fun _ => m) (fun _ => S.inputs m) (fun _ => []) fun _ _ _ => True := ⟨fun _ => ⟨c.distance.2.2.1 m, fun _ _ _ => id⟩, fun _ _ _ _ _ _ _ _ _ => id, fun i _ σ b _ _ _ _ _ _ => itself _ i σ b,
    fun _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, fun _ _ _ => id, rfl⟩, fun _ _ _ _ _ _ _ _ => rfl⟩⟩
  have R := underOnce_roster (fine := fun σ => S.Far (S.index.pieces.map (σ · |>.bytes))) U proof (fun _ => c) K k (fun _ σ far F => List.forall_mem_append.2 ⟨fed (S := { S with Format := F }) c.passes (fun m => ⟨told F m, (c.granted m).2⟩) _ m, fun f a => far.format c.passes F f a _⟩) (by rw [← NNRat.cast_le (K := ℚ)]; norm_num)
  have near := underOnce_close (fine := fun σ => S.Far (S.index.pieces.map (σ · |>.bytes))) U proof K k (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ => c) (fun _ σ far F => List.forall_mem_append.2 ⟨fed (S := { S with Format := F }) c.passes (fun m => ⟨told F m, (c.granted m).2⟩) _ m, fun f a => far.format c.passes F f a _⟩)
  let M := underOnce (fun _ : Unit => S) (fun _ => m) (fun _ => S.inputs m) fun _ _ => frame
  have same h cs x y (t : Tag × Bytes) : Check.at h (Paths.batchOnce (S.relinked U proof m) (S.takeOnce (fun _ => frame) false) (fun z => (S.onceKey false z, none)) cs (x, y) t) = Check.at h ((M ((), fun _ => t)).batch cs x y) := by
    refine .symm ((underOnce_batch U proof h () (fun _ => t) (G := G) cs x y).trans ?_)
    have u : S.takeOnce (fun _ => frame) true t = pure () := if_neg other
    have v : S.onceKey true t = none := if_neg other
    simp only [Paths.batchOnce, u, v, bind_pure_unit]; rfl
  have rare := ((lintegral_string (pieces_ok c.passes).2.2 fun s => ¬ S.Far s).trans (Iop.Proof.chance_distinct (pieces_ok c.passes).2.1 (pieces_ok c.passes).1 _)).le.trans (c.far.trans (up_mono c.count.2))
  have b := R.bench ⟨⟨((), fun _ => (⟨.replicate 64 0, List.length_replicate⟩, []))⟩, by simp [up], fun _ => show 1 ≤ 22 by omega, fun _ _ _ _ => (near.2 ..).trans small, le_trans (le_of_eq (by congr!)) (rare.trans up_strung.le), near.1,
    fun q _ _ _ => few_le ((underOnce_brief (fun _ => c) K (fun _ => few) q).few ..) (show S.calls + _ + _ + _ ≤ _ by omega)⟩ (variants := ([·])) (fun _ => by simp) (F := (ProofFiles × LinkFiles) × Tag × Bytes) (fun π => ((), fun _ => π.2)) (·.1)
  refine b.map (·, ·) (fun _ x s => s.1.any (·.2) && ((s.2.filter fun l => (l.map (·.1)).Perm (List.range S.slots)).bind (·.lookup (number ((x.2.2.1.1.1.client.drop 1).take 4)))).isSome) (fun h r cs ⟨p, o, ⟨⟨x, y⟩, t⟩, ev⟩ => ?_) ?_
  · simp only [Bond.passes, BitCheck.underRule, Paths.bitCheckOnce, through_evaluate_bind, evaluate_underRule, r, evaluate_bind, evaluate_pure, heard, FlashProve.Proof.TryingEach.evaluate_checkEach, List.map_cons, List.map_nil, List.any_cons, List.any_nil, Bool.or_false,
      DeterministicOracleAlgorithm.evaluate]
    by_cases e : x.safeguardCommitment = cs.2; swap; · simp [e]
    obtain ⟨c₁, c₂⟩ := cs; cases e
    simp only [and_true, if_true, Bool.decide_eq_true]
    refine congrArg₂ _ (congrArg Option.isSome ((Check.at_bind ..).trans ((congrArg (Option.bind · _) (same ..)).trans (Check.at_bind ..).symm))) (congrArg Option.isSome ?_)
    refine (congrArg (Option.bind · _) ((Check.at_bind ..).trans ((congrArg (Option.bind · _) ((same ..).trans (congrArg _ (AnyFiles.Member.batch_client ..)))).trans ((Check.at_bind ..).symm.trans ((M ((), fun _ => t)).whole h _ (x, y) ev))))).trans ?_
    change Option.bind (Option.filter _ (Check.at h _)) _ = Option.bind (Option.filter _ (some (Option.getD (Check.at h _) []))) _
    cases Check.at h _; swap; · rfl
    simp only [Option.getD_none, Option.filter]; split <;> rfl
  rintro log l ⟨_, i, yes, no⟩; obtain ⟨⟨cs, x, s⟩, i', rfl⟩ := List.mem_map.1 i
  obtain ⟨a, read⟩ := Bool.and_eq_true_iff.1 yes; obtain ⟨v, read⟩ := Option.isSome_iff_exists.1 read; obtain ⟨u, read, z⟩ := Option.bind_eq_some_iff.1 read
  obtain ⟨⟨p, _⟩, mp, rfl⟩ := List.any_eq_true.1 a
  refine ⟨_, List.mem_map_of_mem i', p, mp, fun ⟨w, a, _, b⟩ => no ?_⟩
  obtain ⟨s', b, eq⟩ := b u (Option.filter_eq_some_iff.1 read).1
  exact ⟨w, a, s', b, _, _, _, eq v (mem_of_lookup z)⟩
end KL.Guarded
