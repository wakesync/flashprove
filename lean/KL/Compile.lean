-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Compile.lean: what the compiler keeps of an accepted schedule: soundness, also with links, and binding. -/
import KL.Sound
import KL.CompileKit
import Face.Final.IopLinked
set_option linter.unusedSectionVars false
namespace KL
open Finset Function FlashProve FlashProve.Compiler
open scoped ENNReal NNRat
open VerifiableInference
variable {p : ℕ} [Big p] (S : System p) (T : ServiceTypes) (proof : T.Package → ProofFiles) {Secrets : Type} {Tape : S.Mode → Type}
  (provers : Iop.Provers (T := S.types T proof) S.family Secrets Tape) (draws : Iop.Draws (S.types T proof) Tape)
  (nextToken : S.Mode → S.Weights → List Token → Option Token) (claims : ServiceClaims (S.types T proof))
  (other : OtherFiles (Iop.laidOut (T := S.types T proof) S.family S.layout provers draws) Tape) (provider : T.Provider) (mode : S.Mode) {round total : ℚ≥0}
/-- The compiled system at a mode, with any provers and other files. -/
noncomputable abbrev System.compiled := (Iop.compile (T := S.types T proof) S.family S.layout provers draws nextToken claims other).system provider mode
noncomputable abbrev System.extractor := Iop.Family.extractor (T := S.types T proof) S.family S.layout

/-! ## The layout is regular -/

theorem System.sizes (yes : S.accepts) (b : Bool := false) : (S.codeAt b).n ≤ 2 ^ 35 ∧ S.slots < 2 ^ 32 := by
  simp only [Programs.accepts, Code.johnson, Code.exact, decide_eq_true_eq] at yes
  exact ⟨(yes.1 b).1.2.2, yes.2.2.2.2.1.1⟩

theorem labels_small : ∀ l ∈ ["link", "batch", "weights", "sample"], l.length < 2 ^ 32 ∧ ∀ letter ∈ l.toList, letter.toNat < 256 := by
  have short : ∀ l ∈ ["link", "batch", "weights", "sample"], l.length < 8 := by decide
  exact fun l m => ⟨(short l m).trans (by norm_num), by revert l; simp⟩

theorem System.proof_eq (linking string second point answer) : S.scheme.proof linking string second point answer = S.proofOnce (S.tie linking second) point answer := by
  cases linking <;> rfl

theorem System.credit_once (linking options) :
    S.schemeLayout.credit S.errors.model linking options = (S.credited false (S.tie linking (Iop.isSecond options)).moves).map up := credit_plain _
theorem System.credit_batch (options) : (S.layoutOf true (S.online (Iop.isSecond options))).credit (S.errors.online options) =
    (S.credited true (S.online (Iop.isSecond options))).map up := credit_plain _

theorem System.low (batch ms j) : ((S.tossesOf batch ms).map (·.1)).getD j 0 ≤ 256 := by
  rw [List.getD_eq_getElem?_getD]
  cases e : ((S.tossesOf batch ms).map (·.1))[j]? with
  | none => exact Nat.zero_le _
  | some w =>
    obtain ⟨q, m, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e)
    exact (tosses_work _ _ _ q m).trans (by omega)

theorem Programs.within_round {S : Programs} (count : S.within round total) : up (errSample S.rows S.code) ≤ up round ∧
    (∀ linking second, ∀ e ∈ (S.credited false (S.tie linking second).moves).map up, e ≤ up round) ∧ ∀ second, ∀ e ∈ (S.credited true (S.online second)).map up, e ≤ up round := by
  simp only [Programs.within, decide_eq_true_eq, List.forall_mem_cons, List.forall_mem_append] at count
  refine ⟨up_mono (count false false false).1.1, fun linking b => List.forall_mem_map.2 fun e m => up_mono ?_,
    fun b => List.forall_mem_map.2 fun e m => up_mono ((count b b b).1.2.2 e m)⟩
  cases linking
  exacts [(count b b b).1.2.1.1 e m, (count b b b).1.2.1.2 e m]

theorem Programs.within_total {S : Programs} (count : S.within round total) (a b c) : let sample := up (errSample S.rows S.code)
    sample + ((S.credited false (S.tie false a).moves).map up).sum + (sample + ((S.credited false (S.tie true b).moves).map up).sum) +
      ((S.credited true (S.online c)).map up).sum ≤ up total := by
  simp only [Programs.within, decide_eq_true_eq, List.sum_append] at count
  simp only [up_sum, ← up_add]
  refine up_mono (le_of_eq_of_le ?_ (count a b c).2)
  simp only [Programs.tie, if_true, Bool.false_eq_true, if_false]
  ring

theorem System.rounds_regular (count : S.within round total) (linking string options) :
    (S.scheme.rounds S.schemeLayout linking string options).Regular (up round) (S.schemeLayout.credit S.errors.model linking options) 0 0 := by
  refine ⟨List.nodup_singleton _, fun found => ?_⟩
  rw [if_neg Bool.false_ne_true]
  dsimp only
  rw [S.proof_eq, S.credit_once]
  exact (verifier_costs ..).regular (S.low _ _) ((Programs.within_round count).2.1 _ _)

theorem System.scheme_regular (count : S.within round total) : S.scheme.Regular S.schemeLayout (up round) S.errors.model where
  sealName := ⟨show dom ≠ given by decide, fun _ _ _ _ _ => by
    rw [S.proof_eq]
    exact verifier_avoids _ _ _ _ _ _ _ ⟨List.mem_cons_self, show dom ∉ [given] by decide⟩⟩
  cells _ _ _ _ m := by cases m; exact fun _ _ => Cell.place.inj
  rounds linking := by
    refine ⟨trivial, trivial, fun string options => ?_, ?_⟩
    · cases linking
      · show (ite _ _ _ : Rounds _ _).Regular _ _ _ _
        split
        exacts [S.rounds_regular count false string options, trivial]
      · exact S.rounds_regular count true string options
    · cases linking
      exacts [fun l m => labels_small l (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)),
        fun l m => labels_small l ((List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))]

theorem System.regular (count : S.within round total) : (Iop.Family.at (T := S.types T proof) S.family mode).Regular
    (Iop.FamilyLayout.at (T := S.types T proof) S.family S.layout mode) S.errors ⟨up round, up total, 0⟩ where
  pieces := ⟨rfl, .nil, nofun⟩
  model := S.scheme_regular count
  safeguard := nofun
  online options := ⟨fun _ _ m => by cases m; exact fun _ _ => Cell.place.inj, fun _ _ _ =>
    (verifier_costs ..).regular' (S.low _ _) (verifier_wide ..) (S.credit_batch options ▸ (Programs.within_round count).2.2 _)⟩
  string := le_rfl
  sample := (Programs.within_round count).1
  total a b c := by
    refine le_trans ?_ (Programs.within_total count (Iop.isSecond a) false (Iop.isSecond c))
    rw [← S.credit_once, ← S.credit_batch]
    exact add_le_add_left (add_le_add_right (add_le_add_right zero_le _) _) _
  masks := ⟨16 * volume S.maskShape, 0, fun _ => ⟨_, List.mem_cons_self, fun _ _ _ _ => Iop.Proof.enforces_all (Name := ℕ) (fun _ => rfl) _ _ _⟩⟩
  words := ⟨fun _ => True, ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => id⟩, fun _ outcome slot masks _ prompt output h => ⟨trivial, by
    have h : S.holds mode outcome slot masks prompt output = true := h
    simp only [System.holds, System.wellFormed, decide_eq_true_eq] at h
    exact h.1.2.2⟩⟩
  label := labels_small "batch" (by decide)
  labels := show ["batch", "weights", "sample"].Nodup by decide

/-! ## The programs make few queries -/

theorem le_queriesOf (ms : Bool → List Move) (b) : ((ms b).map Move.queries).sum ≤ queriesOf ms := by
  cases b
  exacts [le_max_left _ _, le_max_right _ _]

theorem System.few_rounds (linking string options t roots) (small : ∀ e ∈ roots, Small 35 e.2.1) :
    Few ((S.scheme.rounds S.schemeLayout linking string options).run t roots) (47 + queriesOf (S.tie linking · |>.moves)) Any :=
  few_query small fun _ _ => by
    dsimp only
    rw [S.proof_eq]
    exact ((verifier_costs ..).mono (le_queriesOf (S.tie linking · |>.moves) _)).few small

noncomputable abbrev System.linked := Iop.Family.linked (T := S.types T proof) S.family S.layout mode

theorem System.small_roots (yes : S.accepts) (root root') : let part := (S.scheme.dress S.schemeLayout).salted
    ∀ e ∈ [(part.anchor.1, part.anchor.2, root), (part.sealName, part.sealShape, root')], Small 35 (e : ℕ × TreeShape × Bytes).2.1 :=
  List.forall_mem_cons.2 ⟨small_salted (S.sizes yes).1, List.forall_mem_singleton.2 (small_seal _ _)⟩

theorem System.sized (yes : S.accepts) :
    (S.linked T proof mode).toProtocol.Sized (111 + queriesOf (S.offline · |>.moves) + queriesOf S.online) := by
  refine ⟨47 + queriesOf (S.offline · |>.moves), 0, queriesOf S.online, 0, 35, ⟨Nat.zero_le _, fun string options _ _ _ => ?_⟩, small_salted (S.sizes yes true).1, nofun,
    fun _ _ _ _ _ _ small => ((verifier_costs ..).mono (le_queriesOf S.online _)).few' small, ?_⟩
  · show Few ((ite _ _ _ : Rounds ℕ _).run _ _) _ _
    split
    exacts [S.few_rounds false string options _ _ (S.small_roots yes _ _), failR]
  · have := (Nat.clog_le_iff_le_pow one_lt_two).2 (S.sizes yes).2.le
    show 32 + 0 + _ + 0 + _ + 0 + Nat.clog 2 1 + Nat.clog 2 S.slots ≤ _
    rw [Nat.clog_one_right]
    omega

theorem System.few_commit (yes : S.accepts) (weights drawn) : Few ((S.scheme.dress S.schemeLayout).salted.commit [] weights drawn) (41 * S.code.n + 46) Any :=
  Counted.step (a := 0) (P := Any) (Counted.done trivial) (fun _ _ =>
    Counted.step (root_few (small_salted (S.sizes yes).1) rfl _) (fun _ _ => Counted.step (few_point _ _) (fun _ _ =>
      Counted.step (root_few (small_seal _ _) rfl _) (fun _ _ => Counted.step (few_files _ (Nat.zero_le _))
        (fun _ _ => few_le (few_digest _) (by show _ ≤ _ - 0 - S.code.n * 41 - 2 - 1 * 41 - 2; omega))
        (by show _ ≤ _ - 0 - S.code.n * 41 - 2 - 1 * 41; omega))
      (by show 1 * 41 ≤ _ - 0 - S.code.n * 41 - 2; omega)) (by show _ ≤ _ - 0 - S.code.n * 41; omega)) (by show S.code.n * 41 ≤ _; omega)) (by omega)
theorem System.binds (yes : S.accepts) :
    BindsWith (S.compiled T proof provers draws nextToken claims other provider mode) (S.extractor T proof) fun q => Compiler.collisionError (q + S.queries) :=
  Iop.compile_binds (T := S.types T proof) provers draws nextToken claims other provider (S.decodes yes) trivial fun _ _ =>
    FewAlg.queryBound (few_le (S.few_commit yes _ _) (le_max_right _ _))
end KL
