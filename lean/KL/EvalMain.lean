-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalMain.lean: the program kle, which runs eval. -/
import KL.EvalServe
import KL.EvalRangeTransformer
import KL.EvalRunHybrid
import KL.EvalRangeHybrid
import KL.EvalRangeGeneral
import KL.EvalRangeBf16
import KL.EvalOuter
namespace KL.Eval
open Dsl
open Lean (Json)
/-- A network of any scheme: why it doesn't fit a spec, its run with passes over some texts, and a pass in print. -/
structure Served where
  misfit : Spec → Option String
  on : Spec → List (List ℕ) → Run
  print : ℕ → List ℕ → IO Unit
def maskedInTurn := serial% @maskedLogits
instance : Serial Transformer.scheme := ⟨serial% Transformer.scheme.logits, rfl⟩
instance : Serial Hybrid.scheme := ⟨serial% Hybrid.scheme.logits, rfl⟩
instance : Serial General.scheme := ⟨serial% General.scheme.logits, rfl⟩
instance : Serial Bf16.runnable := ⟨serial% Bf16.runnable.logits, rfl⟩
/-- The first network is held to the text, and the second runs. -/
def served {S T : Scheme} [Serial T] (N : Network S) (M : Network T) : Served := ⟨fun spec => if N.fits spec then none else N.misfit spec, fun spec => M.serving spec, M.show⟩
/-- The same values, as a network that runs. -/
def Bf16.asRunnable (N : Network Bf16.scheme) : Network Bf16.runnable := let E : Bf16.Ends := N.ends; let L : List (List Bf16.Block) := N.layers; ⟨E, L⟩
/-- Nothing, if a table isn't that of its words or can't be made. -/
def LanguageModel.served : LanguageModel → Option Served
  | .transformer N => if Transformer.anglesOk N then Eval.served N N else none
  | .hybrid N | .general N => Eval.served N N
  | .bf16 N => (Bf16.ready N).map (Eval.served (Bf16.asRunnable N))
/-- Membership but for the ranges of private values. -/
def LanguageModel.Fits (spec : Spec) : LanguageModel → Prop
  | .transformer N => N.IsMemberWith spec fun _ => Transformer.HasNearestAngles N
  | .hybrid N | .general N | .bf16 N => N.IsMemberWith spec fun _ => True
theorem isIn_block {n A B C D v c d e o f l a u x w m} (p q) {E L spec P} (h : (⟨E, L⟩ : Network ⟨n, A, B, C, D, v, c, d, e, o, p, f, l, a, u, x, w, m⟩).IsMemberWith spec P) :
    (⟨E, L⟩ : Network ⟨n, A, B, C, D, v, c, d, e, o, q, f, l, a, u, x, w, m⟩).IsMemberWith spec P := h
theorem Bf16.isIn (f g) {E : Ends} {L : List (List Block)} {spec P} (h : (⟨E, L⟩ : Network (schemeWith f)).IsMemberWith spec P) : (⟨E, L⟩ : Network (schemeWith g)).IsMemberWith spec P := by
  delta schemeWith at h ⊢; exact isIn_block _ _ h
variable {M : LanguageModel} {X : Served} (h : M.served = some X) {spec : Spec}
include h
/-- **What runs is eval.** -/
theorem LanguageModel.served_on (texts) : X.on spec texts = eval spec M := by
  cases M <;> simp only [served, Option.ite_none_right_eq_some, Option.some.injEq, Option.map_eq_some_iff] at h
  exacts [h.2 ▸ Network.runOn_eq Transformer.causal _, h ▸ Network.runOn_eq Hybrid.causal _, h ▸ Network.runOn_eq General.causal _, h.elim fun _ k => k.2 ▸ (Network.runOn_eq Bf16.causal _).trans (Bf16.ready_run k.1 _)]
theorem LanguageModel.served_fits (fits : X.misfit spec = none) : M.Fits spec := by
  have k {S T} [Serial T] {N : Network S} {N' : Network T} {P : Prop} (p : P) (e : Eval.served N N' = X) : N.IsMemberWith spec fun _ => P := by
    subst e; obtain ⟨family, m, a, b⟩ := N.fits_ok spec (by_contra fun no => by simp [Eval.served, no] at fits); exact ⟨family, m, a, b, p⟩
  cases M <;> simp only [served, Option.ite_none_right_eq_some, Option.some.injEq, Option.map_eq_some_iff] at h
  exacts [k (Transformer.angles_of h.1) h.2, k trivial h, k trivial h, h.elim fun _ e => Bf16.isIn (fun _ => Bf16.given) Bf16.Position.rotaryTables (k trivial e.2)]
/-- **A line of kle eval** with both levels is a valid request at that score; without a line no score makes one (served_none). Ranges aren't tested. -/
theorem LanguageModel.served_valid {B r x a b} (e : answer (X.on spec (texts B r)) B r = some x) (p : x.sum = some a) (q : x.outliers = some b) :
    IsValid spec M B { r with score := ⟨a, b, x.ends⟩ } x.bits := answer_holds (served_on h _ ▸ e) p q
theorem LanguageModel.served_none {B r bits} (e : answer (X.on spec (texts B r)) B r = none) : ¬IsValid spec M B r bits := fun v => answer_none e (served_on h _ ▸ ⟨v.1, v.2.1, fun e => (v.2.2.2 e).2⟩)
omit h
def outerBits (spec : Spec) (named : String → Spec) (judges : List (Served × JudgeModelValues)) (r : Request) : List (String × Bool) :=
  spec.judges.zipWith (fun (name, text) (J, A) => (name, A.bit text (J.on (named text.model) []) spec.start r)) judges
/-- **The first with judges.** -/
theorem LanguageModel.served_all (h : M.served = some X) {named B r x a b} {O : JudgeModels} {judges} (k : List.Forall₂ (fun x y => x.1.served = some y.1 ∧ x.2 = y.2) O judges)
    (e : answer (X.on spec (texts B r)) B r = some x) (p : x.sum = some a) (q : x.outliers = some b) :
    IsValidWithJudgeModels spec named M B O { r with score := ⟨a, b, x.ends⟩ } (inOrder spec (withOuterFlag spec (B.bitOfName (X.on spec (texts B r)) r) (x.bits ++ outerBits spec named judges r))) := by
  refine ⟨_, (served_valid (spec := spec.inner) h (by rw [served_on h] at e ⊢; cases M <;> exact e) p q), ?_⟩
  rw [served_on h]; refine congrArg (inOrder spec <| withOuterFlag spec _ <| x.bits ++ ·) ?_; unfold outerBits JudgeModels.bits; generalize spec.judges = l at *; clear e; revert k; generalize O = m; intro k
  induction k generalizing l with
  | nil => simp
  | cons one _ ih => cases l; exacts [rfl, by simp only [List.zipWith_cons_cons, ih, served_on one.1, one.2]; rfl]

/-- The ranges, with helpers that are given or sought. -/
def LanguageModel.inRange (spec : Spec) (s : Store) (j : Json) : LanguageModel → Except String Bool
  | .transformer N => Transformer.inRange N s j | .hybrid N => pure (Hybrid.inBounds N) | .general N => General.boundsOk N <$> General.helpers s j
  | .bf16 N => pure (spec.families ≠ [] ∧ ∀ model ∈ spec.families, Bf16.inBounds N model.width.most (model.most "MoE" fun x => if (x.field "latent").isWord "none" then .int 0 else x.field "experts"))
/-- **A yes of kle member.** -/
theorem LanguageModel.served_member (h : M.served = some X) (fits : X.misfit spec = none) {s j} (k : M.inRange spec s j = .ok true) : IsMember spec M := by
  have := served_fits h fits
  cases M <;> obtain ⟨model, m, a, b, -⟩ := this <;> refine ⟨model, m, a, b, ?_⟩ <;> unfold inRange at k <;> dsimp only at k
  exacts [Transformer.inRange_ok k, Hybrid.inBounds_iff.1 (Except.ok.inj k), by generalize General.helpers s j = x at k; cases x; exacts [(nomatch k), General.inBounds_ok (Except.ok.inj k)],
    Bf16.inBounds_ok ((of_decide_eq_true (Except.ok.inj k)).2 model m)]

/-! ## The program (untrusted) -/
def LanguageModel.read (s : Store) (j : Json) : Except String LanguageModel := do
  match ← j.getObjValAs? String "is" with
  | "int_transformer" => .transformer <$> Load.load s j | "int_hybrid" => .hybrid <$> Load.load s j | "int_general" => .general <$> Load.load s j | "bf16" => .bf16 <$> Bf16.load s j
  | other => throw s!"no scheme {other}"
def Served.read (s : Store) (j : Json) : Except String Served := do (← LanguageModel.read s j).served.elim (throw "a table has an entry near a tie") pure
instance (A : JudgeModelValues) (x y) : Decidable (A.IsMember x y) := by unfold JudgeModelValues.IsMember; infer_instance
def no (why : String) : IO UInt32 := do IO.eprintln ("NO: " ++ why); return 1
def evalMain (member requests : String) (paths : List String) : IO UInt32 := do
  let (spec, named) ← IO.ofExcept (← readSpec paths); let (s, j) ← readJson member
  let M := (← IO.ofExcept (Served.read s j))
  if let some why := M.misfit spec then return ← no why
  let given := ((j.getObjValD "blocks").getArrVal? 0).toOption.getD .null; let text := spec.inner.blocks.headD { items := [], flag := none, reveal := [] }
  let B ← IO.ofExcept (ConstraintSet.read spec.depth s given text)
  unless spec.blocks.length ≤ 1 ∧ B.fits text ∧ B.InBounds spec.vocab spec.depth ((spec.families.map (·.width.most)).foldl max 0) do return ← no "the constraints"
  let judges ← IO.ofExcept (spec.judges.mapM fun (name, _) => do let x := given.getObjValD name; pure ((← Served.read s (x.getObjValD "member")), JudgeModelValues.mk (← field s x "prompt") (← field s x "question")))
  for ((name, text), J, A) in spec.judges.zip judges do
    if let some why := J.misfit (named text.model) then return ← no s!"{name}: {why}"
    unless A.IsMember text (named text.model) do return ← no s!"{name}: prompt or question"
  for line in ← IO.FS.lines requests do
    let r ← IO.ofExcept (Request.read line); let R := M.on spec (texts B r)
    let some x := answer R B r | return ← no "the spec doesn't take this request"
    IO.println (x.line R B r (inOrder spec (withOuterFlag spec (B.bitOfName R r) (x.bits ++ outerBits spec named judges r))))
  return 0
/-- An expression has its length ahead and the text behind. The score is that of the rule with all levels, on the gaps. -/
def functions : Functions := [("noise", (·.map (noiseOfNumber ·.num.toNat))), ("noise_at", fun x => let n i := (x.getD i 0).num.toNat; [noiseAt (n 0) (n 1) (n 2) (n 3)]),
  ("regex", fun x => let l := x.map (·.num.toNat); let n := l.headD 0; ((StatementLanguage.Regex.parse (.ofList ((l.tail.take n).map .ofNat))).map fun e => ((occurs e (l.drop (n + 1))).toNat : ℚ)).toList),
  ("score", fun x => let D : Scored := ⟨2816, 128, 1024, 512, 0, [], []⟩; let m := x.length; let a := x.toArray; let gap := vec m (a[·]!.num)
    let first (levels : List ℕ) (holds : Option ℕ → Bool) (step most : ℕ) : ℚ := ((levels.find? fun a => holds (some a)).elim most (min most <| · * step) : ℕ)
    [first [0, 4, 8, 16, 32, 64] (D.sums m gap) (m + 128) (m * 2816), first [0, 1] (D.counts m gap) (1 + m / 1024) m, if gap (m - 1) < D.end_bound then 1 else 0])]
/-- Whether a model's text keeps the require lines of each class. -/
def keeps (paths : List String) : IO UInt32 := do
  let { families := [M], .. } :: classes ← paths.mapM fun path : String => do IO.ofExcept (readModel (← IO.FS.readFile path)) | no "a model is due"
  for spec in classes do IO.println (spec.families.any fun F => F.scheme = M.scheme ∧ (F.requires ++ spec.requires).all Cost.shaped ∧ spec.Affords F M)
  return 0
/-- The ranges, alone (texts are due in bf16) or with all else that makes a member. -/
def ranges (whole : Bool) (member : String) (paths : List String) : IO UInt32 := do
  let spec ← if paths = [] then pure { families := [] } else (·.1) <$> (readSpec paths >>= IO.ofExcept)
  let (s, j) ← readJson member
  if whole then if let some why := (← IO.ofExcept (Served.read s j)).misfit spec then return ← no why
  if ← IO.ofExcept (LanguageModel.read s j >>= (·.inRange spec s j)) then pure 0 else no "out of range, at these helpers"
def command : List String → IO UInt32
  | "pass" :: member :: tokens => do let (s, j) ← readJson member; ((← IO.ofExcept (Served.read s j))).print (← IO.ofExcept (field s j "depth")) (tokens.map String.toNat!); return 0
  | "eval" :: member :: requests :: paths => evalMain member requests paths
  | ["apply", file] => Functions.main (functions ++ Transformer.functions ++ Hybrid.functions ++ General.functions ++ Bf16.functions) file
  | "ranges" :: member :: paths => ranges false member paths
  | "member" :: member :: paths => ranges true member paths
  | "keeps" :: paths => keeps paths
  | _ => throw (.userError "usage: kle eval MEMBER REQUESTS TEXT.. FOLDER..; kle member | ranges MEMBER TEXT.. FOLDER..; kle pass MEMBER TOKEN..; kle keeps MODEL CLASS..; kle apply FILE")
def main (arguments : List String) : IO UInt32 := tryCatch (command arguments) fun why => do IO.eprintln why; pure 3
end KL.Eval
