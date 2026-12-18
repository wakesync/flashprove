-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Keyed.Reframed
import Proofs.Plans.Kernel
import Proofs.Witnesses.Defs

/-! The committers of `Tables.provers` are the implementation's, under either test of plans. -/

noncomputable section
open Statements HashCore.F128
namespace Proofs.Plans
open Top (tapeOf)
open Proofs.Writer (Commits commits)
open Proofs.Witnesses (src)

/-- The table of salts has a tree for every oracle of these one-time proofs. -/
def Few (P : KL.Pair) (linking : Bool) (trees : ℕ) : Prop :=
  (∀ g second, commits ((P.side g).tie linking second).moves ≤ trees) ∨ trees = 2 ^ 26

theorem _root_.Proofs.Witnesses.OnceFor.named {S : KL.Spun p128} {W : S.Witnesses} {x M once} (k : Witnesses.OnceFor S W x M once) (y) :
    Witnesses.OnceFor (S.named y) (W.named y) x M once := ⟨k.1, k.2, k.3, k.4, k.5, k.6, k.7⟩

section
variable {S : KL.Spun p128} {H : KL.PairPlans} {W : S.Witnesses} {x : S.Secrets} {C C' : CommitmentFormat} {plan plan' : ProverProgram}
  {secret : C.Secret} {secret' : C'.Secret} {M M' : List Bytes → List ℕ → Scalar} {once : Bool → List Bytes → Arrays Scalar}
  {string : List Bytes} {trees : ℕ} (k : Witnesses.OnceFor S W x M' once) (matrix : M string = x.1.1)
  (own : ∀ r c, M string [c.1, r.1] = secret.1 r c) (own' : ∀ r c, M' string [c.1, r.1] = secret'.1 r c)
  (y : KL.Names S.Mode) {z z' : Bytes} (pt : Pointed C y.bound z) (pt' : Pointed C' y.guardBound z')
include k matrix own own' pt pt'

theorem commits_first (a : Ready C false plan string S.model (S.plansOf H false))
    (b : Ready C' false plan' string (S.at string).safe (S.plansOf H true)) (few : Few S.toPair false trees) (drawn : S.Both H) :
    Commits trees C.encoding secret ((C.committer false plan M (once false) (tapesOf drawn false)).at z) (modelProver (S.named y) H (W.named y) x drawn) string ∧
      Commits trees C'.encoding secret' ((C'.committer false plan' M' (once true) (tapesOf drawn true)).at z') ((S.named y).guardProver H (W.named y) x drawn.2) string :=
  ⟨(a.named y.bound y.frame).commits drawn.1 (W.named y).model x.1 (matrix ▸ own) matrix k.branch (k.rawModel string) (few.imp_left (· false)) pt,
    (b.named y.guardBound y.guardFrame).commits drawn.2 ((W.named y).safe string) (W.load string x).2 (fun r c => (congrFun (k.rows string) _).trans (own' r c))
      (k.rows string).symm (k.safeBranch string) (k.rawSafe string) (few.imp_left (· true)) pt'⟩

theorem commits_link {L} (a : Ready C true plan string S.atLink.model (S.atLink.plansOf (S.after H L) false))
    (b : Ready C' true plan' string (S.atLink.at string).safe (S.atLink.plansOf (S.after H L) true))
    (few : Few S.toPair true trees) (drawn fresh : S.Both H) :
    let ρ := tapesOf (KL.renew drawn.1 fresh.1, KL.renew drawn.2 fresh.2); let l := (S.named y).linkers H (W.named y) L x drawn fresh
    Commits trees C.encoding secret ((C.committer true plan M (once false) (ρ false)).at z) (Writer.linked (modelProver (S.named y) H (W.named y) x drawn) l.1) string ∧
      Commits trees C'.encoding secret' ((C'.committer true plan' M' (once true) (ρ true)).at z')
        (Writer.linked ((S.named y).guardProver H (W.named y) x drawn.2) l.2) string :=
  ⟨(a.named y.bound y.frame).commits (KL.renew drawn.1 fresh.1) ((W.named y).atLink _).model x.1 (matrix ▸ own) matrix k.branch (k.rawModel string) (few.imp_left (· false)) pt,
    (b.named y.guardBound y.guardFrame).commits (KL.renew drawn.2 fresh.2) (((W.named y).atLink _).safe string) (W.load string x).2
      (fun r c => (congrFun (k.rows string) _).trans (own' r c)) (k.rows string).symm (k.safeBranch string) (k.rawSafe string)
      (few.imp_left (· true)) pt'⟩
end

section
variable {F : KL.Final.PublicFiles} {X : KL.Klv.Scrolls} (u : Usable F.schedules X) (c) (string : List Bytes)
include u

theorem Usable.kernelModel : Ready (formatOf F.schedules false c) false (oneTimeProgramOf F X false false (F.meaning.Format, F.meaning.Shaped)) string F.kernel.model
    (F.kernel.plansOf (X.plans F.schedules.pair) false) := u.model F.meaning c string

theorem Usable.kernelSafe : Ready (formatOf F.schedules true c) false (oneTimeProgramOf F X true false (F.meaning.Format, F.meaning.Shaped)) string (F.kernel.at string).safe
    (F.kernel.plansOf (X.plans F.schedules.pair) true) := u.safe F.meaning c string

variable (links : (X.links F.schedules.pair).passes F.schedules.pair (X.plans F.schedules.pair))
include links

theorem Usable.kernelModelLink : Ready (formatOf F.schedules false c) true (oneTimeProgramOf F X false true (F.meaning.Format, F.meaning.Shaped)) string F.kernel.atLink.model
    (F.kernel.atLink.plansOf (F.kernel.after (X.plans F.schedules.pair) (X.links F.schedules.pair)) false) :=
  u.modelLink F.meaning c string links

theorem Usable.kernelSafeLink : Ready (formatOf F.schedules true c) true (oneTimeProgramOf F X true true (F.meaning.Format, F.meaning.Shaped)) string (F.kernel.atLink.at string).safe
    (F.kernel.atLink.plansOf (F.kernel.after (X.plans F.schedules.pair) (X.links F.schedules.pair)) true) :=
  u.safeLink F.meaning c string links
end

variable {scope : KL.Final.PublicFiles → Option Statements.ConstrainedModel} {files : ParsedVerifierDescription scope} {contents : Fin (files.last + 1) → KL.Klv.Scrolls} {T : Tables files}

theorem own_weights (secrets : files.iop.Secrets) (s) (r c) : T.matrix secrets false s [c.1, r.1] = secrets.1.1 r c :=
  Setup.arrayOf_apply _ r c

theorem own_safeguard (secrets : files.iop.Secrets) (s) (r c) : T.matrix secrets true s [c.1, r.1] = secrets.2.1 r c := by
  have a : r.1 < (files.format true).rows := r.2
  have b : c.1 < (files.format true).columns := c.2
  exact (if_pos (KL.In.pair (by omega) (by omega))).trans ((if_pos a).trans (Setup.arrayOf_apply _ r c))

local notation "F" => KL.Final.Setup.toPublicFiles (KL.Final.Rooms.setup (ParsedVerifierDescription.rooms files) 0)
local notation "S" => KL.Final.PublicFiles.kernel F
local notation "H" => KL.Klv.Scrolls.plans (contents 0) (KL.Klv.Papers.pair (KL.Final.Files.schedules (files.contents 0)))
local notation "L" => KL.Klv.Scrolls.links (contents 0) (KL.Klv.Papers.pair (KL.Final.Files.schedules (files.contents 0)))

variable (accepted : Witnesses.Accepted files contents) {W : (files.rooms.setup 0).kernel.Witnesses}
  (meets : (files.rooms.setup 0).kernel.Meets ((contents 0).plans (files.contents 0).schedules.pair) W)
include accepted

theorem link_passes (links : KL.Klv.honestLinks (files.contents 0).schedules (contents 0)) : (L).passes (files.contents 0).schedules.pair H :=
  let ⟨_, _, h⟩ := (accepted.sane 0).honest; links_pass (F).meaning h links

include meets

theorem usable : Usable (F).schedules (contents 0) :=
  ⟨⟨_, _, Setup.prepared (files.rooms.setup 0)⟩, (accepted.sane 0).passes, ruled_of_meets meets⟩

variable [files.Faithful] (once : Witnesses.Once T W) {trees : ℕ} (y : KL.Names (files.rooms.setup 0).kernel.Mode) {z z' : Bytes}
  (pt : Pointed (files.format false) y.bound z) (pt' : Pointed (files.format true) y.guardBound z')
include once pt pt'

theorem first_commits (few : Few (files.contents 0).schedules.pair false trees) (alone classes secrets) (drawn : (S).Both H) (string) :
    let c := (T.provers contents alone classes).committers secrets (tapesOf drawn) none
    Commits trees files.iop.weights secrets.1 (c.1.at z) (modelProver ((S).named y) H (W.named y) (src secrets) drawn) string ∧
      Commits trees files.iop.safeguard secrets.2 (c.2.at z') (((S).named y).guardProver H (W.named y) (src secrets) drawn.2) string := by
  have u := usable accepted meets
  have k := once secrets
  dsimp only [Tables.provers]
  rw [tape_first, tape_first, files.conditions_eq 0]
  have := commits_first (C := formatOf (F).schedules false files.IsWeights) (C' := formatOf (F).schedules true files.IsSafeguard)
    (secret := secrets.1) (secret' := secrets.2) (M := T.matrix secrets false) k rfl
    (own_weights (T := T) secrets string) (own_safeguard secrets string)
    y (by exact pt) (by exact pt') ((u.kernelModel files.IsWeights string)) ((u.kernelSafe files.IsSafeguard string)) few drawn
  exact byKernel% this

theorem link_commits (links : KL.Klv.honestLinks (files.contents 0).schedules (contents 0))
    (few : Few (files.contents 0).schedules.pair true trees) (alone classes secrets) (drawn fresh : (S).Both H) (string) :
    let c := (T.provers contents alone classes).committers secrets (tapesOf drawn) (some (tapesOf fresh))
    let l := ((S).named y).linkers H (W.named y) L (src secrets) drawn fresh
    Commits trees files.iop.weights secrets.1 (c.1.at z) (Writer.linked (modelProver ((S).named y) H (W.named y) (src secrets) drawn) l.1) string ∧
      Commits trees files.iop.safeguard secrets.2 (c.2.at z') (Writer.linked (((S).named y).guardProver H (W.named y) (src secrets) drawn.2) l.2) string := by
  have u := usable accepted meets
  have k := once secrets
  have pass := link_passes accepted links
  dsimp only [Tables.provers]
  rw [tape_link, tape_link, files.conditions_eq 0]
  have := commits_link (C := formatOf (F).schedules false files.IsWeights) (C' := formatOf (F).schedules true files.IsSafeguard)
    (secret := secrets.1) (secret' := secrets.2) (M := T.matrix secrets false) k rfl
    (own_weights (T := T) secrets string) (own_safeguard secrets string)
    y (by exact pt) (by exact pt') ((u.kernelModelLink files.IsWeights string pass)) ((u.kernelSafeLink files.IsSafeguard string pass)) few drawn fresh
  exact byKernel% this

end Proofs.Plans
