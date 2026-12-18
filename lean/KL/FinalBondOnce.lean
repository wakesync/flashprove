-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalBondOnce.lean: lemmas in the older game of a service (KL/FinalOlder). 4 and 5 for a bond or twin alone, where the setup's stack opens an index under a key. After KL/FinalOwnStar and KL/FinalRootsOnce. -/
import KL.FinalRootsOnce
import KL.FinalOwnStar
import KL.OnceReady
import KL.OncePlain
noncomputable section
namespace KL
open KL.Klv KL.Bridge KL.Bond KL.Paths HashCore.F128 FlashProve FlashProve.Compiler VerifiableInference Counted
open scoped Classical ENNReal
namespace Paths
/-- A public program writes both one-time files anew, once. -/
def anewBy {M R : Type} (paste : Commitment × Commitment → Bytes × Bytes → DeterministicOracleAlgorithm (Bytes × Bytes)) : Recast (proofsOnly M (List ProofFiles) R) M (List ProofFiles) (proofsOnly M (List ProofFiles) R).BatchFile where
  Known := Bytes × Bytes
  start c p := let first := p.headD CodeToy.Argument.noFiles; paste (c, first.safeguardCommitment) (first.weights, first.safeguardWeights)
  shows p k := p.map (newly k)
  mode _ := id
  back := id
  back_mode _ _ := rfl
  file k _ f := pure ((newly k f.1, f.2), id)
  part f x := (f.1, x.2)
theorem unlinked {W S V} {P : Protocol W S V} {links part} (has : P.safeguard = some part) {h cs} {first files : ProofFiles} (on : (files.weights, files.safeguardWeights) = (first.weights, first.safeguardWeights)) {r} :
    let x := besideSetup (first.weights, first.safeguardWeights) files; Check.at h (P.resolve links cs x.1 x.2) = some r → r = (files, none, none) ∧ files.weights.head? = some 0 ∧ files.safeguardWeights.head? = some 0 := by
  intro x yes
  by_cases one : files.weights.head? = some 1
  · simp only [x, besideSetup, if_pos one, Protocol.resolve, Committed.resolve, Check.at_bind, Check.at_guard, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at yes
    obtain ⟨_, -, _, ⟨_, e, -⟩, -⟩ := yes; rw [← (Prod.mk.inj on).1, one] at e; cases e.1
  simp only [x, besideSetup, if_neg one, Protocol.resolve, has, Committed.resolve, Check.at_bind, Check.at_guard, Check.at_pure, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at yes
  obtain ⟨_, -, _, ⟨_, a, rfl⟩, _, ⟨_, b, rfl⟩, rfl⟩ := yes; exact ⟨rfl, a.1, b.1⟩
/-- A view on the new files, if what passes on the first files passes under the stamp on the new ones. -/
theorem servedAnew {T : ServiceTypes} {G Q W' S' Z : Type} {Tape : T.Mode → Type} (only : T.Mode) (all' : ∀ m, only = m) {protocol : T.Mode → Protocol T.Weights G ℕ} {honest : Compiler.Honest protocol Q Tape ℕ} {later x right hash} (has : ∀ m, ∃ part, (protocol m).safeguard = some part)
    {P : LinkedProtocol W' S' ℕ} {take : Z → Check Unit} {keys stamp paste first} {u : ServiceView (proofsOnly T.Mode (List ProofFiles) ℕ)} (m : first ∈ u.published.head?) : let h := endRule.on hash; let cs := (u.commitment, first.safeguardCommitment)
    (∀ i z, u.batches[i]? = some z → OnFiles u.published z.2.1.1 ∧ ∃ bitCheck, KL.Passes honest later x right h u.commitment first z bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck) →
    (∀ files : ProofFiles, let own := (paste cs (files.weights, files.safeguardWeights)).evaluate h; let batch client := batchOnce P take keys cs ({ files with weights := own.1, safeguardWeights := own.2, client }, none, none) stamp
      files.weights.head? = some 0 ∧ files.safeguardWeights.head? = some 0 → files.safeguardCommitment = cs.2 → own.1.head? = some 0 ∧
      (∀ p o client, Check.at h ((protocol only).checkClient false cs.1 p o { files with client }) = some () → Check.at h (batch client >>= asClient P.toProtocol false p o client) = some ()) ∧
      ∀ evidence v, Check.at h ((protocol only).bitCheck cs files evidence) = some v → Check.at h (batch files.client >>= asBitsRead P.toProtocol evidence) = some v) →
    let w := (anewBy (M := T.Mode) (R := ℕ) paste).view h u
    ∃ one ∈ w.published.head?, one.safeguardCommitment = first.safeguardCommitment ∧ ∀ i file packages, w.batches[i]? = some (only, file, packages) → OnFiles w.published file.1 ∧
      ∃ evidence reports, (∀ part, (i, (), part) ∈ w.parts → part = some (file.1, evidence, reports)) ∧ ∀ request slot own, (request, slot, own) ∈ packages →
        if honest.relation x only request.prompt request.output then ∃ client ∈ own,
          (Bond.passes ((bitCheckOnce P take keys).underRule endRule) (w.commitment, one.safeguardCommitment) (request.prompt, request.output, (({ file.1 with client }, none, none), stamp), evidence)).evaluate hash = true
        else own = none := by
  intro h cs all bridge w
  have f : u.published.headD CodeToy.Argument.noFiles = first := by rw [List.headD_eq_head?_getD, show u.published.head? = some first from m]; rfl
  let own := (paste cs (first.weights, first.safeguardWeights)).evaluate h
  have keeps (f : ProofFiles) : (newly own f).safeguardCommitment = f.safeguardCommitment := by unfold newly; split <;> rfl
  have view : w = { u with published := u.published.map (newly own), batches := u.batches.map fun y => (y.1, (newly own y.2.1.1, y.2.1.2), y.2.2), parts := w.parts } := by
    simp only [w, Recast.view, Recast.shown, anewBy, f, evaluate_pure, id, List.map_id']
    congr 1; exact List.map_congr_left fun y _ => by simp only [Recast.shown, evaluate_pure, id, List.map_id']; rfl
  refine ⟨newly own first, by rw [view]; exact List.head?_map.trans (congrArg _ m), keeps _, fun i file packages e => ?_⟩
  rw [view] at e; obtain ⟨⟨mode, ⟨files, rest⟩, _⟩, n, e⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans e)
  obtain ⟨rfl, rfl, rfl⟩ : only = mode ∧ (newly own files, rest) = file ∧ _ = packages := ⟨all' _, congrArg (·.2.1) e, congrArg (·.2.2) e⟩
  obtain ⟨on, ⟨shared, evidence, reports⟩, ⟨q, empty, same, v, read, each⟩, parts⟩ := all i _ n
  obtain rfl : files = shared := q.symm
  dsimp only at on empty same read each
  obtain ⟨part, has⟩ := has only
  have lies : (files.weights, files.safeguardWeights) = (first.weights, first.safeguardWeights) := by obtain ⟨_, x, y⟩ := on; cases Option.mem_unique x m; rw [← y]
  rw [Protocol.bitCheckLinked, Check.at_bind] at read; obtain ⟨_, a, read⟩ := Option.bind_eq_some_iff.1 read; obtain ⟨rfl, zero⟩ := unlinked has lies a
  have k := bridge files zero same
  rw [lies] at k
  have new : newly own files = { files with weights := own.1, safeguardWeights := own.2 } := if_pos ⟨zero.1, k.1⟩
  refine ⟨by rw [view]; exact Outer.newly_on on, evidence, reports, fun part p => ?_, fun request slot mine mem => ?_⟩
  · simp only [w, Recast.view, anewBy, f] at p
    obtain ⟨⟨j, _, x⟩, q, ⟨⟩⟩ := List.mem_map.1 p
    simp only [n, Option.bind_some, parts _ q, Option.map_some, Recast.shown, evaluate_pure]; rfl
  have g := each _ _ _ mem
  split <;> rename_i rel; swap; · exact (if_neg rel).mp g
  obtain ⟨⟨lt, -⟩, -, client, o, at', g⟩ := (if_pos rel).mp g
  rw [Protocol.checkLinked, Check.at_bind] at g; obtain ⟨_, a, g⟩ := Option.bind_eq_some_iff.1 g; obtain ⟨rfl, -⟩ := unlinked (files := { files with client }) has lies a
  have x := k.2.1 request.prompt request.output client g; have y := k.2.2 evidence _ read
  refine ⟨client, o, ?_⟩
  simp only [keeps, new, Bond.passes, through_evaluate_bind]
  refine Bool.and_eq_true_iff.2 ⟨(evaluate_underRule ..).trans ((evaluate_bind ..).trans (decide_eq_true ⟨congrArg Option.isSome x, same⟩)), ?_⟩
  rw [empty] at y
  refine (congrArg Option.isSome (congrFun (β := fun _ : ℕ => Option ℕ) ((evaluate_underRule ..).trans (evaluate_bind ..)) _)).trans ((congrArg₂ (fun l n => (Option.bind l (List.lookup n)).isSome) y at').trans ?_)
  exact congrArg Option.isSome (lookup_of_mem (q := (slot, v slot)) (l := (List.range _).map fun i => (i, v i)) (by rw [List.map_map]; exact (List.nodup_range.map fun _ _ => id)) (List.mem_map_of_mem (List.mem_range.2 lt)))
end Paths
namespace Guarded
variable (B : Guarded p128) (U : ServiceTypes) (proof : U.Package → ProofFiles) (m : B.Mode) (guard : Bool) (made : Paths.Indexed Tag)
/-- The key of one stack, its tag, and the program that adds the openings of its index. -/
abbrev keysAt (stamp : Tag × Bytes) := let key := B.onceKey guard stamp; bif guard then (none, key) else (key, none)
def tagAt (side : Bool) : Bytes := if side = guard ∧ B.hasIndex guard then made.tag.1 else []
def pasteAt (cs : Commitment × Commitment) (files : Bytes × Bytes) : DeterministicOracleAlgorithm (Bytes × Bytes) := let P := B.relinked U proof m; let K := B.keysAt guard (made.tag, made.sealed); do
  let s ← drawString P.randomString
  pure (← K.1.elim (pure files.1) fun K => K.paste P.model s cs.1 files.1 made.word made.tree, ← K.2.elim (pure files.2) fun K => K.paste (P.safeguard.get rfl) s cs.2 files.2 made.word made.tree)
variable {B m guard} (F : B.FormedOnce) (yes : B.passes)
include F
theorem pastedAt (frame h) {cs} {files : ProofFiles} : let made := (B.makeOne (fun _ => frame) guard).evaluate h; let own := (B.pasteAt U proof m guard made cs (files.weights, files.safeguardWeights)).evaluate h
    let A := (B.onceTagged (B.tagAt guard made)).plainAt U proof m; let P := B.relinked U proof m
    let batch client := batchOnce P (B.takeOnce (fun _ => frame) guard) (B.keysAt guard) cs ({ files with weights := own.1, safeguardWeights := own.2, client }, none, none) (made.tag, made.sealed)
    files.weights.head? = some 0 ∧ files.safeguardWeights.head? = some 0 → files.safeguardCommitment = cs.2 → own.1.head? = some 0 ∧
    (∀ p o client, Check.at h (A.checkClient false cs.1 p o { files with client }) = some () → Check.at h (batch client >>= asClient P.toProtocol false p o client) = some ()) ∧
    ∀ evidence v, Check.at h (A.bitCheck cs files evidence) = some v → Check.at h (batch files.client >>= asBitsRead P.toProtocol evidence) = some v := by
  intro made own A _ batch zero same
  let P := B.relinked U proof m; let s := (drawString P.randomString).evaluate h
  let on (g : Bool) : Bool := g = guard ∧ B.hasIndex guard
  let D g := if on g then some ((B.stack g).onceDirect (B.stackAt g) made.tag.1) else none
  have good : Check.at h (B.takeOnce (fun _ => frame) guard (made.tag, made.sealed)) = some () ∧ ∀ {A} (part : Committed ℕ A), part.anchor.1 = given → part.sealName = dom → Once.Honest part h s (B.onceKey guard (made.tag, made.sealed)) (D guard) made.word made.tree := by
    simp only [made]; unfold Guarded.takeOnce Guarded.onceKey Guarded.makeOne; simp only [D, on, true_and, decide_eq_true_eq, made, Guarded.makeOne]
    split; swap; · exact ⟨rfl, fun _ _ _ => rfl⟩
    have k := (F.1 guard ‹_›).honest frame h; have z := Guarded.stackAt_same F guard s
    exact ⟨k.2.1, k.2.2 _ _ z.1 z.2.1 z.2.2⟩
  have held : heldBy P.toProtocol D = (B.onceTagged (B.tagAt guard made)).plainAt U proof m := (B.held_at U proof m on fun _ => made.tag.1).trans (by congr 2; funext g; simp only [on, tagAt, decide_eq_true_eq])
  have k client r (passes : Check.at h ((heldBy P.toProtocol D).checkBatch cs { files with client } (none, none)) = some r) : Check.at h (batch client) = some r := by
    have := batchOnce_passes (P := P) (keys := B.keysAt guard) (D := D) (word := fun _ => made.word) (tree := fun _ => made.tree) (files := { files with client }) rfl good.1 zero
      (by cases guard; exacts [good.2 _ rfl rfl, rfl]) (by cases guard; exacts [rfl, good.2 _ rfl rfl]) passes
    simp only [batch, own, pasteAt, evaluate_bind, evaluate_pure]; exact this
  refine ⟨?_, fun p o client a => ?_, fun evidence v a => ?_⟩
  rotate_left
  · rw [show @Protocol.checkClient _ _ _ A = _ from congrArg _ held.symm, client_eq, Check.at_bind] at a
    obtain ⟨r, a, a'⟩ := Option.bind_eq_some_iff.1 a; obtain ⟨c, c'⟩ := cs; cases same
    exact (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨r, k _ r a, a'⟩)
  · rw [show @Protocol.bitCheck _ _ _ A = _ from congrArg _ held.symm, bitCheck_eq, Check.at_bind] at a
    obtain ⟨r, a, a'⟩ := Option.bind_eq_some_iff.1 a
    exact (Check.at_bind ..).trans (Option.bind_eq_some_iff.2 ⟨r, k _ r a, a'⟩)
  simp only [own, pasteAt, evaluate_bind, evaluate_pure]
  generalize (B.keysAt guard (made.tag, made.sealed)).1 = K; cases K; exacts [zero.1, (Once.paste_head ..).trans zero.1]
include yes in
theorem pasteAt_few (made cs files) : Few (B.pasteAt U proof m guard made cs files) (B.index.pieces.length + 2 * (2 ^ 45 + 100)) Any := by
  have k := @F.few_one
  refine Counted.step (few_mapM (c := 1) fun _ _ => few_hash _) (fun _ _ => Counted.step (a := 2 ^ 45 + 100) (P := Any) ?_ (fun _ _ => Counted.step (a := 2 ^ 45 + 100) (P := Any) ?_ (fun _ _ => done trivial) ?_) ?_) ?_
  · cases guard; swap; · exact done trivial
    show Few (Option.elim (B.onceKey false _) _ _) _ _
    unfold onceKey; split; exacts [k false ‹_› _ rfl (small_salted (B.model.sizes (sides yes).1).1) .., done trivial]
  · cases guard; · exact done trivial
    show Few (Option.elim (B.onceKey true _) _ _) _ _
    unfold onceKey; split; exacts [k true ‹_› _ rfl (small_salted (B.safe.sizes (sides yes).2).1) .., done trivial]
  all_goals rw [show (B.relinked U proof m).randomString = B.index.pieces from rfl]; omega
end Guarded
namespace Spun
variable {S : Spun p128} {H : PairPlans} {W W₀ : S.Witnesses} {x : S.Secrets} (first : S.Mode) (yes : S.passes) (plans : H.passes S.toPair) (one : S.Settled) (own : S.MeetsAt H W.admits W x) (all : S.Totals H W₀)
variable (S x) in
/-- Both commitments open to the secrets, as in rootsBind. -/
def Opened (hash : Hash) (c c' : Commitment) : Prop := let parts := Iop.Family.modes (T := S.kinds S.bareKinds id) S.strings S.spun
  (∃ coins, c = ((parts.model.commit parts.randomString x.1 coins).underRule endRule).evaluate hash) ∧ ∃ coins, c' = (((parts.safeguard.get rfl).commit parts.randomString x.2 coins).underRule endRule).evaluate hash
include first in
theorem opened {h c c'} (k : S.Opens H W x (endRule.on h) c c') : S.Opened x h c c' :=
  let ⟨⟨r, u⟩, v⟩ := k; let ⟨t, v⟩ := v first
  ⟨⟨((S.staff H W).randomness r, ((S.lots H).salts r).1), (u first).trans (evaluate_underRule ..).symm⟩, (t.1, t.2.1), v.trans (evaluate_underRule ..).symm⟩
include first in
theorem opens_named {tags h c c'} (k : (S.named (S.ownNames.stamped tags)).Opens H (W.named _) x (endRule.on h) c c') : S.Opened x h c c' := by
  let Is {X : Type} (y : X) (c : Commitment) (part : Committed ℕ X) := ∃ coins, c = ((part.commit S.index.pieces y coins).underRule endRule).evaluate h
  have free {X : Type} (y : X) (c) (part : Committed ℕ X) z r : Is y c { part with configuration := z, rounds := r } = Is y c part := rfl
  have p := Guarded.parts_once S tags; have k := opened (S := S.named (S.ownNames.stamped tags)) first k
  exact ⟨(free ..).mp ((congrArg (Is x.1 c) (p.1 fun _ _ => .reject)).mp k.1), (free ..).mp ((congrArg (Is x.2 c') (p.2 fun _ _ => .reject)).mp k.2)⟩
include yes plans one own all
theorem plainFound (right : S.Rights) (light : ∀ second, S.toils second 32) (L trees batches queries bitChecks) : HoldsInEveryRun ((S.dressed H W first trees).service x) ⟨W.admits, batches, queries, bitChecks⟩ fun h u => SearchesFind h →
    ∃ one ∈ u.published.head?, S.Opens H W x h u.commitment one.safeguardCommitment ∧ ∀ i z, u.batches[i]? = some z → OnFiles u.published z.2.1.1 ∧
      ∃ bitCheck, KL.Passes (S.dressed H W first trees) (S.later H W L first trees) x (S.IsRight · x.1.1 x.2.1) h u.commitment one z bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck := by
  refine Sealing.alone_serves (honest := S.dressed H W first trees) (A := fun r => r.2.Full 32) (C := fun _ r => r.2.Full 40) (fun _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) (fun _ _ _ => salts_full (x := CodeToy.uniform _) fun _ => trivial) fun hash r finds full => ?_
  have at' mode := started (S := S) (W := W) first trees hash x mode r
  have d mode := (release_commitments (h := hash) (c := (S.dressed H W first trees).committers mode x r)).imp_right (· _ rfl)
  have each mode tape full' := Own.written_first (S := S) (L := L) first trees yes plans one own all right light hash finds mode r tape ⟨full, full'⟩
  have files mode q names := (prove_files (h := hash) _ ((S.dressed H W first trees).committers mode x r) q names 0).2.2
  have on mode tape texts names : OnFiles (((S.dressed H W first trees).release first x r).evaluate hash).2 (((S.dressed H W first trees).prove mode x r tape texts names).evaluate hash 0).1 := on_files rfl rfl rfl
  simp only [at'] at d files
  have start : ((S.dressed H W first trees).release first x r).evaluate hash = _ := evaluate_bind ..
  generalize DeterministicOracleAlgorithm.evaluate hash ((S.firstAt H first).release _) = made at d files start
  intro made'
  have e : made' = (made.1.commitment, [⟨made.1.weightsFile, made.1.namesFile 1, [], [], made.2.commitment, made.2.weightsFile, made.2.namesFile 1⟩]) := start
  refine ⟨_, congrArg (·.2.head?) e, ⟨⟨r, fun mode => (congrArg Prod.fst e).trans ((d mode).1.trans ?_)⟩, fun mode => ⟨(_, ⟨_, fun i => (full (4 + i.1, i.2)).trans (by simp [zeroSalts, littleEndian])⟩), (d mode).2⟩⟩, fun mode tape requests full' admits => ⟨?_, on ..⟩⟩
  · exact congrArg (fun s => ((S.firstAt H mode).model.commit S.index.pieces x.1 (S.model.tailOf _ r.1.1 0, s)).evaluate hash) (congrArg Subtype.val (dif_pos full : CodeToy.Argument.fill 32 r.2 = _)).symm
  · rw [e, (d mode).1]; exact each mode tape full' requests admits _ _ (files ..)
theorem plainFrom (blank : S.MeetsAt H (fun _ _ => False) W₀ (W₀.model.blank, W₀.blank)) {certs tails} (hopes : H.hopeful S.toPair certs tails) (far : Tailed S.toGround certs) (some : 0 < S.slots) (more m q a) :
    Sealed.FromTables (I := proofsOnly S.Mode (List ProofFiles) ℕ) more ((S.dressed H W₀ first S.forest).simulator ·) ((S.dressed H W first S.forest).service x) (S.tells W x) ⟨W.admits, m, q, a⟩ (S.leakError H (up tails.count) m (q + more)) := by
  obtain ⟨⟨u, e⟩, form⟩ := Band.laidHides (B := two W W₀ x) (admits := W.admits) first yes plans one ⟨by rintro _ rfl; exact own, blank, _, all⟩ hopes far le_rfl some (sizes := S.toPair.sizes) ⟨le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl⟩ le_rfl
  have := Sealed.core (honest := (two W W₀ x).dressed H first S.forest) (limits := ⟨_, m, q, a⟩) (x := (_, x)) u e form rfl rfl more
  exact this
end Spun
namespace Final.Bound
variable {setup : Setup} {base : Scrolls} {guard : Bool} (t : Bound setup base guard)
/-- The programs that klo checks, and the first step, which makes the index of the setup's stack. -/
abbrev checked := t.root.system setup.schedules guard
abbrev frame (_ : Bound setup base guard) := (bif guard then setup.schedules.guard else setup.schedules.model).indexFrame
def making := (t.checked.makeOne (fun _ => t.frame) guard).asExperimentStep
/-- The provers hash the tag behind the first bytes of that stack. -/
abbrev under (made : Paths.Indexed Tag) := t.kernel.named (t.kernel.ownNames.stamped (t.checked.tagAt guard made))
/-- **What the provider adds**: the openings of the index in the first files; it shows tag and seal. -/
abbrev addingOnce := Recast.behind (fun made => anewBy (M := Unit) (R := ℕ) (t.checked.pasteAt setup.kernel.bareKinds id () guard made)) id (fun f x => (f.1, x.2)) (fun _ => rfl) fun made files => ((made.tag, made.sealed), files)
def onceAlone (tables : t.kernel.Witnesses) (secrets : t.kernel.Secrets) :=
  ((Service.after (I := proofsOnly Unit (List ProofFiles) ℕ) t.making fun made => ((t.under made).dressed t.plansOf (tables.named _) () (t.under made).forest).service secrets).recast t.addingOnce).underRule endRule
/-- Both commitments open. Each bit check is answered; each request in the relation gets files that pass klo's check under tag and seal, and any other gets none. -/
def ServedAlone (secrets : t.kernel.Secrets) (hash : Hash) (view : ServiceView ((proofsOnly Unit (List ProofFiles) ℕ).as Unit ((Tag × Bytes) × List ProofFiles) (proofsOnly Unit (List ProofFiles) ℕ).BatchFile)) : Prop :=
  ∃ first ∈ view.published.2.head?, let ids := order guard (view.commitment, first.safeguardCommitment)
    t.kernel.Opened secrets hash view.commitment first.safeguardCommitment ∧ ∀ index file packages, view.batches[index]? = some ((), file, packages) → OnFiles view.published.2 file.1 ∧
      ∃ evidence reports, (∀ part, (index, (), part) ∈ view.parts → part = some (file.1, evidence, reports)) ∧ ∀ request slot own, (request, slot, own) ∈ packages →
        if t.kernel.relation secrets.1 () request.prompt request.output then ∃ client ∈ own,
          (comparesOnce setup (some t.root) guard ids.1 ids.2 ((request.prompt, request.output, ({ file.1 with client }, none, none), evidence), view.published.1)).evaluate hash = true
        else own = none
theorem direct (made) : let A := (t.checked.onceTagged (t.checked.tagAt guard made)).plainAt setup.kernel.bareKinds id (); let C := (t.under made).firstAt t.plansOf ()
    @Protocol.checkClient _ _ _ A = @Protocol.checkClient _ _ _ C ∧ @Protocol.bitCheck _ _ _ A = @Protocol.bitCheck _ _ _ C := by
  let Z := t.root.on setup.schedules guard; let tags := t.checked.tagAt guard made
  let Q : Papers := { Z with model := { Z.model with bound := Z.model.bound ++ tags false }, guard := { Z.guard with bound := Z.guard.bound ++ tags true } }
  have k := Proof.anyMeaning Q (t.root.meaning setup.schedules guard) (t.root.meant setup.schedules guard (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)) setup.kernel.bareKinds t.kernel.bareKinds id id
  exact k
theorem compares_eq (cs : Commitment × Commitment) (p o files evidence stamp) : let ids := order guard cs; comparesOnce setup (some t.root) guard ids.1 ids.2 ((p, o, files, evidence), stamp) =
    Bond.passes ((bitCheckOnce (t.checked.relinked setup.kernel.bareKinds id ()) (t.checked.takeOnce (fun _ => t.frame) guard) (t.checked.keysAt guard)).underRule endRule) cs (p, o, (files, stamp), evidence) := by
  simp only [comparesOnce, Cards.Rooted.checkOnce, Option.elim, Root.checkOnce, show ∀ c, order guard (order guard c) = c by cases guard <;> exact fun _ => rfl]
  unfold Root.bitCheckOnce; rw [t.accepted]; rfl
theorem served (formed : t.checked.FormedOnce) {tables secrets hash L} {u : ServiceView (proofsOnly Unit (List ProofFiles) ℕ)} : let h := endRule.on hash; let made := (t.checked.makeOne (fun _ => t.frame) guard).evaluate h
    let A := t.under made; let honest := A.dressed t.plansOf (Spun.Witnesses.named tables _) () A.forest; let w := (anewBy (M := Unit) (R := ℕ) (t.checked.pasteAt setup.kernel.bareKinds id () guard made)).view h u
    (∃ one ∈ u.published.head?, A.Opens t.plansOf (tables.named _) secrets h u.commitment one.safeguardCommitment ∧ ∀ i z, u.batches[i]? = some z → OnFiles u.published z.2.1.1 ∧
      ∃ bitCheck, KL.Passes honest (A.later t.plansOf (tables.named _) L () A.forest) secrets (A.IsRight · secrets.1.1 secrets.2.1) h u.commitment one z bitCheck ∧ ∀ part, (i, (), part) ∈ u.parts → part = some bitCheck) →
    t.ServedAlone secrets hash { w with published := ((made.tag, made.sealed), w.published) } := by
  rintro h made A honest w ⟨first, m, opens, all⟩
  obtain ⟨one, a, b, c⟩ := servedAnew (T := A.dressedTypes t.plansOf) () (fun _ => rfl) (honest := honest) (fun _ => ⟨_, rfl⟩) (P := t.checked.relinked setup.kernel.bareKinds id ()) (take := t.checked.takeOnce (fun _ => t.frame) guard) (keys := t.checked.keysAt guard) (hash := hash)
    (paste := t.checked.pasteAt setup.kernel.bareKinds id () guard made) (stamp := (made.tag, made.sealed)) m all fun files zero same =>
    have k := Guarded.pastedAt setup.kernel.bareKinds id (m := ()) (guard := guard) formed t.frame h zero same
    ⟨k.1, fun p o client y => k.2.1 p o client ((congrArg (fun c : Bool → Commitment → List Token → List Token → ProofFiles → KeptDigests → Check Unit => Check.at h (c false _ p o _ (none, none))) (t.direct made).1).trans y),
      fun evidence v y => k.2.2 evidence v ((congrArg (fun c : Commitment × Commitment → ProofFiles → List Bytes → KeptDigests → Check (List (ℕ × ℕ)) => Check.at h (c _ files evidence (none, none))) (t.direct made).2).trans y)⟩
  have d : t.kernel.Opened secrets hash u.commitment one.safeguardCommitment := by rw [b]; exact Spun.opens_named (S := t.kernel) () opens
  exact ⟨one, a, d, fun i file packages e => (c i file packages e).imp_right fun ⟨y, z, parts, each⟩ => ⟨y, z, parts, fun request slot own mem => by simp only [t.compares_eq]; exact each request slot own mem⟩⟩
end Final.Bound
namespace Final
attribute [local irreducible] ZeroKnowledgeBy Sealed.FromTables in
/-- **4 and 5 for a bond or twin alone under a key, at any tables.** One simulator and one leak, named before all tables and rows, serve every pair of stacks with tables that meet the rules there. Tag and seal are shown. -/
theorem Once.bondsServeAndHide {setup : Setup} {base guard} (served : ∃ provider : Provider setup, provider.plans = base) (t : Bound setup base guard) (formed : t.checked.FormedOnce) : let limit := min (t.both.serves t.kernel.toPair) (2 ^ 15)
    ∃ (simulator : ServiceSimulator _ (List Bool × List ℕ) (List ℕ)) (leak : _), ∀ (tables : t.kernel.Witnesses) secrets,
      t.kernel.MeetsAt t.plansOf tables.admits tables secrets → (∀ mode texts slot, tables.verdict mode secrets texts slot = 0) → let limits := ⟨tables.admits, limit, 2 ^ 64, 2 ^ 64⟩
      ZeroKnowledgeBy simulator (t.onceAlone tables secrets) leak limits (1 / 2 ^ 146) ∧ HoldsInEveryRun (t.onceAlone tables secrets) limits (t.ServedAlone secrets) := by
  intro limit; obtain ⟨provider, rfl⟩ := served; let S := t.kernel; let H := t.plansOf
  obtain ⟨W₀, k, -⟩ := witnesses (M := setup.meaning) (Proof.owed setup) t.accepted t.planned (let W := provider.tables; ⟨W.model, W.safe, W.index, W.carries, W.blank, 0, fun _ _ => False, 0⟩) ⟨provider.meets.1, provider.meets.2.1⟩
  obtain ⟨⟨pass, -, -, granted⟩, each, -⟩ := Root.settled (Proof.owed setup) t.accepted (if guard then fun _ => True else setup.meaning.Format) (if guard then setup.meaning.Shaped else fun _ => True)
  obtain ⟨c, calls, -⟩ := Root.vouched (Proof.owed setup) t.accepted
  have h := (Bool.and_eq_true_iff.1 t.planned).1
  obtain ⟨⟨a, b, d, e⟩, rare, guess, u, v, y, z⟩ := honest_plain (S := S) h rfl rfl rfl
  simp only [Klv.honest, KL.Klv.efforts, KL.Klv.measured, Bool.and_eq_true, decide_eq_true_eq] at h
  have one : S.Settled := fun s => ⟨(each s).1, ⟨Guarded.fed pass granted s⟩⟩
  have right : S.Rights := ⟨fun s => (each s).2.1, fun rows c => ⟨by cases guard; exacts [.rfl, ((Proof.checked setup.accepted).1.blind rows c).1], fun _ w => funext₃ fun _ _ _ => congrArg (Bond.Equal t.root.pairs w) (clip_clip _ _)⟩⟩
  have all : S.Totals H W₀ := ⟨k.1, k.2.1⟩
  have yes made : (t.under made).passes := Pair.passes_named _ _ pass
  have set made : (t.under made).Settled := fun s => ⟨⟨⟨(one s).1.1.1, (one s).1.1.2⟩, (one s).1.2.1, (one s).1.2.2⟩, ⟨(one s).2.1⟩⟩
  have plans made : H.passes (t.under made).toPair := PairPlans.passes_named _ _ a
  have few : t.making.QueryBound (2 ^ 42) := FewAlg.queryBound (Q := Any) (by unfold Guarded.makeOne; split; exacts [few_le ((formed.1 guard ‹_›).few_indexer _) (by norm_num), trivial])
  have long : t.checked.index.pieces.length ≤ 2 ^ 47 := by have : t.checked.asks + 2 * t.checked.index.counts.sum ≤ _ := calls; rw [Index.length_pieces]; omega
  refine ⟨t.addingOnce.simulator (ServiceSimulator.after (I := proofsOnly Unit (List ProofFiles) ℕ) t.making fun made T => ((t.under made).dressed H (W₀.named _) () (t.under made).forest).simulator T),
    S.tells { W₀ with verdict := 0 } (W₀.model.blank, W₀.blank), fun W x own none => ⟨?_, fun run hash view seen => ?_⟩⟩
  · have told : S.tells W x = S.tells { W₀ with verdict := 0 } (W₀.model.blank, W₀.blank) := funext fun _ => by
      simp only [Spun.tells, Spun.reports, show ∀ m l, W.verdict m x l = fun _ => 0 from fun m l => funext (none m l)]; rfl
    have core := Sealed.hides (I := proofsOnly Unit (List ProofFiles) ℕ) (leak := S.tells W x) (limits := ⟨W.admits, limit, 2 ^ 64 + limit * 0 + 2 ^ 49, 2 ^ 64⟩) (s := fun made => ((t.under made).dressed H (W.named _) () (t.under made).forest).service x)
      (sim := fun made T => ((t.under made).dressed H (W₀.named _) () (t.under made).forest).simulator T) (ε := S.leakError H (up t.both.tails.count) limit (2 ^ 64 + limit * 0 + 2 ^ 49 + 2 ^ 42)) few fun made => Spun.plainFrom (S := t.under made) (W := W.named _) (W₀ := W₀.named _) () (yes made) (plans made) (set made) own all
      ⟨all.owes _, fun s m l y => k.2.2.2 s _ m l k.2.2.1 (y.imp_left False.elim)⟩ (PairPlans.hopeful_named _ _ b) e h.2.1.1 (2 ^ 42) limit _ _
    have p := Recast.hidesBehind (limits := ⟨W.admits, limit, 2 ^ 64, 2 ^ 64⟩) (admits := W.admits) (R := fun made => anewBy (M := Unit) (R := ℕ) (t.checked.pasteAt setup.kernel.bareKinds id () guard made)) (back := id) (part := fun f x => (f.1, x.2)) (same := fun _ => rfl)
      (kept := fun made files => ((made.tag, made.sealed), files)) (told := S.tells W x) (fun _ _ _ _ => id) (fun _ _ _ => rfl)
      (fun made => ⟨fun _ _ => (few_le (Guarded.pasteAt_few _ _ formed c.passes ..) (by omega)).queryBound, fun _ _ _ => by exact trivial⟩) core
    rw [← told]
    refine (p.underRule endRule_rare).mono' ((add_le_add_left (leak_closed (System.overload_zero (H := H.toPlans) limit (min_le_left ..)) v (y.trans h.1.2.2.2.2) _ rare guess u z) _).trans ?_)
    have w := Keyed.Proof.small (b := limit) (q := 2 ^ 64 + limit * 0 + 2 ^ 49 + 2 ^ 42) (min_le_right ..) (by omega)
    obtain q | q := Lifetime.tiers (t.root.on setup.schedules guard).pair <;> rw [q]
    exacts [w.1.trans (by gcongr <;> norm_num), w.2]
  have p := Recast.holdsBehind (limits := ⟨W.admits, limit, 2 ^ 64, 2 ^ 64⟩) (admits := W.admits) (first := t.making) (R := fun made => anewBy (M := Unit) (R := ℕ) (t.checked.pasteAt setup.kernel.bareKinds id () guard made)) (back := id) (part := fun f x => (f.1, x.2)) (same := fun _ => rfl)
    (kept := fun made files => ((made.tag, made.sealed), files)) (G := fun _ _ _ => True) (fun _ _ _ _ => id) (fun _ => rfl) (fun _ _ _ _ _ => trivial)
    fun made => Spun.plainFound (S := t.under made) (W := W.named _) (W₀ := W₀.named _) () (yes made) (plans made) (set made) own all right (fun s => Pair.toils_named _ _ (d s)) (t.both.links S.toPair) (t.under made).forest limit (2 ^ 64) (2 ^ 64)
  refine Compiler.Proof.underRule_of_found (property := fun h v => ∀ hash, endRule.on hash = h → t.ServedAlone x hash v) (fun run _ view seen finds hash e => ?_) (fun _ _ _ => id) run hash view seen hash rfl
  obtain ⟨made, m, _, ⟨g, -⟩, rfl⟩ := p run _ view seen; subst e
  obtain rfl : made = _ := (PMF.mem_support_pure_iff ..).1 (Ride.run_step .. ▸ m)
  exact t.served formed (g finds)
end Final
end KL
