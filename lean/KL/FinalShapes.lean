-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/FinalShapes.lean: the class, for the usual shapes or any list: what lies in a listed shape is committed as it is, and draws and scores as it does. -/
import KL.FinalPlans
import KL.FinalRoomsServe
namespace KL.Final
open KL.Klv KL.Bridge KL.Ends KL.Spec FlashProve FlashProve.Compiler VerifiableInference
/-- The tensors are 0 where the layout has no entry. -/
def OnTheLayout (setup : PublicFiles) (tensors : Spec.Tensors) : Prop := ∀ layer key place, tensors layer key place ≠ 0 →
  ∃ entry ∈ (setup.layout.laid.getD 0 []).find? (·.n = ⟨.weight, layer, key⟩), List.Forall₂ (· ≤ ·) place (tops entry.axes)
theorem Proof.sameTensors {laid : List Bridge.Entry} {x : List ℕ → ZMod HashCore.F128.p128} {w : Spec.Tensors} (agree : Bridge.Agree (proper laid) (tensors .weight laid x) w)
    (on : ∀ i k l, w i k l ≠ 0 → ∃ e ∈ laid.find? (·.n = ⟨.weight, i, k⟩), List.Forall₂ (· ≤ ·) l (tops e.axes)) (i k l) (free : k ≠ "unused" ∧ k ≠ "tidy") : tensors .weight laid x i k l = w i k l := by
  by_cases h : ∃ e ∈ laid.find? (·.n = ⟨.weight, i, k⟩), List.Forall₂ (· ≤ ·) l (tops e.axes)
  · obtain ⟨e, m, a⟩ := h
    have n : e.n = ⟨.weight, i, k⟩ := by simpa using List.find?_some m
    have := agree e (by simp [freed, proper, List.mem_of_find?_eq_some m, n, free.1, free.2]) l a
    rwa [n] at this
  · rw [not_not.1 (mt (on i k l) h), tensors, Bridge.read]
    cases e : laid.find? (·.n = ⟨.weight, i, k⟩); · simp
    rw [Option.elim_some, if_neg fun a => h ⟨_, e, axes_iff.2 a⟩]; simp
/-- Masks and switches are those of the blank weights. -/
theorem Proof.gates {laid : List Entry} {x : List ℕ → ZMod HashCore.F128.p128} {w : Tensors} (agree : Agree ((proper laid).filter (·.n.gate)) (tensors .weight laid x) w)
    (on : ∀ i k l, w i k l ≠ 0 → ∃ e ∈ laid.find? (·.n = ⟨.weight, i, k⟩), List.Forall₂ (· ≤ ·) l (tops e.axes)) (i k l) (gate : Nm.gate ⟨.weight, i, k⟩ ∧ k ∉ ["unused", "tidy"]) : w i k l = tensors .weight laid x i k l := by
  by_cases h : ∃ e ∈ laid.find? (·.n = ⟨.weight, i, k⟩), List.Forall₂ (· ≤ ·) l (tops e.axes)
  · obtain ⟨e, m, a⟩ := h
    have n : e.n = ⟨.weight, i, k⟩ := by simpa using List.find?_some m
    have free : k ≠ "unused" ∧ k ≠ "tidy" := by simpa using gate.2
    have := agree e (by simp [freed, proper, List.mem_of_find?_eq_some m, n, free.1, free.2, gate.1]) l a
    rw [n] at this; exact this.symm
  · rw [not_not.1 (mt (on i k l) h), tensors, Bridge.read]
    cases e : laid.find? (·.n = ⟨.weight, i, k⟩); · simp
    rw [Option.elim_some, if_neg fun a => h ⟨_, e, axes_iff.2 a⟩]; simp
theorem Proof.inFormat {files : PublicFiles} (w : files.Weights) : (pairMeaning files.schedules files.layout).Format w.1 := by
  obtain ⟨_, _ | _, _⟩ := files; exacts [w.2.2, w.2.2.1]
theorem Proof.scored_congr {r : Request} {g g' : ℕ → ℤ} (long : 2 ≤ r.length) (h : ∀ t < r.length - 1, g t = g' t) : r.ScoredBy g ↔ r.ScoredBy g' := by
  have j : ∀ t ∈ r.judged, g t = g' t := fun t m => h t (Finset.mem_Ico.1 m).2
  unfold Request.ScoredBy
  rw [Finset.sum_congr rfl fun t m => by rw [j t m], Finset.filter_congr fun t m => by rw [j t m], h (r.length - 2) (by omega)]
/-- Each listed shape has blank weights, with matrices of zeros where the key pins no value and lays all kinds in two or more layers (Menu.Depth.spec is empty). Take tensors in the format, below half the prime, that agree with the blank on every word named mask/.. or live/.. (starred or not: more than the shape says),
and whose matrices are 0 where neither a batch's rule nor a one-time rule on that tensor alone reads, and where the layout has no entry. They have the shape; they are the tensors of weights, but for the layout's own two keys;
and these weights have their logits, next tokens, valid outputs and, where clamps aren't told, verdicts, on up to 1,024 tokens (8,192 in a long class, 131,072 in the class far). It isn't shown that all tensors with the shape are like the blank. Behind an open door only the blanks are stated. -/
def ShapesAreCommitted (setup : Setup) (depth : Menu.Depth) (dial : Llama.Dial) (list : Option String) : Prop :=
    ∀ shape ∈ Menu.Shape.chosen depth list, ∃ blank : setup.Weights, @Menu.Shape.Has depth shape (@Menu.families depth dial) blank.tensors ∧
      (depth.spec = "" → ∀ entry ∈ Cards.matrices setup.layout, blank.tensors entry.n.layer entry.n.key = 0) ∧
      ∀ function ∈ setup.functions[0]?, ¬setup.schedules.part.door.lets True → ∀ tensors, Cards.Like setup.layout function blank.tensors tensors → OnTheLayout setup tensors →
        @Menu.Shape.Has depth shape (@Menu.families depth dial) tensors ∧
        ∃ weights : setup.Weights, weights.function = some function ∧ Twins weights.tensors tensors ∧ @Menu.Shape.Has depth shape (@Menu.families depth dial) weights.tensors ∧
          (∀ tokens : List Token, tokens.length ≤ depth.rows → function.logits weights.tensors tokens = function.logits tensors tokens) ∧
          (∀ words : List Token, words.length ≤ depth.rows + 9 → setup.nextToken weights words = some (function.sampled tensors words)) ∧
          (∀ prompt output, setup.ValidOutput weights prompt output ↔ setup.WellFormed prompt output ∧ (request prompt output).ScoredBy ((request prompt output).gaps (function.sampler tensors))) ∧
          (setup.schedules.terms.clamps = false → ∀ safeguard prompt output verdict, setup.WellFormed prompt output →
            (setup.IsWholeVerdict weights safeguard prompt output verdict ↔ function.branch.IsRight tensors (safeguard.tensors weights) prompt output verdict))
theorem Proof.committed {setup : Setup} (made : Formed setup.schedules setup.layout ∧ pairBlank setup.schedules setup.layout = []) {depth dial list} (isClass : setup.layout.lineup = .menu depth dial) (unfixed : setup.Unfixed 0)
    (checked : Cards.shapeFaults setup.schedules setup.layout list ++ Cards.estates setup.schedules setup.layout list = []) : ShapesAreCommitted setup depth dial list := fun s m => by
  obtain ⟨served, aloof, most⟩ := Cards.aloof_of _ _ isClass (List.append_eq_nil_iff.1 checked).1
  replace most : Single.rows setup.schedules setup.layout ≤ depth.rows := by rw [Single.rows, isClass]; exact most
  obtain ⟨formed, blanks⟩ := made; obtain ⟨y, -⟩ := pair_blank _ _ blanks 0 Lineup.length_members.1
  have loose (d) : setup.Unfixed d := fun q k => by unfold Says.Further.fixesAt; split; exacts [unfixed q k, rfl]
  obtain ⟨z₀, ⟨has₀, nil⟩, b⟩ := Cards.filledAt _ _ isClass formed checked y s m
  obtain ⟨z, has, nil, b⟩ : ∃ z : setup.Weights, @Menu.Shape.Has depth s (@Menu.families depth dial) z.tensors ∧ (depth.spec = "" → ∀ entry ∈ Cards.matrices setup.layout, z.tensors entry.n.layer entry.n.key = 0) ∧
      ∀ S ∈ (pair setup.schedules setup.layout)[0]?, ¬setup.schedules.part.door.lets True → ∀ w, Cards.Like setup.layout S z.tensors w → ∃ x : setup.Weights, Agree (proper (setup.layout.laid.getD 0 [])) x.tensors w :=
    ⟨Proof.loose setup z₀.1 (loose _), has₀, nil, fun S k shut w like => let ⟨x, _, g⟩ := b shut S k w like; ⟨Proof.loose setup x.1 (loose _), g⟩⟩
  refine ⟨z, has, nil, fun P k shut w like on => ?_⟩
  obtain ⟨x, e⟩ := b P k shut w like
  have word : setup.layout.word = [] := by
    have c := (List.append_eq_nil_iff.1 checked).2
    simp only [Cards.estates, isClass, show (pair setup.schedules setup.layout)[0]? = _ from k, List.append_eq_nil_iff, KL.Even.need_nil, decide_eq_true_eq] at c
    exact c.1.1.2
  have zero (v : List ℕ → ZMod HashCore.F128.p128) : setup.layout.branch v = 0 := by simp [Bridge.Layout.branch, word, sumT]
  have twins : Twins x.tensors w := fun i key free => funext fun l => by
    rw [PublicFiles.Weights.tensors, Bridge.Layout.at, zero] at e ⊢; exact Proof.sameTensors e on i key l free
  have fn : x.function = some P := (congrArg (setup.functions[·]?) (zero _)).trans k
  have g := of_decide_eq_true aloof
  have gate i key l (y : Nm.gate ⟨.weight, i, key⟩ ∧ key ∉ ["unused", "tidy"]) : w i key l = z.tensors i key l := by
    have a := like.2.1; rw [PublicFiles.Weights.tensors, Bridge.Layout.at, zero] at a ⊢; exact Proof.gates a on i key l y
  have free {key : String} (y : key ∉ ["unused", "tidy"]) : key ≠ "unused" ∧ key ≠ "tidy" := by simpa using y
  have shape : @Menu.Shape.Has depth s (@Menu.families depth dial) w := ⟨fun q mq j le => (gate _ _ _ (g.2.1 q mq)).trans (has.1 q mq j le), fun i le key mk => (gate _ _ _ (g.2.2 i le key mk)).trans (has.2 i le key mk)⟩
  have shape' : @Menu.Shape.Has depth s (@Menu.families depth dial) x.tensors :=
    ⟨fun q mq j le => (congrFun (twins _ _ (free (g.2.1 q mq).2)) _).trans (shape.1 q mq j le), fun i le key mk => (congrFun (twins _ _ (free (g.2.2 i le key mk).2)) _).trans (shape.2 i le key mk)⟩
  obtain rfl : P = ((@Menu.lined depth dial oneSlot).at (unshared setup.schedules setup.layout) setup.schedules.terms.toManner).player := by
    have : (pair setup.schedules setup.layout)[0]? = some _ := k
    rw [pair, pairAt, Setup.members, isClass] at this; exact (Option.some.inj this).symm
  have fx : Model.Format ((@Menu.lined depth dial oneSlot).at (unshared setup.schedules setup.layout) setup.schedules.terms.toManner) x.tensors := by
    obtain ⟨b, mb, f⟩ := (Proof.inFormat x).1.1
    rw [zero, List.getElem?_map, show (pair setup.schedules setup.layout)[0]? = _ from k] at mb; cases mb; exact f
  have sm := @Menu.same_sampler depth dial _ _ _ _ _ _ served aloof twins like.1.1 (fun i key l => least_small prime_eq _) like.1.2 fx
  refine ⟨shape, x, fn, twins, shape', fun l few => (sm l few).1, fun words few => ?_, fun p o => ?_, fun none g p o v well => ?_⟩; rotate_left 2
  · rw [PublicFiles.IsWholeVerdict, fn]; simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    have r := well.2.2.2.2.2.2.2.1
    by_cases q : setup.schedules.terms.question = 0
    · exact iff_of_true (fun n => absurd q n) fun n => absurd q n
    exact iff_of_eq (congrFun (@Menu.same_verdict depth dial _ _ _ _ _ _ served aloof twins like.1.1 (fun i key l => least_small prime_eq _) like.1.2 fx none (g.tensors x) p o (by dsimp only at r; rw [if_neg q] at r; exact r.trans most)) v)
  · rw [PublicFiles.nextToken, fn, Option.map_some]; refine congrArg some ?_
    simp only [Player.sampled]; exact congrFun₂ (sm _ (by simp only [request, List.length_append, List.length_drop, List.length_cons, List.length_nil]; omega)).2.1 _ _
  · rw [PublicFiles.ValidOutput, fn]
    refine and_congr_right fun well => ?_
    simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
    have v := well.2.2
    have short : (request p o).length ≤ depth.rows + 1 := by
      have := v.2.2.2.2.2.1
      dsimp only at this; split at this <;> omega
    exact Proof.scored_congr (by have := v.1; have := v.2.1; omega) fun t lt => by
      unfold Request.gaps; exact congrFun₃ (sm _ (by rw [List.length_take]; omega)).2.2 _ _ _
/-- **The class, by a list.** -/
theorem listedShapesAreCommitted {setup : Setup} (provider : Provider setup) {depth dial list} (isClass : setup.layout.lineup = .menu depth dial) (unfixed : setup.Unfixed 0)
    (checked : Cards.shapeFaults setup.schedules setup.layout list ++ Cards.estates setup.schedules setup.layout list = []) : ShapesAreCommitted setup depth dial list :=
  Proof.committed (Proof.formed provider.accepted) isClass unfixed checked
/-- **No tensors have two of the listed shapes**, which are two or more for a list, or where the key pins no value and lays all kinds in two or more layers (Menu.Depth.spec is empty). -/
theorem listedShapesDiffer (setup : Setup) {depth dial list} (isClass : setup.layout.lineup = .menu depth dial)
    (checked : Cards.shapeFaults setup.schedules setup.layout list ++ Cards.estates setup.schedules setup.layout list = []) :
    (depth.spec = "" ∨ list.isSome → 2 ≤ (Menu.Shape.chosen depth list).length) ∧ (Menu.Shape.chosen depth list).Pairwise fun one other =>
      ∀ tensors, ¬(@Menu.Shape.Has depth one (@Menu.families depth dial) tensors ∧ @Menu.Shape.Has depth other (@Menu.families depth dial) tensors) :=
  Cards.differ_of _ _ isClass (List.append_eq_nil_iff.1 checked).1
theorem usualShapesDiffer (setup : Setup) {depth dial} (isClass : setup.layout.lineup = .menu depth dial) (noSample : depth.spec = "") :
    2 ≤ (Menu.Shape.usual depth).length ∧ (Menu.Shape.usual depth).Pairwise fun one other =>
      ∀ tensors, ¬(@Menu.Shape.Has depth one (@Menu.families depth dial) tensors ∧ @Menu.Shape.Has depth other (@Menu.families depth dial) tensors) := by
  simpa only [Menu.Shape.chosen, noSample, and_self, if_true, true_or, true_imp_iff] using listedShapesDiffer setup isClass (list := none) setup.listed.2.2.1
attribute [local instance] Lifetime.shortest in
/-- **The class**, built to hide the architecture among the usual shapes (the least of each family), which klv checks: each is committed as it is and they differ, where the key pins no value and lays all kinds in two or more layers (Menu.Depth.spec is empty); else nothing is said of shapes. At equal places watchers without slots, and clients at equal leaks, can't tell weights apart. Weaker form: all runs fill their tables by one rule. -/
theorem shapesLookAlike {setup : Setup} (provider : Provider setup) {depth dial} (isClass : setup.layout.lineup = .menu depth dial) (unfixed : setup.Unfixed 0) :
    (ShapesAreCommitted setup depth dial none ∧ (depth.spec = "" → 2 ≤ (Menu.Shape.usual depth).length ∧ (Menu.Shape.usual depth).Pairwise fun one other =>
      ∀ tensors, ¬(@Menu.Shape.Has depth one (@Menu.families depth dial) tensors ∧ @Menu.Shape.Has depth other (@Menu.families depth dial) tensors))) ∧
    ∀ endTokens safeguard safeguard' weights weights', let other := { provider with endTokens }
      AlikeToWatchers (provider.service safeguard weights) (other.service safeguard' weights')
        { provider.limits with parts := 0 } { provider.limits with parts := 0 } (zeroKnowledgeError setup + zeroKnowledgeError setup) ∧
      LookAlike (provider.service safeguard weights) (other.service safeguard' weights') (provider.clientLeak weights) (other.clientLeak weights')
        { provider.limits with parts := 0 } (zeroKnowledgeError setup + zeroKnowledgeError setup) :=
  ⟨⟨listedShapesAreCommitted provider isClass unfixed setup.listed.2.2.1, usualShapesDiffer setup isClass⟩,
    fun e s s' w w' => ⟨alikeToWatchers provider e s s' w w', (lookAlike provider e s s' w w').1⟩⟩
/-- **The class in rooms, by a list**, seen from any total room. All rooms have these weights (Rooms.Weights.at). -/
theorem Rooms.listedShapesAreCommitted {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) (room : rooms.Room) (total : ¬staff.first room) {depth dial list} (isClass : (rooms.files room).layout.lineup = .menu depth dial) (unfixed : (rooms.setup room).Unfixed 0)
    (checked : Cards.shapeFaults (rooms.files room).schedules (rooms.files room).layout list ++ Cards.estates (rooms.files room).schedules (rooms.files room).layout list = []) : ShapesAreCommitted (rooms.setup room) depth dial list :=
  Proof.committed (Rooms.Proof.formedAt (rooms.setup room) (Bool.eq_false_iff.2 total ▸ ((Rooms.Proof.sizes staff.accepted).2 room).2)) isClass unfixed checked
/-- **The class in rooms**: the same for one pair of commitments over all lengths. Watchers who are opened no slot see rooms, places and renewals. -/
theorem Rooms.shapesLookAlike [Lifetime] {kinds} {rooms : Rooms kinds} (staff : rooms.Staff) (room : rooms.Room) (total : ¬staff.first room) {depth dial} (isClass : (rooms.files room).layout.lineup = .menu depth dial) (unfixed : (rooms.setup room).Unfixed 0) :
    (ShapesAreCommitted (rooms.setup room) depth dial none ∧ (depth.spec = "" → 2 ≤ (Menu.Shape.usual depth).length ∧ (Menu.Shape.usual depth).Pairwise fun one other =>
      ∀ tensors, ¬(@Menu.Shape.Has depth one (@Menu.families depth dial) tensors ∧ @Menu.Shape.Has depth other (@Menu.families depth dial) tensors))) ∧
    ∀ budget, staff.Renews budget → ∀ safeguard safeguard' weights weights', let provider := staff.asAsked; let limits := { provider.limits with parts := 0 }
      AlikeToWatchers (provider.service budget safeguard weights) (provider.service budget safeguard' weights') limits limits (Lifetime.error (2 ^ 51) + Lifetime.error (2 ^ 51)) ∧
      LookAlike (provider.service budget safeguard weights) (provider.service budget safeguard' weights') (provider.clientLeak safeguard weights) (provider.clientLeak safeguard' weights') limits (Lifetime.error (2 ^ 51) + Lifetime.error (2 ^ 51)) :=
  ⟨⟨Rooms.listedShapesAreCommitted staff room total isClass unfixed (rooms.listed room).2.2.1, usualShapesDiffer (rooms.setup room) isClass⟩,
    fun b r s s' w w' => ⟨Rooms.alikeToWatchers staff b r s s' w w', (Rooms.zeroKnowledgeForClients staff.asAsked b r s w).lookAlike (Rooms.zeroKnowledgeForClients staff.asAsked b r s' w')⟩⟩
/-- **Behind a yes of klq shapes=**: the check of the list's shapes on the pinned texts. The list isn't pinned: anyone can run the check on a list of their own. -/
theorem shapesChecker_checks (setup : Setup) {pin texts statement tokens} (read : setup.Read pin texts statement tokens) {list : String} (yes : Klp.listed pin texts list = some []) :
    (∃ depth dial, setup.layout.lineup = .menu depth dial) ∧ Cards.shapeFaults setup.schedules setup.layout list ++ Cards.estates setup.schedules setup.layout list = [] := by
  simp only [Klp.listed, Main.pinned, if_pos read.pinned, read.read.1, read.read.2, Option.ite_none_right_eq_some, Option.some.injEq] at yes
  refine ⟨?_, yes.2⟩; have := yes.1; revert this; cases setup.layout.lineup <;> simp
end KL.Final
