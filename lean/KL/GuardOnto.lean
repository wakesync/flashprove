-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/GuardOnto.lean: a test outside the programs, that all tensors in the safeguard's format are those of some safeguard. -/
import KL.BridgeIndex
import KL.BridgeKlvOnto
set_option linter.unusedSectionVars false
namespace KL.Bridge
open Finset Function _root_.KL.Even Spec Ends Klv

/-! ## Tensors that read one cell an entry -/
def order (a : Aff) : List Var := (a.ms.mergeSort fun x y => y.1 ≤ x.1).map (·.2)
/-- The axes that these ties fix, from the known ones on. -/
def grown (known : List Var) : List (Aff × Aff) → Option (List Var)
  | [] => some known
  | q :: l => if q.2.vars ⊆ known ∧ q.1.same (radix (order q.1)) then grown (known ++ order q.1) l else if q.1.vars ⊆ known ∧ q.2.same (radix (order q.2)) then grown (known ++ order q.2) l else none
/-- Untrusted: which side gives which axes. -/
def planned (known : List Var) : List (Aff × Aff) → List (Aff × List Var)
  | [] => []
  | q :: l => if q.2.vars ⊆ known ∧ q.1.same (radix (order q.1)) then (q.2, order q.1) :: planned (known ++ order q.1) l else (q.1, order q.2) :: planned (known ++ order q.2) l
structure Placer where
  groups : List (List Var)
  (params bound : List Var)
  ties : List (Aff × Aff)
  plan : List (Aff × List Var)
  args : List Aff
def placer (x : Entry) : Option Placer := match x.body with
  | [t] => t.fs.getLast?.bind fun f => let ties := t.fs.dropLast.map fun g => (g.2.getD 0 (num 0), g.2.getD 1 (num 0)); let known := x.groups.flatten.filter (· ∉ t.bound)
    if t.coef = 1 ∧ (t.bound.Nodup ∧ x.groups.flatten.Nodup) ∧ t.fs = ties.map (fun q => (.tie 0, [q.1, q.2])) ++ [(.leaf (f.1.ids.headD 0), f.2)] ∧ (grown known ties).any (t.bound ⊆ ·)
    then some ⟨x.groups, x.groups.flatten, t.bound, ties, planned known ties, f.2⟩ else none
  | _ => none
def Placer.sizes (P : Placer) : List ℕ := P.groups.map fun g => volume (tops g) - 1
/-- The cell that an entry reads. -/
def Placer.at (P : Placer) (l : List ℕ) : Option (List ℕ) := let xs := (P.groups.zipWith Even.digits l).flatten
  let all := P.plan.foldl (fun (s : List Var × List ℕ) q => (s.1 ++ q.2, s.2 ++ Even.digits q.2 (q.1.val (envAt s.1 s.2)))) (P.params, xs)
  let e : Env := fun v => if v ∈ P.bound then envAt all.1 all.2 v else envAt P.params xs v
  if (∀ v ∈ P.bound, e v ≤ v.top) ∧ ∀ q ∈ P.ties, q.1.val e = q.2.val e then some (P.args.map (Aff.val e)) else none
theorem grown_one {e e' : Env} (he : Ok e) (he' : Ok e') : ∀ {l known r}, grown known l = some r → (∀ v ∈ known, e v = e' v) → (∀ q ∈ l, q.1.val e = q.2.val e ∧ q.1.val e' = q.2.val e') → ∀ v ∈ r, e v = e' v
  | [], _, _, h, k, _ => by cases h; exact k
  | q :: l, known, r, h, k, t => by
    obtain ⟨⟨a, b⟩, t⟩ := List.forall_mem_cons.1 t
    have step {x y : Aff} (c : y.vars ⊆ known ∧ x.same (radix (order x))) (u : x.val e = y.val e) (u' : x.val e' = y.val e') : ∀ v ∈ known ++ order x, e v = e' v :=
      List.forall_mem_append.2 ⟨k, radix_one he he' (by rw [← Aff.same_val c.2, ← Aff.same_val c.2, u, u']; exact y.congr fun v m => k v (c.1 m))⟩
    unfold grown at h; split_ifs at h with c c'
    exacts [grown_one he he' h (step c a b) t, grown_one he he' h (step c' a.symm b.symm) t]
variable {p : ℕ} [Big p]
theorem placer_reads {laid : List Entry} {n x P l c} (found : laid.find? (·.n = n) = some x) (h : placer x = some P) (hl : In l P.sizes) (k : P.at l = some c) (s : List ℕ → ZMod p) : read laid (fun _ => s) n l = s c := by
  unfold placer at h; split at h; swap; · cases h
  rename_i t whole
  obtain ⟨f, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨⟨one, ⟨nd, apart⟩, form, grow⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 h
  obtain ⟨r, grow, all⟩ := (Option.any_eq_true ..).mp grow
  have within' : List.Forall₂ (fun g i => i < volume (tops g)) x.groups l := by
    simp only [Placer.sizes] at hl; generalize x.groups = gs at hl; clear * - hl
    induction gs generalizing l with
    | nil => cases hl; exact .nil
    | cons g gs ih => cases hl with | cons a b => exact .cons (Nat.lt_of_le_sub_one (volume_pos _) a) (ih b)
  have : In (x.groups.zipWith Even.digits l).flatten (tops x.groups.flatten) := by
    generalize x.groups = gs at within'; clear * - within'; induction within'; exact .nil
    simp only [List.zipWith, List.flatten_cons, tops, List.map_append]; exact List.rel_append (digits_in ‹_›) ‹_›
  have ok := (Run.envAt_ok apart this).1
  obtain ⟨⟨small, held⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k
  simp only [read, found, Option.elim, if_pos within', whole, sumT, List.map_singleton, List.sum_singleton, Term.val, one, Int.cast_one, one_mul]
  generalize (List.map (fun g : Factor => (g.2.getD 0 (num 0), g.2.getD 1 (num 0))) t.fs.dropLast) = ties at *
  generalize envAt (List.foldl _ _ _ : List Var × List ℕ).1 _ = sol at *
  set e₀ := envAt x.groups.flatten (x.groups.zipWith Even.digits l).flatten
  set e : Env := fun v => if v ∈ t.bound then sol v else e₀ v
  have oke : Ok e := fun v => by by_cases m : v ∈ t.bound; exacts [small v m, (if_neg m).trans_le (ok v)]
  have val z : prodF (fun _ => s) 0 t.fs z = (if ∀ q ∈ ties, q.1.val z = q.2.val z then 1 else 0) * s (f.2.map (Aff.val z)) := by
    rw [form, prodF_append]; congr 1; swap; · simp [prodF, Head.val]
    clear * -; induction ties with
    | nil => simp [prodF]
    | cons q l ih => simp only [prodF, List.map_cons, List.prod_cons] at ih ⊢; rw [ih, if_congr List.forall_mem_cons rfl rfl, ite_and]; simp only [Head.val, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, pow_zero, Nat.div_one, ite_mul, one_mul, zero_mul]
  rw [sumOver_off t.bound (e' := e) fun u n => (if_neg n).symm, sumOver_single nd oke fun z o m ⟨v, n, ne⟩ => ?_, val, if_pos held, one_mul]
  rw [val, if_neg fun u => ne (grown_one o oke grow (fun w c => m w (by simpa using (List.mem_filter.1 c).2)) (fun q c => ⟨u q c, held q c⟩) v (of_decide_eq_true all n)), zero_mul]

/-! ## The test -/
def allPar : List ℕ → (List ℕ → Bool) → Bool
  | [], f => f []
  | n :: ns, f => (par (fun j => (List.range (n / 64 + 1)).all fun q => n < 64 * q + j || allIn ns fun l => f ((64 * q + j) :: l)) (List.range 64)).all id
theorem allPar_at : ∀ {s l f}, allPar s f → In l s → f l
  | _, _, _, h, .nil => h
  | n :: _, _, f, h, .cons (a := j) a b => by
    simp only [allPar, par_eq, List.all_map, List.all_eq_true, List.mem_range, comp_apply, id, Bool.or_eq_true, decide_eq_true_eq] at h
    have := h (j % 64) (Nat.mod_lt _ (by decide)) (j / 64) (by omega); rw [Nat.div_add_mod] at this
    exact allIn_at (f := fun l => f (j :: l)) (this.resolve_left (not_lt.2 a)) b
def placerOf (laid : List Entry) (key : String) : Option Placer := (laid.find? (·.n = ⟨.guard, 0, key⟩)).bind placer
def wordSizes (S : Model) : List ℕ := [(S.body.probes + S.spare + 8) / 8 * 8 - 1, S.channels * S.many - 1]
def stepSizes (S : Model) : List ℕ := [S.lines - 1, S.patterns - 1, 63]
/-- Each entry of words and steps has a cell of its own in the safeguard's rows. Raw rows read one cell an entry, those of steps no word, and the question's numbers lie where both look. -/
def cellFaults (S : Model) (shape : List ℕ) (laid : List Entry) (length : ℕ) (owner : List ℕ → Option (Bool × List ℕ)) : List String :=
  let own (kind : Bool) (P : Placer) := allPar P.sizes fun l => (P.at l).any fun c => In c shape ∧ owner c = some (kind, l)
  let line := S.body.probes + S.spare; let first := line % ((line + 8) / 8) * (S.many * S.channels)
  (match placerOf laid "safeguard/words", placerOf laid "safeguard/word_rows" with
    | some P, some R => need (P.sizes = wordSizes S ∧ own false P) (fun _ => "words") ++ need (allPar R.sizes fun l => (R.at l).isSome) (fun _ => "rows of words") ++
      need (∀ k ≤ S.question - 1, ∀ i < 5, let j := 10 * S.many + i + 5 * k; (first + j ≤ length - 1 ∧ In [S.asker, first + j] R.sizes ∧ In [line, j] P.sizes) ∧ R.at [S.asker, first + j] = P.at [line, j]) fun _ => "question"
    | _, _ => ["no words"]) ++
  (if S.patterns = 0 then [] else match placerOf laid "safeguard/steps", placerOf laid "safeguard/step_rows" with
    | some P, some R => need (P.sizes = stepSizes S ∧ own true P) (fun _ => "steps") ++ need (allPar R.sizes fun l => (R.at l).any fun c => (owner c).all (·.1)) fun _ => "rows of steps"
    | _, _ => ["no steps"]) ++ need (0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20 ∧ 0 < S.channels ∧ 0 < S.lines) fun _ => "sizes"
/-- Raw rows in their ranges, with the question's numbers in the vocabulary, pass. -/
theorem raw_passes (S : Model) {n k m} {w : Tensors} (small : ∀ i key l, 2 * |w i key l| < prime) (v : 0 < S.vocabulary ∧ S.vocabulary ≤ 2 ^ 20) (a : ∀ l, -32896 ≤ w 0 "safeguard/word_rows" l ∧ w 0 "safeguard/word_rows" l ≤ 32639)
    (b : S.patterns ≠ 0 → ∀ l, -S.sunk ≤ w 0 "safeguard/step_rows" l ∧ w 0 "safeguard/step_rows" l ≤ 127) {y : ℕ → ℤ} (c : ∀ j ≤ S.question - 1, let first := (S.body.probes + S.spare) % ((S.body.probes + S.spare + 8) / 8) * (S.many * k)
      (0 ≤ y j ∧ y j < S.vocabulary) ∧ (∀ i < 5, first + (10 * S.many + i + 5 * j) ≤ n - 1) ∧ y j = ∑ i ∈ range 5, 2 ^ (16 * i) * w 0 "safeguard/word_rows" [S.asker, first + (10 * S.many + i + 5 * j)]) : (S.rawRules n k m).Passes [] w := by
  unfold Model.rawRules; dsimp only at c ⊢; generalize (S.body.probes + S.spare) % ((S.body.probes + S.spare + 8) / 8) * (S.many * k) = first at c ⊢
  let z (l : List ℕ) : ℤ := if l.getD 1 0 = S.asker ∧ l.getD 2 0 ≤ S.question - 1 then y (l.getD 2 0) else 0
  have hz l : 0 ≤ z l ∧ z l < S.vocabulary := by unfold z; split; exacts [(c _ ‹_ ∧ _›.2).1, ⟨le_rfl, by omega⟩]
  refine ⟨fun u l => if u.kind = .weight then w u.layer u.key l else if u = Model.cell "safeguard/word_rows/limbs0" then z l / 128 ^ l.headD 0 % 128 else (S.vocabulary - 1 - z l) / 128 ^ l.headD 0 % 128, ⟨fun _ _ => ?_, nofun⟩, by funext _ _ _; simp [World.weights], fun e he => ⟨?_, nofun, ?_⟩⟩
  · split; · exact small ..
    rw [Spec.prime_val, Int.abs_eq_natAbs]; split <;> omega
  · obtain ⟨-, room, is⟩ := c _ (he S.asking)
    have r (i) (hi : i ≤ 4) := room i (by omega); have r0 := r 0 (by omega); have := hz [0, e S.card, e S.asking]; have q : e S.asking ≤ S.question - 1 := he S.asking
    simp only [← Nat.add_assoc, Nat.add_zero] at r r0 is
    by_cases u : e S.card = S.asker
    · simp only [z, List.getD_cons_succ, List.getD_cons_zero, u, q, and_self, if_true] at this
      refine List.forall_mem_cons.2 ⟨⟨0, ?_⟩, List.forall_mem_singleton.2 ⟨0, ?_⟩⟩ <;> simp [Model.limbs, List.range_succ, Aff.val, var, num, r, r0, Model.kept, z, u, q, ← Nat.add_assoc, sum_range_succ] at is ⊢ <;> omega
    · refine List.forall_mem_cons.2 ⟨⟨0, ?_⟩, List.forall_mem_singleton.2 ⟨0, ?_⟩⟩ <;> simp [Model.limbs, List.range_succ, Aff.val, var, num, z, u] <;> omega
  · iterate 2 refine List.forall_mem_cons.2 ⟨by simp; omega, ?_⟩
    exact List.forall_mem_append.2 ⟨nofun, List.forall_mem_append.2 ⟨by split; exacts [nofun, List.forall_mem_singleton.2 (by simpa using b ‹_› _)], List.forall_mem_singleton.2 (by simpa using a _)⟩⟩
/-- Words and steps are equal on the format's axes. -/
def SameGuard (S : Model) (a b : Tensors) : Prop := (∀ l, In l (wordSizes S) → a 0 "safeguard/words" l = b 0 "safeguard/words" l) ∧ (S.patterns ≠ 0 → ∀ l, In l (stepSizes S) → a 0 "safeguard/steps" l = b 0 "safeguard/steps" l)
theorem cells_ok (pr : (p : ℤ) = prime) {S shape laid length owner} (c : cellFaults S shape laid length owner = []) {g : Tensors} (form : S.Shaped g) (ask : 0 ≤ S.number g 2 ∧ S.number g 2 < S.vocabulary) (m) :
    ∃ s : List ℕ → ZMod p, clip shape s = s ∧ let t := tensors .guard laid s; SameGuard S t g ∧ S.Shaped t ∧ (S.rawRules length S.channels m).Passes [] t := by
  simp only [cellFaults, List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at c
  obtain ⟨⟨cw, cs⟩, v₀, v₁, ch, ln⟩ := c
  have sunk : 0 ≤ S.sunk ∧ S.sunk ≤ 128 := by unfold Model.sunk; split <;> omega
  let val (c : List ℕ) : ℤ := match owner c with | some (false, l) => if In l (wordSizes S) then g 0 "safeguard/words" l else 0 | some (true, l) => if S.patterns ≠ 0 ∧ In l (stepSizes S) then g 0 "safeguard/steps" l else 0 | none => 0
  have words l (h : In l (wordSizes S)) : -32896 ≤ g 0 "safeguard/words" l ∧ g 0 "safeguard/words" l ≤ 32639 := by
    obtain ⟨i, hi, j, hj, rfl⟩ := h.two; have : 0 < S.channels * S.many := Nat.mul_pos ch (Nat.succ_pos _); exact form.1 i (by omega) j (by omega)
  have steps (z : S.patterns ≠ 0) l (h : In l (stepSizes S)) : -S.sunk ≤ g 0 "safeguard/steps" l ∧ g 0 "safeguard/steps" l ≤ 127 := by
    cases h with | cons a h => obtain ⟨i, hi, j, hj, rfl⟩ := In.two h; exact form.2.1 _ (by omega) i (by omega) j (by omega)
  have narrow c (k : (owner c).all (·.1)) : -S.sunk ≤ val c ∧ val c ≤ 127 := by
    unfold val; split; · simp_all
    · split; exacts [steps ‹_ ∧ _›.1 _ ‹_ ∧ _›.2, by omega]
    omega
  have wide c : -32896 ≤ val c ∧ val c ≤ 32639 := by
    unfold val; split <;> (try split) <;> first | omega | exact words _ ‹_› | (have := steps ‹_ ∧ _›.1 _ ‹_ ∧ _›.2; omega)
  let s : List ℕ → ZMod p := clip shape fun c => (val c : ℤ)
  have least c : (s c).valMinAbs = if In c shape then val c else 0 := by
    unfold s clip; split; swap; · exact ZMod.valMinAbs_zero _
    have := wide c; exact (ZMod.valMinAbs_spec ..).2 ⟨rfl, by rw [pr, Spec.prime_val]; constructor <;> omega⟩
  have reads {key P} (h : placerOf laid key = some P) l : (In l P.sizes → ∀ c, P.at l = some c → tensors .guard laid s 0 key l = if In c shape then val c else 0) ∧ (¬In l P.sizes → tensors .guard laid s 0 key l = 0) := by
    obtain ⟨x, f, k⟩ := Option.bind_eq_some_iff.1 h
    refine ⟨fun a c b => (congrArg ZMod.valMinAbs (placer_reads f k a b s)).trans (least c), fun a => ?_⟩
    have e : P.groups = x.groups := by
      unfold placer at k; split at k; swap; · cases k
      obtain ⟨_, -, k⟩ := Option.bind_eq_some_iff.1 k; obtain ⟨-, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 k; rfl
    simp only [tensors, read, f, Option.elim]; rw [if_neg fun u => a ?_, ZMod.valMinAbs_zero]
    rw [Placer.sizes, e]; generalize x.groups = gs at u; clear * - u; induction u; exacts [.nil, .cons (Nat.le_sub_one_of_lt ‹_›) ‹_›]
  have own {kind key P} (h : placerOf laid key = some P) (k : allPar P.sizes fun l => (P.at l).any fun c => In c shape ∧ owner c = some (kind, l)) l (a : In l P.sizes) : ∃ c, owner c = some (kind, l) ∧ tensors .guard laid s 0 key l = val c := by
    obtain ⟨c, u, w⟩ := (Option.any_eq_true ..).mp (allPar_at k a); obtain ⟨w, w'⟩ := of_decide_eq_true w
    exact ⟨c, w', ((reads h l).1 a c u).trans (if_pos w)⟩
  split at cw; swap; · cases cw
  rename_i P R hP hR; simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at cw; obtain ⟨⟨⟨sz, ow⟩, rw'⟩, q⟩ := cw
  have same l (h : In l (wordSizes S)) : tensors .guard laid s 0 "safeguard/words" l = g 0 "safeguard/words" l := by obtain ⟨c, a, b⟩ := own hP ow l (sz ▸ h); simp only [b, val, a, if_pos h]
  have more (z : S.patterns ≠ 0) : (∀ l, In l (stepSizes S) → tensors .guard laid s 0 "safeguard/steps" l = g 0 "safeguard/steps" l) ∧ ∀ l, -S.sunk ≤ tensors .guard laid s 0 "safeguard/step_rows" l ∧ tensors .guard laid s 0 "safeguard/step_rows" l ≤ 127 := by
    rw [if_neg z] at cs; split at cs; swap; · cases cs
    rename_i P R hP hR; simp only [List.append_eq_nil_iff, need_nil, decide_eq_true_eq] at cs
    refine ⟨fun l h => by obtain ⟨c, a, b⟩ := own hP cs.1.2 l (cs.1.1 ▸ h); simp only [b, val, a, if_pos (And.intro z h)], fun l => ?_⟩
    by_cases h : In l R.sizes; swap; · rw [(reads hR l).2 h]; omega
    obtain ⟨c, a, b⟩ := (Option.any_eq_true ..).mp (allPar_at cs.2 h); rw [(reads hR l).1 h c a]; split; exacts [narrow c b, by omega]
  have number k (hk : k ≤ S.question - 1) : S.number (tensors .guard laid s) (2 + k) = S.number g (2 + k) := by
    simp only [Model.number, Model.figure, S.shelf_ask (show k ≤ S.question by omega)]
    exact sum_congr rfl fun i hi => by rw [show 5 * (2 * S.many + k) + i = 10 * S.many + i + 5 * k by omega, same _ (sz ▸ (q k hk i (mem_range.1 hi)).1.2.2)]
  have asked k (hk : k ≤ S.question - 1) : 0 ≤ S.number g (2 + k) ∧ S.number g (2 + k) < S.vocabulary := by
    rcases k with _ | k; exacts [ask, form.2.2 _ (by omega)]
  refine ⟨s, clip_clip _ _, ⟨same, fun z => (more z).1⟩, ⟨fun i hi j hj => ?_, fun a ha i hi j hj => ?_, fun k hk => number k (by omega) ▸ asked k (by omega)⟩,
    raw_passes S (fun _ _ _ => least_small pr _) ⟨v₀, v₁⟩ (fun l => ?_) (fun z => (more z).2) (y := fun k => S.number g (2 + k)) fun k hk => ⟨asked k hk, fun i hi => (q k hk i hi).1.1, ?_⟩⟩
  · rw [same _ (In.pair (by omega) (by omega))]; exact form.1 i hi j hj
  · rw [(more (by omega)).1 _ (.cons (by omega) (In.pair (by omega) (by omega)))]; exact form.2.1 a ha i hi j hj
  · by_cases h : In l R.sizes; swap; · rw [(reads hR l).2 h]; omega
    obtain ⟨c, a⟩ := Option.isSome_iff_exists.1 (allPar_at rw' h); rw [(reads hR l).1 h c a]; split; exacts [wide c, by omega]
  rw [← number k hk]; simp only [Model.number, Model.figure, S.shelf_ask (show k ≤ S.question by omega)]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨⟨-, a, b⟩, e⟩ := q k hk i (mem_range.1 hi); obtain ⟨c, u⟩ := Option.isSome_iff_exists.1 (allPar_at rw' a)
  rw [show 5 * (2 * S.many + k) + i = 10 * S.many + i + 5 * k by omega, (reads hR _).1 a c u, (reads hP _).1 b c (e ▸ u)]
/-- Untrusted: the entry of each cell. -/
def owners (shape : List ℕ) (laid : List Entry) : Array UInt32 := Id.run do
  let mut a : Array UInt32 := .replicate (volume shape) 0
  for (key, kind) in [("safeguard/words", 0), ("safeguard/steps", 1)] do
    if let some P := placerOf laid key then
      let n := volume P.sizes; let vs := P.sizes.map fun s => (⟨s, 0⟩ : Var)
      let found := par (fun j => (Array.range (n / 64 + 1)).map fun q => let i := j * (n / 64 + 1) + q; if i < n then ((P.at (Even.digits vs i)).elim 0 (flat shape · + 1)).toUInt32 else 0) (List.range 64)
      let mut i := 0
      for part in found do
        for c in part do
          if c ≠ 0 then a := a.setIfInBounds (c.toNat - 1) (2 * i + kind + 1).toUInt32
          i := i + 1
  return a
def ownerOf (shape : List ℕ) (a : Array UInt32) (sizes : Bool → List Var) (c : List ℕ) : Option (Bool × List ℕ) := let n := (a.getD (flat shape c) 0).toNat
  if n = 0 then none else let kind := (n - 1) % 2 == 1; some (kind, Even.digits (sizes kind) ((n - 1) / 2))
variable (T : Papers) (L : Setup)
/-- **The test**, for layouts with one branch. -/
def guardOnto : List String := match pairAt T L oneSlot with
  | [B] => let laid := L.laid.getD 0 []; let shape := T.pair.bare; let a := owners shape laid; let w := (wordSizes B.ends).map (⟨·, 0⟩); let s := (stepSizes B.ends).map (⟨·, 0⟩)
    cellFaults B.ends shape laid (rawLength (L.only .guard)) (ownerOf shape a (bif · then s else w)) ++
      let sizes (B : Player) := (wordSizes B.ends, stepSizes B.ends, B.ends.patterns); need ((pair T L).map sizes = [sizes B]) fun _ => "batches"
  | _ => ["branches"]
/-- **The safeguard's layout is onto.** -/
theorem guard_onto (c : guardOnto T L = []) : ∃ B, pairAt T L oneSlot = [B] ∧ ∀ g : Tensors, B.ends.Shaped g → 0 ≤ B.ends.number g 2 ∧ B.ends.number g 2 < B.ends.vocabulary →
    ∃ s, (clip T.pair.bare s = s ∧ guards T L s) ∧ ∀ d : ℕ, ∀ A ∈ (pair T L)[d]?, SameGuard A.ends (tensors .guard (L.laid.getD d []) s) g := by
  unfold guardOnto at c; split at c; swap; · cases c
  rename_i B e; obtain ⟨c, z⟩ := List.append_eq_nil_iff.1 c; obtain ⟨A, one, z⟩ := List.map_eq_singleton_iff.1 (of_decide_eq_true (need_nil.1 z))
  refine ⟨B, e, fun g form ask => ?_⟩
  obtain ⟨s, a, same, shaped, raw⟩ := cells_ok (p := HashCore.F128.p128) (by decide +kernel) c form ask (rawSizes (L.only .guard)).2
  refine ⟨s, ⟨a, ?_⟩, fun d A' m => ?_⟩; swap
  · rw [one] at m; obtain _ | d := d <;> cases m
    simp only [Prod.mk.injEq] at z; simpa only [SameGuard, z] using same
  simp only [guards, guarding, guardingAt, Guards, e, List.map_singleton, List.head?_cons, Option.elim, List.foldl_cons, List.foldl_nil, Nat.zero_max]
  exact ⟨raw, fun | 0, _, _, m => by cases m; exact shaped | _ + 1, _, _, m => nomatch m⟩
end KL.Bridge
