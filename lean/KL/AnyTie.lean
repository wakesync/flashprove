-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/AnyTie.lean: the digests that tie programs to frames and first bytes, asked of the hash function of the game. -/
import KL.AnyTexts
import KL.AnyFiles
namespace KL.Bridge.Tie
open Klv Main FlashProve FlashProve.Compiler VerifiableInference AnyFiles
open Quick.Run (L)
open HashCore.Game (seen_place extra_mem unH fn)
open HashCore (Dig)
variable (src : Sources) (T : Papers) (laid : Setup) (text : Option String)
def halfAt (guard : Bool) : Half := if guard then T.guard else T.model
def ending (x : Bytes) : Bytes := x.drop (x.length - 64)
def statedIn (frame : Bytes) : Bytes := (((frame.drop (frame.length - 147)).take 83).drop 9).take 64
def filesAt (part : ℕ) : List Bytes := ((rolesOf part).map src).reduceOption.map L
def reelsAt (part : ℕ) : List Bytes := (tapesAt T part).eraseDups.map L
/-- firstBytes, at given digests of files and tapes. -/
def firstText (part : ℕ) (files tapes : List Bytes) : Bytes :=
  code ((((rolesOf part).map src).map (·.isSome), files), drawnKinds T.kinds (programsOf T part), ((tapesAt T part).map (tapesAt T part).eraseDups.idxOf, keyedAt T part), tapes)
def firstDigest (part : ℕ) : DeterministicOracleAlgorithm Bytes := do Compiler.hash (firstText src T part (← (filesAt src part).mapM Compiler.hash) (← (reelsAt T part).mapM Compiler.hash))
/-- indexBytes, at given digests of its data. -/
def indexText (data : List Bytes) : Bytes := code ((indexHead T).1, (indexHead T).2.1, (indexHead T).2.2, data)
/-- The index's digest, with those of its data asked too. -/
def indexDigest : DeterministicOracleAlgorithm Bytes := do Compiler.hash (indexText T (← ((dataOf T).map L).mapM Compiler.hash))
/-- **The tie**: the tests of firstTied, tied, indexTied and Says.Keyed on digests, with queries in the place of BLAKE2b. The text is the one that the safeguard's frame names; the batch's program names the whole one, and the weights' frame its part on the model. -/
def tie (whole : Option String) (model : Option String := none) (ix : DeterministicOracleAlgorithm Bytes := Compiler.hash (indexBytes T)) : DeterministicOracleAlgorithm Bool := do
  let first ← (List.range 3).mapM (firstDigest src T)
  let layouts ← [false, true].mapM fun guard => Compiler.hash (reading T laid guard)
  let index ← ix
  let said ← text.toList.mapM fun x => Compiler.hash (tagged 9 x.toUTF8.toList)
  let all ← whole.toList.mapM fun x => Compiler.hash (tagged 9 x.toUTF8.toList)
  let own ← model.toList.mapM fun x => Compiler.hash (tagged 9 x.toUTF8.toList)
  pure (decide ((((text.isSome ↔ ", states ".toUTF8.toList <:+: T.guard.frame) ∧ ∀ x ∈ said, statedIn T.guard.frame = hex x) ∧ T.states = (all.map hex).flatten ∧ ∀ x ∈ own, statedIn (Says.modelFrame T laid) = hex x) ∧
    (List.range 3).map (hashedFirst T · |>.length) = [192, 192, 128] ∧ (List.range 3).map (ending <| hashedFirst T ·) = first.map hex ∧
    [false, true].map (ending <| halfAt T · |>.frame) = layouts.map hex ∧ (indexNames T.indexFrame).eraseDups = if T.index = {} then [] else [hex index]))
/-- The tie of a verifier that doesn't hold the index. -/
abbrev deepTie (whole model : Option String) := tie src T laid text whole model (indexDigest T)
variable {src T laid text} {whole model : Option String} {ix : DeterministicOracleAlgorithm Bytes}
theorem hex_length (d : Dig) : (hex d.bytes).length = 64 := by simp [hex, Dig.length_bytes]
theorem hex_blake (x : Bytes) : hex ((Compiler.hash x).evaluate blake2b) = hexDigest x := by rw [hexDigest, Hash.blake_eq, Quick.Run.L_toByteArray]; rfl
theorem all_blake (l : List ByteArray) : (l.map L).map (fun x => (Compiler.hash x).evaluate blake2b) = digests l := by
  simp only [digests, List.map_map, Function.comp_def, Task.spawn, Hash.blake_eq, Hash.hashBy, Bool.false_eq_true, if_false]
theorem first_blake {part} (a : tiedAt src T part) : ending (hashedFirst T part) = hex ((firstDigest src T part).evaluate blake2b) := by
  simp only [firstDigest, evaluate_bind, evaluate_mapM, hex_blake]
  rw [filesAt, reelsAt, all_blake, all_blake]; exact (of_decide_eq_true a).2
theorem index_blake : (indexDigest T).evaluate blake2b = (Compiler.hash (indexBytes T)).evaluate blake2b := by
  simp only [indexDigest, evaluate_bind, evaluate_mapM, all_blake]; rfl
theorem tie_blake (a : firstTied src T) (b : tied T laid) (c : indexTied T) (n : text = none → ¬", states ".toUTF8.toList <:+: T.guard.frame) 
    (d : ∀ x ∈ text, Says.Last T.guard.frame x) (w : T.states = whole.elim [] (Says.digest ·.toUTF8.toList))
    (o : ∀ x ∈ model, Says.Last (Says.modelFrame T laid) x := by exact nofun) (i : ix.evaluate blake2b = (Compiler.hash (indexBytes T)).evaluate blake2b := by rfl) : (tie src T laid text whole model ix).evaluate blake2b = true := by
  have mark {f x} (e : Says.Last f x) : statedIn f = hexDigest (tagged 9 x.toUTF8.toList) := by
    rw [statedIn, show _ = _ from e, List.append_assoc, List.drop_left' (by decide +kernel), List.take_left' (by rw [Says.digest, ← hex_blake, evaluate_hash', hex_length])]; rfl
  simp only [firstTied, List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true] at a
  simp only [tie, evaluate_bind, evaluate_pure, evaluate_mapM, decide_eq_true_eq, List.map_map, Function.comp_def, i, hex_blake, List.map_inj_left, List.forall_mem_map]
  exact ⟨⟨⟨⟨fun m => (((List.prefix_append ..).trans (List.prefix_append ..)).trans ((show _ = _ from d _ (Option.get_mem m)) ▸ List.take_prefix ..)).isInfix.trans (List.drop_suffix ..).isInfix, fun m => Option.isSome_iff_ne_none.2 (n · m)⟩, fun x m => mark (d x (Option.mem_toList.1 m))⟩, by rw [w]; cases whole <;> simp [Says.digest], fun x m => mark (o x (Option.mem_toList.1 m))⟩, a.2.1, fun part m => first_blake (a.1 part m), fun g _ => (of_decide_eq_true b).2 g, tied_names c⟩
theorem sizes {part} (few : (tapesAt T part).eraseDups.length ≤ 25) : (filesAt src part).length ≤ 8 ∧ (reelsAt T part).length ≤ 25 := by
  refine ⟨?_, by simpa [reelsAt] using few⟩
  rw [filesAt, List.length_map]; refine (List.reduceOption_length_le _).trans ?_
  rw [List.length_map]; unfold rolesOf; split <;> decide
theorem first_few {part} (few : (tapesAt T part).eraseDups.length ≤ 25) : Few (firstDigest src T part) 34 Any := have := sizes (src := src) few
  Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => few_le (few_hash _) (by omega)) (by omega)) (by omega)
theorem batch_few (few : (tapesAt T 2).eraseDups.length ≤ 25) : Few (firstDigest src T 2) 31 Any :=
  have a : (filesAt src 2).length ≤ 5 := by rw [filesAt, List.length_map]; exact (List.reduceOption_length_le _).trans (by rw [List.length_map]; decide)
  have b := (sizes (src := src) few).2
  Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => few_le (few_hash _) (by omega)) (by omega)) (by omega)
theorem tie_fewer {n} (few : ∀ part < 3, (tapesAt T part).eraseDups.length ≤ 25) (brief : Few ix n Any) : Few (tie src T laid text whole model ix) (105 + n) Any :=
  have first : Few ((List.range 3).mapM (firstDigest src T)) 99 Any := by
    have cons {a l m n} (x : Few (firstDigest src T a) m Any) (y : Few (List.mapM (firstDigest src T) l) n Any) : Few (List.mapM (firstDigest src T) (a :: l)) (m + n) Any := by
      rw [List.mapM_cons]; exact Counted.step x (fun _ _ => Counted.step y (fun _ _ => Counted.done trivial) (by omega)) (by omega)
    exact cons (first_few (few 0 (by decide))) (cons (first_few (few 1 (by decide))) (cons (batch_few (few 2 (by decide))) (n := 0) (by rw [List.mapM_nil]; exact Counted.done trivial)))
  Counted.step first
    (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step brief (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => Counted.done trivial)
      (by rcases text with _ | _ <;> rcases whole with _ | _ <;> rcases model with _ | _ <;> simp <;> omega)) (by rcases text with _ | _ <;> rcases whole with _ | _ <;> simp <;> omega)) (by cases text <;> simp <;> omega)) (by simp; omega)) (by simp; omega)) (by omega)
theorem tie_few (few : ∀ part < 3, (tapesAt T part).eraseDups.length ≤ 25) : Few (tie src T laid text whole model) 106 Any := tie_fewer few (few_hash _)
theorem index_few (few : (dataOf T).length ≤ 32) : Few (indexDigest T) 33 Any :=
  Counted.step (few_mapM fun _ _ => few_hash _) (fun _ _ => few_le (few_hash _) (by rw [List.length_map]; omega)) (by rw [List.length_map]; omega)

/-! ## In the log -/
noncomputable section
open scoped Classical
local notation "Log" => HashCore.Game.Log
def Names (H : Log) (text digits : Bytes) : Prop := ∃ d, (text, d) ∈ H ∧ digits = hex d.bytes
variable (src T laid)
def First (H : Log) (part : ℕ) : Prop := ∃ files tapes : List Dig, List.Forall₂ (fun x d => (x, d) ∈ H) (filesAt src part) files ∧ List.Forall₂ (fun x d => (x, d) ∈ H) (reelsAt T part) tapes ∧
  Names H (firstText src T part (files.map (·.bytes)) (tapes.map (·.bytes))) (ending (hashedFirst T part))
def Laid (H : Log) (guard : Bool) : Prop := Names H (reading T laid guard) (ending (halfAt T guard).frame)
def Indexed (H : Log) : Prop := if T.index = {} then (indexNames T.indexFrame).eraseDups = [] else ∃ x, (indexNames T.indexFrame).eraseDups = [x] ∧ ∃ data, Names H (indexText T data) x
/-- The log also holds the data of the index. -/
def Deep (H : Log) : Prop := if T.index = {} then (indexNames T.indexFrame).eraseDups = [] else ∃ x, (indexNames T.indexFrame).eraseDups = [x] ∧
  ∃ data : List Dig, List.Forall₂ (fun x d => (x, d) ∈ H) ((dataOf T).map L) data ∧ Names H (indexText T (data.map (·.bytes))) x
def Known (k : AnyFiles.Step) (H : Log) : Prop := (List.range 3).map (hashedFirst T · |>.length) = [192, 192, 128] ∧ match k with
  | none => First src T H 2 ∧ (∀ g, Laid T laid H g) ∧ Indexed T H | some (g, none) => Laid T laid H g | some (g, some _) => First src T H g.toNat ∧ Laid T laid H g
def unhex (x : Bytes) : Dig := Classical.epsilon fun d => hex d.bytes = x
def marks (frame : Bytes) : List Dig := [unhex (ending frame)]
abbrev FirstForm := (List Bool × List Bytes) × List (ℕ × Option Run.MatKind × Option Run.MatKind) × (List ℕ × List Bytes) × List Bytes
abbrev IndexForm := (List (Bytes × ℕ) × List (ℕ × ℕ × Made) × List (Option Run.MatKind × Option Run.MatKind)) × (Defined × List (ℕ × Code)) × List (Option (List ℕ)) × List Bytes
/-- The index that the frame in a sample's input names, the digits of a batch's first bytes, or the ID behind those of a one-time proof. -/
def leading (x st : Bytes) (batch : Prop) : Dig := if ∃ y, x = firstInput "sample3" y then unhex ((indexNames ((Classical.epsilon fun y => x = firstInput "sample3" y).drop 32)).headD [])
  else if batch then unhex (ending (st.take 128)) else Dig.ofBytes ((st.drop 192).take 32)
/-- The digests in first bytes, or else in an index's text. -/
def coded (x : Bytes) : List Bytes := if ∃ q : FirstForm, x = code q ∧ q.1.1 ≠ [] then let q := Classical.epsilon fun q : FirstForm => x = code q; q.1.2 ++ q.2.2.2 else (Classical.epsilon fun q : IndexForm => x = code q).2.2.2
/-- The digests that an input names in digits or in code. -/
def spelled (x : Bytes) : List Dig := let step := Classical.epsilon fun q : AnyFiles.Step × Bytes => x = firstInput (label q.1) q.2; let st := step.2; let q := Classical.epsilon fun q : FirstForm => x = code q
  [leading x st (step.1 = none), if step.1 = none then Dig.ofBytes ((st.drop 128).take 32) else unhex (ending (st.take 192)), unhex (statedIn ((unH x).take ((unH x).length - 32)))] ++ [st.drop 32, (st.take (st.length - 66)).drop 192, (unH x).take ((unH x).length - 32)].flatMap marks ++ (unhex ((indexNames (q.2.2.1.2.getLastD [])).headD []) :: ((coded x).map Dig.ofBytes).take 33)
theorem spelled_few (x) : (spelled x).length ≤ 42 := by simp [spelled, marks]; omega
variable {src T laid} {H τ : Log} {src' T' laid'}
theorem first_same {l a b} (e : firstInput l a = firstInput l b) : a = b := by
  simp only [firstInput] at e; exact List.append_cancel_left (tagged_inj (by omega) e)
theorem first_logged {h part} (logged : Logged h H (Compiler.asks h (firstDigest src T part))) (yes : ending (hashedFirst T part) = hex ((firstDigest src T part).evaluate h)) : First src T H part := by
  simp only [firstDigest, evaluate_bind, evaluate_mapM, evaluate_hash', asks_bind, asks_mapM, asks_hash, List.flatMap_singleton', logged_append] at logged yes
  refine ⟨_, _, List.forall₂_map_right_iff.2 (List.forall₂_same.2 logged.1), List.forall₂_map_right_iff.2 (List.forall₂_same.2 logged.2.1), ?_⟩
  simp only [List.map_map, Function.comp_def]; exact ⟨_, logged.2.2 _ (.head _), yes⟩
theorem opened {h} (logged : Logged h H (Compiler.asks h (tie src T laid text whole model ix))) (yes : (tie src T laid text whole model ix).evaluate h = true)
    (names : Logged h H (Compiler.asks h ix) → ∃ data, Names H (indexText T data) (hex (ix.evaluate h))) : (∀ k, Known src T laid k H) ∧ (text.isSome ↔ ", states ".toUTF8.toList <:+: T.guard.frame) ∧ (∀ x ∈ text, Names H (tagged 9 x.toUTF8.toList) (statedIn T.guard.frame)) ∧
      ∀ x ∈ model, Names H (tagged 9 x.toUTF8.toList) (statedIn (Says.modelFrame T laid)) := by
  simp only [tie, evaluate_bind, evaluate_pure, evaluate_mapM, decide_eq_true_eq, List.map_map, Function.comp_def, List.map_inj_left, evaluate_hash', asks_bind, asks_mapM, asks_hash, asks_pure, logged_append, List.forall_mem_map] at logged yes
  refine ⟨fun k => ?_, yes.1.1.1, fun x m => have m := Option.mem_toList.2 m; ⟨_, logged.2.2.2.1 _ (List.mem_flatMap.2 ⟨x, m, .head _⟩), yes.1.1.2 x m⟩,
    fun x m => have m := Option.mem_toList.2 m; ⟨_, logged.2.2.2.2.2.1 _ (List.mem_flatMap.2 ⟨x, m, .head _⟩), yes.1.2.2 x m⟩⟩
  replace yes := yes.2
  have first (part) (lt : part ∈ List.range 3) : First src T H part := first_logged (fun y m => logged.1 y (List.mem_flatMap.2 ⟨part, lt, m⟩)) (yes.2.1 part lt)
  have each (g) : Laid T laid H g := have m : g ∈ [false, true] := by cases g <;> decide
    ⟨_, logged.2.1 _ (List.mem_flatMap.2 ⟨g, m, .head _⟩), yes.2.2.1 g m⟩
  have index : Indexed T H := by rw [Indexed, yes.2.2.2]; split; exacts [rfl, ⟨_, rfl, names logged.2.2.1⟩]
  refine ⟨yes.1, ?_⟩
  rcases k with _ | ⟨g, _ | _⟩; exacts [⟨first 2 (by decide), each, index⟩, each g, ⟨first _ (by cases g <;> decide), each g⟩]
theorem opens {h} (logged : Logged h H (Compiler.asks h (tie src T laid text whole model))) (yes : (tie src T laid text whole model).evaluate h = true) :
    (∀ k, Known src T laid k H) ∧ (text.isSome ↔ ", states ".toUTF8.toList <:+: T.guard.frame) ∧ (∀ x ∈ text, Names H (tagged 9 x.toUTF8.toList) (statedIn T.guard.frame)) ∧
      ∀ x ∈ model, Names H (tagged 9 x.toUTF8.toList) (statedIn (Says.modelFrame T laid)) := opened logged yes fun l => ⟨digests (dataOf T), by rw [show indexText T (digests (dataOf T)) = indexBytes T from rfl]; exact ⟨_, l _ (by rw [asks_hash]; exact .head _), by rw [evaluate_hash']⟩⟩
theorem index_logged {h} (logged : Logged h H (Compiler.asks h (indexDigest T))) : ∃ data : List Dig, List.Forall₂ (fun x d => (x, d) ∈ H) ((dataOf T).map L) data ∧ Names H (indexText T (data.map (·.bytes))) (hex ((indexDigest T).evaluate h)) := by
  simp only [indexDigest, evaluate_bind, evaluate_mapM, evaluate_hash', asks_bind, asks_mapM, asks_hash, List.flatMap_singleton', logged_append] at logged ⊢
  refine ⟨_, List.forall₂_map_right_iff.2 (List.forall₂_same.2 logged.1), ?_⟩
  simp only [List.map_map, Function.comp_def] at logged ⊢; exact ⟨_, logged.2 _ (.head _), rfl⟩
theorem deepOpens {h} (logged : Logged h H (Compiler.asks h (deepTie src T laid text whole model))) (yes : (deepTie src T laid text whole model).evaluate h = true) :
    ((∀ k, Known src T laid k H) ∧ (text.isSome ↔ ", states ".toUTF8.toList <:+: T.guard.frame) ∧ (∀ x ∈ text, Names H (tagged 9 x.toUTF8.toList) (statedIn T.guard.frame)) ∧
      ∀ x ∈ model, Names H (tagged 9 x.toUTF8.toList) (statedIn (Says.modelFrame T laid))) ∧ Deep T H := by
  refine ⟨opened logged yes fun l => let ⟨_, _, k⟩ := index_logged l; ⟨_, k⟩, ?_⟩
  simp only [tie, evaluate_bind, evaluate_pure, decide_eq_true_eq, asks_bind, logged_append] at logged yes
  rw [Deep, yes.2.2.2.2]; split; exacts [rfl, ⟨_, rfl, index_logged logged.2.2.1⟩]
theorem hex_inj : ∀ {a b : Bytes}, hex a = hex b → a = b
  | [], [], _ => rfl
  | x :: a, y :: b, e => by
    let g (c : UInt8) : UInt8 := if c ≤ 57 then c - 48 else c - 87
    have back (x : UInt8) : 16 * g (nibble (x >>> (4 : UInt8))) + g (nibble (x &&& (15 : UInt8))) = x := by obtain ⟨⟨x⟩⟩ := x; revert x; decide +kernel
    obtain ⟨u, e⟩ := List.cons.inj e; obtain ⟨v, e⟩ := List.cons.inj e
    rw [hex_inj e, ← back x, ← back y]; exact congrArg₂ (fun u v => (16 * g u + g v) :: b) u v
theorem bytes_inj' {a b : Dig} (e : a.bytes = b.bytes) : a = b := by rw [← Dig.ofBytes_bytes a, e, Dig.ofBytes_bytes]
variable (good : HashCore.Game.Good (places spelled) H)
include good
theorem Names.one {x y u} : Names H x u → Names H y u → x = y := fun ⟨_, m, e⟩ ⟨_, m', e'⟩ => good.inj m (bytes_inj' (hex_inj (e.symm.trans e')) ▸ m')
theorem First.one {part} (a : First src T H part) (b : First src' T' H part) (e : hashedFirst T part = hashedFirst T' part) :
    (∀ r ∈ rolesOf part, src r = src' r) ∧ drawnKinds T.kinds (programsOf T part) = drawnKinds T'.kinds (programsOf T' part) ∧ tapesAt T part = tapesAt T' part ∧ keyedAt T part = keyedAt T' part := by
  obtain ⟨_, _, f, t, a⟩ := a; obtain ⟨_, _, f', t', b⟩ := b
  have q := code_inj (a.one good (e ▸ b)); simp only [Prod.mk.injEq, (List.map_injective_iff.2 fun _ _ => bytes_inj').eq_iff] at q
  obtain ⟨⟨p, rfl⟩, k, n, rfl⟩ := q
  have one {l l' : List ByteArray} {d} (u : List.Forall₂ (fun x d => (x, d) ∈ H) (l.map L) d) (v : List.Forall₂ (fun x d => (x, d) ∈ H) (l'.map L) d) : l = l' :=
    List.map_injective_iff.2 (fun _ _ => Quick.Run.L_inj) (Relator.LeftUnique.forall₂ (R := fun x d => (x, d) ∈ H) (fun _ _ _ a b => good.inj a b) u v)
  exact ⟨List.map_inj_left.1 (present_inj p (one f f')), k, places_inj n.1 (one t t'), n.2⟩
theorem Laid.one {g} (a : Laid T laid H g) (b : Laid T' laid' H g) (e : (halfAt T g).frame = (halfAt T' g).frame) :
    ((halfAt T g).code, (halfAt T g).rows, (halfAt T g).tail) = ((halfAt T' g).code, (halfAt T' g).rows, (halfAt T' g).tail) := by
  obtain ⟨⟨c, r, t, -⟩, -⟩ := Layout.bytes_apart (Names.one good a (show Names H (reading T' laid' g) _ by rw [e]; exact b)); exact Prod.ext c (Prod.ext r t)
omit good in
theorem head_eq {a b} (e : indexText T a = indexText T' b) : indexHead T = indexHead T' ∧ a = b := by
  have := code_inj e; simp only [Prod.mk.injEq] at this; exact ⟨Prod.ext this.1 (Prod.ext this.2.1 this.2.2.1), this.2.2.2⟩
theorem Indexed.one (u : Indexed T H) (v : Indexed T' H) (e : T.indexFrame = T'.indexFrame) : indexHead T = indexHead T' := by
  rw [Indexed, e] at u; rw [Indexed] at v
  split_ifs at u v with x y
  · exact (head_eq (a := _) (b := _) (indexBytes_none x y)).1
  · obtain ⟨_, v, -⟩ := v; cases u.symm.trans v
  · obtain ⟨_, u, -⟩ := u; cases v.symm.trans u
  · obtain ⟨_, p, _, u⟩ := u; obtain ⟨_, q, _, v⟩ := v; cases p.symm.trans q; exact (head_eq (u.one good v)).1
/-- **One frame, one index with its data.** -/
theorem Deep.one (u : Deep T H) (v : Deep T' H) (e : T.indexFrame = T'.indexFrame) : indexBytes T = indexBytes T' ∧ dataOf T = dataOf T' := by
  rw [Deep, e] at u; rw [Deep] at v
  split_ifs at u v with x y
  · exact ⟨indexBytes_none x y, by simp only [dataOf, readsOf, frontOf, x, y, ne_eq, not_true, and_false, if_false]; rfl⟩
  · obtain ⟨_, v, -⟩ := v; cases u.symm.trans v
  · obtain ⟨_, u, -⟩ := u; cases v.symm.trans u
  obtain ⟨_, p, _, a, u⟩ := u; obtain ⟨_, q, _, b, v⟩ := v; cases p.symm.trans q
  obtain ⟨k, d⟩ := head_eq (u.one good v); cases (List.map_injective_iff.2 fun _ _ => bytes_inj') d
  have z : dataOf T = dataOf T' := List.map_injective_iff.2 (fun _ _ => Quick.Run.L_inj) (Relator.LeftUnique.forall₂ (R := fun x d => (x, d) ∈ H) (fun _ _ _ a b => good.inj a b) a b)
  exact ⟨show indexText T _ = indexText T' _ by rw [indexText, indexText, k, z], z⟩
variable (s : τ <:+ H)
include s
theorem Names.early {x u y d} (a : Names H x u) (m : (y, d) ∈ τ) (k : unhex u ∈ spelled y) : Names τ x u := by
  obtain ⟨c, a, rfl⟩ := a
  rw [show unhex (hex c.bytes) = c from bytes_inj' (hex_inj (Classical.epsilon_spec (p := fun d : Dig => hex d.bytes = _) ⟨c, rfl⟩))] at k
  exact ⟨c, good.mem_of_seen s a (seen_place m (extra_mem (List.mem_append_right _ k))), rfl⟩
theorem Laid.early {g y d} (a : Laid T laid H g) (m : (y, d) ∈ τ) (k : marks (halfAt T g).frame ⊆ spelled y) : Laid T laid τ g := Names.early good s a m (k (.head _))
theorem First.early {part y d} (few : (filesAt src part).length ≤ 8 ∧ (reelsAt T part).length ≤ 25) (a : First src T H part) (m : (y, d) ∈ τ) (k : unhex (ending (hashedFirst T part)) ∈ spelled y) : First src T τ part := by
  obtain ⟨f, t, u, v, a⟩ := a
  replace a := a.early good s m k
  have ⟨_, z, _⟩ := a
  have inner {x c} (q : c ∈ f ++ t) (r : (x, c) ∈ H) : (x, c) ∈ τ := good.mem_of_seen s r (seen_place z (extra_mem (List.mem_append_right _ (List.mem_append_right _ (.tail _ (by
    rw [coded, if_pos ⟨_, rfl, by simp only [ne_eq, List.map_eq_nil_iff]; unfold rolesOf; split <;> decide⟩]; dsimp only
    rw [← code_inj (Classical.epsilon_spec (p := fun q : FirstForm => firstText .. = code q) ⟨_, rfl⟩), ← List.map_append, List.map_map, List.take_of_length_le (by have := u.length_eq; have := v.length_eq; simp; omega)]
    exact List.mem_map.2 ⟨c, q, Dig.ofBytes_bytes c⟩))))))
  have all {l ds} (sub : ds ⊆ f ++ t) (w : List.Forall₂ (fun x d => (x, d) ∈ H) l ds) : List.Forall₂ (fun x d => (x, d) ∈ τ) l ds :=
    List.forall₂_iff_get.2 ⟨w.length_eq, fun i p q => inner (sub (List.get_mem ..)) (w.get p q)⟩
  exact ⟨f, t, all (List.subset_append_left ..) u, all (List.subset_append_right ..) v, a⟩
omit good s in
theorem keyed_mem {x} (b : First src T' τ 2) (e : (indexNames T'.indexFrame).eraseDups = [x]) : ∃ y d, (y, d) ∈ τ ∧ unhex x ∈ spelled y := by
  obtain ⟨_, _, -, -, _, z, -⟩ := b
  refine ⟨_, _, z, List.mem_append_right _ ?_⟩
  rw [← code_inj (Classical.epsilon_spec (p := fun q : FirstForm => firstText .. = code q) ⟨_, rfl⟩)]
  revert e; show _ → _ ∈ unhex ((indexNames T'.indexFrame).headD []) :: _
  cases indexNames T'.indexFrame; exacts [nofun, fun e => by rw [List.eraseDups_cons] at e; cases (List.cons.inj e).1; exact .head _]
theorem Indexed.early (a : Indexed T H) (b : First src T' τ 2) (same : T'.indexFrame = T.indexFrame := by rfl) : Indexed T τ := by
  unfold Indexed at a ⊢; split_ifs at a ⊢; · exact a
  obtain ⟨x, e, _, a⟩ := a; obtain ⟨_, _, z, k⟩ := keyed_mem b (same ▸ e)
  exact ⟨x, e, _, a.early good s z k⟩
omit good s in
theorem parting {labels : List (Bytes × ℕ)} {bits : List Bool} {x y} (e : code labels ++ x = code bits ++ y) (ne : bits ≠ []) : ∃ q ∈ labels.head?, q.1.length ≤ 1 := by
  rcases bits with _ | ⟨b, bits⟩; · exact absurd rfl ne
  rcases labels with _ | ⟨⟨name, n⟩, l⟩ <;> simp only [code, List.flatMap_cons, List.append_assoc] at e
  · exact absurd (sevens_apart _ e).1 (by simp)
  · exact ⟨_, rfl, (sevens_apart _ (sevens_apart _ e).2).1.trans_le b.toNat_le⟩
theorem Deep.within (few : (dataOf T).length ≤ 32) (long : ∀ q ∈ T.index.labels.head?, 2 ≤ q.1.length) (a : Deep T H) (k : ∀ x, (indexNames T.indexFrame).eraseDups = [x] → ∃ y d, (y, d) ∈ τ ∧ unhex x ∈ spelled y) : Deep T τ := by
  unfold Deep at a ⊢; split_ifs at a ⊢; · exact a
  obtain ⟨x, e, data, u, a⟩ := a; obtain ⟨_, _, z, k⟩ := k x e
  replace a := a.early good s z k
  refine ⟨x, e, data, List.forall₂_iff_get.2 ⟨u.length_eq, fun i p q => ?_⟩, a⟩
  obtain ⟨_, z, -⟩ := a
  refine good.mem_of_seen s (u.get p q) (seen_place z (extra_mem (List.mem_append_right _ (List.mem_append_right _ (.tail _ ?_)))))
  rw [coded, if_neg, ← code_inj (Classical.epsilon_spec (p := fun q : IndexForm => indexText T _ = code q) ⟨_, rfl⟩), List.map_map, List.take_of_length_le (by have := u.length_eq; simp at this ⊢; omega)]
  · exact List.mem_map.2 ⟨_, List.get_mem .., Dig.ofBytes_bytes _⟩
  rintro ⟨q, e, ne⟩
  obtain ⟨x, m, le⟩ := parting (labels := T.index.labels) (bits := q.1.1) ((List.append_assoc ..).symm.trans (e.trans (List.append_assoc ..))) ne
  exact absurd (long x m) (by omega)
/-- What the final log knows of the index, it knew at the batch's first step, and at the sample under the index's frame. -/
theorem Deep.early (few : (dataOf T).length ≤ 32) (long : ∀ q ∈ T.index.labels.head?, 2 ≤ q.1.length) (a : Deep T H) : (First src T τ 2 → Deep T τ) ∧
    ∀ r d, r.length = 32 → (firstInput "sample3" (r ++ T.indexFrame), d) ∈ τ → Deep T τ := by
  refine ⟨fun b => a.within good s few long fun _ => keyed_mem b, fun r d l m => a.within good s few long fun x e => ⟨_, _, m, ?_⟩⟩
  have z := Classical.epsilon_spec (p := fun y => firstInput "sample3" (r ++ T.indexFrame) = firstInput "sample3" y) ⟨_, rfl⟩
  rw [spelled, leading, if_pos ⟨_, rfl⟩, ← first_same z, List.drop_left' l]
  revert e; cases indexNames T.indexFrame; exacts [nofun, fun e => by rw [List.eraseDups_cons] at e; cases (List.cons.inj e).1; exact .head _]
omit good s in
theorem marked {k : AnyFiles.Step} {a b r : Bytes} : (a.length = 128 → k = none → unhex (ending a) ∈ spelled (firstInput (label k) (a ++ r))) ∧ (r.length = 32 → marks b ⊆ spelled (firstInput (label k) (r ++ b)) ∧ marks b ⊆ spelled (tagged 7 (b ++ r))) ∧
    (a.length = 192 → r.length = 66 → (k ≠ none → unhex (ending a) ∈ spelled (firstInput (label k) (a ++ b ++ r))) ∧ marks b ⊆ spelled (firstInput (label k) (a ++ b ++ r))) := by
  have e' st := first_inj (Classical.epsilon_spec (p := fun q : AnyFiles.Step × Bytes => firstInput (label k) st = firstInput (label q.1) q.2) ⟨(k, st), rfl⟩)
  have e st := (e' st).2
  have mark {x f} (q) : marks f ⊆ spelled x := fun _ m => List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨f, q, m⟩))
  exact ⟨fun l n => by rw [spelled, leading, if_neg fun ⟨_, z⟩ => label_ne z.symm, ← e, ← (e' _).1, if_pos n, List.take_left' l]; exact .head _, fun l => ⟨mark (by rw [← e, List.drop_left' l]; exact .head _), mark (by simp [unH_tagged, l])⟩,
    fun l l' => ⟨fun n => by rw [spelled, ← e, ← (e' _).1, if_neg n, List.append_assoc a, List.take_left' l]; exact .tail _ (.head _), mark (by rw [← e, List.take_left' (by simp [l']; omega), List.drop_left' l]; exact .tail _ (.head _))⟩⟩
/-- What the final log knows of a step's texts, it knew at the step. -/
theorem Known.early (few : ∀ part < 3, (tapesAt T part).eraseDups.length ≤ 25) {k : AnyFiles.Step} {st d} (form : ∃ r : Bytes, match k with
    | none => st = T.describe ++ r ∧ ∀ g, ∃ c, Framed τ (halfAt T g).frame c | some (g, none) => r.length = 32 ∧ st = r ++ (halfAt T g).frame
    | some (g, some _) => r.length = 66 ∧ st = (halfAt T g).bound ++ (halfAt T g).frame ++ r) (m : (firstInput (label k) st, d) ∈ τ) (a : Known src T laid k H) : Known src T laid k τ := by
  obtain ⟨r, form⟩ := form; have l := a.1
  simp only [List.range, List.range.loop, List.map_cons, hashedFirst, List.cons.injEq] at l
  refine ⟨a.1, ?_⟩
  rcases k with _ | ⟨g, _ | z⟩
  · have f := a.2.1.early good s (sizes (few _ (by decide))) m (form.1 ▸ (marked (b := [])).1 l.2.2.1 rfl)
    exact ⟨f, fun g => let ⟨_, _, lr, z⟩ := form.2 g; (a.2.2.1 g).early good s z ((marked (k := none) (a := [])).2.1 lr).2, a.2.2.2.early good s f⟩
  · exact a.2.early good s m (form.2 ▸ ((marked (a := [])).2.1 form.1).1)
  · have b := form.2 ▸ (marked (k := some (g, some z))).2.2 (show (halfAt T g).bound.length = 192 by cases g; exacts [l.1, l.2.1]) form.1
    exact ⟨a.2.1.early good s (sizes (few _ (by cases g <;> decide))) m (by cases g <;> exact b.1 nofun), a.2.2.early good s m b.2⟩
omit good s
/-- Among the queries, this text has the digest that the digits spell. -/
def Spells (log : QueryLog) (digits x : Bytes) : Prop := ∃ digest : Bytes, (digest.length = 32 ∧ digits = hex digest) ∧ preimage log (number digest) = some x
/-- The queries show this frame under the commitment, and this text behind its last digits. -/
def Beneath (frame x : Bytes) (c : Commitment) (log : QueryLog) : Prop := (∃ root : Bytes, root.length = 32 ∧ preimage log (Nat.ofBits c) = some (tagged 7 (frame ++ root))) ∧ Spells log (ending frame) x
/-- The same for the reading of the layout; the safeguard's frame also names this text, if any, and the weights' frame that one. -/
def Under (T : Papers) (laid : Setup) (text : Option String) (guard : Bool) (c : Commitment) (log : QueryLog) (model : Option String := none) : Prop := let frame := (halfAt T guard).frame
  Beneath frame (reading T laid guard) c log ∧ (guard → (text.isSome ↔ ", states ".toUTF8.toList <:+: frame) ∧ ∀ x ∈ text, Spells log (statedIn frame) (tagged 9 x.toUTF8.toList)) ∧
    ∀ x ∈ model, Spells log (statedIn frame) (tagged 9 x.toUTF8.toList)
theorem Under.plain {g c log} (a : Under T laid text g c log model) : Under T laid text g c log := ⟨a.1, a.2.1, nofun⟩
theorem number_bytes (L : Log) (d : Dig) : preAt L (number d.bytes) = HashCore.Game.pre d L := by
  rw [show number d.bytes = digestAt d.bytes 0 by rw [digestAt, List.drop_zero, List.take_of_length_le d.length_bytes.le], digestAt_eq, preAt_toNat, ← List.append_nil d.bytes, ← List.nil_append (_ ++ _), HashCore.Game.digAt_eq [] _ _ (n := 0) rfl]
theorem beneath {gate frame c log} (t : Told spelled gate frame c log) : ∃ h H, (Logged h H (Compiler.asks h gate) ∧ gate.evaluate h = true) ∧
    (∀ x, Names H x (ending frame) → Beneath frame x c log) ∧ ∀ x, Names H x (statedIn frame) → Spells log (statedIn frame) x := by
  obtain ⟨h, L, H, good, s, e, logged, yes, root, l, m⟩ := t
  have one {x u} (a : Names H x u) (q : unhex u ∈ spelled (tagged 7 (frame ++ root))) : Spells log u x := by
    obtain ⟨d, z, rfl⟩ := a.early good s m q; exact ⟨_, ⟨d.length_bytes, rfl⟩, by rw [e, number_bytes, (good.mono s).pre z]⟩
  exact ⟨h, H, ⟨logged, yes⟩, fun _ a => ⟨⟨root, l, by rw [e, ofBits_digest, preAt_toNat, (good.mono s).pre m]⟩, one a (by simp [spelled, marks, unH_tagged, l])⟩, fun _ a => one a (by simp [spelled, unH_tagged, l])⟩
theorem under' {g c log gate} (t : Told spelled gate (halfAt T g).frame c log) (opens : ∀ {h H}, Logged h H (Compiler.asks h gate) → gate.evaluate h = true → (∀ k, Known src T laid k H) ∧ (text.isSome ↔ ", states ".toUTF8.toList <:+: T.guard.frame) ∧
    (∀ x ∈ text, Names H (tagged 9 x.toUTF8.toList) (statedIn T.guard.frame)) ∧ ∀ x ∈ model, Names H (tagged 9 x.toUTF8.toList) (statedIn (Says.modelFrame T laid))) : Under T laid text g c log (bif g then none else model) := by
  obtain ⟨_, _, y, a, b⟩ := beneath t; have k := opens y.1 y.2
  exact ⟨a _ (k.1 (some (g, none))).2, by rintro rfl; exact ⟨k.2.1, fun x q => b _ (k.2.2.1 x q)⟩, by cases g; exacts [fun x q => b _ (k.2.2.2 x q), nofun]⟩
theorem under {g c log} (t : Told spelled (tie src T laid text whole model) (halfAt T g).frame c log) : Under T laid text g c log (bif g then none else model) := under' t opens
theorem Spells.one {log u x y} : Spells log u x → Spells log u y → x = y := fun ⟨_, p, q⟩ ⟨_, p', q'⟩ => Option.some.inj (q.symm.trans (hex_inj (p.2.symm.trans p'.2) ▸ q'))
theorem Beneath.one {f f' x y c log} : Beneath f x c log → Beneath f' y c log → f = f' ∧ x = y := fun ⟨⟨_, l, a⟩, u⟩ ⟨⟨_, l', b⟩, v⟩ =>
  have e := (List.append_inj' (tagged_inj (by omega) (Option.some.inj (a.symm.trans b))) (l.trans l'.symm)).1; ⟨e, u.one (e ▸ v)⟩
theorem toList_eq (a : ByteArray) : a.toList = L a := by
  have k i r : ByteArray.toList.loop a i r = r.reverse ++ (L a).drop i := by
    fun_induction ByteArray.toList.loop a i r with
    | case1 i r lt ih => rw [← Quick.Run.L_length] at lt; rw [ih, List.drop_eq_getElem_cons lt, Quick.Run.get!_eq, List.getD_eq_getElem _ _ lt]; simp
    | case2 i r ge => rw [List.drop_of_length_le (by rw [Quick.Run.L_length]; omega), List.append_nil]
  exact k 0 []
theorem Under.one {text' g c log model'} (a : Under T laid text g c log model) (b : Under T' laid' text' g c log model') : (halfAt T g).frame = (halfAt T' g).frame ∧ reading T laid g = reading T' laid' g ∧ (g → text = text') := by
  obtain ⟨a, v, -⟩ := a; obtain ⟨b, v', -⟩ := b; have e := (a.one b).1
  refine ⟨e, (a.one b).2, fun k => ?_⟩
  have z := (v k).1.trans (e ▸ (v' k).1.symm)
  cases text <;> cases text' <;> simp only [Option.isSome, Bool.false_eq_true, iff_true, true_iff] at z ⊢
  have := tagged_inj (by omega) (((v k).2 _ rfl).one (e ▸ (v' k).2 _ rfl))
  rw [toList_eq, toList_eq] at this
  exact congrArg some (String.toByteArray_inj.1 (Quick.Run.L_inj this))
theorem Under.weighs {text' g c log model'} (a : Under T laid text g c log model) (b : Under T' laid' text' g c log model') : ∀ x ∈ model, ∀ y ∈ model', x = y := fun x p y q => by
  have := tagged_inj (by omega) ((a.2.2 x p).one (by rw [(a.1.one b.1).1]; exact b.2.2 y q))
  rw [toList_eq, toList_eq] at this
  exact String.toByteArray_inj.1 (Quick.Run.L_inj this)
/-- Under one digest in the batch's program, the whole texts have one hash value. -/
theorem stated {h text' whole' model' ix'} (a : (tie src T laid text whole model ix).evaluate h = true) (b : (tie src' T' laid' text' whole' model' ix').evaluate h = true) (e : T.states = T'.states) :
    let value (x : String) := (Compiler.hash (tagged 9 x.toUTF8.toList)).evaluate h; whole.map value = whole'.map value := by
  simp only [tie, evaluate_bind, evaluate_pure, evaluate_mapM, decide_eq_true_eq, evaluate_hash'] at a b ⊢
  have k := a.1.2.1.symm.trans (e.trans b.1.2.1); have l := congrArg List.length k
  cases whole <;> cases whole' <;> simp [hex_length] at k l ⊢
  exact hex_inj k
end
end KL.Bridge.Tie
