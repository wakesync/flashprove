-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/SaysSpelled.lean: a table of steps on tokens finds an expression in the tokens' bytes (functions/ends/spelled.py). -/
import Mathlib
import Language.SafeguardMeaning
import Language.RegexFacts
namespace KL.Says
open StatementLanguage Regex
/-- A state of an automaton on symbols, beside the last symbol's kind and what the search has begun. -/
abbrev Place := ℕ × Neighbour × List Regex
variable (e : Regex) (A : ℕ → ℕ → ℕ) (Z : ℕ → Bool) (top : ℕ)
def endsAt (x : Place) (a : Neighbour) : Bool := (e :: x.2.2).any (nullable x.2.1 a)
def after (x : Place) (s : ℕ) : Place := (A x.1 s, .of (some s), ((e :: x.2.2).flatMap (derivatives x.2.1 s)).eraseDups)
/-- The state after these symbols; none once a match is found. -/
def walked : ℕ → List ℕ → Option ℕ | q, [] => some q | q, s :: l => if 64 ≤ A q s then none else walked (A q s) l
def closed (R : List Place) : Bool := decide <| (0, .edge, []) ∈ R ∧ ∀ x ∈ R, Z x.1 = endsAt e x .edge ∧ ∀ s ≤ top,
  if 64 ≤ A x.1 s then endsAt e x (.of (some s)) ∨ [.edge, .control, .word, .other].all (endsAt e (after e A x s)) else endsAt e x (.of (some s)) = false ∧ after e A x s ∈ R
/-- Untrusted: all places that can be reached. -/
partial def reached (R : List Place) : List Place → List Place
  | [] => R | x :: l => if x ∈ R ∨ 4096 < R.length then reached R l else reached (x :: R) (((List.range (top + 1)).filterMap fun s => if 64 ≤ A x.1 s then none else some (after e A x s)).eraseDups ++ l)
/-- A token steps as its symbols do. -/
def Spells (states : List ℕ) (step : ℕ → ℕ) (l : List ℕ) : Bool :=
  (∀ s ∈ l, s ≤ top) ∧ ∀ q ∈ states, ((walked A q l).elim (64 ≤ step q % 128) fun x => step q % 128 = x ∧ x < 64 ∧ Z x = decide (128 ≤ step q) : Bool)
variable {e A Z top} {R : List Place}
theorem search_walked (h : closed e A Z top R) : ∀ w, ∀ x ∈ R, (∀ s ∈ w, s ≤ top) → (e.search x.2.1 x.2.2 w = (walked A x.1 w).elim true Z ∧ ∀ q ∈ walked A x.1 w, q ∈ R.map (·.1)) := by
  have k := (of_decide_eq_true h).2
  intro w; induction w with intro x m few
  | nil => exact ⟨(k _ m).1.symm, fun _ y => Option.some.inj y ▸ List.mem_map_of_mem m⟩
  | cons s w ih =>
    have y := (k _ m).2 s (few s (.head _)); rw [search, ← endsAt, walked]; split_ifs at y ⊢; swap
    · rw [y.1]; exact ih _ y.2 fun s m => few s (.tail _ m)
    refine ⟨Bool.or_eq_true_iff.2 (y.imp_right fun y => ?_), nofun⟩
    have : ∀ a, endsAt e (after e A x s) a := fun a => List.all_eq_true.1 y a (by cases a <;> simp)
    cases w; exacts [this _, Bool.or_eq_true_iff.2 (.inl (this _))]
theorem walked_append : ∀ u w q, walked A q (u ++ w) = (walked A q u).bind (walked A · w)
  | [], _, _ => rfl | s :: u, w, q => by simp only [List.cons_append, walked]; split; exacts [rfl, walked_append u w _]
theorem table_finds (h : closed e A Z top R) {table : ℕ → ℕ → ℕ} {symbols n t u} (l : List ℕ) (first : Spells A Z top [0] (table · t) u) (k : ∀ t ∈ l, Spells A Z top (R.map (·.1)).dedup (table · t) (symbols t)) :
    (Language.tokenTable n 64).accepts table (t :: l) = e.occursIn (u ++ l.flatMap symbols) := by
  have z := (of_decide_eq_true h).1; simp only [Spells, decide_eq_true_eq, List.mem_dedup, List.forall_mem_singleton] at k first
  rw [occursIn, (search_walked h _ _ z (List.forall_mem_append.2 ⟨first.1, fun s m => let ⟨t, a, b⟩ := List.mem_flatMap.1 m; (k t a).1 s b⟩)).1, Language.accepts]
  suffices s : ∀ x ∈ R, ((walked A x.1 u).elim (64 ≤ table x.1 t % 128) fun y => table x.1 t % 128 = y ∧ y < 64 ∧ Z y = decide (128 ≤ table x.1 t) : Bool) → ((List.range (t :: l).length).any fun j =>
    let v := table (((t :: l).take j).foldl (table · · % 64) x.1) ((t :: l).getD j 0); 64 ≤ v % (2 * 64) ∨ j + 1 = (t :: l).length ∧ 2 * 64 ≤ v) = (walked A x.1 (u ++ l.flatMap symbols)).elim true Z from s _ z first.2
  replace first := first.1; induction l generalizing t u <;> intro x m b <;> have c := (search_walked h _ _ m first).2 <;> rw [List.length_cons, List.range_succ_eq_map, List.any_cons, List.any_map, walked_append] <;>
    cases g : walked A _ u <;> rw [g] at b c <;> replace b := of_decide_eq_true b
  · simp [b]
  · simp [walked, b, b.2.1.not_ge]
  · simp [b]
  · rename_i v l ih _; obtain ⟨y, m', rfl⟩ := List.mem_map.1 (c _ rfl)
    rw [Option.bind_some, List.flatMap_cons, ← ih (fun t m => k t (.tail _ m)) (k v (.head _)).1 y m' ((k v (.head _)).2 _ (c _ rfl))]
    simp [Function.comp_def, b.1, b.2.1.not_ge, show table x.1 t % 64 = y.1 by omega]
theorem accepts_congr {f g n} {l : List ℕ} (h : ∀ t ∈ l, ∀ q < 64, f q t = g q t) : (Language.tokenTable n 64).accepts f l = (Language.tokenTable n 64).accepts g l := by
  have (u : List ℕ) (k : u ⊆ l) (q) (z : q < 64) : u.foldl (f · · % 64) q = u.foldl (g · · % 64) q ∧ u.foldl (g · · % 64) q < 64 := by
    induction u generalizing q with | nil => exact ⟨rfl, z⟩ | cons t u ih => rw [List.foldl, List.foldl, h t (k (.head _)) q z]; exact ih (List.subset_of_cons_subset k) _ (Nat.mod_lt _ (by omega))
  simp only [Language.accepts]; refine Bool.eq_iff_iff.2 (List.any_eq_true.trans ((exists_congr fun j => and_congr_right fun m => ?_).trans List.any_eq_true.symm))
  have k := this _ (List.take_subset j l) 0 (by omega); rw [k.1, h _ (by rw [List.getD_eq_getElem _ _ (List.mem_range.1 m)]; exact List.getElem_mem _) _ k.2]
def letters := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList
def unbase (s : String) : List UInt8 := let l := (s.toList.filter (· ≠ '=')).map letters.idxOf; let n := l.foldl (64 * · + ·) 0
  (List.range (6 * l.length / 8)).map fun i => (n / 2 ^ (6 * l.length - 8 * (i + 1))).toUInt8
/-- **The tokens' bytes**: a line has them in base 64, and the token's number. Control tokens have no line. -/
def bytesOf (file : String) (n : ℕ) : Array (Option (List UInt8)) := (file.splitOn "\n").foldl (fun a x => match x.splitOn " " with | [s, t] => a.setIfInBounds t.toNat! (unbase s) | _ => a) (.replicate n none)
/-- The one file of these bytes. -/
def written (a : Array (Option (List UInt8))) : String := a.zipIdx.foldl (init := "") fun s x => x.1.elim s fun l => let k := (8 * l.length + 5) / 6; let n := l.foldl (256 * · + ·.toNat) 0 * 2 ^ (6 * k - 8 * l.length)
  s ++ .ofList ((List.range k).map (fun i => letters.getD (n / 64 ^ (k - 1 - i) % 64) '=') ++ .replicate ((4 - k % 4) % 4) '=') ++ s!" {x.2}\n"
def symbolsOf (bytes : ℕ → Option (List UInt8)) (joined : Bool) (t : ℕ) : List ℕ := ((bytes t).elim [256] (·.map (·.toNat))).filter (!joined || · != 256)
def classes : Regex → List (List (ℕ × ℕ)) | .symbols l => [l] | .sequence a b | .choice a b => classes a ++ classes b | .repeated a _ _ => classes a | _ => []
/-- Untrusted: for each symbol a token of that symbol alone, or of one that the expression reads alike. -/
def singles (e : Regex) (symbols : ℕ → List ℕ) (n : ℕ) : Array ℕ := let one := (List.range n).foldl (fun a t => if let [s] := symbols t then a.setIfInBounds s (some t) else a) (Array.replicate 257 none)
  let kind (s : ℕ) := (Neighbour.of (some s), (classes e).map (·.any fun r => r.1 ≤ s ∧ s ≤ r.2))
  .ofFn fun s : Fin 257 => (one[s.1]! <|> (List.range 257).findSome? fun u => if kind u = kind s then one[u]! else none).getD 0
/-- The table finds the expression. Untrusted: the automaton on symbols, from the tokens of one symbol. -/
def spells (e : Regex) (table : ℕ → ℕ → ℕ) (symbols : ℕ → List ℕ) (top n : ℕ) (start : Option ℕ) : Bool :=
  let one := singles e symbols n; let B := Array.ofFn fun i : Fin (64 * 257) => table (i / 257) one[i.1 % 257]! % 128
  let A q s := B.getD (257 * q + s) 0; let R := reached e A top [] [(0, .edge, [])]; let states := (R.map (·.1)).dedup; let last := ((R.filter (endsAt e · .edge)).map (·.1)).dedup
  closed e A last.contains top R && ((List.range n).all (fun t => Spells A last.contains top states (table · t) (symbols t)) && start.all fun t => Spells A last.contains top [0] (table · t) [])
theorem spelled_bit {P S} [ScoreArithmetic S] {m : Meaning P S} {N : SafeguardNumbers P S} {table joined n start p q prompt output piece i j} (h : spells e table (symbolsOf N.bytes joined) top n start) (same : ∀ t < n, ∀ q < 64, N.tables p q t = table q t)
    (few : ∀ t ∈ prompt ++ output, t < n) (some : prompt ≠ [] ∧ output ≠ []) (first : N.skipsStartToken = start.isSome ∧ ∀ s ∈ start, prompt.head? = .some s) (side) :
    Detector.bit m N q prompt output piece i (.pattern (.regex e joined) side) = Detector.bit m N q prompt output piece j (.pattern (.tokenTable p 64) side) := by
  simp only [spells, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.forall_mem_append] at h few
  have r (l : List ℕ) (f) : (Language.regex e joined).accepts f (N.symbols l) = e.occursIn (l.flatMap (symbolsOf N.bytes joined)) := by
    rw [Language.accepts]; congr 1; unfold SafeguardNumbers.symbols symbolsOf; cases joined <;> simp [List.filter_flatMap] <;> congr <;> funext t <;> cases N.bytes t <;> simp
  have k {t l u} (z : ∀ v ∈ t :: l, v < n) a := (accepts_congr (n := p) fun t m => same t (z t m)).trans (table_finds h.1 (u := u) l a fun t m => h.2.1 t (z t (.tail _ m)))
  have w (l) (o : l ≠ []) (z : ∀ v ∈ l, v < n) (f) : (Language.regex e joined).accepts f (N.symbols l) = (Language.tokenTable p 64).accepts (N.tables p) l := by
    obtain ⟨t, l, rfl⟩ := List.exists_cons_of_ne_nil o; have := of_decide_eq_true (h.2.1 t (z t (.head _)))
    exact (r _ f).trans (k z (decide_eq_true ⟨this.1, List.forall_mem_singleton.2 (this.2 _ (List.mem_dedup.2 (List.mem_map_of_mem (of_decide_eq_true h.1).1)))⟩)).symm
  cases side; swap; exact w _ some.2 few.2 table
  simp only [Detector.bit, first.1]; cases start; exact w _ some.1 few.1 _
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.1 (first.2 _ rfl); exact (r l _).trans (k few.1 h.2.2).symm
end KL.Says
