-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/Reading.lean: the client's rule on replies and on groups of them, without its running alarm. -/
import KL.Hash
import Face.Noise
namespace KL.Reading

structure Request where
  prompt : List Nat
  reply : List Nat
  seed : Nat
  temperature : Nat
  limit : Option Nat
  ending : String
  cut : Bool
  /-- The edge of the bars, in tokens, if the request or its program is past it. -/
  beyond : Option Nat
  pending : Bool
  probe : Bool
  score : Option (Nat × Nat × Nat)
/-- It is proved, and too long for the bars. -/
def Request.unlisted (r : Request) : Bool := r.score.isSome ∧ r.beyond.isSome

/-- a is the score's class, or 0 without a proof. The kinds are greedy (0), drawn at temperature 1 (1) and other (2). -/
structure Row where
  r : Request
  (number kind n a far : Nat)
  (exact unbounded cut ended doubted empty : Bool)

def price (n a : Nat) : Nat := min (704 * n) ((n + 128) * 2 ^ (a - 1))

def row (r : Request) (number : Nat) : Row :=
  let n := r.reply.length
  let (g, far, e) := r.score.getD (0, 0, 0)
  let ended := r.ending == "finished"
  let near := e == 1 || g == 0
  let a := ([1, 2, 3, 4, 5].find? fun a => g ≤ 4 * price n a).getD 6
  let cut := r.cut || r.ending == "closed" || !ended && r.limit.all (n < ·)
  let empty := ended && n == 1
  let proved := r.score.isSome && r.ending != "" && n > 0 && (!empty || a == 1 && near)
  { r, number, n, far, empty, kind := if r.temperature == 0 then 0 else if r.temperature == 256 then 1 else 2
    a := if proved then a else 0, exact := proved && g == 0, unbounded := g == 4 * 704 * n
    cut := cut && n > 0, ended := ended && !cut, doubted := ended && !cut && !near }

def noBars (edge : Nat) : String := let three (n : Nat) := (toString (1000 + n % 1000)).drop 1
  s!"no verdict: the rule has no bars past {if edge < 1000 then toString edge else if edge < 10 ^ 6 then s!"{edge / 1000},{three edge}" else s!"{edge / 10 ^ 6},{three (edge / 1000)},{three edge}"} tokens"
/-- The words on one reply, and whether it passes. -/
def reply (r : Request) : String × Bool :=
  let x := row r 0
  if x.exact then (if x.cut then "exact, but it is cut short, or a token has no text" else "exact", !x.cut)
  else if r.unlisted then (noBars (r.beyond.getD 0), false)
  else if x.empty then (if x.a = 0 then "not judged: empty, and not the model's near choice, so it counts as no reply" else "not judged: empty", false)
  else if x.a = 0 then (if x.n > 0 ∧ r.ending = "" then "not judged: no honest reply ends so" else "not judged: not proved", false)
  else if x.kind = 2 then ("not judged: another temperature", false)
  else if x.cut then ("not passed, which accuses nobody: it is cut short, or a token has no text", false)
  else if x.unbounded then ("not passed, which accuses nobody: its score is over the limit", false)
  else if x.n < 64 ∧ (r.prompt.length > 1024 ∨ x.doubted ∨ (x.n + 128) * 2 ^ (x.a - 1) > 24 * x.n) then ("too short to tell", false)
  else (if x.doubted then "consistent, ending not confirmed" else "consistent", !x.doubted)

def sum (rows : List Row) (f : Row → Nat) : Nat := (rows.map f).sum
def opened (rows : List Row) : Nat := rows.countP (·.a = 6)
def openWords (rows : List Row) : Nat := sum (rows.filter (·.a = 6)) (·.n)
def fewOpen (rows : List Row) : Bool := 1000 * openWords rows ≤ 50 * sum rows (·.n)
def doubtful (rows : List Row) : Bool :=
  let ended := rows.filter fun x => x.ended ∧ x.kind ≠ 2
  ended.countP (·.doubted) > 3 + 24 * ended.length / 1000

structure Sums where
  (n opened : Nat)
  (read above good : Bool)

/-- The line is 7.75. -/
def sums (rows : List Row) : Sums :=
  let (n, words) := (rows.length, sum rows (·.n))
  let read : Bool := n ≥ 30 ∧ words ≥ 64 * n
  let longer : Bool := words > 1024 * n
  let above : Bool := 4 * sum rows (fun x => price x.n x.a) > 31 * (words + 128 * n) ∨ openWords rows > 1024 + 4 * words / 1000 ∨
    !longer ∧ 100 * rows.countP (·.far > 0) > 80 * n ∨ opened rows > 1 + 64 * n / 1000 ∨ doubtful rows
  let means := sum rows fun x => let d := x.n + min x.n 128; min ((price x.n x.a * 4096 + d - 1) / d) (32 * 4096)
  ⟨n, opened rows, read, read && above, read && !longer && fewOpen rows && means ≤ 31 * 1024 * n⟩

inductive Word | passed | above | few | incomplete deriving DecidableEq

/-- One reply a prompt, by lot. -/
def picks (all : List Row) (salt : String) : List Nat :=
  let lot (x : Row) := let name := toString x.number; (Quick.Run.L (Hash.blake false s!"pick\n{salt}\nrequest-{"".pushn '0' (8 - name.length)}{name}\t".toUTF8)).map (·.toNat)
  let lots := (all.filter (·.kind ≠ 2)).map fun x => (x, lot x)
  (lots.filter fun (x, k) => lots.all fun (y, l) => y.r.prompt ≠ x.r.prompt ∨ k ≤ l).map (·.1.number)

/-- The word by the line alone, whether one of its bars is passed, and its sums. -/
def line (all : List Row) (salt : String) : Word × Bool × List Sums :=
  let picks := picks all salt; let rows := all.filter (!·.r.pending); let proved := all.filter (·.a > 0)
  let kinds := [0, 1].map fun k => sums (proved.filter fun x => x.kind = k ∧ x.number ∈ picks)
  let beside := proved.filter fun x => x.number ∉ picks ∨ !(kinds[x.kind]?.any (·.read))
  let once (of : List Row) := ((of.filter (·.kind = 0)).map (·.r.prompt)).eraseDups.length + of.countP (·.kind = 1)
  let flagged : Bool := kinds.any (·.above) ∨ opened beside > 1 + 64 * beside.length / 1000 ∨ doubtful beside ∨ doubtful proved ∨
    once (rows.filter (·.cut)) > 1 + once rows / 1000
  let good := kinds.all (fun k => k.n < 30 ∨ k.good) ∧ kinds.any (·.read) ∧ fewOpen proved
  (if proved.length < rows.length then .incomplete else if flagged then .above else if good then .passed else .few, flagged, kinds)

/-- One number a prompt. -/
def mean (rows : List Row) (f : Row → Int) : List Int :=
  (rows.map (·.r.prompt)).eraseDups.map fun ask => let own := rows.filter (·.r.prompt = ask); (own.map f).sum / own.length

def openPrompts (rows : List Row) : Int := (mean rows fun x => if x.a = 6 then 1024 else 0).sum / 1024

/-- The replies to the last 100 prompts, if there are more. -/
def newest (rows : List Row) : List Row :=
  match (rows.reverse.map (·.r.prompt)).eraseDups[100]? with
  | some ask => (rows.reverse.takeWhile (·.r.prompt ≠ ask)).reverse
  | none => []

/-- The noise at a reply's tokens, less its mean, in 2^-16 nats. -/
def lift (r : Request) : Int :=
  ((r.reply.zipIdx (r.prompt.length - 1)).map fun (v, t) => (FlashProve.plainNoise 16 (FlashProve.keyAt 256 r.seed) t v : Nat) - (264958 : Int)).sum

/-- Whether the replies are dear or often open, and the noise at their tokens is no higher than chance makes it. -/
def untied (rows : List Row) (least : Nat) : Bool :=
  let prices := ((mean rows fun x => price x.n x.a).zip (mean rows (·.n))).mergeSort fun x y => x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2
  let (n, words) : Nat × Int := (prices.length, (prices.map (·.2)).sum)
  let dear (n : Nat) : Bool := ((prices.take n).map fun (price, words) => 2 * price - 31 * (words + 128)).sum > (0 : Int)
  n ≥ 30 && words ≥ least * n && (dear n && dear (n - 3) || openPrompts rows > 8 + 64 * n / 1000) &&
    let d := (mean rows fun x => min (lift x.r) (x.n * 2 ^ 16)).sum
    d < 0 ∨ 5 * d * d < 74 * words * 2 ^ 32

/-- Whether proved replies lie far past the line: two thirds are open, or they ignore their seeds. -/
def farOnce (rows : List Row) (read : List Nat) (newestOnly again : Bool) : Bool :=
  let all := rows.map fun x => if x.unbounded ∧ (again ∨ x.kind = 2) then { x with a := 6 } else x
  let many (rows : List Row) : Bool := let n : Int := (mean rows fun _ => 0).length; openPrompts rows > max (2 * n / 3) (10 + n / 3)
  let drawn := all.filter (·.kind = 1)
  let drawn := if newestOnly ∨ (if again then sum drawn (·.n) ≥ 64 * drawn.length else 1 ∈ read) then drawn else []
  let parts (kinds : List Nat) := [all, all.filter fun x => x.n ≥ 64 ∧ !again].flatMap fun its => its :: kinds.map fun k => its.filter (·.kind = k)
  !newestOnly && (many (all.filter (·.kind ∉ read)) || (parts [0, 1, 2]).any many || untied drawn 0) ||
    untied (newest drawn) (if newestOnly then 0 else 64) || (parts [0, 1]).any (many <| newest ·)

def far (rows : List Row) (read : List Nat) (newestOnly : Bool) : Bool :=
  let rest := rows.filter fun x => x.n > 1 ∨ !x.ended
  farOnce rows read newestOnly false || rest.length < rows.length && farOnce rest [] newestOnly true

/-- A seed that served before proves nothing. -/
def fresh : List Row → List Nat → List Row
  | [], _ => []
  | x :: rest, seen =>
    if x.kind = 0 ∨ x.a = 0 then x :: fresh rest seen
    else { x with a := if x.r.seed ∈ seen then 0 else x.a } :: fresh rest (x.r.seed :: seen)

/-- The word, and whether an alarm rings, also among the proved replies alone. Each further step has fewer rows. -/
def pooled (salt : String) (lineAlarm : Bool) : Nat → List Row → Word × Bool
  | 0, _ => (.few, false)
  | steps + 1, rows =>
    let rows := fresh rows []
    let l := line rows salt; let word := l.1; let flagged := l.2.1; let kinds := l.2.2; let proved := rows.filter (·.a > 0)
    let read := [0, 1].filter fun k => kinds[k]?.any (·.read)
    let rings := flagged && (lineAlarm || far proved read false)
    let rest := (rows.filter (!·.empty)).map ({ · with cut := false })
    if word = .incomplete then (word, rings || (pooled salt lineAlarm steps proved).2)
    else if word ≠ .passed then (word, rings)
    else if rows.length > 100 ∧ far proved read true ∨ kinds.any (fun k => k.read ∧ k.opened > 1 + k.n / 100) then (.above, false)
    else if rest.length = rows.length then (word, false)
    else
      let enough := ((line rest salt).2.2.zip kinds).all fun (fewer, k) => !k.read ∨ fewer.n ≥ 30
      (if enough ∧ (pooled salt lineAlarm steps rest).1 = .passed then .passed else .few, false)

def rowsOf (requests : List Request) : List Row := ((requests.zipIdx 1).map fun (r, i) => row r i).filter fun x => !x.r.probe ∨ x.r.score.isNone
/-- The words on all of a client's replies, and whether they pass. -/
def group (requests : List Request) (salt : String) (lineAlarm : Bool) : String × Bool :=
  let rows := rowsOf requests
  match pooled salt lineAlarm (rows.length + 1) rows, rows.any (·.r.pending) with
  | (.incomplete, rings), _ => ("incomplete: a reply or a proof is missing" ++ if rings then ", and an ALARM" else "", false)
  | (.above, true), _ => ("ALARM", false)
  | _, true => ("pending: replies or proofs are still due", false)
  | (.above, _), _ => ("not passed, and no alarm", false)
  | (.few, _), _ => ("no verdict: too few, too short or too far one by one", false)
  | (.passed, _), _ => ("passed", true)

/-! ## What a pass means -/
def Row.g (x : Row) : Nat := (x.r.score.getD (0, 0, 0)).1
/-- A row that counts has a score, within its price unless it is open. -/
def Row.Priced (x : Row) : Prop := x.n = x.r.reply.length ∧ (0 < x.a → x.r.score.isSome ∧ 0 < x.n ∧ (x.a ≠ 6 → x.g ≤ 4 * price x.n x.a))
theorem row_priced (r k) : (row r k).Priced := by
  refine ⟨rfl, fun h => ?_⟩
  simp only [row, Row.g] at h ⊢; generalize r.score.getD (0, 0, 0) = s at h ⊢
  split at h <;> rename_i p; swap; · omega
  rw [if_pos p]; simp only [Bool.and_eq_true, decide_eq_true_eq] at p
  refine ⟨p.1.1.1, p.1.2, fun a => ?_⟩
  cases e : List.find? _ [1, 2, 3, 4, 5] <;> rw [e] at a; · exact absurd rfl a
  simpa using List.find?_some e
/-- **A reply passes** only with a score, which is 0, or says something and for a short reply is at most 96 units a token. -/
theorem reply_passes {r} (h : (reply r).2) : ∃ g k e, r.score = some (g, k, e) ∧ let n := r.reply.length; 0 < n ∧ (g = 0 ∨ g ≠ 2816 * n ∧ (64 ≤ n ∨ g ≤ 96 * n)) := by
  have p := row_priced r 0; unfold reply at h; dsimp only at h
  have score (a : 0 < (row r 0).a) : ∃ g k e, r.score = some (g, k, e) := let ⟨⟨_, _, _⟩, e⟩ := Option.isSome_iff_exists.1 (p.2 a).1; ⟨_, _, _, e⟩
  by_cases a : (row r 0).exact
  · simp only [row, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at a
    obtain ⟨⟨g, k, e⟩, s⟩ := Option.isSome_iff_exists.1 a.1.1.1.1; exact ⟨g, k, e, s, a.1.1.2, .inl (by simpa [s] using a.2)⟩
  rw [if_neg a] at h; split at h; cases h
  split at h; cases h
  split at h; cases h
  split at h; cases h
  split at h; cases h
  split at h; cases h
  split at h; cases h
  rename_i z _ _ u short
  obtain ⟨g, k, e, s⟩ := score (by omega); have q := p.2 (by omega)
  refine ⟨g, k, e, s, q.2.1, .inr ⟨fun z => u (by simp [row, s, z]), ?_⟩⟩
  have y : (row r 0).g = g := by simp [Row.g, row, s]
  have n : (row r 0).n = r.reply.length := rfl
  rw [y, n] at q; rw [n] at short; unfold price at q; generalize (row r 0).a = c at *
  refine or_iff_not_imp_left.2 fun few => ?_
  have : (r.reply.length + 128) * 2 ^ (c - 1) ≤ 24 * r.reply.length := not_lt.1 fun k => short ⟨by omega, .inr (.inr k)⟩
  have := q.2.2 (by rintro rfl; omega); omega
theorem fresh_priced : ∀ {l seen}, (∀ x ∈ l, Row.Priced x) → ∀ x ∈ fresh l seen, x.Priced
  | [], _, _ => nofun
  | x :: l, seen, h => by
    have ⟨a, b⟩ := List.forall_mem_cons.1 h
    unfold fresh; split <;> refine List.forall_mem_cons.2 ⟨?_, fresh_priced b⟩; exact a
    split; exacts [⟨a.1, nofun⟩, a]
theorem fresh_asked : ∀ l seen, (fresh l seen).map (·.r) = l.map (·.r)
  | [], _ => rfl
  | x :: l, seen => by unfold fresh; split <;> simp [fresh_asked l]
theorem pooled_line {salt alarm n rows b} (h : pooled salt alarm (n + 1) rows = (.passed, b)) : (line (fresh rows []) salt).1 = .passed := by
  unfold pooled at h; dsimp only at h; split_ifs at h with a c <;> first | exact not_not.1 c | (rw [a] at h; cases h) | exact absurd (congrArg Prod.fst h) c
/-- **A group passes** only if all its replies but for probes have scores under seeds of their own, at most a twentieth of the tokens lie in open replies, and for greedy or for drawn replies
the lot picks 30 or more, of 64 tokens in the mean, few of them open, and the scores of the others add up to at most 31 units for each token and 128 more a reply. -/
theorem group_passes {rs salt alarm} (h : (group rs salt alarm).2) : let rows := fresh (rowsOf rs) []
    rows.map (·.r) = (rowsOf rs).map (·.r) ∧ (∀ x ∈ rows, 0 < x.a ∧ x.r.score.isSome) ∧ 20 * openWords rows ≤ sum rows (·.n) ∧
    ∃ k ∈ [0, 1], let P := rows.filter fun x => x.kind = k ∧ x.number ∈ picks rows salt; let words := sum P (·.n)
      30 ≤ P.length ∧ 64 * P.length ≤ words ∧ opened P ≤ 1 + 64 * P.length / 1000 ∧ sum (P.filter (·.a ≠ 6)) Row.g ≤ 31 * (words + 128 * P.length) := by
  intro rows
  have priced : ∀ x ∈ rows, x.Priced := fresh_priced fun x m => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 (List.mem_filter.1 m).1; exact row_priced ..
  unfold group at h; dsimp only at h; split at h <;> try cases h
  rename_i e waits
  have none : rows.filter (!·.r.pending) = rows := List.filter_eq_self.2 fun x m => by
    have : x.r ∈ (rowsOf rs).map (·.r) := fresh_asked (rowsOf rs) [] ▸ List.mem_map_of_mem m
    obtain ⟨y, m', e⟩ := List.mem_map.1 this
    cases p : x.r.pending; rfl; exact (waits (List.any_eq_true.2 ⟨y, m', e ▸ p⟩)).elim
  have l : (line rows salt).1 = .passed := pooled_line e
  refine ⟨fresh_asked .., ?_⟩; clear_value rows
  unfold line at l; dsimp only at l; rw [none] at l
  split_ifs at l with a b c
  have all : rows.filter (·.a > 0) = rows := (List.filter_sublist).eq_of_length_le (not_lt.1 a)
  rw [all] at b c; have pos x m : 0 < Row.a x := of_decide_eq_true (List.filter_eq_self.1 all x m)
  obtain ⟨-, c, d⟩ := c
  refine ⟨fun x m => ⟨pos x m, ((priced x m).2 (pos x m)).1⟩, by have := of_decide_eq_true d; omega, ?_⟩
  obtain ⟨_, m, c⟩ := List.any_eq_true.1 c; obtain ⟨k, n, rfl⟩ := List.mem_map.1 m
  have under : ¬ _ := fun y => b (decide_eq_true (.inl (List.any_eq_true.2 ⟨_, m, y⟩)))
  refine ⟨k, n, ?_⟩; intro P words
  have inP : ∀ x ∈ P, x ∈ rows := fun x m => (List.mem_filter.1 m).1
  change (sums P).read = true at c; change ¬ (sums P).above = true at under; clear_value P
  simp only [sums, Bool.and_eq_true, decide_eq_true_eq, not_and, not_or] at c under
  have u := under c
  refine ⟨c.1, c.2, by omega, le_trans ?_ (not_lt.1 u.1)⟩
  clear u under c words; induction P with
  | nil => exact Nat.zero_le _
  | cons x P ih =>
    obtain ⟨m, k⟩ := List.forall_mem_cons.1 inP; have := ih k; have := ((priced x m).2 (pos x m)).2.2
    simp only [sum, List.filter_cons] at *; split <;> simp only [List.map_cons, List.sum_cons, decide_eq_true_eq] at * <;> omega
end KL.Reading
