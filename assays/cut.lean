import Face
open Room Face
set_option autoImplicit false

-- the cut (2026-12-08, a scratch carve). a place made of tapes; a line may point at lines on other tapes; a drip
-- writes onto its tape what reached it from a source it does not own. a drip was down for fourteen hours and what
-- was sent in that window never reached its tape. said here on what stands:
--   the object     a world is its tapes by number; a line is read only for what it points at (a tape, a number);
--                  a cut is a count per tape; it is consistent when the lines under each count are there and point
--                  only under the counts (`consistent`); the record is whole when its own extent is a cut (`whole`)
--   forward        a consistent cut stays consistent whatever is written after it, on any tape, by anyone
--   whole          a line that points only at what is already there keeps the record whole; so does any run of
--                  lines that point nowhere, which is what intake is
--   the gap        whichever of a source's events reached the tape, the record is whole: the theorem is said for
--                  every choice of what was kept, and the source is not among what `whole` reads
--   the order      the record is its tapes: two histories with the same lines in the same order on each tape are
--                  alike at every tape; two lines neither of which points at the other may be written in either
--                  order; a line is not written before what it points at
-- and where it stops, as rows and refusals: a tape with a gap is no prefix of the tape without one (the numbers
-- after the gap are the tape's, not the source's); a gap and a quiet source write the same tape; a seat that keeps
-- the interleaving parts two histories the tapes cannot

namespace Cut.Treaty

def pointsWithin (c : Nat → Nat) : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => p.2 ≤ c p.1 ∧ pointsWithin c ps

def held {L : Type} (points : L → List (Nat × Nat)) (c : Nat → Nat) : Nat → List L → Prop
  | 0, _ => True
  | _ + 1, [] => False
  | n + 1, l :: t => pointsWithin c (points l) ∧ held points c n t

def consistent {L : Type} (points : L → List (Nat × Nat)) (w : Nat → List L) (c : Nat → Nat) : Prop :=
  ∀ i, held points c (c i) (w i)

def extent {L : Type} (w : Nat → List L) : Nat → Nat := fun i => (w i).length

def whole {L : Type} (points : L → List (Nat × Nat)) (w : Nat → List L) : Prop :=
  consistent points w (extent w)

def backed {L : Type} (points : L → List (Nat × Nat)) (w : Nat → List L) (l : L) : Prop :=
  pointsWithin (extent w) (points l)

def write {L : Type} (w : Nat → List L) (i : Nat) (d : List L) : Nat → List L :=
  fun j => cond (Nat.beq i j) (w j ++ d) (w j)

def grows {L : Type} (w w' : Nat → List L) : Prop := ∀ i, ∃ d, w' i = w i ++ d

def reached {E L : Type} (kept : E → Bool) (render : E → L) : List E → List L
  | [] => []
  | e :: es => cond (kept e) (render e :: reached kept render es) (reached kept render es)

def play {L : Type} : List (Nat × L) → (Nat → List L) → Nat → List L
  | [], w => w
  | e :: h, w => play h (write w e.1 [e.2])

def lane {L : Type} (k : Nat) : List (Nat × L) → List L
  | [] => []
  | e :: h => cond (Nat.beq e.1 k) (e.2 :: lane k h) (lane k h)

def tapesFace (L : Type) : Face.{0, 0, 0} := ⟨Nat → List L, Nat, List L, fun w k => w k⟩

def writtenAt {L : Type} : List (Nat × L) → Nat → Option Nat
  | [], _ => none
  | e :: _, 0 => some e.1
  | _ :: h, n + 1 => writtenAt h n

def historyFace (L : Type) : Face.{0, 0, 0} := ⟨List (Nat × L), Nat, Option Nat, fun h n => writtenAt h n⟩

def Line : Type := Nat × List (Nat × Nat)
def aims (l : Line) : List (Nat × Nat) := l.2
def said (l : Line) : Nat := l.1
def message (n : Nat) : Line := (n, [])
def reads (n : Nat) : Option Nat → Bool
  | some m => Nat.beq m n
  | none => false

def nowhere : Nat → List Line := fun _ => []

def numbered : List Line → Nat → Option Nat
  | [], _ => none
  | _ :: _, 0 => none
  | l :: _, 1 => some (said l)
  | _ :: t, n + 2 => numbered t (n + 1)

def sent : List Nat := [10, 20, 30, 40]
def all (_ : Nat) : Bool := true
def outage (n : Nat) : Bool := Nat.beq n 10 || Nat.beq n 40
def missed (n : Nat) : Bool := Nat.beq n 20 || Nat.beq n 30

def fullTape : List Line := reached all message sent
def gappedTape : List Line := reached outage message sent
def backfilled : List Line := gappedTape ++ reached missed message sent
def quietTape : List Line := reached all message [10, 40]

def gappedWorld : Nat → List Line := write nowhere 1 gappedTape
def answer : Line := (7, [(1, 2)])
def answered : Nat → List Line := write gappedWorld 2 [answer]
def early : Line := (8, [(1, 3)])

#guard fullTape.length == 4
#guard gappedTape.length == 2
#guard numbered fullTape 2 == some 20
#guard numbered gappedTape 2 == some 40
#guard numbered fullTape 4 == some 40
#guard numbered gappedTape 3 == none
#guard backfilled.length == 4
#guard numbered backfilled 2 == numbered gappedTape 2
#guard numbered backfilled 3 == some 20
#guard numbered backfilled 3 != numbered fullTape 3
#guard quietTape.length == gappedTape.length
#guard numbered quietTape 2 == numbered gappedTape 2
#guard (answered 2).length == 1
#guard (answered 1).length == 2

def oneThenTwo : List (Nat × Line) := [(1, message 10), (2, message 5)]
def twoThenOne : List (Nat × Line) := [(2, message 5), (1, message 10)]
def firstOf (h : List (Nat × Line)) : Option Nat := writtenAt h 0

#guard (play oneThenTwo nowhere 1).length == (play twoThenOne nowhere 1).length
#guard (play oneThenTwo nowhere 2).length == (play twoThenOne nowhere 2).length
#guard firstOf oneThenTwo == some 1
#guard firstOf twoThenOne == some 2

theorem a_length_is_under_its_append {L : Type} : ∀ (t d : List L), t.length ≤ (t ++ d).length
  | [], _ => Nat.zero_le _
  | _ :: t, d => Nat.succ_le_succ (a_length_is_under_its_append t d)

theorem a_wider_cut_holds_the_same_pointers (c c' : Nat → Nat) (hc : ∀ j, c j ≤ c' j) :
    ∀ ps : List (Nat × Nat), pointsWithin c ps → pointsWithin c' ps
  | [], _ => True.intro
  | p :: ps, h => ⟨Nat.le_trans h.1 (hc p.1), a_wider_cut_holds_the_same_pointers c c' hc ps h.2⟩

theorem a_wider_cut_holds_the_same_lines {L : Type} (points : L → List (Nat × Nat)) (c c' : Nat → Nat)
    (hc : ∀ j, c j ≤ c' j) : ∀ (n : Nat) (t : List L), held points c n t → held points c' n t
  | 0, _, _ => True.intro
  | _ + 1, [], h => h.elim
  | n + 1, l :: t, h =>
      ⟨a_wider_cut_holds_the_same_pointers c c' hc (points l) h.1,
       a_wider_cut_holds_the_same_lines points c c' hc n t h.2⟩

theorem what_is_held_is_held_whatever_follows {L : Type} (points : L → List (Nat × Nat)) (c : Nat → Nat) :
    ∀ (n : Nat) (t d : List L), held points c n t → held points c n (t ++ d)
  | 0, _, _, _ => True.intro
  | _ + 1, [], _, h => h.elim
  | n + 1, _ :: t, d, h => ⟨h.1, what_is_held_is_held_whatever_follows points c n t d h.2⟩

theorem two_held_runs_are_held_end_to_end {L : Type} (points : L → List (Nat × Nat)) (c : Nat → Nat) :
    ∀ (t d : List L), held points c t.length t → held points c d.length d → held points c (t ++ d).length (t ++ d)
  | [], _, _, hd => hd
  | _ :: t, d, ht, hd => ⟨ht.1, two_held_runs_are_held_end_to_end points c t d ht.2 hd⟩

theorem a_write_misses_every_other_tape {L : Type} (w : Nat → List L) (i j : Nat) (d : List L)
    (h : Nat.beq i j = false) : write w i d j = w j := by
  show cond (Nat.beq i j) (w j ++ d) (w j) = w j
  rw [h]
  rfl

theorem a_write_lands_on_its_own_tape {L : Type} (w : Nat → List L) (i j : Nat) (d : List L)
    (h : Nat.beq i j = true) : write w i d j = w j ++ d := by
  show cond (Nat.beq i j) (w j ++ d) (w j) = w j ++ d
  rw [h]
  rfl

theorem a_write_only_grows {L : Type} (w : Nat → List L) (i : Nat) (d : List L) : grows w (write w i d) :=
  fun j => by
    cases h : Nat.beq i j with
    | true => exact ⟨d, a_write_lands_on_its_own_tape w i j d h⟩
    | false => exact ⟨[], (a_write_misses_every_other_tape w i j d h).trans (the_append_rests (w j)).symm⟩

theorem growing_carries_on {L : Type} (w w' w'' : Nat → List L) (h : grows w w') (h' : grows w' w'') :
    grows w w'' :=
  fun j => by
    have ⟨d, hd⟩ := h j
    have ⟨d', hd'⟩ := h' j
    exact ⟨d ++ d', by rw [hd', hd]; exact the_appends_regroup (w j) d d'⟩

theorem every_history_only_grows {L : Type} : ∀ (h : List (Nat × L)) (w : Nat → List L), grows w (play h w)
  | [], w => fun j => ⟨[], (the_append_rests (w j)).symm⟩
  | e :: h, w =>
      growing_carries_on w (write w e.1 [e.2]) (play h (write w e.1 [e.2])) (a_write_only_grows w e.1 [e.2])
        (every_history_only_grows h (write w e.1 [e.2]))

theorem the_extent_only_grows {L : Type} (w w' : Nat → List L) (h : grows w w') (j : Nat) :
    extent w j ≤ extent w' j := by
  have ⟨d, hd⟩ := h j
  show (w j).length ≤ (w' j).length
  rw [hd]
  exact a_length_is_under_its_append (w j) d

theorem a_cut_stands_whatever_is_written_after {L : Type} (points : L → List (Nat × Nat)) (w w' : Nat → List L)
    (c : Nat → Nat) (hg : grows w w') (hc : consistent points w c) : consistent points w' c :=
  fun i => by
    have ⟨d, hd⟩ := hg i
    rw [hd]
    exact what_is_held_is_held_whatever_follows points c (c i) (w i) d (hc i)

theorem a_cut_stands_through_every_history {L : Type} (points : L → List (Nat × Nat)) (w : Nat → List L)
    (c : Nat → Nat) (h : List (Nat × L)) (hc : consistent points w c) : consistent points (play h w) c :=
  a_cut_stands_whatever_is_written_after points w (play h w) c (every_history_only_grows h w) hc

theorem nothing_yet_is_a_cut {L : Type} (points : L → List (Nat × Nat)) (w : Nat → List L) :
    consistent points w (fun _ => 0) :=
  fun _ => True.intro

theorem what_points_only_inside_keeps_the_record_whole {L : Type} (points : L → List (Nat × Nat))
    (w : Nat → List L) (i : Nat) (d : List L) (hw : whole points w)
    (hd : held points (extent (write w i d)) d.length d) : whole points (write w i d) :=
  fun j => by
    have up : ∀ k, extent w k ≤ extent (write w i d) k := the_extent_only_grows w (write w i d) (a_write_only_grows w i d)
    have old : held points (extent (write w i d)) (w j).length (w j) :=
      a_wider_cut_holds_the_same_lines points (extent w) (extent (write w i d)) up (w j).length (w j) (hw j)
    show held points (extent (write w i d)) (write w i d j).length (write w i d j)
    cases h : Nat.beq i j with
    | true =>
        rw [a_write_lands_on_its_own_tape w i j d h]
        exact two_held_runs_are_held_end_to_end points (extent (write w i d)) (w j) d old hd
    | false =>
        rw [a_write_misses_every_other_tape w i j d h]
        exact old

theorem a_backed_line_keeps_the_record_whole {L : Type} (points : L → List (Nat × Nat)) (w : Nat → List L)
    (i : Nat) (l : L) (hw : whole points w) (hb : backed points w l) : whole points (write w i [l]) :=
  what_points_only_inside_keeps_the_record_whole points w i [l] hw
    ⟨a_wider_cut_holds_the_same_pointers (extent w) (extent (write w i [l]))
        (the_extent_only_grows w (write w i [l]) (a_write_only_grows w i [l])) (points l) hb,
     True.intro⟩

theorem what_reached_the_tape_points_nowhere {E L : Type} (points : L → List (Nat × Nat)) (render : E → L)
    (free : ∀ e, points (render e) = []) (kept : E → Bool) (c : Nat → Nat) :
    ∀ es : List E, held points c (reached kept render es).length (reached kept render es)
  | [] => True.intro
  | e :: es => by
      have ih := what_reached_the_tape_points_nowhere points render free kept c es
      show held points c (cond (kept e) (render e :: reached kept render es) (reached kept render es)).length
        (cond (kept e) (render e :: reached kept render es) (reached kept render es))
      cases kept e with
      | true =>
          show pointsWithin c (points (render e)) ∧ _
          rw [free e]
          exact ⟨True.intro, ih⟩
      | false => exact ih

theorem an_intake_gap_leaves_the_record_whole {E L : Type} (points : L → List (Nat × Nat)) (render : E → L)
    (free : ∀ e, points (render e) = []) (w : Nat → List L) (i : Nat) (hw : whole points w) (es : List E)
    (kept : E → Bool) : whole points (write w i (reached kept render es)) :=
  what_points_only_inside_keeps_the_record_whole points w i (reached kept render es) hw
    (what_reached_the_tape_points_nowhere points render free kept (extent (write w i (reached kept render es))) es)

theorem an_intake_gap_moves_no_cut {E L : Type} (points : L → List (Nat × Nat)) (render : E → L)
    (w : Nat → List L) (i : Nat) (es : List E) (kept : E → Bool) (c : Nat → Nat) (hc : consistent points w c) :
    consistent points (write w i (reached kept render es)) c :=
  a_cut_stands_whatever_is_written_after points w (write w i (reached kept render es)) c
    (a_write_only_grows w i (reached kept render es)) hc

theorem the_record_is_its_lanes {L : Type} :
    ∀ (h : List (Nat × L)) (w : Nat → List L) (k : Nat), play h w k = w k ++ lane k h
  | [], w, k => (the_append_rests (w k)).symm
  | e :: h, w, k => by
      show play h (write w e.1 [e.2]) k = w k ++ cond (Nat.beq e.1 k) (e.2 :: lane k h) (lane k h)
      rw [the_record_is_its_lanes h (write w e.1 [e.2]) k]
      cases hb : Nat.beq e.1 k with
      | true =>
          rw [a_write_lands_on_its_own_tape w e.1 k [e.2] hb]
          exact the_appends_regroup (w k) [e.2] (lane k h)
      | false =>
          rw [a_write_misses_every_other_tape w e.1 k [e.2] hb]
          rfl

theorem histories_with_the_same_lanes_are_alike_at_every_tape {L : Type} (h h' : List (Nat × L))
    (w : Nat → List L) (same : ∀ k, lane k h = lane k h') : alike (tapesFace L) (play h w) (play h' w) :=
  fun k => by
    show play h w k = play h' w k
    rw [the_record_is_its_lanes h w k, the_record_is_its_lanes h' w k, same k]

theorem two_lines_backed_together_are_written_in_either_order {L : Type} (points : L → List (Nat × Nat))
    (w : Nat → List L) (i j : Nat) (a b : L) (ha : backed points w a) (hb : backed points w b) :
    backed points (write w j [b]) a ∧ backed points (write w i [a]) b :=
  ⟨a_wider_cut_holds_the_same_pointers (extent w) (extent (write w j [b]))
      (the_extent_only_grows w (write w j [b]) (a_write_only_grows w j [b])) (points a) ha,
   a_wider_cut_holds_the_same_pointers (extent w) (extent (write w i [a]))
      (the_extent_only_grows w (write w i [a]) (a_write_only_grows w i [a])) (points b) hb⟩

theorem a_line_is_not_written_before_what_it_points_at {L : Type} (points : L → List (Nat × Nat))
    (w : Nat → List L) (i : Nat) (b : L) (ps : List (Nat × Nat))
    (hp : points b = (i, (w i).length + 1) :: ps) : ¬ backed points w b :=
  fun h => by
    have h' : pointsWithin (extent w) (points b) := h
    rw [hp] at h'
    exact Nat.not_succ_le_self (w i).length h'.1

theorem the_day_with_its_gap_is_whole : whole aims gappedWorld :=
  an_intake_gap_leaves_the_record_whole aims message (fun _ => rfl) nowhere 1 (fun _ => True.intro) sent outage

theorem the_day_without_it_would_be_whole_too : whole aims (write nowhere 1 fullTape) :=
  an_intake_gap_leaves_the_record_whole aims message (fun _ => rfl) nowhere 1 (fun _ => True.intro) sent all

theorem an_answer_to_what_arrived_keeps_the_day_whole : whole aims answered :=
  a_backed_line_keeps_the_record_whole aims gappedWorld 2 answer the_day_with_its_gap_is_whole
    ⟨Nat.le_refl 2, True.intro⟩

theorem a_pointer_past_the_tape_is_not_backed : ¬ backed aims gappedWorld early :=
  a_line_is_not_written_before_what_it_points_at aims gappedWorld 1 early [] rfl

theorem the_backfill_moves_no_cut (c : Nat → Nat) (hc : consistent aims answered c) :
    consistent aims (write answered 1 (reached missed message sent)) c :=
  an_intake_gap_moves_no_cut aims message answered 1 sent missed c hc

theorem a_gapped_tape_is_no_prefix_of_the_full_one : ¬ ∃ d, fullTape = gappedTape ++ d :=
  fun ⟨_, hd⟩ => nomatch (congrArg (fun t => reads 20 (numbered t 2)) hd : true = false)

theorem a_gap_and_a_quiet_source_write_alike : reached outage message sent = reached all message [10, 40] := rfl

theorem the_tapes_hear_no_interleaving : alike (tapesFace Line) (play oneThenTwo nowhere) (play twoThenOne nowhere) :=
  histories_with_the_same_lanes_are_alike_at_every_tape oneThenTwo twoThenOne nowhere (fun k => by
    show cond (Nat.beq 1 k) (message 10 :: cond (Nat.beq 2 k) [message 5] []) (cond (Nat.beq 2 k) [message 5] [])
      = cond (Nat.beq 2 k) (message 5 :: cond (Nat.beq 1 k) [message 10] []) (cond (Nat.beq 1 k) [message 10] [])
    cases k with
    | zero => rfl
    | succ k =>
        cases k with
        | zero => rfl
        | succ k =>
            cases k with
            | zero => rfl
            | succ k => rfl)

theorem a_seat_that_keeps_the_interleaving_parts_them : ¬ alike (historyFace Line) oneThenTwo twoThenOne :=
  fun h => nomatch (congrArg (reads 1) (h (0 : Nat)) : true = false)

end Cut.Treaty
