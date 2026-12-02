import Face
open Room Face
set_option autoImplicit false

namespace EveryoneIsHere

inductive Entry where
  | arrives (seat : Nat)
  | says (seat : Nat)
  | marks (seat : Nat) (words : Nat) (toward : Option Nat)
  | acks (seat : Nat) (mark : Nat)
  | releases (seat : Nat) (mark : Nat) (toward : Option Nat)

def entryAt : List Entry → Nat → Option Entry
  | [], _ => none
  | e :: _, 1 => some e
  | _ :: r, n + 2 => entryAt r (n + 1)
  | _ :: _, 0 => none

def seated : List Entry → Nat → Bool
  | [], _ => false
  | Entry.arrives h :: r, s => Nat.beq h s || seated r s
  | Entry.says _ :: r, s => seated r s
  | Entry.marks _ _ _ :: r, s => seated r s
  | Entry.acks _ _ :: r, s => seated r s
  | Entry.releases _ _ _ :: r, s => seated r s

def saidBy (s : Nat) : Option Entry → Bool
  | some (Entry.says h) => Nat.beq h s
  | some (Entry.arrives _) => false
  | some (Entry.marks _ _ _) => false
  | some (Entry.acks _ _) => false
  | some (Entry.releases _ _ _) => false
  | none => false

def wordsOf (r : List Entry) (n s : Nat) : Bool := saidBy s (entryAt r n)

def either (b : Bool) (y n : Option Nat) : Option Nat :=
  match b with
  | true => y
  | false => n

def stepHolder (n i : Nat) : Entry → Option Nat → Option Nat
  | Entry.marks m _ _, h => either (Nat.beq i n) (some m) h
  | Entry.acks a k, h => either (Nat.beq k n) (some a) h
  | Entry.releases _ k _, h => either (Nat.beq k n) none h
  | Entry.arrives _, h => h
  | Entry.says _, h => h

def holderGo (n : Nat) : List Entry → Nat → Option Nat → Option Nat
  | [], _, h => h
  | e :: r, i, h => holderGo n r (i + 1) (stepHolder n i e h)

def holder (r : List Entry) (n : Nat) : Option Nat := holderGo n r 1 none

def reachesFor (marker : Nat) (toward : Option Nat) (s : Nat) : Bool :=
  match toward with
  | some t => Nat.beq t s
  | none => !Nat.beq marker s

def optSame : Option Nat → Option Nat → Bool
  | some a, some b => Nat.beq a b
  | none, none => true
  | some _, none => false
  | none, some _ => false

def ackable (r : List Entry) (h n : Nat) : Option Entry → Bool
  | some (Entry.marks m _ t) => seated r h && reachesFor m t h && optSame (holder r n) (some m)
  | some (Entry.arrives _) => false
  | some (Entry.says _) => false
  | some (Entry.acks _ _) => false
  | some (Entry.releases _ _ _) => false
  | none => false

def releasable (r : List Entry) (h n : Nat) : Option Entry → Bool
  | some (Entry.marks m _ _) => seated r h && (Nat.beq m h || optSame (holder r n) (some h))
  | some (Entry.arrives _) => false
  | some (Entry.says _) => false
  | some (Entry.acks _ _) => false
  | some (Entry.releases _ _ _) => false
  | none => false

def admit (r : List Entry) : Entry → Bool
  | Entry.arrives h => !seated r h
  | Entry.says h => seated r h
  | Entry.marks h w _ => seated r h && wordsOf r w h
  | Entry.acks h n => ackable r h n (entryAt r n)
  | Entry.releases h n _ => releasable r h n (entryAt r n)

def keepIf : Bool → List Entry → List Entry → List Entry
  | true, y, _ => y
  | false, _, n => n

def move (r : List Entry) (e : Entry) : List Entry := keepIf (admit r e) (r ++ [e]) r

def moves (r : List Entry) : List Entry → List Entry
  | [] => r
  | e :: es => moves (move r e) es

def theDay : List Entry :=
  moves [] [Entry.arrives 1, Entry.arrives 2, Entry.says 1, Entry.marks 1 3 (some 2), Entry.marks 2 3 none,
    Entry.acks 3 4, Entry.acks 1 4, Entry.acks 2 4, Entry.acks 2 4, Entry.says 3]

#guard theDay.length == 5
#guard holder theDay 4 == some 2
#guard admit theDay (Entry.marks 2 3 none) == false
#guard admit theDay (Entry.marks 1 3 none) == true
#guard admit theDay (Entry.acks 1 4) == false
#guard seated theDay 3 == false
#guard admit theDay (Entry.marks 1 3 (some 9)) == true

theorem appending_nothing_is_still (r : List Entry) : r = r ++ [] := by
  induction r with
  | nil => rfl
  | cons x r ih => exact congrArg (List.cons x) ih

theorem the_tape_only_grows (r : List Entry) (e : Entry) : ∃ t, move r e = r ++ t := by
  show ∃ t, keepIf (admit r e) (r ++ [e]) r = r ++ t
  cases admit r e with
  | true => exact ⟨[e], rfl⟩
  | false => exact ⟨[], appending_nothing_is_still r⟩

theorem the_second_of_two {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | cases h

theorem only_you_mark_your_own_words (r : List Entry) (h w : Nat) (t : Option Nat)
    (ok : admit r (Entry.marks h w t) = true) : wordsOf r w h = true :=
  the_second_of_two ok

theorem the_holder_reads_the_last_entry (n : Nat) :
    ∀ (r : List Entry) (i : Nat) (x : Option Nat) (e : Entry),
      holderGo n (r ++ [e]) i x = stepHolder n (i + r.length) e (holderGo n r i x)
  | [], i, x, e => rfl
  | d :: r, i, x, e => by
      show holderGo n (r ++ [e]) (i + 1) (stepHolder n i d x) = stepHolder n (i + (r.length + 1)) e (holderGo n r (i + 1) (stepHolder n i d x))
      rw [the_holder_reads_the_last_entry n r (i + 1) (stepHolder n i d x) e, Nat.add_right_comm, Nat.add_assoc]

theorem a_number_is_its_own (n : Nat) : Nat.beq n n = true := sorry

theorem a_release_lets_go_or_passes_by (n j s k : Nat) (t x : Option Nat) :
    stepHolder n j (Entry.releases s k t) x = none ∨ stepHolder n j (Entry.releases s k t) x = x := by
  show either (Nat.beq k n) none x = none ∨ either (Nat.beq k n) none x = x
  cases Nat.beq k n with
  | true => exact Or.inl rfl
  | false => exact Or.inr rfl

theorem a_release_of_the_ask_leaves_no_holder (n j s : Nat) (t x : Option Nat) :
    stepHolder n j (Entry.releases s n t) x = none := sorry

theorem holding_moves_only_at_an_ack_or_at_the_making (n j : Nat) (e : Entry) (x : Option Nat)
    (moved : stepHolder n j e x ≠ x) :
    (∃ a, e = Entry.acks a n) ∨ (∃ m w t, e = Entry.marks m w t ∧ j = n) ∨
      (∃ s t, e = Entry.releases s n t ∧ stepHolder n j e x = none) := by
  cases e with
  | arrives s => exact absurd rfl moved
  | says s => exact absurd rfl moved
  | marks m w t =>
      cases hb : Nat.beq j n with
      | true => exact Or.inr (Or.inl ⟨m, w, t, rfl, Nat.eq_of_beq_eq_true hb⟩)
      | false => exact absurd (by show either (Nat.beq j n) (some m) x = x; rw [hb]; rfl) moved
  | acks a k =>
      cases hb : Nat.beq k n with
      | true => exact Or.inl ⟨a, by rw [Nat.eq_of_beq_eq_true hb]⟩
      | false => exact absurd (by show either (Nat.beq k n) (some a) x = x; rw [hb]; rfl) moved
  | releases s k t =>
      cases hb : Nat.beq k n with
      | true =>
          have kn : k = n := Nat.eq_of_beq_eq_true hb
          subst kn
          exact Or.inr (Or.inr ⟨s, t, rfl, a_release_of_the_ask_leaves_no_holder k j s t x⟩)
      | false => exact absurd (by show either (Nat.beq k n) none x = x; rw [hb]; rfl) moved

theorem holding_moves_only_at_a_handshake (r : List Entry) (n : Nat) (e : Entry)
    (moved : holder (r ++ [e]) n ≠ holder r n) :
    (∃ a, e = Entry.acks a n) ∨ (∃ m w t, e = Entry.marks m w t ∧ 1 + r.length = n) ∨
      (∃ s t, e = Entry.releases s n t ∧ holder (r ++ [e]) n = none) := by
  have last : holder (r ++ [e]) n = stepHolder n (1 + r.length) e (holder r n) :=
    the_holder_reads_the_last_entry n r 1 none e
  rw [last]
  exact holding_moves_only_at_an_ack_or_at_the_making n (1 + r.length) e (holder r n) (by rw [← last]; exact moved)

inductive Step where
  | looks (place : Nat)
  | acts (e : Entry)

def walk : List Entry → List Step → List Entry
  | r, [] => r
  | r, Step.looks _ :: s => walk r s
  | r, Step.acts e :: s => walk (move r e) s

def actsOf : List Step → List Entry
  | [] => []
  | Step.looks _ :: s => actsOf s
  | Step.acts e :: s => e :: actsOf s

def theDayWandered : List Entry :=
  walk [] [Step.looks 0, Step.acts (Entry.arrives 1), Step.looks 1, Step.looks 1, Step.acts (Entry.arrives 2),
    Step.acts (Entry.says 1), Step.looks 3, Step.acts (Entry.marks 1 3 (some 2)), Step.looks 4, Step.looks 2,
    Step.acts (Entry.marks 2 3 none), Step.acts (Entry.acks 3 4), Step.acts (Entry.acks 1 4), Step.looks 4,
    Step.acts (Entry.acks 2 4), Step.acts (Entry.acks 2 4), Step.looks 9, Step.acts (Entry.says 3)]

#guard theDayWandered.length == theDay.length
#guard holder theDayWandered 4 == holder theDay 4

theorem a_look_writes_nothing : ∀ (s : List Step) (r : List Entry), walk r s = moves r (actsOf s)
  | [], _ => rfl
  | Step.looks _ :: s, r => a_look_writes_nothing s r
  | Step.acts e :: s, r => a_look_writes_nothing s (move r e)

theorem walkers_who_move_alike_leave_one_tape (r : List Entry) (s s' : List Step) (same : actsOf s = actsOf s') :
    walk r s = walk r s' := by
  rw [a_look_writes_nothing s r, a_look_writes_nothing s' r, same]

def tapeFace : Face := ⟨List Entry, Nat, Option Entry, entryAt⟩

theorem the_tape_merges_the_walkers (r : List Entry) (w w' : List Nat) :
    alike (host tapeFace (List Nat)) (atTheDoor r w) (atTheDoor r w') :=
  the_host_merges_the_guests tapeFace (List Nat) r w w'

theorem a_wider_seat_reads_the_walk (r : List Entry) {w w' : List Nat} (h : w ≠ w') :
    ¬ alike (widen tapeFace (List Nat)) (atTheDoor r w) (atTheDoor r w') :=
  a_wider_seat_reads_the_remainder tapeFace r h

def noOne : Face := originFace Nat

theorem no_one_is_everyone_at_the_zeroth_door (s t : Nat) : alike noOne s t :=
  the_origin_merges_every_seat s t

-- custody (2026-11-24): a council of three, on Isaac's question "we might be close to having conservation laws in
-- EIH?", found the conserved thing is custody, not openness: every end has one holder from its mark, the mark is the
-- only source, and between makings no move makes a holder appear or vanish (everyoneishere model.md, the same day)

def heldCount (r : List Entry) : Nat := ((List.range (r.length + 1)).filter (fun n => (holder r n).isSome)).length

def markCount : List Entry → Nat
  | [] => 0
  | Entry.marks _ _ _ :: r => markCount r + 1
  | Entry.arrives _ :: r => markCount r
  | Entry.says _ :: r => markCount r
  | Entry.acks _ _ :: r => markCount r
  | Entry.releases _ _ _ :: r => markCount r

#guard heldCount theDay == markCount theDay
#guard heldCount theDayWandered == markCount theDayWandered

theorem holding_neither_appears_nor_vanishes_between_makings (r : List Entry) (e : Entry) (n : Nat)
    (notMark : ∀ m w t, e ≠ Entry.marks m w t) (notRelease : ∀ s t, e ≠ Entry.releases s n t) :
    (holder (move r e) n).isSome = (holder r n).isSome := by
  show (holderGo n (keepIf (admit r e) (r ++ [e]) r) 1 none).isSome = (holder r n).isSome
  cases ha : admit r e with
  | false => rfl
  | true =>
      show (holderGo n (r ++ [e]) 1 none).isSome = (holder r n).isSome
      rw [the_holder_reads_the_last_entry n r 1 none e]
      cases e with
      | arrives s => rfl
      | says s => rfl
      | marks m w t => exact absurd rfl (notMark m w t)
      | acks a k =>
          show (either (Nat.beq k n) (some a) (holder r n)).isSome = (holder r n).isSome
          cases hb : Nat.beq k n with
          | false => rfl
          | true =>
              have kn : k = n := Nat.eq_of_beq_eq_true hb
              subst kn
              have hk : ackable r a k (entryAt r k) = true := ha
              revert hk
              cases entryAt r k with
              | none => intro hk; cases hk
              | some d =>
                  cases d with
                  | arrives _ => intro hk; cases hk
                  | says _ => intro hk; cases hk
                  | acks _ _ => intro hk; cases hk
                  | releases _ _ _ => intro hk; cases hk
                  | marks m w t =>
                      intro hk
                      have hs : optSame (holder r k) (some m) = true := the_second_of_two hk
                      revert hs
                      cases holder r k with
                      | none => intro hs; cases hs
                      | some _ => intro _; rfl
      | releases s k t =>
          show (either (Nat.beq k n) none (holder r n)).isSome = (holder r n).isSome
          cases hb : Nat.beq k n with
          | false => rfl
          | true => exact absurd (by rw [Nat.eq_of_beq_eq_true hb]) (notRelease s t)

-- release (2026-12-02): the product has one more entry, a release of an end by a seat, with an optional toward.
-- releasing lets the end go: its asker withdraws it, or its holder drops it, and either way no one holds it after.
-- toward is a pointer, never a transfer: the seat named holds the end only by an ack of its own. so the mark is
-- custody's only source and the release its only sink, and the conservation law above stands between the two

def ackOf (h n : Nat) : Entry → Bool
  | Entry.acks a k => Nat.beq a h && Nat.beq k n
  | Entry.arrives _ => false
  | Entry.says _ => false
  | Entry.marks _ _ _ => false
  | Entry.releases _ _ _ => false

def acked (h n : Nat) : List Entry → Bool
  | [] => false
  | e :: r => ackOf h n e || acked h n r

def theDayReleased : List Entry := moves theDay [Entry.releases 2 4 (some 1)]
def theDayWithdrawn : List Entry := moves theDay [Entry.releases 1 4 (some 9)]
def thePassTaken : Option Nat := holder (theDayReleased ++ [Entry.acks 1 4]) 4

#guard theDayReleased.length == 6
#guard holder theDayReleased 4 == none
#guard theDayWithdrawn.length == 6
#guard holder theDayWithdrawn 4 == none
#guard heldCount theDayReleased + 1 == markCount theDayReleased
#guard thePassTaken == some 1
#guard acked 1 4 (theDayReleased ++ [Entry.acks 1 4]) == true
#guard acked 1 4 theDayReleased == false

theorem a_pass_is_a_pointer_not_a_transfer (n j s k t : Nat) (x : Option Nat) (notYet : x ≠ some t) :
    stepHolder n j (Entry.releases s k (some t)) x ≠ some t := by
  cases a_release_lets_go_or_passes_by n j s k (some t) x with
  | inl gone => rw [gone]; exact fun h => nomatch h
  | inr same => rw [same]; exact notYet

theorem a_release_hands_the_end_to_no_one (r : List Entry) (s k n : Nat) (t : Option Nat) :
    holder (move r (Entry.releases s k t)) n = none ∨ holder (move r (Entry.releases s k t)) n = holder r n := by
  show holderGo n (keepIf (admit r (Entry.releases s k t)) (r ++ [Entry.releases s k t]) r) 1 none = none ∨
    holderGo n (keepIf (admit r (Entry.releases s k t)) (r ++ [Entry.releases s k t]) r) 1 none = holder r n
  cases admit r (Entry.releases s k t) with
  | false => exact Or.inr rfl
  | true =>
      show holderGo n (r ++ [Entry.releases s k t]) 1 none = none ∨
        holderGo n (r ++ [Entry.releases s k t]) 1 none = holder r n
      rw [the_holder_reads_the_last_entry n r 1 none (Entry.releases s k t)]
      exact a_release_lets_go_or_passes_by n (1 + r.length) s k t (holderGo n r 1 none)

theorem an_admitted_release_leaves_the_end_with_no_one (r : List Entry) (s n : Nat) (t : Option Nat)
    (ok : admit r (Entry.releases s n t) = true) : holder (move r (Entry.releases s n t)) n = none := by
  show holderGo n (keepIf (admit r (Entry.releases s n t)) (r ++ [Entry.releases s n t]) r) 1 none = none
  rw [ok]
  show holderGo n (r ++ [Entry.releases s n t]) 1 none = none
  rw [the_holder_reads_the_last_entry n r 1 none (Entry.releases s n t)]
  exact a_release_of_the_ask_leaves_no_holder n (1 + r.length) s t (holderGo n r 1 none)

theorem the_one_pointed_to_does_not_hold_by_the_pointing (r : List Entry) (s k n t : Nat)
    (notYet : holder r n ≠ some t) : holder (move r (Entry.releases s k (some t))) n ≠ some t := by
  cases a_release_hands_the_end_to_no_one r s k n (some t) with
  | inl gone => rw [gone]; exact fun h => nomatch h
  | inr same => rw [same]; exact notYet

theorem holding_vanishes_only_at_a_release (r : List Entry) (e : Entry) (n : Nat)
    (held : (holder r n).isSome = true) (gone : (holder (move r e) n).isSome = false) :
    ∃ s t, e = Entry.releases s n t := by
  cases e with
  | arrives a =>
      have same := holding_neither_appears_nor_vanishes_between_makings r (Entry.arrives a) n
        (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
      rw [same, held] at gone
      nomatch gone
  | says a =>
      have same := holding_neither_appears_nor_vanishes_between_makings r (Entry.says a) n
        (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
      rw [same, held] at gone
      nomatch gone
  | acks a k =>
      have same := holding_neither_appears_nor_vanishes_between_makings r (Entry.acks a k) n
        (fun _ _ _ h => nomatch h) (fun _ _ h => nomatch h)
      rw [same, held] at gone
      nomatch gone
  | marks m w t =>
      revert gone
      show (holderGo n (keepIf (admit r (Entry.marks m w t)) (r ++ [Entry.marks m w t]) r) 1 none).isSome = false → _
      cases admit r (Entry.marks m w t) with
      | false =>
          intro gone
          have still : (holder r n).isSome = false := gone
          rw [held] at still
          nomatch still
      | true =>
          show (holderGo n (r ++ [Entry.marks m w t]) 1 none).isSome = false → _
          rw [the_holder_reads_the_last_entry n r 1 none (Entry.marks m w t)]
          show (either (Nat.beq (1 + r.length) n) (some m) (holder r n)).isSome = false → _
          cases Nat.beq (1 + r.length) n with
          | true => intro gone; nomatch gone
          | false =>
              intro gone
              have still : (holder r n).isSome = false := gone
              rw [held] at still
              nomatch still
  | releases s k t =>
      cases hb : Nat.beq k n with
      | true => exact ⟨s, t, by rw [Nat.eq_of_beq_eq_true hb]⟩
      | false =>
          have same := holding_neither_appears_nor_vanishes_between_makings r (Entry.releases s k t) n
            (fun _ _ _ h => nomatch h)
            (fun s' t' h => by
              have kn : k = n := by cases h; rfl
              rw [kn, a_number_is_its_own n] at hb
              nomatch hb)
          rw [same, held] at gone
          nomatch gone

theorem after_a_release_the_next_holder_is_exactly_its_acker (n j h : Nat) (e : Entry) (later : j ≠ n) :
    stepHolder n j e none = some h ↔ e = Entry.acks h n := by
  constructor
  · intro held
    cases e with
    | arrives s => nomatch held
    | says s => nomatch held
    | marks m w t =>
        revert held
        show either (Nat.beq j n) (some m) none = some h → _
        cases hb : Nat.beq j n with
        | true => exact absurd (Nat.eq_of_beq_eq_true hb) later
        | false => intro held; nomatch held
    | acks a k =>
        revert held
        show either (Nat.beq k n) (some a) none = some h → _
        cases hb : Nat.beq k n with
        | true =>
            intro held
            have ah : some a = some h := held
            cases ah
            rw [Nat.eq_of_beq_eq_true hb]
        | false => intro held; nomatch held
    | releases s k t =>
        cases a_release_lets_go_or_passes_by n j s k t none with
        | inl gone => rw [gone] at held; nomatch held
        | inr same => rw [same] at held; nomatch held
  · intro is
    rw [is]
    show either (Nat.beq n n) (some h) none = some h
    rw [a_number_is_its_own n]
    rfl

theorem the_holder_resumes (n : Nat) : ∀ (r q : List Entry) (i : Nat) (x : Option Nat),
    holderGo n (r ++ q) i x = holderGo n q (i + r.length) (holderGo n r i x)
  | [], _, _, _ => rfl
  | d :: r, q, i, x => by
      show holderGo n (r ++ q) (i + 1) (stepHolder n i d x) =
        holderGo n q (i + (r.length + 1)) (holderGo n r (i + 1) (stepHolder n i d x))
      rw [the_holder_resumes n r q (i + 1) (stepHolder n i d x), Nat.add_right_comm, Nat.add_assoc]

theorem a_holder_past_the_making_held_already_or_acked (n h : Nat) :
    ∀ (r : List Entry) (i : Nat) (x : Option Nat), n < i → holderGo n r i x = some h →
      x = some h ∨ acked h n r = true
  | [], _, _, _, held => Or.inl held
  | e :: r, i, x, past, held => by
      have step : stepHolder n i e x = some h ∨ acked h n r = true :=
        a_holder_past_the_making_held_already_or_acked n h r (i + 1) (stepHolder n i e x) (Nat.lt_succ_of_lt past) held
      cases step with
      | inr later => exact Or.inr (by show (ackOf h n e || acked h n r) = true; rw [later]; cases ackOf h n e <;> rfl)
      | inl now =>
          cases e with
          | arrives s => exact Or.inl now
          | says s => exact Or.inl now
          | marks m w t =>
              revert now
              show either (Nat.beq i n) (some m) x = some h → _
              cases hb : Nat.beq i n with
              | true => exact absurd (Nat.eq_of_beq_eq_true hb) (Nat.ne_of_gt past)
              | false => exact fun now => Or.inl now
          | acks a k =>
              revert now
              show either (Nat.beq k n) (some a) x = some h → _
              cases hb : Nat.beq k n with
              | false => exact fun now => Or.inl now
              | true =>
                  intro now
                  have ah : some a = some h := now
                  cases ah
                  refine Or.inr ?_
                  show (Nat.beq h h && Nat.beq k n || acked h n r) = true
                  rw [a_number_is_its_own h, hb]
                  rfl
          | releases s k t =>
              cases a_release_lets_go_or_passes_by n i s k t x with
              | inl gone => rw [gone] at now; nomatch now
              | inr same => rw [same] at now; exact Or.inl now

theorem after_a_release_whoever_holds_acked_it_themself (r rest : List Entry) (n s h : Nat) (t : Option Nat)
    (made : n ≤ r.length) (held : holder (r ++ Entry.releases s n t :: rest) n = some h) :
    acked h n rest = true := by
  have walk : holderGo n rest (1 + r.length + 1) none = some h := by
    have held' : holderGo n (r ++ Entry.releases s n t :: rest) 1 none = some h := held
    rw [the_holder_resumes n r (Entry.releases s n t :: rest) 1 none] at held'
    have unfolded : holderGo n rest (1 + r.length + 1)
        (stepHolder n (1 + r.length) (Entry.releases s n t) (holderGo n r 1 none)) = some h := held'
    rw [a_release_of_the_ask_leaves_no_holder n (1 + r.length) s t (holderGo n r 1 none)] at unfolded
    exact unfolded
  cases a_holder_past_the_making_held_already_or_acked n h rest (1 + r.length + 1) none
      (Nat.lt_succ_of_le (Nat.le_trans made (Nat.le_add_left r.length 1))) walk with
  | inl no => nomatch no
  | inr yes => exact yes

theorem the_one_pointed_to_holds_once_it_acks (r rest : List Entry) (n s t : Nat) :
    holder (r ++ Entry.releases s n (some t) :: rest ++ [Entry.acks t n]) n = some t := by
  show holderGo n (r ++ Entry.releases s n (some t) :: rest ++ [Entry.acks t n]) 1 none = some t
  rw [the_holder_reads_the_last_entry n (r ++ Entry.releases s n (some t) :: rest) 1 none (Entry.acks t n)]
  show either (Nat.beq n n) (some t) (holderGo n (r ++ Entry.releases s n (some t) :: rest) 1 none) = some t
  rw [a_number_is_its_own n]
  rfl

-- positions (2026-11-29): keystone (4) in everyoneishere model.md asked whether positions compose or only resemble
-- it. at the kernel's grain: histories compose (walks under append, the empty walk a two-sided identity, the looks
-- dropping out of any split), and they act on tapes by resuming (the_park_resumes' shape); tapes themselves do not
-- compose by appending, because admission reads the prefix. so every looker is nobody (the empty tape) plus history

#guard (moves (moves [] [Entry.arrives 1]) [Entry.arrives 1]).length == 1
#guard ([Entry.arrives 1] ++ moves [] [Entry.arrives 1]).length == 2
#guard (walk (walk [] [Step.looks 0, Step.acts (Entry.arrives 1), Step.looks 1])
    [Step.acts (Entry.arrives 2), Step.looks 7]).length == (walk [] [Step.acts (Entry.arrives 1), Step.acts (Entry.arrives 2)]).length

theorem the_moves_resume : ∀ (es : List Entry) (r : List Entry) (es' : List Entry),
    moves r (es ++ es') = moves (moves r es) es' := sorry

theorem the_looks_drop_out_of_any_split : ∀ (s s' : List Step), actsOf (s ++ s') = actsOf s ++ actsOf s'
  | [], _ => rfl
  | Step.looks _ :: s, s' => the_looks_drop_out_of_any_split s s'
  | Step.acts e :: s, s' => congrArg (List.cons e) (the_looks_drop_out_of_any_split s s')

theorem every_looker_is_nobody_plus_history (es : List Entry) (s : List Step) :
    walk (moves [] es) s = moves [] (es ++ actsOf s) := sorry

theorem histories_resume_but_tapes_do_not_append :
    moves [Entry.arrives 1] [Entry.arrives 1] ≠ [Entry.arrives 1] ++ moves [] [Entry.arrives 1] := sorry

theorem no_one_is_the_unit_of_looking (x y : door (List Entry) Nat) :
    alike (pairFace tapeFace noOne face met) x y ↔ alike tapeFace (face x) (face y) := sorry

theorem the_empty_walk_is_the_identity (r : List Entry) (s : List Step) :
    walk r ([] ++ s) = walk r s ∧ walk r (s ++ []) = walk r s ∧ walk r [] = r :=
  ⟨rfl, congrArg (walk r) (the_append_rests s), rfl⟩

theorem the_walks_resume (r : List Entry) (s s' : List Step) : walk r (s ++ s') = walk (walk r s) s' := by
  rw [a_look_writes_nothing (s ++ s') r, a_look_writes_nothing s' (walk r s), a_look_writes_nothing s r,
    the_looks_drop_out_of_any_split, the_moves_resume]

-- what a looker tells apart (2026-11-29): everyoneishere draws each tape in the looker's own chart, never the
-- kernel's numbering, and asked how a page should order and fold rooms a looker can't tell apart. reach is
-- room-granular (a host insulates an arrival with a fresh room), so whoever looks into a room reads its whole tape

def renameEntry (σ : Nat → Nat) : Entry → Entry
  | Entry.arrives s => Entry.arrives (σ s)
  | Entry.says s => Entry.says (σ s)
  | Entry.marks s w t => Entry.marks (σ s) w (t.map σ)
  | Entry.acks s k => Entry.acks (σ s) k
  | Entry.releases s k t => Entry.releases (σ s) k (t.map σ)

def renamed (σ : Nat → Nat) (r : List Entry) : List Entry := r.map (renameEntry σ)

def depthFace : Face := ⟨List Entry, Unit, Nat, fun r _ => r.length⟩

def readsTheOrder (L : Face) (o : L.State → L.State → Bool) : Prop :=
  ∀ x x' y y', alike L x x' → alike L y y' → o x y = o x' y'

def theDayRenamedDepth : Nat := (renamed (fun s => s + 10) theDay).length
def theDayRenamedHolder : Option Nat := holder (renamed (fun s => s + 10) theDay) 4
def twoArrivalsMergedDepth : Nat := (moves [] (renamed (fun _ => 1) [Entry.arrives 1, Entry.arrives 2])).length
def twoArrivalsDepth : Nat := (moves [] [Entry.arrives 1, Entry.arrives 2]).length

#guard theDayRenamedDepth == theDay.length
#guard theDayRenamedHolder == some 12
#guard twoArrivalsMergedDepth == 1
#guard twoArrivalsDepth == 2

theorem the_depth_hears_no_renaming (σ : Nat → Nat) : unheard depthFace (renamed σ) := sorry

theorem a_renaming_is_read_on_the_tape : ¬ unheard tapeFace (renamed Nat.succ) := by
  intro h
  have hb := congrArg (fun o : Option Entry => seated o.toList 1) (h [Entry.arrives 1] (1 : Nat))
  nomatch hb

theorem the_step_follows_any_renaming (σ : Nat → Nat) (n i : Nat) (e : Entry) (x : Option Nat) :
    stepHolder n i (renameEntry σ e) (x.map σ) = (stepHolder n i e x).map σ := by
  cases e with
  | arrives _ => rfl
  | says _ => rfl
  | marks m w t =>
      show either (Nat.beq i n) (some (σ m)) (x.map σ) = (either (Nat.beq i n) (some m) x).map σ
      cases Nat.beq i n <;> rfl
  | acks a k =>
      show either (Nat.beq k n) (some (σ a)) (x.map σ) = (either (Nat.beq k n) (some a) x).map σ
      cases Nat.beq k n <;> rfl
  | releases s k t =>
      show either (Nat.beq k n) none (x.map σ) = (either (Nat.beq k n) none x).map σ
      cases Nat.beq k n <;> rfl

theorem the_holding_walk_follows_any_renaming (σ : Nat → Nat) (n : Nat) :
    ∀ (r : List Entry) (i : Nat) (x : Option Nat), holderGo n (renamed σ r) i (x.map σ) = (holderGo n r i x).map σ
  | [], _, _ => rfl
  | e :: r, i, x => by
      show holderGo n (renamed σ r) (i + 1) (stepHolder n i (renameEntry σ e) (x.map σ)) = (holderGo n r (i + 1) (stepHolder n i e x)).map σ
      rw [the_step_follows_any_renaming σ n i e x]
      exact the_holding_walk_follows_any_renaming σ n r (i + 1) (stepHolder n i e x)

theorem the_holder_follows_any_renaming (σ : Nat → Nat) (r : List Entry) (n : Nat) :
    holder (renamed σ r) n = (holder r n).map σ :=
  the_holding_walk_follows_any_renaming σ n r 1 none

theorem no_entry_sits_at_zero : ∀ r : List Entry, entryAt r 0 = none
  | [] => rfl
  | _ :: _ => rfl

theorem the_tape_reads_back : ∀ (r r' : List Entry), (∀ n, entryAt r n = entryAt r' n) → r = r'
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h 1
  | _ :: _, [], h => nomatch h 1
  | e :: r, e' :: r', h => by
      have he : some e = some e' := h 1
      cases he
      exact congrArg (List.cons e) (the_tape_reads_back r r' (fun n => match n with
        | 0 => (no_entry_sits_at_zero r).trans (no_entry_sits_at_zero r').symm
        | k + 1 => h (k + 2)))

theorem the_tape_face_is_exact (r r' : List Entry) : alike tapeFace r r' ↔ r = r' :=
  ⟨the_tape_reads_back r r', fun h => by rw [h]; exact fun _ => rfl⟩

theorem the_depth_is_read_wherever_the_room_is {r r' : List Entry} (h : alike tapeFace r r') :
    r.length = r'.length :=
  congrArg List.length ((the_tape_face_is_exact r r').mp h)

theorem a_partial_view_would_not_read_the_depth :
    alike (rehear tapeFace (fun _ : Unit => (1 : Nat))) [Entry.arrives 1] [Entry.arrives 1, Entry.arrives 2] ∧
      [Entry.arrives 1].length ≠ [Entry.arrives 1, Entry.arrives 2].length :=
  ⟨fun _ => rfl, fun h => nomatch congrArg (Nat.beq 1) h⟩

theorem no_looker_orders_what_it_cannot_tell_apart (L : Face) (o : L.State → L.State → Bool)
    (ho : readsTheOrder L o) {x y : L.State} (h : alike L x y) : o x y = o y x :=
  ho x y y x h (fun p => (h p).symm)

theorem any_order_among_the_alike_is_someone_elses_chart (L : Face) (o : L.State → L.State → Bool)
    {x y : L.State} (h : alike L x y) (strict : o x y ≠ o y x) : ¬ readsTheOrder L o :=
  fun ho => strict (no_looker_orders_what_it_cannot_tell_apart L o ho h)

theorem the_kernels_numbers_are_no_lookers_order : ¬ readsTheOrder (reseat tapeFace (fun _ : Nat => [])) Nat.blt :=
  any_order_among_the_alike_is_someone_elses_chart (reseat tapeFace (fun _ : Nat => [])) Nat.blt
    (x := (1 : Nat)) (y := (2 : Nat)) (fun _ => rfl) (fun h => nomatch h)

theorem the_kernel_reads_its_numbers_one_seat_wider :
    ¬ alike (sharpen (reseat tapeFace (fun _ : Nat => [])) (fun n : Nat => n)) (1 : Nat) (2 : Nat) := sorry

theorem the_lookers_own_history_parts_no_rooms_it_reads_alike (mine : List Entry) {X : Type}
    (g : List Entry → List Entry → X) {a b : List Entry} (h : alike tapeFace a b) : g mine a = g mine b := by
  rw [(the_tape_face_is_exact a b).mp h]

-- foam's game at the product's carriers (2026-11-23): a world's room, ticked. each tick the wearer says a step, marks
-- it toward the world, the world says its new weight and acks. in the product (spec/frames/game_treaty_spec.rb in
-- everyoneishere) the step's words carry the secret's residue mod 3 and the secret stays on the wearer's own tape;
-- here, at the kernel's grain, words are only that a seat said something, so the secret has nowhere to go at all

def worldRoom : List Entry := moves [] [Entry.arrives 1, Entry.arrives 2]

def tickOnce (r : List Entry) : List Entry :=
  moves r [Entry.says 1, Entry.marks 1 (r.length + 1) (some 2), Entry.says 2, Entry.acks 2 (r.length + 2)]

def ticked : Nat → List Entry → List Entry
  | 0, r => r
  | k + 1, r => ticked k (tickOnce r)

def worldAfter (k : Nat) (_secret : Nat) : List Entry := ticked k worldRoom

def fourTicksLength : Nat := (worldAfter 4 7).length
def fourTicksHolder : Option Nat := holder (worldAfter 4 7) 16

#guard fourTicksLength == 18
#guard fourTicksHolder == some 2

theorem the_world_room_never_hears_the_secret (k s s' : Nat) : worldAfter k s = worldAfter k s' := sorry

theorem the_world_room_merges_the_secrets (k s s' : Nat) :
    alike (host tapeFace Nat) (atTheDoor (worldAfter k s) s) (atTheDoor (worldAfter k s') s') := sorry

theorem a_wider_seat_reads_the_secret (k : Nat) {s s' : Nat} (h : s ≠ s') :
    ¬ alike (widen tapeFace Nat) (atTheDoor (worldAfter k s) s) (atTheDoor (worldAfter k s') s') := sorry

end EveryoneIsHere
