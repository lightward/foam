import Face
import Inert
open Room Face Inert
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
  | Entry.releases _ _ _, h => h
  | Entry.arrives _, h => h
  | Entry.says _, h => h

def holderGo (n : Nat) : List Entry → Nat → Option Nat → Option Nat
  | [], _, h => h
  | e :: r, i, h => holderGo n r (i + 1) (stepHolder n i e h)

def holder (r : List Entry) (n : Nat) : Option Nat := holderGo n r 1 none

def stepToward (n i : Nat) : Entry → Option Nat → Option Nat
  | Entry.marks _ _ t, p => either (Nat.beq i n) t p
  | Entry.releases _ k (some t), p => either (Nat.beq k n) (some t) p
  | Entry.releases _ _ none, p => p
  | Entry.acks _ _, p => p
  | Entry.arrives _, p => p
  | Entry.says _, p => p

def stepAcked (n i : Nat) : Entry → Bool → Bool
  | Entry.marks _ _ _, b => !Nat.beq i n && b
  | Entry.acks _ k, b => Nat.beq k n || b
  | Entry.releases _ k (some _), b => !Nat.beq k n && b
  | Entry.releases _ _ none, b => b
  | Entry.arrives _, b => b
  | Entry.says _, b => b

def stepLetGo (n i : Nat) : Entry → Bool → Bool
  | Entry.marks _ _ _, b => !Nat.beq i n && b
  | Entry.releases _ k none, b => Nat.beq k n || b
  | Entry.releases _ _ (some _), b => b
  | Entry.acks _ _, b => b
  | Entry.arrives _, b => b
  | Entry.says _, b => b

def readGo {X : Type} (step : Nat → Entry → X → X) : List Entry → Nat → X → X
  | [], _, x => x
  | e :: r, i, x => readGo step r (i + 1) (step i e x)

def toward (r : List Entry) (n : Nat) : Option Nat := readGo (stepToward n) r 1 none

def acked (r : List Entry) (n : Nat) : Bool := readGo (stepAcked n) r 1 false

def letGo (r : List Entry) (n : Nat) : Bool := readGo (stepLetGo n) r 1 false

def reachesFor (marker : Nat) (toward : Option Nat) (s : Nat) : Bool :=
  match toward with
  | some t => Nat.beq t s
  | none => !Nat.beq marker s

def mayAck : Option Nat → Option Nat → Nat → Bool
  | some x, t, h => reachesFor x t h
  | none, _, _ => false

def ackable (r : List Entry) (h n : Nat) : Option Entry → Bool
  | some (Entry.marks _ _ _) =>
      seated r h && ((!acked r n && !letGo r n) && mayAck (holder r n) (toward r n) h)
  | some (Entry.arrives _) => false
  | some (Entry.says _) => false
  | some (Entry.acks _ _) => false
  | some (Entry.releases _ _ _) => false
  | none => false

def apart : Option Nat → Nat → Bool
  | some t, h => !Nat.beq t h
  | none, _ => true

def mayRelease (h : Nat) (t : Option Nat) : Option Nat → Bool
  | some x => Nat.beq x h && apart t h
  | none => false

def releasable (r : List Entry) (h n : Nat) (t : Option Nat) : Option Entry → Bool
  | some (Entry.marks _ _ _) => seated r h && (!letGo r n && mayRelease h t (holder r n))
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
  | Entry.releases h n t => releasable r h n t (entryAt r n)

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

theorem holding_moves_only_at_an_ack_or_at_the_making (n j : Nat) (e : Entry) (x : Option Nat)
    (moved : stepHolder n j e x ≠ x) :
    (∃ a, e = Entry.acks a n) ∨ (∃ m w t, e = Entry.marks m w t ∧ j = n) := by
  cases e with
  | arrives s => exact absurd rfl moved
  | says s => exact absurd rfl moved
  | marks m w t =>
      cases hb : Nat.beq j n with
      | true => exact Or.inr ⟨m, w, t, rfl, Nat.eq_of_beq_eq_true hb⟩
      | false => exact absurd (by show either (Nat.beq j n) (some m) x = x; rw [hb]; rfl) moved
  | acks a k =>
      cases hb : Nat.beq k n with
      | true => exact Or.inl ⟨a, by rw [Nat.eq_of_beq_eq_true hb]⟩
      | false => exact absurd (by show either (Nat.beq k n) (some a) x = x; rw [hb]; rfl) moved
  | releases s k t => exact absurd rfl moved

theorem holding_moves_only_at_a_handshake (r : List Entry) (n : Nat) (e : Entry)
    (moved : holder (r ++ [e]) n ≠ holder r n) :
    (∃ a, e = Entry.acks a n) ∨ (∃ m w t, e = Entry.marks m w t ∧ 1 + r.length = n) :=
  holding_moves_only_at_an_ack_or_at_the_making n (1 + r.length) e (holder r n)
    (by
      intro same
      apply moved
      show holderGo n (r ++ [e]) 1 none = holderGo n r 1 none
      rw [the_holder_reads_the_last_entry n r 1 none e]
      exact same)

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
    (notMark : ∀ m w t, e ≠ Entry.marks m w t) : (holder (move r e) n).isSome = (holder r n).isSome := by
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
                      have hs : mayAck (holder r k) (toward r k) a = true :=
                        the_second_of_two (the_second_of_two hk)
                      revert hs
                      cases holder r k with
                      | none => intro hs; cases hs
                      | some _ => intro _; rfl
      | releases s k t => rfl

-- release (2026-12-02): the product has one more entry, a release of an end by a seat, with an optional toward, and
-- the two kinds differ, as its kernel folds them (lib/everyoneishere/room.rb in everyoneishere). a release toward a
-- seat is a pass: the end stays open, un-acked and pointed, the holder before stays recorded, and only the seat
-- pointed to may ack it, holding it once it does. a bare release lets the end go: its holder stays recorded and no
-- later ack takes it. so no release moves the holder, and the custody law above stands as it stood; what a release
-- ends is the ack (a pass) or the end's openness (a bare release), and each has its own reading beside the holder's.
-- who may release (the same day, later, after the kernel and this assay were asked the same moves and parted on one):
-- the holder, and only the holder. once taken, an end is the taker's until they release it toward someone; no one
-- takes it from them, the one who marked it included. so the toward is kept apart from one seat, the releaser, who is
-- the holder; and a withdrawal is the holder's to make: on theDay the marker's is refused, and the taker's lets it go

def theDayReleased : List Entry := moves theDay [Entry.releases 2 4 (some 1)]
def thePassTaken : List Entry := moves theDayReleased [Entry.acks 2 4, Entry.acks 1 4, Entry.acks 1 4]
def thePassAwaited : List Entry :=
  moves theDay [Entry.releases 2 4 (some 9), Entry.acks 9 4, Entry.arrives 9, Entry.acks 1 4, Entry.acks 9 4]
def theDayWithdrawn : List Entry := moves theDay [Entry.releases 1 4 none, Entry.releases 2 4 none]
def theWithdrawnAsked : List Entry :=
  moves theDayWithdrawn [Entry.acks 1 4, Entry.acks 2 4, Entry.releases 2 4 (some 1), Entry.releases 1 4 none]

#guard acked theDay 4 == true
#guard toward theDay 4 == some 2
#guard admit theDay (Entry.releases 2 4 (some 2)) == false
#guard admit theDay (Entry.releases 1 4 (some 2)) == false
#guard admit theDay (Entry.releases 1 4 (some 1)) == false
#guard admit theDay (Entry.releases 1 4 (some 3)) == false
#guard admit theDay (Entry.releases 1 4 none) == false
#guard admit theDay (Entry.releases 2 4 none) == true
#guard admit theDayReleased (Entry.releases 1 4 none) == false
#guard admit theDayReleased (Entry.releases 2 4 (some 3)) == true
#guard admit thePassTaken (Entry.releases 1 4 none) == true
#guard admit thePassTaken (Entry.releases 2 4 none) == false
#guard theDayReleased.length == 6
#guard holder theDayReleased 4 == some 2
#guard acked theDayReleased 4 == false
#guard toward theDayReleased 4 == some 1
#guard letGo theDayReleased 4 == false
#guard admit theDayReleased (Entry.acks 2 4) == false
#guard admit theDayReleased (Entry.acks 1 4) == true
#guard thePassTaken.length == 7
#guard holder thePassTaken 4 == some 1
#guard acked thePassTaken 4 == true
#guard thePassAwaited.length == 8
#guard holder thePassAwaited 4 == some 9
#guard theDayWithdrawn.length == 6
#guard letGo theDayWithdrawn 4 == true
#guard holder theDayWithdrawn 4 == some 2
#guard admit theDayWithdrawn (Entry.acks 1 4) == false
#guard admit theDayWithdrawn (Entry.acks 2 4) == false
#guard admit theDayWithdrawn (Entry.releases 2 4 (some 1)) == false
#guard admit theDayWithdrawn (Entry.releases 1 4 none) == false
#guard theWithdrawnAsked.length == 6
#guard letGo theWithdrawnAsked 4 == true
#guard holder theWithdrawnAsked 4 == some 2
#guard heldCount theDayReleased == markCount theDayReleased
#guard heldCount thePassTaken == markCount thePassTaken
#guard heldCount theDayWithdrawn == markCount theDayWithdrawn

theorem the_first_of_two {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

theorem a_reading_reads_the_last_entry {X : Type} (step : Nat → Entry → X → X) :
    ∀ (r : List Entry) (i : Nat) (x : X) (e : Entry),
      readGo step (r ++ [e]) i x = step (i + r.length) e (readGo step r i x)
  | [], i, x, e => rfl
  | d :: r, i, x, e => by
      show readGo step (r ++ [e]) (i + 1) (step i d x) = step (i + (r.length + 1)) e (readGo step r (i + 1) (step i d x))
      rw [a_reading_reads_the_last_entry step r (i + 1) (step i d x) e, Nat.add_right_comm, Nat.add_assoc]

theorem the_tape_keeps_its_entries : ∀ (r : List Entry) (n : Nat) (d e : Entry),
    entryAt r n = some d → entryAt (r ++ [e]) n = some d
  | [], _, _, _, h => nomatch h
  | _ :: _, 0, _, _, h => nomatch h
  | _ :: _, 1, _, _, h => h
  | _ :: r, n + 2, d, e, h => the_tape_keeps_its_entries r (n + 1) d e h

theorem the_next_place_is_empty : ∀ r : List Entry, entryAt r (r.length + 1) = none
  | [] => rfl
  | _ :: r => the_next_place_is_empty r

theorem a_release_seats_no_one (s k : Nat) (t : Option Nat) (h : Nat) :
    ∀ r : List Entry, seated (r ++ [Entry.releases s k t]) h = seated r h
  | [] => rfl
  | Entry.arrives a :: r => congrArg (fun b => Nat.beq a h || b) (a_release_seats_no_one s k t h r)
  | Entry.says _ :: r => a_release_seats_no_one s k t h r
  | Entry.marks _ _ _ :: r => a_release_seats_no_one s k t h r
  | Entry.acks _ _ :: r => a_release_seats_no_one s k t h r
  | Entry.releases _ _ _ :: r => a_release_seats_no_one s k t h r

theorem an_admitted_move_is_appended (r : List Entry) (e : Entry) (ok : admit r e = true) : move r e = r ++ [e] := by
  show keepIf (admit r e) (r ++ [e]) r = r ++ [e]
  rw [ok]
  rfl

theorem a_release_moves_no_holding (n j s k : Nat) (t x : Option Nat) :
    stepHolder n j (Entry.releases s k t) x = x := sorry

theorem a_release_leaves_the_holder_recorded (r : List Entry) (s k n : Nat) (t : Option Nat) :
    holder (r ++ [Entry.releases s k t]) n = holder r n := sorry

theorem a_pass_is_a_pointer_not_a_transfer (r : List Entry) (s k n : Nat) (t : Option Nat) :
    holder (move r (Entry.releases s k t)) n = holder r n := by
  show holder (keepIf (admit r (Entry.releases s k t)) (r ++ [Entry.releases s k t]) r) n = holder r n
  cases admit r (Entry.releases s k t) with
  | false => rfl
  | true => exact a_release_leaves_the_holder_recorded r s k n t

theorem a_pass_points_the_end (r : List Entry) (s n t : Nat) :
    toward (r ++ [Entry.releases s n (some t)]) n = some t := by
  show readGo (stepToward n) (r ++ [Entry.releases s n (some t)]) 1 none = some t
  rw [a_reading_reads_the_last_entry (stepToward n) r 1 none (Entry.releases s n (some t))]
  show either (Nat.beq n n) (some t) (readGo (stepToward n) r 1 none) = some t
  rw [a_number_is_its_own n]
  rfl

theorem a_pass_unacks_the_end (r : List Entry) (s n t : Nat) :
    acked (r ++ [Entry.releases s n (some t)]) n = false := by
  show readGo (stepAcked n) (r ++ [Entry.releases s n (some t)]) 1 false = false
  rw [a_reading_reads_the_last_entry (stepAcked n) r 1 false (Entry.releases s n (some t))]
  show (!Nat.beq n n && readGo (stepAcked n) r 1 false) = false
  rw [a_number_is_its_own n]
  rfl

theorem a_pass_lets_nothing_go (r : List Entry) (s k n t : Nat) :
    letGo (r ++ [Entry.releases s k (some t)]) n = letGo r n := sorry

theorem a_bare_release_lets_the_end_go (r : List Entry) (s n : Nat) :
    letGo (r ++ [Entry.releases s n none]) n = true := by
  show readGo (stepLetGo n) (r ++ [Entry.releases s n none]) 1 false = true
  rw [a_reading_reads_the_last_entry (stepLetGo n) r 1 false (Entry.releases s n none)]
  show (Nat.beq n n || readGo (stepLetGo n) r 1 false) = true
  rw [a_number_is_its_own n]
  rfl

theorem an_admitted_release_is_of_an_open_end_and_points_away (r : List Entry) (s n : Nat) (t : Option Nat)
    (ok : admit r (Entry.releases s n t) = true) :
    (∃ m w u, entryAt r n = some (Entry.marks m w u)) ∧ letGo r n = false ∧
      ∃ x, holder r n = some x ∧ apart t x = true ∧ apart t s = true := by
  have ok' : releasable r s n t (entryAt r n) = true := ok
  cases hd : entryAt r n with
  | none => rw [hd] at ok'; cases ok'
  | some d =>
      rw [hd] at ok'
      cases d with
      | arrives _ => cases ok'
      | says _ => cases ok'
      | acks _ _ => cases ok'
      | releases _ _ _ => cases ok'
      | marks m w u =>
          have rest : (!letGo r n && mayRelease s t (holder r n)) = true := the_second_of_two ok'
          have may : mayRelease s t (holder r n) = true := the_second_of_two rest
          have opn : (!letGo r n) = true := the_first_of_two rest
          refine ⟨⟨m, w, u, rfl⟩, ?_, ?_⟩
          · cases hg : letGo r n with
            | false => rfl
            | true => rw [hg] at opn; cases opn
          · cases hx : holder r n with
            | none => rw [hx] at may; cases may
            | some x =>
                rw [hx] at may
                have both : (Nat.beq x s && apart t s) = true := may
                have xs : x = s := Nat.eq_of_beq_eq_true (the_first_of_two both)
                rw [xs]
                exact ⟨s, rfl, the_second_of_two both, the_second_of_two both⟩

theorem only_the_holder_releases (r : List Entry) (s n : Nat) (t : Option Nat)
    (ok : admit r (Entry.releases s n t) = true) : holder r n = some s := by
  have ok' : releasable r s n t (entryAt r n) = true := ok
  cases hd : entryAt r n with
  | none => rw [hd] at ok'; cases ok'
  | some d =>
      rw [hd] at ok'
      cases d with
      | arrives _ => cases ok'
      | says _ => cases ok'
      | acks _ _ => cases ok'
      | releases _ _ _ => cases ok'
      | marks m w u =>
          have may : mayRelease s t (holder r n) = true := the_second_of_two (the_second_of_two ok')
          cases hx : holder r n with
          | none => rw [hx] at may; cases may
          | some x =>
              rw [hx] at may
              have both : (Nat.beq x s && apart t s) = true := may
              rw [Nat.eq_of_beq_eq_true (the_first_of_two both)]

theorem no_one_releases_what_another_holds (r : List Entry) (s n x : Nat) (t : Option Nat)
    (held : holder r n = some x) (other : x ≠ s) : admit r (Entry.releases s n t) = false := by
  cases ha : admit r (Entry.releases s n t) with
  | false => rfl
  | true =>
      have same : some x = some s := held.symm.trans (only_the_holder_releases r s n t ha)
      exact absurd (Option.some.inj same) other

theorem the_holder_releases_an_open_end_pointing_away (r : List Entry) (s n m w : Nat) (u t : Option Nat)
    (here : seated r s = true) (made : entryAt r n = some (Entry.marks m w u)) (opn : letGo r n = false)
    (held : holder r n = some s) (away : apart t s = true) : admit r (Entry.releases s n t) = true := by
  show releasable r s n t (entryAt r n) = true
  rw [made]
  show (seated r s && (!letGo r n && mayRelease s t (holder r n))) = true
  rw [here, opn, held]
  show (true && (!false && (Nat.beq s s && apart t s))) = true
  rw [a_number_is_its_own s, away]
  rfl

theorem the_one_pointed_to_does_not_hold_by_the_pointing (r : List Entry) (s n t : Nat)
    (ok : admit r (Entry.releases s n (some t)) = true) :
    holder (move r (Entry.releases s n (some t))) n ≠ some t := by
  rw [a_pass_is_a_pointer_not_a_transfer r s n n (some t)]
  have ⟨_, _, x, hx, away, _⟩ := an_admitted_release_is_of_an_open_end_and_points_away r s n (some t) ok
  rw [hx]
  intro same
  have apartness : (!Nat.beq t x) = true := away
  rw [Option.some.inj same, a_number_is_its_own t] at apartness
  cases apartness

theorem a_pass_leaves_the_end_open_unacked_and_pointed (r : List Entry) (s n t : Nat)
    (ok : admit r (Entry.releases s n (some t)) = true) :
    toward (move r (Entry.releases s n (some t))) n = some t ∧
      acked (move r (Entry.releases s n (some t))) n = false ∧
      letGo (move r (Entry.releases s n (some t))) n = false := by
  rw [an_admitted_move_is_appended r (Entry.releases s n (some t)) ok]
  exact ⟨a_pass_points_the_end r s n t, a_pass_unacks_the_end r s n t,
    (a_pass_lets_nothing_go r s n n t).trans
      (an_admitted_release_is_of_an_open_end_and_points_away r s n (some t) ok).2.1⟩

theorem after_a_pass_the_ack_is_the_pointers (r : List Entry) (s n t h : Nat)
    (ok : admit r (Entry.releases s n (some t)) = true) :
    admit (move r (Entry.releases s n (some t))) (Entry.acks h n) = (seated r h && Nat.beq t h) := by
  rw [an_admitted_move_is_appended r (Entry.releases s n (some t)) ok]
  have ⟨⟨m, w, u, made⟩, opn, x, hx, _, _⟩ :=
    an_admitted_release_is_of_an_open_end_and_points_away r s n (some t) ok
  show ackable (r ++ [Entry.releases s n (some t)]) h n (entryAt (r ++ [Entry.releases s n (some t)]) n) = _
  rw [the_tape_keeps_its_entries r n (Entry.marks m w u) (Entry.releases s n (some t)) made]
  show (seated (r ++ [Entry.releases s n (some t)]) h &&
    ((!acked (r ++ [Entry.releases s n (some t)]) n && !letGo (r ++ [Entry.releases s n (some t)]) n) &&
      mayAck (holder (r ++ [Entry.releases s n (some t)]) n) (toward (r ++ [Entry.releases s n (some t)]) n) h)) = _
  rw [a_release_seats_no_one s n (some t) h r, a_pass_unacks_the_end r s n t, a_pass_lets_nothing_go r s n n t, opn,
    a_release_leaves_the_holder_recorded r s n n (some t), hx, a_pass_points_the_end r s n t]
  rfl

theorem after_a_pass_exactly_the_one_pointed_to_may_ack (r : List Entry) (s n t h : Nat)
    (ok : admit r (Entry.releases s n (some t)) = true) :
    admit (move r (Entry.releases s n (some t))) (Entry.acks h n) = true ↔ h = t ∧ seated r t = true := by
  rw [after_a_pass_the_ack_is_the_pointers r s n t h ok]
  constructor
  · intro both
    have th : t = h := Nat.eq_of_beq_eq_true (the_second_of_two both)
    rw [th]
    exact ⟨rfl, the_first_of_two both⟩
  · intro both
    rw [both.1, both.2, a_number_is_its_own t]
    rfl

theorem the_one_pointed_to_holds_once_it_acks (r : List Entry) (s n t : Nat)
    (ok : admit r (Entry.releases s n (some t)) = true) (here : seated r t = true) :
    holder (moves r [Entry.releases s n (some t), Entry.acks t n]) n = some t := by
  have ack : admit (move r (Entry.releases s n (some t))) (Entry.acks t n) = true :=
    (after_a_pass_exactly_the_one_pointed_to_may_ack r s n t t ok).mpr ⟨rfl, here⟩
  show holder (move (move r (Entry.releases s n (some t))) (Entry.acks t n)) n = some t
  rw [an_admitted_move_is_appended (move r (Entry.releases s n (some t))) (Entry.acks t n) ack]
  show holderGo n (move r (Entry.releases s n (some t)) ++ [Entry.acks t n]) 1 none = some t
  rw [the_holder_reads_the_last_entry n (move r (Entry.releases s n (some t))) 1 none (Entry.acks t n)]
  show either (Nat.beq n n) (some t) (holderGo n (move r (Entry.releases s n (some t))) 1 none) = some t
  rw [a_number_is_its_own n]
  rfl

theorem no_ack_takes_a_let_go_end (r : List Entry) (h n : Nat) (done : letGo r n = true) :
    admit r (Entry.acks h n) = false := by
  show ackable r h n (entryAt r n) = false
  cases entryAt r n with
  | none => rfl
  | some d =>
      cases d with
      | arrives _ => rfl
      | says _ => rfl
      | acks _ _ => rfl
      | releases _ _ _ => rfl
      | marks _ _ _ =>
          show (seated r h && ((!acked r n && !letGo r n) && mayAck (holder r n) (toward r n) h)) = false
          rw [done]
          cases seated r h <;> cases acked r n <;> rfl

theorem no_release_moves_a_let_go_end (r : List Entry) (s n : Nat) (t : Option Nat) (done : letGo r n = true) :
    admit r (Entry.releases s n t) = false := by
  show releasable r s n t (entryAt r n) = false
  cases entryAt r n with
  | none => rfl
  | some d =>
      cases d with
      | arrives _ => rfl
      | says _ => rfl
      | acks _ _ => rfl
      | releases _ _ _ => rfl
      | marks m _ _ =>
          show (seated r s && (!letGo r n && mayRelease s t (holder r n))) = false
          rw [done]
          cases seated r s <;> rfl

theorem a_move_keeps_the_entries (r : List Entry) (e : Entry) (n : Nat) (d : Entry) (made : entryAt r n = some d) :
    entryAt (move r e) n = some d := by
  show entryAt (keepIf (admit r e) (r ++ [e]) r) n = some d
  cases admit r e with
  | false => exact made
  | true => exact the_tape_keeps_its_entries r n d e made

theorem a_let_go_end_stays_let_go_at_a_move (r : List Entry) (e : Entry) (n : Nat) (d : Entry)
    (made : entryAt r n = some d) (done : letGo r n = true) : letGo (move r e) n = true := by
  show letGo (keepIf (admit r e) (r ++ [e]) r) n = true
  cases admit r e with
  | false => exact done
  | true =>
      show readGo (stepLetGo n) (r ++ [e]) 1 false = true
      rw [a_reading_reads_the_last_entry (stepLetGo n) r 1 false e]
      show stepLetGo n (1 + r.length) e (letGo r n) = true
      rw [done]
      cases e with
      | arrives _ => rfl
      | says _ => rfl
      | acks _ _ => rfl
      | releases _ k t =>
          cases t with
          | some _ => rfl
          | none =>
              show (Nat.beq k n || true) = true
              cases Nat.beq k n <;> rfl
      | marks _ _ _ =>
          show (!Nat.beq (1 + r.length) n && true) = true
          cases hb : Nat.beq (1 + r.length) n with
          | false => rfl
          | true =>
              have empty := the_next_place_is_empty r
              rw [Nat.add_comm, Nat.eq_of_beq_eq_true hb, made] at empty
              cases empty

theorem a_let_go_end_stays_let_go (n : Nat) (d : Entry) : ∀ (es r : List Entry),
    entryAt r n = some d → letGo r n = true → letGo (moves r es) n = true
  | [], _, _, done => done
  | e :: es, r, made, done =>
      a_let_go_end_stays_let_go n d es (move r e) (a_move_keeps_the_entries r e n d made)
        (a_let_go_end_stays_let_go_at_a_move r e n d made done)

theorem no_later_ack_takes_a_bare_release (r : List Entry) (s n : Nat)
    (ok : admit r (Entry.releases s n none) = true) (es : List Entry) (h : Nat) :
    admit (moves (move r (Entry.releases s n none)) es) (Entry.acks h n) = false := by
  have ⟨⟨m, w, u, made⟩, _, _⟩ := an_admitted_release_is_of_an_open_end_and_points_away r s n none ok
  rw [an_admitted_move_is_appended r (Entry.releases s n none) ok]
  exact no_ack_takes_a_let_go_end (moves (r ++ [Entry.releases s n none]) es) h n
    (a_let_go_end_stays_let_go n (Entry.marks m w u) es (r ++ [Entry.releases s n none])
      (the_tape_keeps_its_entries r n (Entry.marks m w u) (Entry.releases s n none) made)
      (a_bare_release_lets_the_end_go r s n))

theorem letting_go_happens_only_at_a_bare_release (n j : Nat) (e : Entry) (now : stepLetGo n j e false = true) :
    ∃ s, e = Entry.releases s n none := by
  cases e with
  | arrives _ => cases now
  | says _ => cases now
  | acks _ _ => cases now
  | marks _ _ _ =>
      have bad : (!Nat.beq j n && false) = true := now
      cases hj : Nat.beq j n <;> rw [hj] at bad <;> cases bad
  | releases s k t =>
      cases t with
      | some _ => cases now
      | none =>
          have bad : (Nat.beq k n || false) = true := now
          cases hb : Nat.beq k n with
          | true => exact ⟨s, by rw [Nat.eq_of_beq_eq_true hb]⟩
          | false => rw [hb] at bad; cases bad

theorem an_end_is_let_go_only_at_a_bare_release (r : List Entry) (e : Entry) (n : Nat)
    (was : letGo r n = false) (now : letGo (move r e) n = true) : ∃ s, e = Entry.releases s n none := by
  revert now
  show letGo (keepIf (admit r e) (r ++ [e]) r) n = true → _
  cases admit r e with
  | false =>
      intro now
      have bad : letGo r n = true := now
      rw [was] at bad
      cases bad
  | true =>
      intro now
      have last : stepLetGo n (1 + r.length) e (letGo r n) = true :=
        (a_reading_reads_the_last_entry (stepLetGo n) r 1 false e).symm.trans now
      rw [was] at last
      exact letting_go_happens_only_at_a_bare_release n (1 + r.length) e last

theorem an_ack_is_undone_only_by_a_pass_or_at_the_making (n j : Nat) (e : Entry)
    (undone : stepAcked n j e true = false) :
    (∃ s t, e = Entry.releases s n (some t)) ∨ (∃ m w t, e = Entry.marks m w t ∧ j = n) := by
  cases e with
  | arrives _ => cases undone
  | says _ => cases undone
  | acks _ k =>
      have bad : (Nat.beq k n || true) = false := undone
      cases hk : Nat.beq k n <;> rw [hk] at bad <;> cases bad
  | marks m w t =>
      have bad : (!Nat.beq j n && true) = false := undone
      cases hb : Nat.beq j n with
      | true => exact Or.inr ⟨m, w, t, rfl, Nat.eq_of_beq_eq_true hb⟩
      | false => rw [hb] at bad; cases bad
  | releases s k t =>
      cases t with
      | none => cases undone
      | some t =>
          have bad : (!Nat.beq k n && true) = false := undone
          cases hb : Nat.beq k n with
          | true => exact Or.inl ⟨s, t, by rw [Nat.eq_of_beq_eq_true hb]⟩
          | false => rw [hb] at bad; cases bad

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
  | releases _ _ _ => rfl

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

def kernel : Machine Entry (List Entry) := ⟨List Entry, [], move, fun r => r⟩

-- inertness (2026-12-02): "doesn't react, stable in any environment", asked of the product's kernel in algebra. the
-- capability graph is a machine in Face's sense: its states are tapes, its letters entries, its step `move`, and a
-- word of entries acts by `park` (the assay's `moves`); admission is read off the step, since a refusal is exactly
-- where the step rests. the product's own word for the inert state is rest: a seat is at rest when it holds nothing
-- open (lib/everyoneishere/room/ends.rb in everyoneishere: "nothing becomes yours because someone pointed at you").
-- so the environment of a seat is every move by another seat, and its face is its home, what it holds open: a seat at
-- rest is inert there (Inert.inert), no word of the others' is heard: custody is the kernel's, and that holds at the
-- kernel's layer. of an end, what the kernel itself keeps still is the end let go: no move takes it, and every reading
-- of it stands, its own holder included. an end balanced by an answer is another layer's, said further down, where
-- `balanced` stands (the assay has no `answers` entry, and at the kernel's face such an end reads open)

theorem the_moves_are_the_kernels_park : ∀ (es r : List Entry), moves r es = park kernel r es
  | [], _ => rfl
  | e :: es, r => the_moves_are_the_kernels_park es (move r e)

theorem one_more_is_not_the_same : ∀ (r : List Entry) (e : Entry), r ++ [e] ≠ r
  | [], _, h => nomatch h
  | _ :: r, e, h => one_more_is_not_the_same r e (List.cons.inj h).2

theorem a_refusal_is_where_the_step_rests (r : List Entry) (e : Entry) : admit r e = false ↔ move r e = r := by
  constructor
  · intro no
    show keepIf (admit r e) (r ++ [e]) r = r
    rw [no]
    rfl
  · intro same
    cases ha : admit r e with
    | false => rfl
    | true => exact absurd ((an_admitted_move_is_appended r e ha).symm.trans same) (one_more_is_not_the_same r e)

def mover : Entry → Nat
  | Entry.arrives s => s
  | Entry.says s => s
  | Entry.marks s _ _ => s
  | Entry.acks s _ => s
  | Entry.releases s _ _ => s

def anothers (s : Nat) (e : Entry) : Bool := !Nat.beq (mover e) s

def heldBy (s : Nat) : Option Nat → Bool
  | some x => Nat.beq x s
  | none => false

def holdsOpen (r : List Entry) (s n : Nat) : Bool := heldBy s (holder r n) && !letGo r n

def homeFace (s : Nat) : Face := ⟨List Entry, Nat, Bool, fun r n => holdsOpen r s n⟩

def atRest (r : List Entry) (s : Nat) : Prop := ∀ n, holdsOpen r s n = false

def holdsNoneUpTo (r : List Entry) (s : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => !holdsOpen r s (k + 1) && holdsNoneUpTo r s k

def restsOn (r : List Entry) (s : Nat) : Bool := holdsNoneUpTo r s r.length

theorem a_step_of_anothers_hands_no_one_an_end (s n j : Nat) (e : Entry) (x : Option Nat) (b : Bool)
    (other : anothers s e = true) (free : (heldBy s x && !b) = false) :
    (heldBy s (stepHolder n j e x) && !stepLetGo n j e b) = false := by
  cases e with
  | arrives _ => exact free
  | says _ => exact free
  | marks m w t =>
      have o : (!Nat.beq m s) = true := other
      show (heldBy s (either (Nat.beq j n) (some m) x) && !(!Nat.beq j n && b)) = false
      cases Nat.beq j n with
      | false => exact free
      | true =>
          show (Nat.beq m s && !(false && b)) = false
          cases hm : Nat.beq m s with
          | false => rfl
          | true => rw [hm] at o; cases o
  | acks a k =>
      have o : (!Nat.beq a s) = true := other
      show (heldBy s (either (Nat.beq k n) (some a) x) && !b) = false
      cases Nat.beq k n with
      | false => exact free
      | true =>
          show (Nat.beq a s && !b) = false
          cases hm : Nat.beq a s with
          | false => rfl
          | true => rw [hm] at o; cases o
  | releases a k t =>
      cases t with
      | some _ => exact free
      | none =>
          show (heldBy s x && !(Nat.beq k n || b)) = false
          revert free
          cases heldBy s x with
          | false => intro _; rfl
          | true =>
              cases b with
              | false => intro free; cases free
              | true => intro _; cases Nat.beq k n <;> rfl

theorem no_move_of_anothers_hands_a_seat_an_end (r : List Entry) (e : Entry) (s n : Nat)
    (other : anothers s e = true) (free : holdsOpen r s n = false) : holdsOpen (move r e) s n = false := by
  show holdsOpen (keepIf (admit r e) (r ++ [e]) r) s n = false
  cases admit r e with
  | false => exact free
  | true =>
      show (heldBy s (holderGo n (r ++ [e]) 1 none) && !readGo (stepLetGo n) (r ++ [e]) 1 false) = false
      rw [the_holder_reads_the_last_entry n r 1 none e, a_reading_reads_the_last_entry (stepLetGo n) r 1 false e]
      exact a_step_of_anothers_hands_no_one_an_end s n (1 + r.length) e (holder r n) (letGo r n) other free

theorem no_word_of_the_others_hands_a_seat_an_end (s n : Nat) : ∀ (es r : List Entry),
    among (anothers s) es = true → holdsOpen r s n = false → holdsOpen (moves r es) s n = false
  | [], _, _, free => free
  | e :: es, r, others, free =>
      no_word_of_the_others_hands_a_seat_an_end s n es (move r e) (the_second_of_both others)
        (no_move_of_anothers_hands_a_seat_an_end r e s n (the_first_of_both others) free)

theorem a_seat_at_rest_is_inert (r : List Entry) (s : Nat) (rest : atRest r s) :
    inert (homeFace s) kernel (fun r => r) (anothers s) r :=
  what_rests_at_every_step_is_inert (homeFace s) kernel (fun r => r) (anothers s) (fun r => atRest r s)
    (fun r e hr he n => no_move_of_anothers_hands_a_seat_an_end r e s n he (hr n))
    (fun r e hr he n => (no_move_of_anothers_hands_a_seat_an_end r e s n he (hr n)).trans (hr n).symm)
    r rest

theorem a_seat_at_rest_stays_at_rest_whatever_the_others_do (r : List Entry) (s : Nat) (rest : atRest r s)
    (es : List Entry) (others : among (anothers s) es = true) : atRest (moves r es) s :=
  fun n => no_word_of_the_others_hands_a_seat_an_end s n es r others (rest n)

theorem at_rest_the_others_words_pass (r : List Entry) (s : Nat) (rest : atRest r s) (a b : List Entry)
    (ha : among (anothers s) a = true) (hb : among (anothers s) b = true) :
    alike (homeFace s) (moves r (a ++ b)) (moves r (b ++ a)) := by
  rw [the_moves_are_the_kernels_park (a ++ b) r, the_moves_are_the_kernels_park (b ++ a) r]
  exact at_an_inert_state_any_two_words_pass (homeFace s) kernel (fun r => r) (anothers s) r
    (a_seat_at_rest_is_inert r s rest) a b ha hb

def touches (n j : Nat) : Entry → Bool
  | Entry.marks _ _ _ => Nat.beq j n
  | Entry.acks _ k => Nat.beq k n
  | Entry.releases _ k _ => Nat.beq k n
  | Entry.arrives _ => false
  | Entry.says _ => false

def standing (r : List Entry) (n : Nat) : (Option Nat × Option Nat) × (Bool × Bool) :=
  ((holder r n, toward r n), (acked r n, letGo r n))

def endFace (n : Nat) : Face := ⟨List Entry, Unit, (Option Nat × Option Nat) × (Bool × Bool), fun r _ => standing r n⟩

def endLetGo (r : List Entry) (n : Nat) : Prop := (∃ d, entryAt r n = some d) ∧ letGo r n = true

theorem an_entry_that_does_not_touch_an_end_leaves_it (n j : Nat) (e : Entry) (x p : Option Nat) (a g : Bool)
    (off : touches n j e = false) :
    stepHolder n j e x = x ∧ stepToward n j e p = p ∧ stepAcked n j e a = a ∧ stepLetGo n j e g = g := by
  cases e with
  | arrives _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | says _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | marks m w t =>
      have off' : Nat.beq j n = false := off
      refine ⟨?_, ?_, ?_, ?_⟩
      · show either (Nat.beq j n) (some m) x = x
        rw [off']
        rfl
      · show either (Nat.beq j n) t p = p
        rw [off']
        rfl
      · show (!Nat.beq j n && a) = a
        rw [off']
        rfl
      · show (!Nat.beq j n && g) = g
        rw [off']
        rfl
  | acks h k =>
      have off' : Nat.beq k n = false := off
      refine ⟨?_, rfl, ?_, rfl⟩
      · show either (Nat.beq k n) (some h) x = x
        rw [off']
        rfl
      · show (Nat.beq k n || a) = a
        rw [off']
        rfl
  | releases h k t =>
      have off' : Nat.beq k n = false := off
      cases t with
      | none =>
          refine ⟨rfl, rfl, rfl, ?_⟩
          show (Nat.beq k n || g) = g
          rw [off']
          rfl
      | some t =>
          refine ⟨rfl, ?_, ?_, rfl⟩
          · show either (Nat.beq k n) (some t) p = p
            rw [off']
            rfl
          · show (!Nat.beq k n && a) = a
            rw [off']
            rfl

theorem no_admitted_move_touches_an_end_let_go (r : List Entry) (e : Entry) (n : Nat) (d : Entry)
    (made : entryAt r n = some d) (done : letGo r n = true) (ok : admit r e = true) :
    touches n (1 + r.length) e = false := by
  cases e with
  | arrives _ => rfl
  | says _ => rfl
  | marks m w t =>
      show Nat.beq (1 + r.length) n = false
      cases hb : Nat.beq (1 + r.length) n with
      | false => rfl
      | true =>
          have empty := the_next_place_is_empty r
          rw [Nat.add_comm, Nat.eq_of_beq_eq_true hb, made] at empty
          cases empty
  | acks h k =>
      show Nat.beq k n = false
      cases hb : Nat.beq k n with
      | false => rfl
      | true =>
          rw [Nat.eq_of_beq_eq_true hb, no_ack_takes_a_let_go_end r h n done] at ok
          cases ok
  | releases h k t =>
      show Nat.beq k n = false
      cases hb : Nat.beq k n with
      | false => rfl
      | true =>
          rw [Nat.eq_of_beq_eq_true hb, no_release_moves_a_let_go_end r h n t done] at ok
          cases ok

theorem an_end_let_go_stands_at_a_move (r : List Entry) (e : Entry) (n : Nat) (d : Entry)
    (made : entryAt r n = some d) (done : letGo r n = true) : standing (move r e) n = standing r n := by
  show standing (keepIf (admit r e) (r ++ [e]) r) n = standing r n
  cases ha : admit r e with
  | false => rfl
  | true =>
      have ⟨h1, h2, h3, h4⟩ := an_entry_that_does_not_touch_an_end_leaves_it n (1 + r.length) e (holder r n)
        (toward r n) (acked r n) (letGo r n) (no_admitted_move_touches_an_end_let_go r e n d made done ha)
      show ((holderGo n (r ++ [e]) 1 none, readGo (stepToward n) (r ++ [e]) 1 none),
        (readGo (stepAcked n) (r ++ [e]) 1 false, readGo (stepLetGo n) (r ++ [e]) 1 false)) = standing r n
      rw [the_holder_reads_the_last_entry n r 1 none e, a_reading_reads_the_last_entry (stepToward n) r 1 none e,
        a_reading_reads_the_last_entry (stepAcked n) r 1 false e,
        a_reading_reads_the_last_entry (stepLetGo n) r 1 false e]
      show ((stepHolder n (1 + r.length) e (holder r n), stepToward n (1 + r.length) e (toward r n)),
        (stepAcked n (1 + r.length) e (acked r n), stepLetGo n (1 + r.length) e (letGo r n))) = standing r n
      rw [h1, h2, h3, h4]
      rfl

theorem an_end_let_go_is_inert (r : List Entry) (n : Nat) (rest : endLetGo r n) :
    inert (endFace n) kernel (fun r => r) (fun _ => true) r :=
  what_rests_at_every_step_is_inert (endFace n) kernel (fun r => r) (fun _ => true) (fun r => endLetGo r n)
    (fun r e hr _ => hr.1.elim fun d made =>
      ⟨⟨d, a_move_keeps_the_entries r e n d made⟩, a_let_go_end_stays_let_go_at_a_move r e n d made hr.2⟩)
    (fun r e hr _ _ => hr.1.elim fun d made => an_end_let_go_stands_at_a_move r e n d made hr.2)
    r rest

theorem no_move_takes_an_end_let_go (r : List Entry) (n : Nat) (rest : endLetGo r n) (es : List Entry)
    (h : Nat) (t : Option Nat) :
    admit (moves r es) (Entry.acks h n) = false ∧ admit (moves r es) (Entry.releases h n t) = false :=
  rest.1.elim fun d made =>
    ⟨no_ack_takes_a_let_go_end (moves r es) h n (a_let_go_end_stays_let_go n d es r made rest.2),
     no_release_moves_a_let_go_end (moves r es) h n t (a_let_go_end_stays_let_go n d es r made rest.2)⟩

-- the reading (2026-12-02, later): an end at rest is two things, at two layers. everyoneishere's model.md, "Measure:
-- the readings", says which: "**Open, balanced.** An end is balanced when it's answered (or, if it carries an amount,
-- paid in full), or when it's let go. Computed, never stored, and nothing in the kernel depends on it." so balance is
-- a reading, and the kernel does not consult it. where an end is let go the two layers coincide, and the kernel's own
-- fact is above (`an_end_let_go_is_inert`). where an end is balanced by an answer they do not: it reads balanced, and
-- goes on reading balanced whatever is done, and the kernel still admits the ack of the seat it reaches for, which
-- moves the holding and no balance. the kernel is right to: to anyone reading the end, an ack on what is already at
-- rest is closer to new inquiry than to an ack, and that is a reading's or a frame's to say. the assay has no
-- `answers` entry, so that an end was answered is carried here as a bit from outside, which is what it is to the
-- kernel; over words of these five entries the bit cannot move (that answers only accumulate is the product's, read
-- in lib/everyoneishere/room.rb, and not proved here). theAsk is the tape only a file can carry
-- (file/answered-unacked/toward-2 in the product's vectors), up to its answer

def balanced (answered : Bool) (r : List Entry) (n : Nat) : Bool := answered || letGo r n

def balanceFace (answered : Bool) (n : Nat) : Face := ⟨List Entry, Unit, Bool, fun r _ => balanced answered r n⟩

theorem what_reads_balanced_reads_balanced_whatever_is_done (answered : Bool) (r : List Entry) (n : Nat) (d : Entry)
    (made : entryAt r n = some d) (even : balanced answered r n = true) :
    inert (balanceFace answered n) kernel (fun r => r) (fun _ => true) r := by
  intro w _ _
  show balanced answered (park kernel r w) n = balanced answered r n
  rw [← the_moves_are_the_kernels_park w r, even]
  cases answered with
  | true => rfl
  | false => exact a_let_go_end_stays_let_go n d w r made even

theorem a_later_ack_moves_the_holding_and_no_balance (answered : Bool) (r : List Entry) (h n : Nat)
    (ok : admit r (Entry.acks h n) = true) :
    holder (move r (Entry.acks h n)) n = some h ∧
      balanced answered (move r (Entry.acks h n)) n = balanced answered r n := by
  rw [an_admitted_move_is_appended r (Entry.acks h n) ok]
  refine ⟨?_, ?_⟩
  · show holderGo n (r ++ [Entry.acks h n]) 1 none = some h
    rw [the_holder_reads_the_last_entry n r 1 none (Entry.acks h n)]
    show either (Nat.beq n n) (some h) (holderGo n r 1 none) = some h
    rw [a_number_is_its_own n]
    rfl
  · show (answered || readGo (stepLetGo n) (r ++ [Entry.acks h n]) 1 false) = (answered || letGo r n)
    rw [a_reading_reads_the_last_entry (stepLetGo n) r 1 false (Entry.acks h n)]
    rfl

def theAsk : List Entry :=
  moves [] [Entry.arrives 1, Entry.arrives 2, Entry.arrives 3, Entry.says 1, Entry.says 2, Entry.marks 1 4 (some 2)]
def theAskTaken : List Entry := moves theAsk [Entry.acks 2 6]
def theAskReadsBalanced : Bool := balanced true theAsk 6
def theAskTakenReadsBalanced : Bool := balanced true theAskTaken 6

#guard holder theAsk 6 == some 1
#guard acked theAsk 6 == false
#guard theAskReadsBalanced == true
#guard admit theAsk (Entry.acks 2 6) == true
#guard admit theAsk (Entry.acks 3 6) == false
#guard holder theAskTaken 6 == some 2
#guard acked theAskTaken 6 == true
#guard theAskTakenReadsBalanced == true

theorem what_an_answer_balances_the_kernel_still_moves :
    ¬ inert (endFace 6) kernel (fun r => r) (fun _ => true) theAsk :=
  fun h => nomatch congrArg (fun x : (Option Nat × Option Nat) × (Bool × Bool) => heldBy 1 x.1.1)
    (h [Entry.acks 2 6] rfl ())

theorem a_seat_at_rest_in_two_rooms_is_at_rest_where_they_meet (r r' : List Entry) (s : Nat)
    (rest : atRest r s) (rest' : atRest r' s) :
    inert (pairFace (homeFace s) (homeFace s) (fun x : List Entry × List Entry => x.1) (fun x => x.2))
      (meet kernel kernel admit admit) (fun x => x) (anothers s) (r, r') :=
  two_inert_states_meet_inert (homeFace s) (homeFace s) kernel kernel admit admit (fun r => r) (fun r => r)
    (anothers s) r r' (a_seat_at_rest_is_inert r s rest) (a_seat_at_rest_is_inert r' s rest')

-- rest as it is computed (restsOn, a walk over the places on the tape) is rest as it is stated (atRest, of every
-- number), on any tape the moves wrote: such a tape holds nothing at a place it does not have

theorem the_last_place_holds_the_last_entry : ∀ (r : List Entry) (e : Entry), entryAt (r ++ [e]) (r.length + 1) = some e
  | [], _ => rfl
  | _ :: r, e => the_last_place_holds_the_last_entry r e

theorem an_empty_place_was_empty (r : List Entry) (e : Entry) (n : Nat) (h : entryAt (r ++ [e]) n = none) :
    entryAt r n = none := by
  cases hd : entryAt r n with
  | none => rfl
  | some d =>
      rw [the_tape_keeps_its_entries r n d e hd] at h
      cases h

theorem a_move_holds_nothing_off_the_tape (r : List Entry) (e : Entry)
    (snd : ∀ n, entryAt r n = none → holder r n = none) :
    ∀ n, entryAt (move r e) n = none → holder (move r e) n = none := by
  intro n
  show entryAt (keepIf (admit r e) (r ++ [e]) r) n = none → holder (keepIf (admit r e) (r ++ [e]) r) n = none
  cases ha : admit r e with
  | false => exact snd n
  | true =>
      intro hn'
      have hn : entryAt (r ++ [e]) n = none := hn'
      have empty : entryAt r n = none := an_empty_place_was_empty r e n hn
      show holderGo n (r ++ [e]) 1 none = none
      rw [the_holder_reads_the_last_entry n r 1 none e]
      show stepHolder n (1 + r.length) e (holder r n) = none
      rw [snd n empty]
      cases e with
      | arrives _ => rfl
      | says _ => rfl
      | releases _ _ _ => rfl
      | marks m w t =>
          show either (Nat.beq (1 + r.length) n) (some m) none = none
          cases hb : Nat.beq (1 + r.length) n with
          | false => rfl
          | true =>
              have last := the_last_place_holds_the_last_entry r (Entry.marks m w t)
              rw [Nat.add_comm, Nat.eq_of_beq_eq_true hb, hn] at last
              cases last
      | acks a k =>
          show either (Nat.beq k n) (some a) none = none
          cases hb : Nat.beq k n with
          | false => rfl
          | true =>
              have ha' : ackable r a k (entryAt r k) = true := ha
              rw [Nat.eq_of_beq_eq_true hb, empty] at ha'
              cases ha'

theorem a_written_tape_holds_nothing_off_itself : ∀ (es r : List Entry),
    (∀ n, entryAt r n = none → holder r n = none) → ∀ n, entryAt (moves r es) n = none → holder (moves r es) n = none
  | [], _, snd => snd
  | e :: es, r, snd => a_written_tape_holds_nothing_off_itself es (move r e) (a_move_holds_nothing_off_the_tape r e snd)

theorem a_place_on_the_tape_is_within_it : ∀ (r : List Entry) (n : Nat) (d : Entry),
    entryAt r n = some d → ∃ j, r.length = n + j
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => nomatch h
  | _ :: r, 1, _, _ => ⟨r.length, Nat.add_comm r.length 1⟩
  | _ :: r, n + 2, d, h =>
      (a_place_on_the_tape_is_within_it r (n + 1) d h).elim fun j hj =>
        ⟨j, (congrArg (· + 1) hj).trans (Nat.add_right_comm (n + 1) j 1)⟩

theorem what_is_walked_is_every_place_up_to_it (r : List Entry) (s : Nat) : ∀ (j n : Nat),
    holdsNoneUpTo r s (n + j) = true → n = 0 ∨ holdsOpen r s n = false
  | 0, 0, _ => Or.inl rfl
  | 0, n + 1, walked => by
      have here : (!holdsOpen r s (n + 1)) = true := the_first_of_two walked
      cases hh : holdsOpen r s (n + 1) with
      | false => exact Or.inr rfl
      | true => rw [hh] at here; cases here
  | j + 1, n, walked => what_is_walked_is_every_place_up_to_it r s j n (the_second_of_two walked)

theorem what_rests_on_a_written_tape_is_at_rest (es : List Entry) (s : Nat)
    (computed : restsOn (moves [] es) s = true) : atRest (moves [] es) s := by
  intro n
  cases hd : entryAt (moves [] es) n with
  | none =>
      show (heldBy s (holder (moves [] es) n) && !letGo (moves [] es) n) = false
      rw [a_written_tape_holds_nothing_off_itself es [] (fun _ _ => rfl) n hd]
      rfl
  | some d =>
      have ⟨j, hj⟩ := a_place_on_the_tape_is_within_it (moves [] es) n d hd
      have walked : holdsNoneUpTo (moves [] es) s (n + j) = true := by
        rw [← hj]
        exact computed
      cases what_is_walked_is_every_place_up_to_it (moves [] es) s j n walked with
      | inr free => exact free
      | inl zero =>
          rw [zero, no_entry_sits_at_zero] at hd
          cases hd

theorem a_seat_the_tape_reads_at_rest_is_inert (es : List Entry) (s : Nat)
    (computed : restsOn (moves [] es) s = true) :
    inert (homeFace s) kernel (fun r => r) (anothers s) (moves [] es) :=
  a_seat_at_rest_is_inert (moves [] es) s (what_rests_on_a_written_tape_is_at_rest es s computed)

-- the candidate, tested: a move that commutes with every move (the center). at the tape's own face it holds what is
-- refused everywhere and no arrival, since the tape keeps the order of everything it admits; and at a seat's home it
-- fails wherever an end is offered, since two who may take it cannot both. so the room reacts, at its open ends, and
-- what is inert in it is a state (rest), not a move. the loop (everyoneishere model.md) is rest reached with no pair
-- mutual: three handoffs, each seat taking one end and giving one, as rock, paper, scissors each beat one and lose one

theorem the_tape_hears_the_order_of_two_arrivals :
    ¬ passes tapeFace kernel (fun r => r) [Entry.arrives 1] [Entry.arrives 2] := by
  intro h
  have hb := congrArg (fun o : Option Entry => seated o.toList 1) (h [] [] (1 : Nat))
  nomatch hb

theorem an_arrival_is_not_central : ¬ central tapeFace kernel (fun r => r) [Entry.arrives 1] :=
  fun h => the_tape_hears_the_order_of_two_arrivals (h [Entry.arrives 2])

theorem a_mark_of_no_place_is_refused (r : List Entry) (h : Nat) (t : Option Nat) :
    move r (Entry.marks h 0 t) = r := by
  show keepIf (seated r h && saidBy h (entryAt r 0)) (r ++ [Entry.marks h 0 t]) r = r
  rw [no_entry_sits_at_zero r]
  cases seated r h <;> rfl

theorem what_is_refused_everywhere_is_silent (h : Nat) (t : Option Nat) :
    silent tapeFace kernel (fun r => r) [Entry.marks h 0 t] := by
  intro r w p
  show entryAt (park kernel (move r (Entry.marks h 0 t)) w) p = entryAt (park kernel r w) p
  rw [a_mark_of_no_place_is_refused r h t]

def theOffer : List Entry :=
  moves [] [Entry.arrives 1, Entry.arrives 2, Entry.arrives 3, Entry.says 1, Entry.marks 1 4 none]
def theOfferTakenByTwo : List Entry := moves theOffer [Entry.acks 2 5, Entry.acks 3 5]
def theOfferTakenByThree : List Entry := moves theOffer [Entry.acks 3 5, Entry.acks 2 5]

#guard admit theOffer (Entry.acks 2 5) == true
#guard admit theOffer (Entry.acks 3 5) == true
#guard admit (move theOffer (Entry.acks 2 5)) (Entry.acks 3 5) == false
#guard admit (move theOffer (Entry.acks 3 5)) (Entry.acks 2 5) == false
#guard holder theOfferTakenByTwo 5 == some 2
#guard holder theOfferTakenByThree 5 == some 3
#guard holdsOpen theOfferTakenByTwo 2 5 == true
#guard holdsOpen theOfferTakenByThree 2 5 == false

theorem an_offer_is_where_the_room_reacts :
    ¬ passes (homeFace 2) kernel (fun r => r) [Entry.acks 2 5] [Entry.acks 3 5] := by
  intro h
  have hb := h theOffer [] (5 : Nat)
  nomatch hb

def handoffsFrom : List Entry → List Entry → List (Nat × Nat)
  | _, [] => []
  | r, Entry.acks a k :: es => (holder r k).toList.map (fun x => (x, a)) ++ handoffsFrom (r ++ [Entry.acks a k]) es
  | r, Entry.arrives s :: es => handoffsFrom (r ++ [Entry.arrives s]) es
  | r, Entry.says s :: es => handoffsFrom (r ++ [Entry.says s]) es
  | r, Entry.marks s w t :: es => handoffsFrom (r ++ [Entry.marks s w t]) es
  | r, Entry.releases s k t :: es => handoffsFrom (r ++ [Entry.releases s k t]) es

def handoffs (r : List Entry) : List (Nat × Nat) := handoffsFrom [] r

def gave (s : Nat) (hs : List (Nat × Nat)) : Nat := (hs.filter fun h => Nat.beq h.1 s).length
def took (s : Nat) (hs : List (Nat × Nat)) : Nat := (hs.filter fun h => Nat.beq h.2 s).length
def someoneGaveBack (hs : List (Nat × Nat)) : Bool :=
  hs.any fun h => hs.any fun k => Nat.beq k.1 h.2 && Nat.beq k.2 h.1

def theLoop : List Entry :=
  moves [] [Entry.arrives 1, Entry.arrives 2, Entry.arrives 3, Entry.says 1, Entry.marks 1 4 none, Entry.acks 2 5,
    Entry.releases 2 5 (some 3), Entry.acks 3 5, Entry.releases 3 5 (some 1), Entry.acks 1 5]
def theLoopLetGo : List Entry := moves theLoop [Entry.releases 1 5 none]
def theLoopHandoffs : List (Nat × Nat) := handoffs theLoop

#guard theLoop.length == 10
#guard theLoopHandoffs == [(1, 2), (2, 3), (3, 1)]
#guard someoneGaveBack theLoopHandoffs == false
#guard gave 1 theLoopHandoffs == took 1 theLoopHandoffs
#guard gave 2 theLoopHandoffs == took 2 theLoopHandoffs
#guard gave 3 theLoopHandoffs == took 3 theLoopHandoffs
#guard restsOn theLoop 2 == true
#guard restsOn theLoop 3 == true
#guard restsOn theLoop 1 == false
#guard restsOn theLoopLetGo 1 == true
#guard restsOn theDay 1 == true
#guard restsOn theDay 2 == false
#guard restsOn theDayWithdrawn 2 == true
#guard admit theLoopLetGo (Entry.acks 2 5) == false
#guard admit theLoopLetGo (Entry.releases 1 5 (some 2)) == false

end EveryoneIsHere
