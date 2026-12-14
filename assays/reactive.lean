import Face
import Inert
open Room Face Inert
set_option autoImplicit false

-- a room that reacts, built to be caught (2026-12-02). it is the product's assay's kernel (assays/everyoneishere.lean:
-- the same entries, the same readings, the same admission) with two rules bent, and nothing else changed:
--   a pass is a transfer    a release toward a seat makes that seat the holder at once (stepHolder), where the
--                           product's leaves the releaser holding until the seat acks: here something becomes yours
--                           because someone pointed at you
--   a let-go end is taken   an ack no longer asks whether the end was let go (ackable)
-- so a seat at rest is stirred by another's move, and an end at rest changes hands. the rows below say so in algebra
-- (neither is inert, by the same definitions the product's rows cite), and `tools/counter inert` says so of the vectors
-- this room writes (assays/reactive.capabilities.jsonl, written by `tools/counter inert --write-reactive` from these
-- defs): a check of inertness that passes this room has stopped checking

namespace Reactive.Treaty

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
  | Entry.releases _ k (some t), h => either (Nat.beq k n) (some t) h
  | Entry.releases _ _ none, h => h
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
      seated r h && (!acked r n && mayAck (holder r n) (toward r n) h)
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

def kernel : Machine Entry (List Entry) := ⟨List Entry, [], move, fun r => r⟩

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

def holdsNoneUpTo (r : List Entry) (s : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => !holdsOpen r s (k + 1) && holdsNoneUpTo r s k

def restsOn (r : List Entry) (s : Nat) : Bool := holdsNoneUpTo r s r.length

def standing (r : List Entry) (n : Nat) : (Option Nat × Option Nat) × (Bool × Bool) :=
  ((holder r n, toward r n), (acked r n, letGo r n))

def endFace (n : Nat) : Face := ⟨List Entry, Unit, (Option Nat × Option Nat) × (Bool × Bool), fun r _ => standing r n⟩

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

def theOffer : List Entry := moves [] [Entry.arrives 1, Entry.arrives 2, Entry.says 1, Entry.marks 1 3 none]
def thePass : List Entry := moves theOffer [Entry.releases 1 4 (some 2)]
def theOfferLetGo : List Entry := moves theOffer [Entry.releases 1 4 none]
def theLetGoTaken : List Entry := moves theOfferLetGo [Entry.acks 2 4]

def twoRestsAtTheOffer : Bool := restsOn theOffer 2
def twoRestsAfterThePass : Bool := restsOn thePass 2
def thePassIsAnothers : Bool := among (anothers 2) [Entry.releases 1 4 (some 2)]
def theHolderLetGo : Option Nat := holder theOfferLetGo 4
def theHolderOnceTaken : Option Nat := holder theLetGoTaken 4

#guard twoRestsAtTheOffer == true
#guard thePassIsAnothers == true
#guard twoRestsAfterThePass == false
#guard holder thePass 4 == some 2
#guard letGo theOfferLetGo 4 == true
#guard admit theOfferLetGo (Entry.acks 2 4) == true
#guard theHolderLetGo == some 1
#guard theHolderOnceTaken == some 2

theorem a_pass_that_transfers_stirs_a_seat_at_rest :
    ¬ inert (homeFace 2) kernel (fun r => r) (anothers 2) theOffer :=
  fun h => nomatch h [Entry.releases 1 4 (some 2)] rfl (4 : Nat)

theorem a_let_go_end_that_is_taken_is_not_inert :
    ¬ inert (endFace 4) kernel (fun r => r) (fun _ => true) theOfferLetGo :=
  fun h => nomatch congrArg (fun x : (Option Nat × Option Nat) × (Bool × Bool) => heldBy 1 x.1.1)
    (h [Entry.acks 2 4] rfl ())

end Reactive.Treaty
