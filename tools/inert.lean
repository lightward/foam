/-! inert: the capability graph a set of vectors describes, read for inertness.

the vectors are a kernel's own answers, one JSON line a tape (everyoneishere's bin/capabilities writes the product's;
`tools/counter inert --write-reactive` writes the reactive room's from assays/reactive.lean): the entries, the moves the
kernel admitted from there, and the kernel's own readings — every end as it stands, the seats at rest, and both again
after each admitted move. nothing here decides what rest is; a line's `rest` and `ends` are the kernel's word.

what is asked of the graph, each a reading of these lines and nothing more:
  rest, of a seat    for every tape, every seat the kernel reads at rest, every admitted move by another seat: is the
                     seat still at rest after it? (Inert.inert at the seat's home, one step at a time; that one step at
                     every resting state is every word is Inert.what_rests_at_every_step_is_inert)
  rest, of an end    for every tape, every end the kernel reads balanced, every admitted move: is any move taken on
                     the end, and does the end read the same after? one answer is not a witness but the boundary
                     between two layers, and is reported as that: an end balanced by an answer and never acked, the
                     ack of the seat it reaches for admitted, and after it the end held by that seat, acked, and
                     balanced as it was. balance is a reading ("Computed, never stored, and nothing in the kernel
                     depends on it", everyoneishere's model.md, "Measure: the readings"), so the kernel is right not
                     to refuse that ack: the holding moves and no reading of rest does. anything else on an end at
                     rest is a witness: a move on an end let go, a release of a balanced end, an ack after which
                     the end reads open or let go or reaches elsewhere, another's move that rereads it
  the squares        wherever the vectors hold both tapes one move on: do two admitted moves pass each other (each
                     still admitted after the other, the same readings either way, the two new places renumbered)?
                     the candidate was that inert is central, commuting with everything; a move that does not pass
                     another is a reaction, and the property asked is that every reaction is between two moves on one
                     open end. a reaction anywhere else is a witness
  the readings       (the product's vectors only) the kernel's readings against the assay's own `holder`, `acked`,
                     `toward`, `letGo` and `restsOn`, on the tape and after every admitted move: the theorems are about
                     the assay's readings, so this is where they meet the product's word. on tapes with answers the
                     assay has no entry for what balanced the end, and the count of what it reads differently is the gap
  rest, unreturned   (the product's vectors only; a count, never a witness) tapes on which every seat is at rest though
                     an end changed hands and no one gave back to the one they took from: rest is a seat holding
                     nothing, not a pair made even, and a cycle of handoffs with no mutual pair reaches it
  the page's line    (a contrast, never a witness) a home says "at rest" only when nothing reaches for the seat
                     untaken either; that line is stirred by another's move by design, and the count says how often

it is not a module: `tools/inert.sh` writes an assay's own text above this body, opens its namespace where `ASSAY` stands
below, and runs the two as one file, so the readings compared are the assay's by construction. it is a reading: what
it says holds of these lines, as of this run, and of nothing else -/

namespace InertReading
open Lean (Json)
open ASSAY

deriving instance BEq for Entry

inductive Said where
  | arrives (s : Nat)
  | says (s : Nat)
  | marks (s w : Nat) (t : Option Nat) (amount : Option Nat)
  | acks (s n : Nat)
  | releases (s n : Nat) (t : Option Nat)
  | answers (s n w : Nat) (amount : Option Nat)
  deriving BEq, Hashable

def entryOf : Said → Entry
  | .arrives s => Entry.arrives s
  | .says s => Entry.says s
  | .marks s w t _ => Entry.marks s w t
  | .acks s n => Entry.acks s n
  | .releases s n t => Entry.releases s n t
  | .answers s _ _ _ => Entry.arrives s

def isAnswer : Said → Bool
  | .answers _ _ _ _ => true
  | _ => false

def kindOf : Said → String
  | .arrives _ => "arrives"
  | .says _ => "says"
  | .marks _ _ _ _ => "marks"
  | .acks _ _ => "acks"
  | .releases _ _ _ => "releases"
  | .answers _ _ _ _ => "answers"

def moverOf : Said → Nat
  | .arrives s => s
  | .says s => s
  | .marks s _ _ _ => s
  | .acks s _ => s
  | .releases s _ _ => s
  | .answers s _ _ _ => s

def endOf : Said → Option Nat
  | .acks _ n => some n
  | .releases _ n _ => some n
  | .answers _ n _ _ => some n
  | _ => none

def amountWord : Option Nat → String
  | some a => s!" (amount {a})"
  | none => ""

def Said.say : Said → String
  | .arrives s => s!"s{s} arrives"
  | .says s => s!"s{s} says"
  | .marks s w (some t) a => s!"s{s} marks #{w} toward s{t}{amountWord a}"
  | .marks s w none a => s!"s{s} marks #{w} toward no one{amountWord a}"
  | .acks s n => s!"s{s} acks #{n}"
  | .releases s n (some t) => s!"s{s} releases #{n} toward s{t}"
  | .releases s n none => s!"s{s} lets #{n} go"
  | .answers s n w a => s!"s{s} answers #{n} with #{w}{amountWord a}"

def sayTape (p : List Said) : String :=
  match p with
  | [] => "(empty)"
  | _ => ", ".intercalate ((List.range p.length).zip p |>.map fun (i, x) => s!"#{i + 1} {x.say}")

def natAt (a : Array Json) (i : Nat) : Except String Nat := (a.getD i Json.null).getNat?

def optNatAt (a : Array Json) (i : Nat) : Except String (Option Nat) :=
  let j := a.getD i Json.null
  if j.isNull then pure none else some <$> j.getNat?

def saidOf (j : Json) : Except String Said := do
  let a ← j.getArr?
  match ← (a.getD 0 Json.null).getStr? with
  | "arrives" => return .arrives (← natAt a 1)
  | "says" => return .says (← natAt a 1)
  | "marks" => return .marks (← natAt a 1) (← natAt a 2) (← optNatAt a 3) (← optNatAt a 4)
  | "acks" => return .acks (← natAt a 1) (← natAt a 2)
  | "releases" => return .releases (← natAt a 1) (← natAt a 2) (← optNatAt a 3)
  | "answers" => return .answers (← natAt a 1) (← natAt a 2) (← natAt a 3) (← optNatAt a 4)
  | other => throw s!"{other} is no kind of entry"

def saidsOf (j : Json) : Except String (List Said) := do (← j.getArr?).toList.mapM saidOf

/-- an end as the kernel reads it: [end, holder, acked, toward|null, let go, open] -/
structure EndRead where
  n : Nat
  holder : Nat
  acked : Bool
  toward : Option Nat
  letGo : Bool
  isOpen : Bool
  deriving BEq

def endReadOf (j : Json) : Except String EndRead := do
  let a ← j.getArr?
  return { n := ← natAt a 0, holder := ← natAt a 1, acked := ← (a.getD 2 Json.null).getBool?, toward := ← optNatAt a 3,
           letGo := ← (a.getD 4 Json.null).getBool?, isOpen := ← (a.getD 5 Json.null).getBool? }

def endReadsOf (j : Json) : Except String (List EndRead) := do (← j.getArr?).toList.mapM endReadOf

def natsOf (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)

structure Line where
  id : String
  entries : List Said
  seats : List Nat
  admitted : List Said
  ends : List EndRead
  resting : List Nat
  after : List (List EndRead × List Nat)

def lineOf (j : Json) : Except String Line := do
  let after ← (← (← j.getObjVal? "after").getArr?).toList.mapM fun x => do
    let pair ← x.getArr?
    return (← endReadsOf (pair.getD 0 Json.null), ← natsOf (pair.getD 1 Json.null))
  return {
    id := ← (← j.getObjVal? "id").getStr?
    entries := ← saidsOf (← j.getObjVal? "tape")
    seats := ← natsOf (← j.getObjVal? "seats")
    admitted := ← saidsOf (← j.getObjVal? "admitted")
    ends := ← endReadsOf (← j.getObjVal? "ends")
    resting := ← natsOf (← j.getObjVal? "rest")
    after }

/-- the ends once a move is made: those the line says are new or read differently, over the rest as they stood -/
def endsAfter (before changed : List EndRead) : List EndRead :=
  changed ++ before.filter fun e => !changed.any (·.n == e.n)

def sameEnds (a b : List EndRead) : Bool :=
  a.length == b.length && a.all fun e => b.any (· == e)

def sameSeats (a b : List Nat) : Bool :=
  a.all b.contains && b.all a.contains

def sayEnd (e : EndRead) : String :=
  let reach := match e.toward with
    | some t => s!"reaching for s{t}"
    | none => "reaching for no one"
  s!"#{e.n} held by s{e.holder}, {if e.acked then "acked" else "not acked"}, {reach}, " ++
    s!"{if e.letGo then "let go" else "not let go"}, {if e.isOpen then "open" else "balanced"}"

def howBalanced (e : EndRead) : String := if e.letGo then "let go" else "balanced, not let go"

def standingWord (e : EndRead) : String :=
  if !e.isOpen then "at rest" else if e.acked then "open, acked" else "open, not acked"

structure Seen where
  count : Nat
  size : Nat
  id : String
  told : String

abbrev Seens := Std.HashMap String Seen

def Seens.note (t : Seens) (cls : String) (size : Nat) (id : String) (told : Unit → String) : Seens :=
  match t[cls]? with
  | none => t.insert cls { count := 1, size, id, told := told () }
  | some x =>
      if size < x.size then t.insert cls { count := x.count + 1, size, id, told := told () }
      else t.insert cls { x with count := x.count + 1 }

def Seens.total (t : Seens) : Nat := t.fold (fun n _ x => n + x.count) 0

def sortedSeens (t : Seens) : List (String × Seen) := (t.toArray.qsort fun a b => a.1 < b.1).toList

def printSeens (t : Seens) (indent : String) : IO Unit := do
  for (cls, x) in sortedSeens t do
    IO.println s!"{indent}{cls}: {x.count}"
    IO.println s!"{indent}  the shortest, {x.id}: {x.told}"

/-- a home's own line: at rest, and nothing open reaching for the seat untaken (lib/everyoneishere/room/view.rb) -/
def pageRest (s : Nat) (ends : List EndRead) (resting : List Nat) : Bool :=
  resting.contains s && !ends.any fun e => e.isOpen && !e.acked && e.toward == some s

def twoKinds (a b : Said) : String :=
  let x := kindOf a
  let y := kindOf b
  if x ≤ y then s!"{x} × {y}" else s!"{y} × {x}"

def markPlaces (r : List Entry) : List Nat :=
  (List.range r.length).filterMap fun i => match (r.drop i).head? with
    | some (Entry.marks _ _ _) => some (i + 1)
    | _ => none

/-- one end, the kernel's reading against the assay's -/
def endAgrees (r : List Entry) (e : EndRead) : Bool :=
  holder r e.n == some e.holder && acked r e.n == e.acked && toward r e.n == e.toward && letGo r e.n == e.letGo &&
    (!letGo r e.n) == e.isOpen

def sayAssayEnd (r : List Entry) (n : Nat) : String :=
  let who := match holder r n with
    | some x => s!"held by s{x}"
    | none => "held by no one"
  let reach := match toward r n with
    | some t => s!"reaching for s{t}"
    | none => "reaching for no one"
  s!"#{n} {who}, {if acked r n then "acked" else "not acked"}, {reach}, {if letGo r n then "let go" else "not let go"}"

structure Reading where
  path : String
  system : String
  tapes : Nat := 0
  moves : Nat := 0
  seatAsked : Nat := 0
  seatInside : Nat := 0
  seatStirred : Seens := {}
  endAsked : Nat := 0
  endsAtRest : Nat := 0
  endStirred : Seens := {}
  boundary : Seens := {}
  squares : Nat := 0
  passed : Seens := {}
  reactions : Seens := {}
  offOpen : Seens := {}
  compared : Bool := false
  freeTapes : Nat := 0
  endsCompared : Nat := 0
  seatsCompared : Nat := 0
  stepsCompared : Nat := 0
  readingsParted : Seens := {}
  answerTapes : Nat := 0
  gapEnds : Nat := 0
  gapEndsOf : Nat := 0
  gapSeats : Nat := 0
  gapSeatsOf : Nat := 0
  gapExample : Option (Nat × String) := none
  allRest : Nat := 0
  restMoved : Nat := 0
  restUnreturned : Seens := {}
  restCycles : Seens := {}
  pageAsked : Nat := 0
  pageStirred : Seens := {}

def Reading.reactions_ (x : Reading) : Nat := x.seatStirred.total + x.endStirred.total + x.offOpen.total

def Reading.witnesses (x : Reading) : Nat := x.reactions_ + x.readingsParted.total

def readFile (path : String) : IO Reading := do
  let lines := (← IO.FS.lines path).toList.filter (· != "")
  let some first := lines.head? | throw (IO.userError s!"inert: {path} is empty")
  let header ← IO.ofExcept (Json.parse first)
  let system := (header.getObjValAs? String "system").toOption.getD "everyoneishere"
  let all ← (lines.drop 1).mapM fun l => IO.ofExcept (Json.parse l >>= lineOf)
  let mut index : Std.HashMap (List Said) Line := {}
  for v in all do index := index.insert v.entries v
  let mut x : Reading := { path, system, compared := system == "everyoneishere" }
  for v in all do
    let size := v.entries.length
    let made := v.admitted.zip v.after
    x := { x with tapes := x.tapes + 1, moves := x.moves + made.length }
    let answerFree := !v.entries.any isAnswer
    -- rest, of a seat
    for (m, (changed, restAfter)) in made do
      for s in v.resting do
        if s != moverOf m then
          x := { x with seatAsked := x.seatAsked + 1 }
          if answerFree && !isAnswer m then x := { x with seatInside := x.seatInside + 1 }
          if !restAfter.contains s then
            let now := (endsAfter v.ends changed).filter fun e => e.isOpen && e.holder == s
            x := { x with seatStirred := x.seatStirred.note s!"a seat at rest · holding after another's {kindOf m}" size v.id fun _ =>
              s!"{sayTape v.entries}; s{s} is at rest; then {m.say}, and " ++
                (if now.isEmpty then s!"the kernel no longer reads s{s} at rest" else s!"s{s} holds {", ".intercalate (now.map sayEnd)}") }
    -- rest, of an end
    for e in v.ends do
      if !e.isOpen then
        x := { x with endsAtRest := x.endsAtRest + 1 }
        for (m, (changed, _)) in made do
          x := { x with endAsked := x.endAsked + 1 }
          let taken := endOf m == some e.n
          let reread := changed.find? (·.n == e.n)
          let layered := match m, reread with
            | .acks s k, some now =>
                k == e.n && !e.letGo && !e.acked && now.holder == s && now.acked && !now.letGo && !now.isOpen &&
                  now.toward == e.toward
            | _, _ => false
          if layered then
            x := { x with boundary := x.boundary.note "an end balanced by an answer, never acked · the ack of the seat it reaches for is admitted, and moves the holding and no balance" size v.id fun _ =>
              s!"{sayTape v.entries}; the end stands {sayEnd e}; then {m.say}" ++
                (match reread with
                 | some now => s!", and it stands {sayEnd now}"
                 | none => "") }
          else if taken || reread.isSome then
            let what := (if taken then s!"{kindOf m} admitted on it" else s!"another's {kindOf m}") ++
              (if reread.isSome then ", and it reads differently after" else ", and it reads the same after")
            x := { x with endStirred := x.endStirred.note s!"an end at rest ({howBalanced e}) · {what}" size v.id fun _ =>
              s!"{sayTape v.entries}; the end stands {sayEnd e}; then {m.say}" ++
                (match reread with
                 | some now => s!", and it stands {sayEnd now}"
                 | none => "") }
    -- the squares
    let next (m : Said) : Option Line :=
      match index[v.entries ++ [m]]? with
      | some l => some l
      | none => match m with
          | .answers s n _ _ => index[v.entries ++ [m, .acks s n]]?
          | _ => none
    let stepped := made.filterMap fun (m, _) => (next m).map fun l => (m, l)
    for (a, la) in stepped do
      for (b, lb) in stepped do
        if kindOf a < kindOf b || (kindOf a == kindOf b && hash a < hash b) then
          x := { x with squares := x.squares + 1 }
          let bThen := la.admitted.contains b
          let aThen := lb.admitted.contains a
          let outcome : Option String :=
            if !bThen && !aThen then some "each forecloses the other"
            else if !bThen || !aThen then some "one forecloses the other"
            else
              let wa := la.entries.length - size
              let wb := lb.entries.length - size
              let renumber (n : Nat) : Nat := if n ≤ size then n else if n ≤ size + wa then n + wb else n - wa
              match (la.admitted.zip la.after).find? (·.1 == b), (lb.admitted.zip lb.after).find? (·.1 == a) with
              | some (_, (cab, rab)), some (_, (cba, rba)) =>
                  let eab := (endsAfter la.ends cab).map fun e => { e with n := renumber e.n }
                  let eba := endsAfter lb.ends cba
                  if sameEnds eab eba && sameSeats rab rba then none else some "the order is read"
              | _, _ => some "the order is read"
          let shared := match endOf a, endOf b with
            | some n, some k => if n == k then v.ends.find? (·.n == n) else none
            | _, _ => none
          let site := match shared with
            | some e => s!"on one end, {standingWord e}"
            | none => "on no one end"
          let told := fun (_ : Unit) => s!"{sayTape v.entries}; the two moves: {a.say}; {b.say}"
          match outcome with
          | none => x := { x with passed := x.passed.note s!"{twoKinds a b} · {site}" size v.id told }
          | some outcome =>
              let cls := s!"{twoKinds a b} · {site} · {outcome}"
              x := { x with reactions := x.reactions.note cls size v.id told }
              let onOpen := match shared with
                | some e => e.isOpen
                | none => false
              if !onOpen then x := { x with offOpen := x.offOpen.note cls size v.id told }
    -- the page's line
    for (m, (changed, restAfter)) in made do
      for s in v.seats do
        if s != moverOf m && pageRest s v.ends v.resting then
          x := { x with pageAsked := x.pageAsked + 1 }
          if !pageRest s (endsAfter v.ends changed) restAfter then
            x := { x with pageStirred := x.pageStirred.note s!"another's {kindOf m}" size v.id fun _ =>
              s!"{sayTape v.entries}; then {m.say}, and something reaches for s{s} untaken" }
    -- the readings, against the assay's
    if x.compared then
      let r := v.entries.map entryOf
      if answerFree then
        x := { x with freeTapes := x.freeTapes + 1 }
        if markPlaces r != v.ends.map (·.n) then
          x := { x with readingsParted := x.readingsParted.note "the ends on the tape" size v.id fun _ => sayTape v.entries }
        for e in v.ends do
          x := { x with endsCompared := x.endsCompared + 1 }
          if !endAgrees r e then
            x := { x with readingsParted := x.readingsParted.note "an end, on the tape" size v.id fun _ =>
              s!"{sayTape v.entries}; the kernel reads {sayEnd e}; the assay reads {sayAssayEnd r e.n}" }
        for s in v.seats do
          x := { x with seatsCompared := x.seatsCompared + 1 }
          if restsOn r s != v.resting.contains s then
            x := { x with readingsParted := x.readingsParted.note "a seat's rest, on the tape" size v.id fun _ =>
              s!"{sayTape v.entries}; the kernel reads s{s} {if v.resting.contains s then "at rest" else "holding"}, the assay the other" }
        if v.seats.all v.resting.contains then
          let hs := handoffs r
          let told := fun (_ : Unit) =>
            s!"{sayTape v.entries}; the handoffs: {", ".intercalate (hs.map fun h => s!"s{h.1} to s{h.2}")}"
          x := { x with allRest := x.allRest + 1 }
          if !hs.isEmpty then
            x := { x with restMoved := x.restMoved + 1 }
            if !someoneGaveBack hs then
              x := { x with restUnreturned := x.restUnreturned.note "no one gave back to the one they took from" size v.id told }
              if v.seats.all fun s => gave s hs == took s hs then
                x := { x with restCycles := x.restCycles.note "and every seat gave as many as it took (a cycle)" size v.id told }
        for (m, (changed, restAfter)) in made do
          if !isAnswer m then
            x := { x with stepsCompared := x.stepsCompared + 1 }
            let r' := r ++ [entryOf m]
            if !admit r (entryOf m) then
              x := { x with readingsParted := x.readingsParted.note "a move the kernel admits and the assay refuses" size v.id fun _ =>
                s!"{sayTape v.entries}; then {m.say}" }
            for e in changed do
              if !endAgrees r' e then
                x := { x with readingsParted := x.readingsParted.note "an end, after a move" size v.id fun _ =>
                  s!"{sayTape v.entries}; then {m.say}; the kernel reads {sayEnd e}; the assay reads {sayAssayEnd r' e.n}" }
            for s in v.seats do
              if restsOn r' s != restAfter.contains s then
                x := { x with readingsParted := x.readingsParted.note "a seat's rest, after a move" size v.id fun _ =>
                  s!"{sayTape v.entries}; then {m.say}; the kernel reads s{s} {if restAfter.contains s then "at rest" else "holding"}, the assay the other" }
      else
        x := { x with answerTapes := x.answerTapes + 1 }
        for e in v.ends do
          x := { x with gapEndsOf := x.gapEndsOf + 1 }
          if !endAgrees r e then
            x := { x with gapEnds := x.gapEnds + 1 }
            let better := match x.gapExample with
              | some (n, _) => decide (size < n)
              | none => true
            if better then
              x := { x with gapExample := some (size, s!"{v.id}: {sayTape v.entries}; the kernel reads {sayEnd e}; the assay reads {sayAssayEnd r e.n}") }
        for s in v.seats do
          x := { x with gapSeatsOf := x.gapSeatsOf + 1 }
          if restsOn r s != v.resting.contains s then x := { x with gapSeats := x.gapSeats + 1 }
  return x

def Reading.print (x : Reading) : IO Unit := do
  IO.println ""
  IO.println s!"{x.path} (the {x.system} kernel's own answers): {x.tapes} tapes, {x.moves} admitted moves, each with what the kernel reads after it"
  IO.println ""
  IO.println "rest, of a seat: a seat the kernel reads at rest, and an admitted move by another seat"
  IO.println s!"  asked {x.seatAsked} times (a tape, a seat at rest, another's move); the seat was no longer at rest after: {x.seatStirred.total}"
  if x.compared then
    IO.println s!"  {x.seatInside} of those are on answer-free tapes with no answer as the move (what the assay's theorem speaks of); {x.seatAsked - x.seatInside} involve an answer, and are readings only"
  printSeens x.seatStirred "  REACTS  "
  IO.println ""
  IO.println "rest, of an end: an end the kernel reads balanced, and any admitted move"
  IO.println s!"  asked {x.endAsked} times ({x.endsAtRest} ends at rest on their tapes, each against every admitted move there); a move was taken on the end, or it read differently after: {x.endStirred.total + x.boundary.total}"
  IO.println s!"  of those, at the boundary between the layers (balance is a reading, and the kernel does not consult it; never a witness): {x.boundary.total}"
  printSeens x.boundary "  BOUNDARY  "
  IO.println s!"  and off it (a witness): {x.endStirred.total}"
  printSeens x.endStirred "  REACTS  "
  IO.println ""
  IO.println "the squares: two admitted moves from one tape, where the vectors hold both tapes one move on"
  IO.println s!"  {x.squares} squares; in {x.passed.total} the two moves pass each other:"
  printSeens x.passed "    "
  IO.println s!"  in {x.reactions.total} they do not (a reaction):"
  printSeens x.reactions "    "
  IO.println s!"  reactions that are not between two moves on one open end: {x.offOpen.total}"
  printSeens x.offOpen "  REACTS  "
  if x.compared then
    IO.println ""
    IO.println "the readings, the kernel's against the assay's (holder, acked, toward, letGo, restsOn)"
    IO.println s!"  answer-free tapes: {x.freeTapes}; {x.endsCompared} ends and {x.seatsCompared} seats read on the tape, and both again after each of {x.stepsCompared} admitted moves; parted: {x.readingsParted.total}"
    printSeens x.readingsParted "  PARTED  "
    IO.println s!"  tapes with answers: {x.answerTapes}; the assay has no entry for an answer, so it is not held to these: of {x.gapEndsOf} ends it reads {x.gapEnds} differently, and of {x.gapSeatsOf} seats' rest, {x.gapSeats}"
    match x.gapExample with
    | some (_, told) => IO.println s!"    the shortest, {told}"
    | none => pure ()
  if x.compared then
    IO.println ""
    IO.println "rest without a mutual pair (answer-free tapes; handoffs read by the assay's `handoffs`, an ack moving an end from its holder)"
    IO.println s!"  tapes on which the kernel reads every seat at rest: {x.allRest}; on {x.restMoved} of them an end changed hands on the way"
    printSeens x.restUnreturned "    "
    printSeens x.restCycles "    "
  IO.println ""
  IO.println "the page's line, for contrast (at rest, and nothing reaching for the seat untaken): never a witness"
  IO.println s!"  asked {x.pageAsked} times; the line no longer held after another's move: {x.pageStirred.total}"
  printSeens x.pageStirred "    "
  IO.println ""
  if x.witnesses == 0 then
    IO.println (s!"READING {x.path}: no reaction found off an open end, and no seat or end at rest stirred, on these {x.tapes} tapes, as of this run" ++
      (if x.boundary.total > 0 then s!"; {x.boundary.total} at the boundary between the layers (an answered end, acked later), which the kernel allows" else ""))
  else
    if x.reactions_ > 0 then
      IO.println s!"READING {x.path}: REACTIVE — {x.reactions_} witnesses in {x.seatStirred.size + x.endStirred.size + x.offOpen.size} classes, each with its shortest tape above"
    if x.readingsParted.total > 0 then
      IO.println s!"READING {x.path}: the kernel's readings PARTED from the assay's — {x.readingsParted.total} in {x.readingsParted.size} classes, each with its shortest tape above"

/-! the writer: the vectors of the assay above this body, from a small set of its own tapes -/

def jn (n : Nat) : Json := Lean.toJson n

def jo : Option Nat → Json
  | some n => jn n
  | none => Json.null

def entryJson : Entry → Json
  | Entry.arrives s => Json.arr #["arrives", jn s]
  | Entry.says s => Json.arr #["says", jn s]
  | Entry.marks s w t => Json.arr #["marks", jn s, jn w, jo t]
  | Entry.acks s n => Json.arr #["acks", jn s, jn n]
  | Entry.releases s n t => Json.arr #["releases", jn s, jn n, jo t]

def endsRead (r : List Entry) : List (Nat × Json) :=
  (markPlaces r).map fun n =>
    (n, Json.arr #[jn n, jo (holder r n), Json.bool (acked r n), jo (toward r n), Json.bool (letGo r n), Json.bool (!letGo r n)])

def restRead (seats : List Nat) (r : List Entry) : Json := Json.arr ((seats.filter (restsOn r)).map jn).toArray

def frame (seats : List Nat) (size : Nat) : List Entry :=
  let numbers := List.range (size + 2)
  let towards := none :: seats.map some
  seats.flatMap fun s =>
    [Entry.arrives s, Entry.says s]
      ++ numbers.flatMap (fun n => towards.map fun t => Entry.marks s n t)
      ++ numbers.map (fun n => Entry.acks s n)
      ++ numbers.flatMap (fun n => towards.map fun t => Entry.releases s n t)

def lineJson (seats : List Nat) (id : String) (r : List Entry) : Json :=
  let asked := frame seats r.length
  let admitted := asked.filter (admit r)
  let before := endsRead r
  let after := admitted.map fun m =>
    let r' := r ++ [m]
    let changed := (endsRead r').filter fun (n, j) => !before.any fun (k, was) => k == n && was.compress == j.compress
    Json.arr #[Json.arr (changed.map (·.2)).toArray, restRead seats r']
  Json.mkObj [("id", id), ("tape", Json.arr (r.map entryJson).toArray), ("seats", Json.arr (seats.map jn).toArray),
    ("asked", jn asked.length), ("admitted", Json.arr (admitted.map entryJson).toArray),
    ("ends", Json.arr (before.map (·.2)).toArray), ("rest", restRead seats r), ("after", Json.arr after.toArray)]

def tagOf : Entry → String
  | Entry.acks s _ => s!"a{s}"
  | Entry.releases s _ (some t) => s!"r{s}>{t}"
  | Entry.releases s _ none => s!"r{s}>none"
  | _ => "?"

def write (system : String) : IO Unit := do
  let seats := [1, 2, 3]
  IO.println (Json.mkObj [("format", "everyoneishere-capabilities/1"), ("system", system),
    ("seats", Json.arr (seats.map jn).toArray), ("kinds", Json.arr #["arrives", "says", "marks", "acks", "releases"]),
    ("readings", Json.arr #["ends", "rest", "after"])]).compress
  let mut written : List (List Entry) := []
  for toward in [none, some 2] do
    let start := moves [] [Entry.arrives 1, Entry.arrives 2, Entry.arrives 3, Entry.says 1, Entry.marks 1 4 toward]
    let name := match toward with
      | some t => s!"{system}/toward-{t}"
      | none => s!"{system}/toward-none"
    let mut frontier : List (String × List Entry) := [(name, start)]
    let mut every := frontier
    for _ in [0, 1] do
      frontier := frontier.flatMap fun (id, r) =>
        let on := seats.flatMap fun s => Entry.acks s 5 :: (none :: seats.map some).map fun t => Entry.releases s 5 t
        (on.filter (admit r)).map fun m => (s!"{id}/{tagOf m}", r ++ [m])
      every := every ++ frontier
    for (id, r) in every do
      if !written.contains r then
        written := r :: written
        IO.println (lineJson seats id r).compress

def main (args : List String) : IO UInt32 := do
  match args with
  | ["write", system] => write system; return 0
  | _ =>
    let mut bad := 0
    let mut verdicts : Array String := #[]
    for a in args do
      let (want, path) :=
        if a.startsWith "react:" then ("react", (a.drop 6).toString) else if a.startsWith "hold:" then ("hold", (a.drop 5).toString) else ("hold", a)
      let x ← readFile path
      x.print
      let found := x.witnesses
      if want == "hold" then
        if found == 0 then
          verdicts := verdicts.push (s!"  {path}: no reaction found on {x.tapes} tapes" ++
            (if x.boundary.total > 0 then s!"; {x.boundary.total} at the boundary between the layers" else ""))
        else
          bad := bad + 1
          if x.reactions_ > 0 then verdicts := verdicts.push s!"  {path}: REACTIVE, {x.reactions_} witnesses"
          if x.readingsParted.total > 0 then verdicts := verdicts.push s!"  {path}: the readings PARTED from the assay's, {x.readingsParted.total}"
      else
        if x.reactions_ == 0 then
          bad := bad + 1
          verdicts := verdicts.push s!"  {path}: built to react, and NOT CAUGHT — the check has stopped checking"
        else verdicts := verdicts.push s!"  {path}: built to react, and caught ({x.reactions_} witnesses)"
    IO.println ""
    IO.println "inert, as of this run:"
    for v in verdicts do IO.println v
    return (if bad == 0 then 0 else 1)

end InertReading

def main (args : List String) : IO UInt32 := InertReading.main args
