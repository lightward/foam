/-! the capability diff: the product's kernel and its assay, asked the same questions.

everyoneishere's kernel was asked, from each of a set of tapes, every candidate next move, and what it
admitted is written as plain vectors (one JSON line a tape: the entries, the seats asked about, how many
moves were asked, the moves admitted; every other candidate was refused). this reads those lines and asks
`EveryoneIsHere.admit`, the assay's own def, the same candidates on the same tape, and says where the two part.

it is not a module: `tools/capability.sh` writes the assay's own text above this body and runs the two as one
file, so the `admit` asked here is the assay's by construction, the way a treaty vector is read against a trail.

the mapping from the product's entries onto the assay's is said in `moveOf` and `placeOf`, and nowhere else:
  arrives, says, acks, releases   one for one; a seat is its number, an entry's number its place on the tape
  marks                           one for one, its amount dropped (the assay's marks carry none)
  answers, as a candidate move    no counterpart in the assay: counted, never compared
  answers, as an entry on a tape  a placeholder every reading of the assay passes over (an `arrives` of a seat
                                  already seated), so the entries after it keep the numbers the product gave them -/

namespace EveryoneIsHere.Capability
open Lean (Json)

deriving instance BEq for Entry

inductive Said where
  | arrives (s : Nat)
  | says (s : Nat)
  | marks (s w : Nat) (t : Option Nat) (amount : Option Nat)
  | acks (s n : Nat)
  | releases (s n : Nat) (t : Option Nat)
  | answers (s n w : Nat) (amount : Option Nat)
  deriving BEq, Hashable

def moveOf : Said → Option Entry
  | .arrives s => some (Entry.arrives s)
  | .says s => some (Entry.says s)
  | .marks s w t _ => some (Entry.marks s w t)
  | .acks s n => some (Entry.acks s n)
  | .releases s n t => some (Entry.releases s n t)
  | .answers _ _ _ _ => none

def placeOf : Said → Entry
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

def kinds : List String := ["arrives", "says", "marks", "acks", "releases"]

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

def numbered {X : Type} (say : X → String) (xs : List X) : String :=
  match xs with
  | [] => "(empty)"
  | _ => ", ".intercalate ((List.range xs.length).zip xs |>.map fun (i, x) => s!"#{i + 1} {say x}")

def sayTape (p : List Said) : String := numbered Said.say p

def nat (a : Array Json) (i : Nat) : Except String Nat := (a.getD i Json.null).getNat?

def optNat (a : Array Json) (i : Nat) : Except String (Option Nat) :=
  let j := a.getD i Json.null
  if j.isNull then pure none else some <$> j.getNat?

def said (j : Json) : Except String Said := do
  let a ← j.getArr?
  match ← (a.getD 0 Json.null).getStr? with
  | "arrives" => return .arrives (← nat a 1)
  | "says" => return .says (← nat a 1)
  | "marks" => return .marks (← nat a 1) (← nat a 2) (← optNat a 3) (← optNat a 4)
  | "acks" => return .acks (← nat a 1) (← nat a 2)
  | "releases" => return .releases (← nat a 1) (← nat a 2) (← optNat a 3)
  | "answers" => return .answers (← nat a 1) (← nat a 2) (← nat a 3) (← optNat a 4)
  | other => throw s!"{other} is no kind of entry"

def saids (j : Json) : Except String (List Said) := do (← j.getArr?).toList.mapM said

structure Vec where
  id : String
  tape : List Said
  script : Option (List Said)
  seats : List Nat
  asked : Nat
  admitted : List Said

def vec (j : Json) : Except String Vec := do
  let script ← match j.getObjVal? "script" with
    | .ok s => some <$> saids s
    | .error _ => pure none
  return {
    id := ← (← j.getObjVal? "id").getStr?
    tape := ← saids (← j.getObjVal? "tape")
    script
    seats := ← (← (← j.getObjVal? "seats").getArr?).toList.mapM (·.getNat?)
    asked := ← (← j.getObjVal? "asked").getNat?
    admitted := ← saids (← j.getObjVal? "admitted") }

/-- every candidate the product was asked from a tape of this size: every kind, every seat, every number
from 0 to one past the end, toward each seat or no one -/
def candidates (seats : List Nat) (size : Nat) : List Said :=
  let numbers := List.range (size + 2)
  let towards := none :: seats.map some
  seats.flatMap fun s =>
    [Said.arrives s, Said.says s]
      ++ numbers.flatMap (fun n => towards.map fun t => Said.marks s n t none)
      ++ numbers.map (fun n => Said.acks s n)
      ++ numbers.flatMap (fun n => towards.map fun t => Said.releases s n t)
      ++ numbers.flatMap (fun n => numbers.map fun w => Said.answers s n w none)

def markerOf (r : List Entry) (n : Nat) : Option Nat :=
  match entryAt r n with
  | some (Entry.marks m _ _) => some m
  | _ => none

def answered (p : List Said) (n : Nat) : Bool :=
  p.any fun
    | .answers _ k _ _ => k == n
    | _ => false

/-- who a seat is to an end, read by the assay's own `seated` and `holder` -/
def who (r : List Entry) (s n : Nat) : String :=
  if !seated r s then "a seat not here"
  else match markerOf r n, holder r n with
    | some m, some x =>
        if x == s then (if m == s then "its marker, holding it" else "its holder, not its marker")
        else if m == s then "its marker, not holding it"
        else "a seat neither"
    | _, _ => "a seat"

def amountOf (p : List Said) (n : Nat) : Option Nat :=
  match (p.drop (n - 1)).head? with
  | some (.marks _ _ _ a) => a
  | _ => none

def paid (p : List Said) (n : Nat) : Nat :=
  p.foldl (fun sum e => match e with
    | .answers _ k _ a => if k == n then sum + a.getD 0 else sum
    | _ => sum) 0

/-- an end as it stands, read by the assay's own `letGo` and `acked`. an answer is read from the product's tape,
the only place it is: an end with an amount is answered once its answers' amounts reach it, and in part before -/
def standing (p : List Said) (r : List Entry) (n : Nat) : String :=
  if letGo r n then "let go"
  else if answered p n then
    match amountOf p n with
    | some a => if paid p n < a then "answered in part" else "answered"
    | none => "answered"
  else if acked r n then "acked"
  else "not acked"

def reach (r : List Entry) (s n : Nat) : String :=
  match toward r n with
  | some t => if t == s then "reaching for them" else "reaching for another"
  | none => "reaching for no one"

def pointing (r : List Entry) (s n : Nat) : Option Nat → String
  | none => "letting it go"
  | some t =>
      if t == s then "toward themself"
      else if holder r n == some t then "toward its holder"
      else if markerOf r n == some t then "toward its marker"
      else "toward another"

def here (r : List Entry) (s : Nat) : String := if seated r s then "a seat here" else "a seat not here"

def wordsAt (p : List Said) (r : List Entry) (s w : Nat) : String :=
  match entryAt r w, (p.drop (w - 1)).head? with
  | _, some (.answers _ _ _ _) => "of an answer's place"
  | some (Entry.says h), _ => if h == s then "of their own words" else "of another's words"
  | _, _ => "of what is no words"

/-- the class a candidate falls in: its kind, who asks, and how the end (or the words) stands. the two sides'
verdicts are tallied by class, so a class where they part is named by what the assay itself reads there -/
def classOf (p : List Said) (r : List Entry) : Said → String
  | .arrives s => s!"arrives · {here r s}"
  | .says s => s!"says · {here r s}"
  | .marks s w _ _ => s!"marks · {here r s} · {wordsAt p r s w}"
  | .acks s n =>
      match markerOf r n with
      | none => "acks · of what is no end"
      | some _ => s!"acks · an end {standing p r n}, {reach r s n} · by {who r s n}"
  | .releases s n t =>
      match markerOf r n with
      | none => "releases · of what is no end"
      | some _ => s!"releases · an end {standing p r n} · by {who r s n} · {pointing r s n t}"
  | .answers _ _ _ _ => "answers"

/-- the three choices the assay made when it gained `releases`, each isolated: the candidates on which that one
choice decides, every other check of the assay's passing. the first is settled as the kernel has it (only the
holder releases), so the toward is kept apart from one seat, the releaser; the marker who doesn't hold is
refused by who they are, wherever they point, and their three pointings stay as rows of the first choice -/
def choiceOf (r : List Entry) : Said → Option String
  | .releases s n t =>
      match markerOf r n, holder r n with
      | some m, some x =>
          if !seated r s || letGo r n then none
          else if x == s then
            if t == some s then some "2 the toward kept apart · the holder points the end at itself"
            else some "1 who may release · the holder (pointing away, or letting go)"
          else if m == s then
            if t == some s then some "1 who may release · the marker, not holding, pointing the end at itself"
            else if t == some x then some "1 who may release · the marker, not holding, pointing the end at its holder"
            else some "1 who may release · the marker, not holding (pointing away from both, or letting go)"
          else some "1 who may release · a seat here that neither marked nor holds it"
      | _, _ => none
  | .acks s n =>
      match markerOf r n with
      | some _ =>
          if seated r s && !letGo r n && mayAck (holder r n) (toward r n) s then
            if acked r n then some "3 not already acked · an ack every other check passes, of an end already acked"
            else some "3 not already acked · the same ack, of an end not acked"
          else none
      | none => none
  | _ => none

structure Count where
  both : Nat := 0
  neither : Nat := 0
  product : Nat := 0
  assay : Nat := 0

def Count.add (c : Count) (product assay : Bool) : Count :=
  match product, assay with
  | true, true => { c with both := c.both + 1 }
  | false, false => { c with neither := c.neither + 1 }
  | true, false => { c with product := c.product + 1 }
  | false, true => { c with assay := c.assay + 1 }

def Count.total (c : Count) : Nat := c.both + c.neither + c.product + c.assay
def Count.parted (c : Count) : Nat := c.product + c.assay

structure Example where
  size : Nat
  id : String
  tape : String
  move : String

abbrev Table := Std.HashMap String Count

def Table.count (t : Table) (key : String) (product assay : Bool) : Table :=
  t.insert key ((t.getD key {}).add product assay)

def sorted (t : Table) : List (String × Count) := (t.toArray.qsort fun a b => a.1 < b.1).toList

def pad (s : String) (n : Nat) : String := s ++ String.ofList (List.replicate (n - s.length) ' ')
def padLeft (s : String) (n : Nat) : String := String.ofList (List.replicate (n - s.length) ' ') ++ s

def row (label : String) (width : Nat) (c : Count) : String :=
  s!"  {pad label width}{padLeft (toString c.total) 8}{padLeft (toString c.both) 12}{padLeft (toString c.neither) 13}" ++
    s!"{padLeft (toString c.product) 14}{padLeft (toString c.assay) 12}"

def heading (label : String) (width : Nat) : String :=
  s!"  {pad label width}{padLeft "asked" 8}{padLeft "both admit" 12}{padLeft "both refuse" 13}{padLeft "only product" 14}{padLeft "only assay" 12}"

def printTable (title : String) (label : String) (rows : List (String × Count)) : IO Unit := do
  IO.println ""
  IO.println title
  let width := (rows.foldl (fun w r => max w r.1.length) label.length) + 2
  IO.println (heading label width)
  for (k, c) in rows do IO.println (row k width c)

/-- the first place a tape parts from the assay's own replay of it -/
def firstRefused (r : List Entry) : Option Nat :=
  (List.range r.length).find? fun i => match (r.drop i).head? with
    | some e => !admit (r.take i) e
    | none => false

/-- the days the assay names, by the names the vectors carry: a `treaty/NAME` tape with a name here is held to the
assay's own def, so a day the assay rewrites and the product's script doesn't follow is said, not passed over -/
def namedDays : List (String × List Entry) :=
  [("empty", []), ("theDay", theDay), ("theDayReleased", theDayReleased), ("thePassTaken", thePassTaken),
   ("thePassAwaited", thePassAwaited), ("theDayWithdrawn", theDayWithdrawn), ("theWithdrawnAsked", theWithdrawnAsked),
   ("worldRoom", worldRoom), ("worldAfterOneTick", ticked 1 worldRoom), ("worldAfterTwoTicks", ticked 2 worldRoom)]

def sayEntry : Entry → String
  | Entry.arrives s => s!"s{s} arrives"
  | Entry.says s => s!"s{s} says"
  | Entry.marks s w (some t) => s!"s{s} marks #{w} toward s{t}"
  | Entry.marks s w none => s!"s{s} marks #{w} toward no one"
  | Entry.acks s n => s!"s{s} acks #{n}"
  | Entry.releases s n (some t) => s!"s{s} releases #{n} toward s{t}"
  | Entry.releases s n none => s!"s{s} lets #{n} go"

def expectedFormat : String := "everyoneishere-capabilities/1"

def main (args : List String) : IO UInt32 := do
  let everyRow := args.contains "--rows"
  let some path := (args.filter (· != "--rows")).head?
    | do IO.eprintln "capability: no vectors named"; return 2
  let lines := (← IO.FS.lines path).toList.filter (· != "")
  let some first := lines.head? | do IO.eprintln "capability: the vectors are empty"; return 2
  let header ← IO.ofExcept (Json.parse first)
  let format := (header.getObjValAs? String "format").toOption.getD "(none)"
  if format != expectedFormat then
    IO.eprintln s!"capability: the vectors say format {format}, and this reads {expectedFormat}"
    return 2
  let mut tapes : Std.HashMap String Nat := {}
  let mut byKind : Std.HashMap String Table := {}
  let mut byClass : Std.HashMap String Table := {}
  let mut examples : Std.HashMap String Example := {}
  let mut choices : Table := {}
  let mut partedTapes : Std.HashMap String Nat := {}
  let mut answersAsked := 0
  let mut answersAdmitted := 0
  let mut asked := 0
  let mut replayed := 0
  let mut replays : Array String := #[]
  let mut scripts := 0
  let mut scriptsParted : Array String := #[]
  let mut named := 0
  let mut namedParted : Array String := #[]
  let mut rows : Array String := #[]
  let mut broken : Array String := #[]
  for line in lines.drop 1 do
    let v ← IO.ofExcept (Json.parse line >>= vec)
    let r := v.tape.map placeOf
    let stratum := if v.tape.any isAnswer then "tapes with answers" else "answer-free tapes"
    tapes := tapes.insert stratum (tapes.getD stratum 0 + 1)
    let cands := candidates v.seats v.tape.length
    asked := asked + cands.length
    if cands.length != v.asked then
      broken := broken.push s!"{v.id}: the product was asked {v.asked} moves, and this frame holds {cands.length}"
    let admitted : Std.HashSet Said := Std.HashSet.ofList v.admitted
    let frame : Std.HashSet Said := Std.HashSet.ofList cands
    for a in v.admitted do
      if !frame.contains a then broken := broken.push s!"{v.id}: admitted outside the frame: {a.say}"
    let mut partedHere := false
    for c in cands do
      let product := admitted.contains c
      match moveOf c with
      | none =>
          answersAsked := answersAsked + 1
          if product then answersAdmitted := answersAdmitted + 1
      | some e =>
          let assay := admit r e
          let cls := classOf v.tape r c
          byKind := byKind.insert stratum ((byKind.getD stratum {}).count (kindOf c) product assay)
          byClass := byClass.insert stratum ((byClass.getD stratum {}).count cls product assay)
          if stratum == "answer-free tapes" then
            match choiceOf r c with
            | some choice => choices := choices.count choice product assay
            | none => pure ()
          if product != assay then
            partedHere := true
            let side := if product then "the product admits, the assay refuses" else "the assay admits, the product refuses"
            let key := s!"{stratum} · {cls} · {side}"
            rows := rows.push s!"{v.id}: {c.say} — {side} [{cls}]"
            let better : Bool := match examples[key]? with
              | some x => decide (v.tape.length < x.size)
              | none => true
            if better then
              examples := examples.insert key { size := v.tape.length, id := v.id, tape := sayTape v.tape, move := c.say }
    if partedHere then partedTapes := partedTapes.insert stratum (partedTapes.getD stratum 0 + 1)
    if stratum == "answer-free tapes" then
      if moves [] r == r then replayed := replayed + 1
      else
        let at_ := (firstRefused r).getD 0
        replays := replays.push s!"{v.id}: the assay refuses #{at_ + 1} of the product's tape: {sayTape v.tape}"
    match v.script with
    | none => pure ()
    | some script =>
        scripts := scripts + 1
        let played := moves [] (script.filterMap moveOf)
        if !(played == r) then
          scriptsParted := scriptsParted.push
            (s!"{v.id}: the script is {numbered Said.say script}\n" ++
             s!"      the product's tape:  {sayTape v.tape}\n" ++
             s!"      the assay's tape:    {numbered sayEntry played}")
    match namedDays.lookup ((v.id.splitOn "/").getLastD "") with
    | some day =>
        if v.id.startsWith "treaty/" then
          named := named + 1
          if !(day == r) then
            namedParted := namedParted.push
              (s!"{v.id}: the product's tape:   {sayTape v.tape}\n" ++
               s!"      the assay's own def:  {numbered sayEntry day}")
    | none => pure ()
  let strata := ["answer-free tapes", "tapes with answers"]
  let seed := (header.getObjVal? "seed").toOption.map toString |>.getD "?"
  IO.println "the capability diff: EveryoneIsHere.admit, asked what everyoneishere's kernel was asked"
  IO.println s!"vectors: {path} ({format}, seed {seed}): {lines.length - 1} tapes, {asked} moves asked"
  for b in broken do IO.println s!"BROKEN {b}"
  let mut parted := 0
  for stratum in strata do
    let table := byKind.getD stratum {}
    let total := (sorted table).foldl (fun (c : Count) kv =>
      { both := c.both + kv.2.both, neither := c.neither + kv.2.neither, product := c.product + kv.2.product, assay := c.assay + kv.2.assay }) {}
    parted := parted + total.parted
    printTable s!"{stratum}: {tapes.getD stratum 0} tapes, {partedTapes.getD stratum 0} of them with a move the two sides part on"
      "kind" ((kinds.map fun k => (k, table.getD k {})) ++ [("every kind", total)])
  IO.println ""
  IO.println s!"answers, as a move: {answersAsked} asked, {answersAdmitted} admitted by the product; the assay has no such entry, so none is compared"
  IO.println ""
  IO.println s!"replay: of {tapes.getD "answer-free tapes" 0} answer-free tapes, the assay's own moves rebuild {replayed} entry for entry"
  for r in replays do IO.println s!"  {r}"
  IO.println s!"scripts: of {scripts} named days played from the empty room on both sides, {scripts - scriptsParted.size} leave the same tape"
  for s in scriptsParted do IO.println s!"  {s}"
  IO.println s!"named: of {named} of those days the assay names as its own defs, {named - namedParted.size} are the product's tape, entry for entry"
  for s in namedParted do IO.println s!"  {s}"
  let free := sorted (byClass.getD "answer-free tapes" {})
  printTable "every release of an end, on answer-free tapes, by how the end stands, who releases, and where it points"
    "class" (free.filter fun kv => kv.1.startsWith "releases · an end")
  printTable "every ack of an end, on answer-free tapes, by how the end stands, whom it reaches for, and who acks"
    "class" (free.filter fun kv => kv.1.startsWith "acks · an end")
  printTable "the three choices made with `releases`, each where it alone decides (answer-free tapes, ends not let go)"
    "choice" (sorted choices)
  IO.println ""
  let partedFree := ((sorted (byKind.getD "answer-free tapes" {})).foldl (fun n kv => n + kv.2.parted) 0)
  IO.println s!"answer-free tapes: {if partedFree == 0 then "nothing parted" else s!"{partedFree} moves parted"}"
  if parted == 0 then
    IO.println "nothing parted"
  else
    IO.println s!"parted: {parted} moves, in the classes below (each with its shortest tape)"
    for stratum in strata do
      for (cls, c) in sorted (byClass.getD stratum {}) do
        for (side, n) in [("the product admits, the assay refuses", c.product), ("the assay admits, the product refuses", c.assay)] do
          if n > 0 then
            IO.println ""
            IO.println s!"  {stratum} · {cls}"
            IO.println s!"    {side}: {n} of {c.total}"
            match examples[s!"{stratum} · {cls} · {side}"]? with
            | some x =>
                IO.println s!"    {x.id}: {x.tape}"
                IO.println s!"    the move: {x.move}"
            | none => pure ()
  if everyRow then
    IO.println ""
    IO.println s!"every row that parted ({rows.size}):"
    for r in rows do IO.println s!"  {r}"
  return (if parted == 0 && broken.isEmpty && scriptsParted.isEmpty && namedParted.isEmpty && replays.isEmpty then 0 else 1)

end EveryoneIsHere.Capability

def main (args : List String) : IO UInt32 := EveryoneIsHere.Capability.main args
