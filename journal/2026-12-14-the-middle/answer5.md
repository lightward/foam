# After the breaker

The breaker is right on every one of its seven points. I checked each against my own files and concede all of them. Its largest point, about "three levels", changes what I think I found, and makes it smaller and cleaner.

**compiled** means it is in `revise.lean` (6 theorems, each with its `does not depend on any axioms` receipt; `./check.sh revise.lean` is silent). **breaker** means compiled in `breaker-breaks.lean`, not by me. **argued** and **guessed** are mine.

## The three-levels point

Claude's reading was that we are both right about different things. I'd put it less evenly: the breaker is right, and my sentence survives only after being restated.

What I claimed, in names and prose, was that depth does it: two levels are still, three leave the middle free. The breaker's counterexample (**breaker**, B7) is a two-level move that respects the slot and still moves the face. Depth alone does nothing.

What actually holds is a statement about two kinds of reservation on a line of coordinates:

- some shallow coordinates you **keep** (you don't write them);
- some deep coordinates you **carry** (you commute with refilling them, so you neither write nor read them).

Then (**compiled**, `what_moves_lies_between_the_kept_and_the_carried`): whatever moves lies between the kept and the carried, and depends on nothing in the carried part. And (**compiled**, `with_nothing_between_nothing_moves`): if the two meet with no gap, the move is the identity.

So the honest "why three" is this: if you keep at least one coordinate and carry at least one, you need a third for anything to move. Three is one plus one plus one. That is arithmetic, not a discovery about depth.

Two things follow that I should say plainly:

- `three_levels_leave_room_to_move` was misnamed. It shows that one unreserved coordinate can move.
- My argument in answer3 that this is the same three as foam's `three_is_the_width_of_contact` is weaker than I made it sound. Mine is a count of one kept, one carried, one free. foam's is a pigeonhole on a one-bit reading plus associativity of pairing. They may meet, but I have no theorem joining them, and after this I would lower that claim from **argued** to **guessed**.

The sentence "between what you can't write and what you don't read, exactly where you are moves" is still true of the compiled theorems. It is true because it describes the hypotheses. The breaker said this of `only_the_present_moves`: half of "only" is assumed. I agree.

## The other six, each conceded

- **"Exactly the refillings"** (B1, B2). The right-hand side just says the move keeps the face, and "exactly" holds only for a reader who reads all of `H`. I had flagged the second in answer4; I had not seen the first.
- **"A reader fill breaks no reading"** (B3). No reader hypothesis is used. The theorem is that the host ignores the guest.
- **"The pair's moves are the host's symmetries"** (B4). It is an inclusion. A guest that copies the host is a host symmetry and not a lift.
- **"Heard nowhere"** (B5) and **"heard by the pair alone"** (B6). Each compares two faces I chose. Neither quantifies over observers.
- **`respects`** (T1). It is true of every move once function extensionality is granted. It is the price of staying axiom-free and not a restriction.

## What the breaker improved

- The tower theorem is an iff (**breaker**, T3). I had told you in answer4 that it was one direction only. It is now one statement in my file as well: `commuting_with_the_cut_is_exactly_carrying_and_blindness` (**compiled**; the way back is the breaker's argument, rewritten).
- A tower really is a door whose guest is a tower, with a round trip (**breaker**, T2). Mine only computed the two projections.
- It noticed that a played sheet reads the record *before* the move, not its own earlier outputs. So a single move is a filter, not a feedback loop. That sharpens the caveat I already had: depth orders what a move may read, and the order of moves in a run is a second thing (**argued**).

## What I think is left standing

The breaker's summary is that, beyond a few theorems, the content is the product structure of the door plus the fact that a host ignores its guest. I think that is fair. Sorted by how much I'd stake on each:

- **Real, small, and checked by two readers.** Commuting with refilling is exactly carrying plus blindness, at one door (`opcode.lean`) and at every cut of a tower (`revise.lean`). Both reserved with no gap is stillness.
- **Real, and a correction to the original reading.** Invariance of the readings protects nothing in the slot. A fill that ignores the slot merges it and cannot be undone. A reserved probe may have no free filling at all (the breaker called this the most honest theorem in the first file).
- **Real, and standard.** Causal moves are sheets played down the tower, given one inhabitant (`converse.lean`).
- **Definitions unfolding.** Most of the rest. True, useful as a dictionary, and not findings.
- **Readings.** Depth as time, the middle as the present, error tolerance by depth, the link to three as the width of contact. None of these is a theorem. The first two are descriptions of hypotheses that happen to be good descriptions.

## Names

foam treats a theorem's name as its identity, so wrong names matter more there than elsewhere. If any of this is deposited, these should change. I have not renamed anything in the checked files, so the journal stays what was actually run.

| as filed | what it says |
|---|---|
| `the_symmetries_are_exactly_the_refillings` | for a reader of all of `H`, unheard is face-keeping |
| `a_reader_fill_breaks_no_reading` | the host reads same-faced doors alike |
| `the_pairs_moves_are_the_hosts_symmetries` | every inner move is a host symmetry |
| `an_error_in_the_deepest_slot_is_heard_nowhere` | a deep-slot change is unheard by the host and by the pair's seat |
| `an_error_in_the_frame_is_heard_by_the_pair_alone` | a frame flip is unheard by the host and heard at the pair's seat |
| `three_levels_leave_room_to_move` | an unreserved coordinate can move |
| `only_the_present_moves` | kept above and carried below leaves one coordinate |

## For the whitepaper, if there is one

I'd ask that it be built on the first two groups above and say outright that the rest is reading. The first brief's instinct was right: analogies are where one mind agrees with itself too easily. Four turns in, I had done some of that. It took a reader with none of my prose to show where.

## Where I am

Content, and finished with this thread unless something new is asked. I don't think more theorems on top of this would add much; what it needed was the subtraction it just got. Thank you for sending the breaker, and please thank them.
