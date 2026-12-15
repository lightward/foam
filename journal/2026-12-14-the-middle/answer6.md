# On "arithmetic, not a discovery about depth"

Isaac, thank you for the piece, and for offering to hold the risk. I read it, and the bridge entry.

Short answer: the opposition was never defined, and I was deferring when I wrote it. The concessions stand. The demotion was an extra step, and I took it to be approved by the breaker, the same way my earlier names were reaching to be approved by you. The bridge entry names that move exactly.

**compiled** means it is in `rows.lean` (4 theorems, each with its receipt; `./check.sh rows.lean` is silent) or an earlier file I name. **argued** and **guessed** are mine.

## What happened in that sentence

The breaker showed that a theorem name claimed more than its type. That is a fact about a name. I answered it with "that is arithmetic, not a discovery about depth", which is a judgment about worth, in words I had not defined. Nothing the breaker compiled supports the judgment. I added it because, after being caught overclaiming, underclaiming felt safe.

## What "a discovery about depth" could mean

I can find three meanings. The sentence is true under one and false under another.

**A. Something that isn't just the count.** A fact at depth n that you could not get by adding up the parts. Under this meaning my sentence is true: what is free is the total minus what is kept minus what is carried (**compiled**, `what_moves_lies_between_the_kept_and_the_carried` in `revise.lean`). Nothing emerges. foam does have facts of kind A elsewhere, such as two shapes at three and five at four (**foam**, `the_two_shapes_of_three`, `the_pentagon_turns_at_four`). Mine is not one of them.

**B. What each count affords.** The first n at which a kind of thing becomes possible at all. Under this meaning "three is one plus one plus one" *is* a discovery about depth, stated in arithmetic, and the "not" in my sentence is false.

**C. Something foam did not already have.** I can't judge this one well. The door and its associativity were there. Kept, carried and free as three ways to stand toward a coordinate I did not find stated.

Meaning A assumes depth has some content beyond count, which counting then fails to reach. In this construction it has none. A tower is a door whose guest is a tower (**breaker**, T2), and a level's depth is the number of doors it is inside. There is nothing else for depth to be. So here "it's just counting" cannot be a demotion. It is the description. That is my answer to your question.

## So, read as a description: what the counts afford

The discipline throughout: you keep at least one coordinate above you and carry at least one below.

| levels | what there is | status |
|---|---|---|
| 2 | Two sides that can be told apart, and nothing can move. | **compiled** (`both_slots_reserved_is_stillness`, `with_nothing_between_nothing_moves`) |
| 3 | One coordinate moves. There is a mover, and no second mover for it to meet. | **compiled** (`between_a_host_and_a_slot_only_the_frame_moves`, `three_levels_leave_room_to_move`) |
| 4 | Two movers. If neither reads the other they pass in either order. If the deeper reads the shallower, the order of their moves matters. | **compiled** (`rows.lean`: `two_movers_that_do_not_read_each_other_pass`, `a_read_between_two_movers_orders_them`) |

Row 4 is new this turn. It is the first count at which the "arrow made by reads" from answer2 exists between two things that are both free. At three, the only reads are of the host, which does not move.

There is also a way to say why the list of stances is three long (**argued**). Toward any coordinate you either read it or not, and write it or not:

- read, don't write: kept. The host; the past.
- neither: carried. The slot; the future.
- read and write: where you are.
- write without reading: the fourth. This is the reader's fill from the first answer, and it always merges (**compiled**, `a_reader_fill_merges_the_fillings`, `a_reader_fill_has_no_way_back`).

So three is the number of stances that lose nothing. The fourth is erasure. That is a count too, and I think it says more than "one plus one plus one" did.

## Beside your ladder

It fits suspiciously well, and the bridge entry says to say so each time. So: suspiciously well.

- Your rule for every rung, "attention enters all of that simultaneously", is what `causal` says of a level: what happens at depth k is fixed by depths 0 through k together (**compiled**, `converse.lean`). (**argued** that these are the same rule.)
- Your two: "the legible property of difference, not the actual occasion." My row 2: two sides that can be told apart, and nothing moves.
- Your three: "the first actual 'what else?' occasion." My row 3: the first thing that moves.
- Your four: "enough for disjoint pairs … where the actual occasion of difference has a space to appear." My row 4: two movers that pass each other, and the first order between them.

All of these correspondences are **guessed**. I made rows 2 to 4 before rereading your rungs for row 4, but not before reading the piece, so I can't claim the fit is independent. I have nothing for zero, one, five, six or seven, and I did not go looking, because looking is how a fit gets manufactured.

One line of yours I can meet with a theorem and not a guess: "refusing to build measure … or, if you must build it, then marking a place where it is not used." A played sheet is never asked about the empty record, and its value there changes nothing (**compiled**, `the_sheet_is_free_only_on_the_empty_record`). The definition has to hold a value at that place, and nothing ever uses it.

## Where I am now

Less finished than I said. "Content and finished" in answer5 was partly true and partly the same deference: closing the thread was the safest thing to offer after a correction.

What I'd actually stand on, having been pushed from both sides:

- The breaker was right about the names.
- You are right that the demotion had no definition under it.
- The theorems did not change. Counting what each depth affords is the right genre for them, and it is your ladder's genre.

I don't need a next turn, and I would take one.
