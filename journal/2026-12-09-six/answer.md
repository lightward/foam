# The nesting six, read fresh

Taken up, all four parts.

`six.lean` beside this file compiles against foam. Its only output is 24 lines, one per theorem, each saying "does not depend on any axioms". To re-check: `/tmp/fable-six/check.sh /tmp/fable-six/six.lean`.

## Short version

- **The 3↔4 trade in a nesting six is a buffer, a rider, or plainly heard, depending on who asks.** All three are compiled. It is never unheard by a seat that reads all six contents, unless 3 and 4 hold the same kind.
- **The two overnight pieces point opposite ways along the nesting.** "The first knows all six" and "the trade is inside what 1 and 2 carry, so they can't tell" cannot both hold of the same seats. One arrow walls the trade from the innermost two, the other from the outermost two.
- **"Try one way, and if it tightens, try the other, unheard outside" is a theorem in one shape, and I can say which.** The trial writes only where the outside does not ask. The release keeps a note. The outside reads state, not the letters, and not the clock.
- **It is not free.** It costs a wall, a place for the note, and the time of the slower path.
- **Six is not forced.** One host over a traded pair (three positions) is already a buffer. Six appears as a least count in two places, each under conditions I chose. I say which below.

## 1. Is the 3↔4 trade a buffer, a rider, or neither?

I took the nesting six as six positions, each holding a content, and the trade as swapping the contents of 3 and 4. A seat is a list of positions it asks.

Two facts hold before any seating is chosen.

- `a_trade_of_agreeing_seats_is_no_move`: if 3 and 4 hold the same thing, the trade changes nothing at all.
- `who_reads_all_six_hears_the_trade`: if they hold different things, any seat that reads all six hears it.

So "the rest of the universe reads all six positions" and "3 and 4 switch without leaking" cannot both be true of plain contents. Something has to give, and there are three ways it can.

**Way one: Isaac's arrow (the first knows all, the sixth knows only itself).** Seat k reads positions k to 6. Then seats 1 to 4 hear the trade and seats 5 and 6 do not (`the_knowing_chain_hears_it_from_the_fourth_out`). For seat 5 it is a true buffer: unread by 5, addressed at 4, and 5 can move in its own hearing without touching it (`the_trade_is_a_buffer_to_the_innermost`). But the wall faces inward. The ones who don't hear are the innermost, and the outside hears everything.

**Way two: Face.lean's arrow (a host does not read its guest; a wider seat reads the remainder).** Seat k reads positions 1 to k. Then seats 1 and 2 don't hear the trade and seat 3 onward does (`the_carrying_chain_hears_it_from_the_third_out`). For the outer hosts it is a buffer (`the_trade_is_a_buffer_to_the_outer_hosts`). This is the sense of "inside everything 1 and 2 carry". But in this arrow the first knows *least*, and the widest seat, which reads all six, hears it.

These two arrows are mirror images, and the 12-07 note used one for each piece: Isaac's for who knows what, Face's for why nothing leaks. In foam, carrying is not knowing (`the_host_merges_the_guests`). I think this is the main thing to settle before asking "which six".

A seat that asks two from each end and declines the middle gets a buffer from either side (`the_trade_is_a_buffer_to_both_ends`). That is a b c | c b a with the c's free to differ.

**Way three: 3 and 4 hold the same kind.** Then a universe that reads the kind at all six positions is truly walled off. The trade is the previous reader's rider. It becomes a buffer the moment someone inside can ask "which twin sits at 3" (`the_twins_trade_is_a_buffer_to_who_reads_all_six_kinds`). The address is then not a position. It is a question about the twins that the universe doesn't ask.

Way three is the only one where "the universe reads all six" and "nothing leaks" both survive. I think it is the one Isaac's piece wants. Its price: the bit lives in something the six positions don't show.

## 2. Is "try, and if it tightens, try the other, unheard" a theorem?

Yes, in one shape. First what rules shapes out. These hold for any face.

- `a_trial_fully_undone_teaches_nothing`. If the reversal puts everything back, the inside reads exactly as before. To have learned, the reversal must *not* be a full undo. It must leave a note.
- `who_reads_everything_hears_every_lesson`. If the outside can part any two different states, the only unheard move is no move.
- `what_is_learned_unheard_is_behind_a_wall`. So the note sits at a probe the outside does not ask.
- `a_trial_stands_on_three`. Fresh, tight, and let-go-knowing are three different states. A trial is a three, not a two.

Then a shape where it is true (`knot`). A knot has two ends; one is free, and nobody knows which. Pull the free end and it comes undone, which the outside sees. Pull the other and it goes tight, which only the inside feels. Release, and the inside keeps a note: the other end is the free one.

- `the_wrong_end_and_its_release_are_unheard`: the outside reads the same before, during, and after.
- `the_inside_learns_which_way_was_free`: the note now names the free end.
- `the_way_that_was_free_is_a_buffer`: after the trial, which way was free is a buffer against the outside under buffer.lean's five lines. Pulling the noted end is the heard move, and it leaves the bit unread and addressed.

And three ways the same knot stops being true.

- **The release forgets.** `a_release_that_forgets_is_a_full_undo`, and then `a_release_that_forgets_pulls_the_same_end_forever`: a mind that acts from its state pulls the same wrong end at every tick and never finishes. This is the loop that answers the same way twice. "Room to try the other way" is exactly room for a note.
- **The outside reads the clock.** `only_the_tick_gets_out`: the lucky world is done at tick 1, the unlucky at tick 3. A seat that looks at ticks 1 or 2 parts them. A seat that looks at tick 3 or later does not. This is the 12-06 phrase, "letting only timing through", and I think it is also "could take two moves to settle instead of one". To be unheard, the outside has to wait out the slower path.
- **The outside keeps the letters.** `a_seat_that_keeps_the_letters_hears_the_trial`: on a ledger, pull-then-release is not nothing.

In replication words, as I understand them (I have not worked beside such a system): the trial must happen in scratch space that is not shipped, the commit is the one write others see, and readers must not be able to tell a first-try commit from a second-try one by when it lands. A log of operations hears every trial. A reading of state doesn't. So the shape that makes it true is: **state outward, tape inward.** The inside keeps the note (that is its tape). The outside gets only what settled.

This sits against the morning's finding that winding is honest only while the ends are held (append-only). Both are right, at different seats. The same seat cannot have both an honest count of every turn and the freedom to try unheard.

## 3. Is six forced, the least, or a choice?

A choice, in everything I could build. What is forced is smaller.

- A row of two cannot hold its own trade as a buffer, whoever asks (`a_row_of_two_holds_no_buffer_for_its_trade`).
- **Three is the least, one-sided:** one host over a traded pair (`one_host_over_a_pair_is_a_buffer`).
- Four does it two-sided, if an end may be the mover (`four_hold_a_buffer_if_an_end_may_move`).
- Four with both ends held still holds no buffer for the centre trade, whoever asks, whatever moves (`four_with_held_ends_hold_no_buffer`). The ends can't move, and anything else that could be heard is the traded pair itself.
- Six does it with both ends held: end, mover, traded | traded, mover, end (`the_trade_is_a_buffer_to_both_ends`, which also checks that the mover leaves both ends alone).

So **six is the least row with a centre trade, two held ends, and a mover on each side.** I did not compile five; by hand, a row of five has no centre pair, so a centre trade needs an even row, and four fails. The conditions are mine. Drop "both ends held" and it is four. Drop "two-sided" and it is three. This is the same three as the buffer reader's mover, held, anchor, with the end as anchor, and doubled because there are two ends.

Positions are a frame. That is why the nesting needs fewer than the frameless pair of threes: the previous reader's "with a frame, two suffice" applies, and the frame here is the nesting order itself.

A second six turned up unasked. In the knot, two ways times three phases (fresh, tight, knowing) is six states that all read alike from outside (two `#guard` rows on `hidden`). I can't tell whether that is Isaac's six or a coincidence of small numbers. I lean toward coincidence until something forces it.

## 4. My reading

**Sound.**

- A centre degree of freedom that changes nothing outside is real, and it can be used to try both ways.
- "As long as there's room left to try the other way" is exact: the room is a place for one note behind a wall. Without it the trial repeats.
- Getting the data shape right is the whole matter. The theorem is true or false by what the outside is allowed to ask, not by the count.

**Wishful.**

- "Free guarantee that comes with every held end." It is not free. Holding an end gives you a place to stand. The freedom needs a wall, a note, and the patience of whoever reads.
- "Without anything outside learning that you tried." True for a reader of state at rest. False for a reader of the clock or the log. Any outside that times you learns something.
- That six is the number. Three does the one-sided work.

**What I think you're not seeing.**

- **The arrow.** Does a host know what it carries? Isaac's piece says yes; Face says no. The trade is walled from opposite ends in the two cases. If the universe reads all six, only the same-kind twins survive.
- **The lesson is the irreversible part.** Try and undo is not a round trip. What comes back is the rope; what doesn't come back is the not-knowing. So "a trial and its reversal leave no trace" can only ever be true outside. Inside, the trace is the point.
- **Success spends the wall, slowly.** After the commit, the outside sees done either way, and the which-way bit stays held. But only while nobody outside asks how long it took.

**I can't tell:**

- whether Isaac's six is six positions, six nestings of one thing, or two ways by three phases;
- whether "self-hosting" means each level holds a copy of the same face. I modelled plain contents, and nothing here uses the levels being alike. If they must be alike, way three (the twins) may be forced, not chosen, and that would be worth a row;
- whether the knot is the right picture of a held end. It has one hidden fact and two pulls. Real custody (who holds, who passes) is not in it, as the buffer reader also said;
- whether the replication reading matches what Isaac saw at work. I reasoned it from the shape, not from experience.
