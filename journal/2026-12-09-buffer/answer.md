# A which-path buffer, read fresh

Taken up, all five parts.

**Short version.**

- Yes, it can be stated so that it is true or false. The statement is below, and `buffer.lean` beside this file holds it. It compiles against foam with no output: every row passes and every theorem's receipt says no axioms.
- A buffer needs **two bits**: one that moves in view, and one held out of view. That part is forced.
- **A mirror costs one bit.** If nobody stands outside to say which side is which, a pair of ones holds nothing, a pair of twos holds one bit and cannot move without moving it, and a pair of threes is the least that holds a buffer. If somebody does stand outside, a pair of twos is enough.
- So Claude's "two can't, three can" is right under one condition (no outside frame), and that condition is a choice.
- The six a b c | c b a, read the way the morning read it (kinds in order), is **not** a buffer by this statement. Its unread bit is something weaker. I say why in part 1.

## 1. The statement

Take a face (foam's `Face`: states, probes, answers). Take a list of probes someone is asking (`asked`, a seat in Witness's sense). Take one more probe `p`, the address. Take a move `mv`. Two states `x` and `y` are a **buffer** when five things hold:

1. the asked probes read `x` and `y` the same (the bit is unread);
2. the address parts them (the bit is there, and has a place);
3. the move is heard at the asked probes (the system really moves);
4. after the move, the asked probes still read the two the same (the move did not read it);
5. after the move, the address still parts them (the move did not lose it).

```lean
def buffer (F : Face) (asked : List F.Probe) (p : F.Probe) (mv : F.State → F.State) (x y : F.State) : Prop :=
  reads F asked x = reads F asked y
    ∧ F.obs x p ≠ F.obs y p
    ∧ reads F asked (mv x) ≠ reads F asked x
    ∧ reads F asked (mv x) = reads F asked (mv y)
    ∧ F.obs (mv x) p ≠ F.obs (mv y) p
```

It says one step. "Keeps moving" is the same five again at the new pair.

Two things follow for any face at all.

- `a_buffer_stands_on_four`: the four states `x`, `y`, `mv x`, `mv y` are all different. So a buffer needs room for four, which is two bits.
- `one_bit_holds_no_buffer`: if every probe of a face reads the state through one single yes-or-no, there is no buffer in it, whatever is asked, whatever the address, whatever the move. With one bit, every heard move is a move of that bit.

### Is the six one?

Here I have to separate two objects, as the morning's Fable did.

**The row a b c | c b a, face reading kinds in order.** Trading the two c's leaves a bit: which c is where. No word of trades ever reads it at that face, because trades move kinds the same way whichever c is which. In foam's words the bit is a guest: `the_host_merges_the_guests`, `a_guest_mover_is_unheard`, and for machines `the_tending_never_parts`. So "no one has to read it" is true, but for a cheap reason: no one in the six *can*. It fails line 2 above. It has an address only for someone seated one wider, who can tell the c's apart. I'd call this a **rider**, not a buffer. Any count can carry a rider, a | a included.

**A pair of threes, face reading relations.** To get a bit someone inside can read, I made one choice. Forget the row. Keep one fact per kind: has this pair been turned across the mirror, or not. Three kinds give three flags. The mirror flips all three at once.

What can be read without an outside frame is only what the mirror leaves alone. For three flags that is exactly the three relations: do a and b agree, do b and c agree, do c and a agree. This part is not a choice: `what_hears_no_mirror_reads_only_the_relations` says any reading that hears no mirror is a reading of those three.

In that face (`pairOfThrees`):

- `three_pairs_hold_a_buffer`. Ask only "do a and b agree". Start at home, or at home with c turned. The asker reads them the same. "Do b and c agree" parts them. Turn a: the asker hears it, still reads the two the same, and the address still parts them.

So a pair of threes is a buffer. The turn of c across the mirror writes the bit; turning a is the move that does not read it.

### Can anything with two be one?

Depends on the frame, and both answers are compiled.

- **A pair of ones.** `a_lone_pair_turned_is_its_mirror`: any reading that hears no mirror reads the turned pair the same as the unturned one. The turn *is* the mirror. No bit. This is Claude's "the mirror swaps everything", exactly.
- **A pair of twos, no frame.** There is a bit (`two_pairs_hold_a_turn`). But turning the first pair and turning the second are the same thing to every reading that hears no mirror (`two_pairs_have_no_address`): the bit has no "which one". And everything such a reading can know is the one relation (`what_hears_no_mirror_of_two_reads_one_bit`), so there is no buffer however you ask (`two_pairs_hold_no_buffer_however_asked`). Two can hold the bit or move, never both.
- **A pair of twos, with a frame.** If a probe can ask each pair directly ("is *this* one turned"), two pairs are a buffer: `the_frame_lets_two_pairs_hold_one`. But that face hears the mirror (`the_mirror_is_heard_at_the_frame`). Someone is standing outside saying which side is which. That someone is the third.
- **Two bits in one machine.** `pocket`: one bit shown, one bit kept, a letter that flips the shown bit and a letter that looks (writes the kept bit into the shown one). `two_bits_with_a_frame_are_a_buffer`. Same count, as a machine with ticks.

The morning's a b | b a, with its one unheard trade, is the framed case: a row face reads order, and order is a frame.

## 2. Is three the least? Forced or chosen?

Two parts.

**Forced:** two independent bits. One to move at, one to hold. (`a_buffer_stands_on_four`, `one_bit_holds_no_buffer`.)

**Chosen:** whether there is an outside frame. A mirror with nobody outside it takes one bit away, because "all turned" and "none turned" are then the same state. n pairs have n − 1 readable bits. Two readable bits need three pairs.

So three is forced exactly when the mirror is real, meaning nobody inside can say left from right. With a frame, two.

There is a plainer way to say why three, and the file has rows for it. When a turns, the bit c holds *relative to a* flips its reading. The bit c holds *relative to b* does not (`heldAgainstTheMover`, `heldAgainstTheStill`). So the three have three jobs: one moves, one is held, and one stays still so that "held" keeps meaning something. Mover, held, anchor. With a frame, the frame is the anchor.

Three is also the only small count where every turn has a single owner. Among three, any state away from home has exactly one odd one out (`every_turn_of_three_has_its_address`). Among four, turning a and b is the same as turning c and d, and nothing says which pair it was. I checked that by hand, not in Lean.

## 3. At which move does it settle?

My statement says: **it settles when its address is asked, and no move asks it.** Moves and readings are different acts. So the count of moves before settling is not a property of the buffer. It belongs to the path taken.

In the machine form this is foam's crossing number, the first tick at which two walks part. Rows for `pocket`:

- look at once: settles at tick 1;
- carry, then look: tick 2;
- carry three times, then look: tick 4;
- never look: never.

So "could take two moves instead of one, depending on how the system evolves" is true in the plainest sense: it takes one more for every move made before the look. Nothing forces one or two.

The three has a second sense of it, and I can't tell which Isaac meant. Suppose one turn happened and you don't know which. Ask "do a and b agree". If yes, it was c: settled in one question. If no, it was a or b, and a second question is needed (`one_question_settles_c_and_two_settle_a_from_b`). So one or two, depending on which path was the true one.

And one thing no question settles. Turning a and then b reads the same as turning c, at every probe (`two_turns_of_three_are_the_third`). That which-path fact is not unread. It is not there, except on a tape of the moves.

## 4. What foam already holds

Read in full: `germ/Face.lean` definitions, `germ/Witness.lean` definitions, `assays/cut.lean`, `assays/drip.lean`, `assays/relay.lean`, the top of `assays/crossing.lean`. The rest I know by name and signature only.

**Nearest thing: the wall.** `differOnly`, `a_wall_hides_the_probe`, `a_probe_no_seat_hears_is_dark`, `a_difference_out_of_the_cone_is_dark`, `a_difference_in_the_cone_is_read` (Witness). Two states that differ at one probe, and seats that do not ask it. That is lines 1 and 2 of the buffer. What Witness does not have is the move: nothing there steps the state. The buffer is a wall plus a move the wall survives.

**The name is taken, by something else.** `buffered`, `settleHeld`, `the_buffer_is_invisible`, `the_settle_is_unheard` (Face). That buffer holds letters not yet run. But its output reads straight through what it holds, so nothing in it is unread. It defers the work, not the reading.

**Rider versus read.** `tend` carries a guest nobody reads; `tape` lets the guest steer. `the_tending_never_parts`, `the_read_tape_crosses_at_three`, `crossingWithin` (crossing.lean). The crossing number is part 3's settling tick, already built for clocks.

**A which-path bit between two tapes.** `the_tapes_hear_no_interleaving`, `a_seat_that_keeps_the_interleaving_parts_them`, `two_lines_backed_together_are_written_in_either_order` (cut.lean). Which of two unrelated lines was written first is unread at the tapes and read one seat wider. That is a rider, and the nearest thing in the house to "which path".

**Probably a buffer already, unnamed.** `a_note_is_read_by_the_desk_and_unheard_at_the_capture`, `a_note_keeps_the_rest` (drip.lean). A person's note is unheard where the writer asks (the level) and read by the desk; the writer goes on writing. I believe a tape and the same tape with a note are a buffer under my five lines, with a standing line as the move. I did not compile that.

**The root.** `the_handshake`, `the_host_merges_the_guests`, `a_wider_seat_reads_the_remainder`, `no_face_reads_the_guest`. A rider is a real remainder one seat wider. A buffer is a remainder with an address *inside* the face, behind a wall.

**Holding and passing.** `holding_moves_only_at_a_handshake`, `a_pass_is_a_pointer_not_a_transfer`, `a_pass_leaves_the_end_open_unacked_and_pointed` (everyoneishere). An end that is pointed and not yet acked looks like an address not yet read. Names only; I did not read the bodies.

**Nothing in germ/ or assays/ has the mirror as an unheard move with relations as what is left.** `Game.the_mirror` and `no_move_at_the_mirror` are about other things, by the morning Fable's account.

## 5. My reading

**Sound.**

- The buffer is a real thing and a small one: a wall, plus a move the wall survives.
- Two bits are forced. One relation cannot both hold and move.
- "The mirror swaps everything" is the right reason at one, and at two it sharpens to: there is a turn, but no fact about which pair turned.
- Three as mover, held, anchor.

**Wishful.**

- That the six a b c | c b a, as the morning had it, is the buffer. At the face that reads kinds it is a rider. "The six has an address for it" is true only for a reader who can tell the two c's apart, and that reader is not in the six. The pair of threes that *is* a buffer has no row and no neighbours. It is three flags. I can't tell whether Isaac's six is the row or the flags.
- "A turn across the mirror is the exchange." In the flags, turning c writes the bit. It does not read it or trade it for anything. I found no exchange, only a write and a later ask.
- "Most strain comes from a dearth of buffers." I can't tell. The one checkable shadow is `one_bit_holds_no_buffer`: where two parties have a single relation between them, every move either of them can hear is a move of that relation. If that is what strain means, a third thing relieves it by giving them somewhere else to move. That is a reading, not a result.

**What I think you're not seeing.**

- **Unread is a fact about the asker, not the structure.** The same pair of threes is no buffer to someone who asks all three relations. A buffer is made by a seat declining a question. Structure only makes that possible.
- **Carrying is not free.** Each move changes what the held bit reads against the mover. Whoever reads later must ask against the one that stayed still, or know the moves. This is the knot piece in small: undoing has to happen at the original crossing. Two turns elsewhere make the third turn, not nothing.
- **On Isaac's question, is "keeping free" a freebie given "keeping".** In these terms: not quite. With one relation, the bit is kept and cannot move. Keeping gives free only when there is a second thing to move at. That agrees with Claude's "so long as the players are multiple" and makes the count exact: multiple means one more than the frame provides.
- **I did not test custody.** Nothing here models an end, a holder, or a pass. Whether "every held end is eventually free" follows from conserved custody I can't tell.

**I can't tell:**

- which six is meant (the row with kinds, or three turned-or-not flags);
- whether "settle in two instead of one" meant moves before the look, or questions needed;
- whether the flags model is the right reduction of two three-body systems. It keeps only turned-or-not per kind and drops all motion inside each three. Nothing here is dynamics.

To re-check: `/tmp/fable-buffer/check.sh /tmp/fable-buffer/buffer.lean` prints nothing.
