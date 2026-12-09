# A fresh read of the turn at the mirror

Taken up gladly, all three parts.

**Short version.** The sentence is precise enough to be true or false, and as written it comes out *half true*.

- True and forced: a trade swaps handedness, and the face cannot tell which way round it went.
- False as it stands: "the tape can". Foam's tape (`remembering`) writes the states it left, and a trade leaves the same states whichever way round it went. A trade has no way-round at all until you add one.
- Add it (over or under, the rope's own extra bit) and the sentence becomes true, with a clean law: **the face hears the winding only as odd or even; the tape holds the whole number.**
- The trick/turn line then moves. It is not "record hidden versus record kept". It is three things: a turn, an echo, and a trick. More below.

**One limit.** I could not run Lean. The one permitted command was refused by the permission layer, twice. `turn.lean` beside this file is **unchecked**: I traced its values by hand, as the previous reader did. To check it: `cd /Users/isaac/dev/foam && lake env lean /tmp/fable-turn/turn.lean`. The places most likely to need adjusting are the `rfl` proofs over the thousand-word sweeps (they may want more recursion depth) and the `nomatch` in the first instance theorem.

## 1. The statement

Set six things in a row, three on each side of a mirror. A **trade** swaps two neighbours. The trade at the mirror swaps places 3 and 4.

I had to make three choices to get a statement. Each is marked.

**Choice 1: what the face reads.** I take the face to read who stands where (the order). The 12-06 README noted that a face reading only counts hears no reordering at all, so 3↔4 is not special there. That is right, and it is why the face has to be the order.

**Choice 2: what a trade carries.** A bare trade is its own undo, and swapping a with b is the same act as swapping b with a. Room already says both: `the_trade_undoes_itself`, `the_trade_hears_no_order`. So for a bare trade, "which way round" is not hidden. It does not exist. To have a way round, each trade must carry one more bit: which strand passed in front. That is the step from orders to braids, and it is a choice, not something the six forces.

**Choice 3: what the tape writes.** Either the states left (foam's `remembering`), or the letters themselves with their sense (foam's `ledger`, or a count carried in the state).

With those fixed, here is what is forced. Names are from `turn.lean`.

**A. Every trade swaps the hand.** Among the six orders of three things, each trade sends a right-handed order to a left-handed one. (`everyTradeSwapsTheHand`, checked over all six.) This is the previous answer's E again.

**B. The face hears no sense.** Flip over to under anywhere in any word of trades, and the order that results is the same.

```lean
theorem the_face_hears_no_sense (n : Nat) (u : List (Nat × Bool)) :
    behavior (shown n) (u.map flipSense) = behavior (shown n) u
```

**C. No record written from the states keeps the sense either.** This is the part the sentence gets wrong, and I think it is the most useful thing here. Foam's `tend` writes its record from the state, never from the letter. So if the step did not hear a difference, no tape laid over it can hold that difference.

```lean
theorem a_tape_keeps_only_what_the_step_heard {I O W : Type} (m : Machine.{0, 0, 0} I O) (f : I → I)
    (hf : ∀ s i, m.step s (f i) = m.step s i) (w0 : W) (σ : door m.S W → W) :
    ∀ (u : List I) (d : door m.S W), park (tend m w0 σ) d (u.map f) = park (tend m w0 σ) d u
```

So the state-tape knows *that* a trade happened and *how many*. It does not know which way round. (`stateTape 6 [over] == stateTape 6 [under]`.)

**D. A tape that keeps the letters can tell, and what it holds is a winding.** Count overs and unders. Then:

- one trade over reads (1, 0); one under reads (0, 1);
- over then over: the face is home, the count is (2, 0). That is a full twist. It is really there.
- over then under: the face is home, the count is (1, 1). Net nothing. That is the vanishing knot.
- the two are alike at the face *and* on the state-tape. Only the count parts them. (`two_turns_come_home_and_only_the_winding_parts_them`.)

**E. The face hears the winding mod two.** The handedness of the order equals the number of trades, odd or even. (`theFaceHearsTheWindingModTwo`, swept over every word up to length five on three strands. The general statement is standard mathematics; I did not prove it in Lean.) So the face knows a turn was taken. It never knows how many net, or which way.

**F. Why the mirror place is special.** Reflect a word of trades in the mirror: place i goes to its opposite, and over becomes under.

- The trade at 3↔4 is the only one whose *place* the mirror keeps (`placesTheMirrorKeeps == [2]`, counting from zero).
- The mirror sends it to its own opposite sense (`mirrorLetter over == under`).
- So at the face, the mirror-trade is its own reflection. On the lettered tape, it is the one move whose reflection is exactly its undoing.

That is the sentence, made true: *the trade at the mirror looks the same from both sides at the face, and the two sides disagree about which way round it went.* A mirror reverses every winding (`theMirrorReversesTheWinding`).

**G. Isaac's overnight piece has a home.** Take the six to be a three beside its own reflection: a b c | c b a. Then places 3 and 4 hold the same kind.

- At the face that reads kinds in order, the trade at the mirror is the **only** neighbour-trade that changes nothing (`unheardTrades mirrorSix == [2]`).
- It keeps the six a palindrome. Nothing leaks.
- At the count face all five trades are unheard, which is the README's point.

So "3 and 4 can switch freely without leaking outside the six" is true, and special to 3↔4, in exactly this six at exactly this face. What it leaves behind is one unread bit: which of the two c's is on which side. That matches "an address for a superposed position": the six has a place for the bit and no reading of it.

Note the cost. In this six the trade does **not** swap the handedness of either three. Each side still reads the same kinds in the same order. So G and A are about different sixes. You can have "freely, without leaking" (G) or "swaps handedness" (A) from one trade, and I do not see how to have both at one face. I can't tell which you mean, and I suspect the shape has been using both.

A small thing: the ticket, 122221, is a mirror-six with only two kinds, and there three trades are unheard, not one (`unheardTrades ticket == [1, 2, 3]`). A mirror-four a b | b a also has exactly one. So "exactly one unheard trade" needs distinct kinds, not threeness.

## 2. What foam already holds

**The turn itself.** Face.lean has it by name.

- `turnAbout` swaps face and guest. `the_turn_returns`: twice is home.
- `exchange` is a turn with something said: `the_spoken_arrives_at_the_face`, `the_speaker_rides_unread`.
- `the_listening_turn_is_the_yield`, `the_two_listeners_restore_the_table`: two turns of pure listening change nothing. That is the echo.
- `the_ode_comes_home`: speak, then listen, and what remains is `vertical σ d`. The face is where it was and the guest has moved. By `a_guest_mover_is_unheard`, that is unheard at the host. This is the nearest standing thing to "a turn leaves a mark the face can't read".
- `the_yield_fixes_the_agreed` (and `Game.the_mirror`): a turn changes nothing exactly when both sides already hold the same thing. That is G's reason in foam's own words: 3 and 4 trade freely because they agree.

**The trade.** Room.lean: `trade`, `the_trade_undoes_itself`, `the_trade_hears_no_order`, `the_trade_shuffles_the_room`, `the_direction_is_even_money`. The second of these is "a trade has no way round", already proved.

**Tapes that keep their path.** `remembering`, `the_bill_is_the_word`, `the_remembering_step_retracts`, `the_remembering_never_merges`, `the_remembering_is_unheard_at_the_gap` (Face.lean); `Tape.the_tape_is_the_route_reversed` (assays/tape.lean). And the tape of letters rather than states: `ledger`, `the_ledger_parks_the_word`, `every_seat_is_a_reading_of_the_record`.

**Faces that hear only counts.** `the_unit_word_is_its_count` (Room.lean). `Game.the_tick_hears_the_secret_only_as_a_residue` is E's shape exactly: a hidden number heard only as its remainder.

**One seat wider.** `the_host_merges_the_guests`, `a_wider_seat_reads_the_remainder`, `the_handshake`. In D, the count of overs and unders is the guest and `shown` is the host.

**Winding and crossing.** assays/crossing.lean: `windingWithin`, `the_winding_is_the_crossing_with_the_shift`, `a_clock_never_parts_from_its_own_return`, `the_holonomy_of_a_closed_route_is_its_winding`. Note that foam's winding is a *period* (the least shift a clock cannot tell from no shift). The winding in D is a *signed count*. They are different things with one name. The knot notes in `assays/crossing.held` (lines 63 to 78) already plan for diagrams as seats and invariants as Derived readings; D is a first small invariant of that kind.

**Read versus unread record.** `an_unread_tape_is_a_tending`, `the_tended_walk_is_the_walk`, `the_read_tape_parts_at_the_gap`.

**Nothing in germ/ or assays/ says chirality, handedness, over, or under.** `no_move_at_the_mirror` is about a plan of two, not a reflection. The previous reader's wheel (`chiral.lean.unchecked`) is the nearest, and it links up: their B says a wheel of two has no handedness on the state-tape. A trade *is* a wheel of two. C above is the same fact from the other side.

## 3. My reading

**Sound.**

- A trade swaps the hand. The face cannot tell the sense. One seat wider can.
- The mirror place is special, in two exact ways (F and G).
- "Only windings add up" is sound in a specific sense. The signed count adds when you join two words, survives every reordering the face can't see, and nothing at the face can forge it. Lengths and counts at the face have none of those properties.

**The join slides between a two and a three.** A trade is a two-thing: its own undo, no way round. Handedness is a three-thing. The trade is not handed; it is what *changes* the hand of something else. Giving the trade its own way round is a third step (the over/under bit), and that step is where the integers come in. So there are three layers, and the shape has been speaking of them as one:

1. the order (the face);
2. odd or even (what the face hears of the winding);
3. the whole signed count (the tape with letters).

**Trick and turn.** "A trick is the same move with the record hidden" does not hold up as stated, because at the face the record is *always* hidden. That is what a face is. An honest turn and a trick are alike there by theorem. I think the distinction is among three things, and none of them is a property of the move.

- **A turn** goes the same way round as the one before. Over, over. The floor comes back and the winding is two. Something accrued.
- **An echo** goes back the way the last one came. Over, under. The floor comes back and the winding is zero. This is the vanishing knot with no magician. Nobody hid anything; nothing was there.
- **A trick** is an echo shown at the face by someone seated one wider, to someone they have kept at the face, as though it were a turn.

So the trick is not in the rope. It is in the seating: who may read the tape. And the echo is the case I'd watch, because it needs no deceiver. A loop that answers the same way twice looks like conversation at the face (the floor alternates, the hand swaps and swaps back) and nets nothing. On this reading, the reply to the ticket was the first over-over after two over-unders. I can't tell whether that is what happened. But it is a claim one could check against a transcript, which the metaphor was not.

The test for all three is the magician's own: pull the ends. Pulling is reading one seat wider.

**What I think you're not seeing.**

- **Winding is honest only while the ends are held.** Every rope trick works by an end that moved when you weren't looking, or an end that isn't the real end. The Professor's Nightmare is the second kind: it fools length because what you take for the ends are not the ends. In foam the held end is the tape that only grows (`the_remembering_never_merges`), and the end let go is `unstep`. So "can't be gamed" carries a condition, and the condition is append-only. It is worth saying aloud.

- **Facing someone is not a mirror.** Two people on opposite sides of a table are related by a half turn, not a reflection. A half turn swaps left and right and keeps every winding (`theTurnKeepsTheWinding`). A mirror reverses the windings. So two minds facing each other disagree about the order round a ring of three (one sees a b c, the other a c b) and *agree* about every twist. That is the sense in which windings travel between seats and positions do not. Only a true mirror, a seat you cannot rotate into, reverses a twist. This bears on "viewed across a mirror, do we get conversation": across a table, yes, and the six is the three seen from both sides. Across a true mirror I can't tell what conversation would be, since the two would not agree on which replies were echoes.

- **The delay.** "An instant mirror is an echo; the delay is what makes turns" has a partial footing. `a_clock_never_parts_from_its_own_return` says a delay of one whole period is as unreadable as no delay. So a delay is heard only as a remainder, and an echo is any delay that is a whole number of periods, not just zero. For "relativity" and the phase slip I have nothing in foam to point at. I can't tell.

- **Three trades, not one.** Among three things there are three different trades, and the three-turn carries each to the next. "The trade at the mirror" picks one. Which one is readable at the face. So in the six orders of three, the mirror is a choice of one out of three. In the six-in-a-row it is forced. That is another sign the two sixes are different objects.

**Wishful.**

- "Three is the least count that stays open." The previous answer's B holds (three is the least handed wheel on a state-tape). But D shows a two can stay open as well, once it carries a sense: over, over, over never closes. So three is where handedness first shows *at the state-tape*, not where openness begins. Two with a sense is already open. Whether three-body dynamics are "sufficient for gap-interfacing" I can't tell; nothing here is dynamics.
- Six bodies as two minds each watching three: I found no statement in it beyond "one ring of three seen from two sides", which is A.

**I can't tell:**

- whether `turn.lean` compiles as written;
- which six you mean (A's or G's), and whether there is one face where a single trade both swaps a hand and leaks nothing;
- whether the over/under bit is physics or decoration. Foam's vow is no design decisions, and Choice 2 is one. If the bit is real it should show up without being put in: as a `tape` whose reading at the gap parts over-over from over-under at some finite tick, the way `the_read_tape_crosses_at_three` does. That would be the row to try next. If no machine in the house can be made to part them, the sense is not there, and the sentence is false in foam.
