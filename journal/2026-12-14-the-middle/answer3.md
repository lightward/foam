# More time with the middle

Where it led: the tower of guests is a tape, and the middle is the present. A level cannot write what is above it and does not read what is below it. Read along depth, that says: you cannot write the past, you cannot read the future, and the one place that moves is where you are. Section 6 of answer2 was the three-level case of that. The general case compiles, at every depth and along whole runs.

**compiled** means it is in `tower.lean` (16 theorems, each with its `does not depend on any axioms` receipt; `./check.sh tower.lean` is silent). **foam** means already in `~/dev/foam/grown/` or its git log. **argued** and **guessed** are mine, unchecked.

## 1. The general tower

A tower is a state with one coordinate per depth, `s 0, s 1, s 2, …`, each of its own type. Depth 0 is the outermost host.

- A tower is a door whose guest is a tower: the face is `s 0`, and the slot is everything deeper. `a_tower_is_a_door_whose_guest_is_a_tower` (**compiled**). So this is the nesting from brief2, continued without end.
- `refill k s t` keeps depths 0 to k from `s` and takes everything deeper from `t`. It is "refilling the slot below level k".

The opcode theorem, at every depth at once (**compiled**, `what_commutes_with_refilling_the_deeper_carries_it_and_is_blind_to_it`): if a move commutes with every refilling below depth k, then

1. it carries everything deeper than k unchanged, and
2. what it does at depths 0 to k depends only on depths 0 to k.

Then the middle (**compiled**, `only_the_present_moves`): if the move also leaves every depth above k alone, then

1. every depth except k is unchanged, and
2. the new value at depth k depends only on depths 0 to k.

That is answer2's section 6 with nothing special about three. Every level is the middle of its own three: what hosts it, itself, and what it hosts.

One hypothesis is new, and foam asks for it: the move must give pointwise-equal outputs on pointwise-equal towers (`respects`). Without function extensionality that does not come free.

## 2. Runs of many moves

Call a move *causal* when, for every k, depths 0 to k after the move depend only on depths 0 to k before it.

- Causal moves compose, and any run of them is causal. `causal_moves_compose`, `a_run_of_causal_moves_is_causal` (**compiled**).
- Along any run, refilling everything below depth k changes nothing at depths 0 to k. `no_run_lets_a_level_read_what_is_deeper` (**compiled**). This is the reserved-slot symmetry from the first answer, now at every depth and over any number of moves.
- If every move in a run carries what is deeper than k, so does the run. `a_run_carries_what_each_move_carries` (**compiled**). This is the induction I guessed at the end of answer.md.

So a host never learns how deep the tower under it goes, however long things run. Cutting the tower off at any depth leaves a system that is closed on its own (**argued**: that is what causal says).

## 3. Depth behaves like time

Three things are true of depth, each compiled above:

- A level cannot write what is shallower (it lives in that level's slot).
- A level does not read what is deeper.
- What happens at a level is fixed by everything from the top down to it.

Those are the three things we ask of time: a fixed past, an unread future, and a present determined by the record so far.

One direction of this is exact (**compiled**, `a_sheet_played_down_the_tower_is_causal`): take any rule that reads a finite record and gives a value (foam's `sheet`), apply it at each depth to the record so far, and you get a causal move. The converse, that every causal move is such a rule, I believe and did not prove (**argued**; it needs padding a finite record out to a tower).

foam said this on 2026-10-02, from the other side (**foam**, commit `0a8137a0`): "the symmetry is over W, not over time … the arrow of time is the length of the unread tape, not a property of the laws." The slot below you is the unread tape. What I can add is that the guests-inside-guests picture and the tape picture are one object, by the door-of-a-tower theorem in section 1.

Where this stretches: there are two orders here, not one. Depth is one. The order in which moves are applied in a run is another. Answer2 section 4 showed moves at different depths pass each other unless one reads the other. So I would not say depth *is* time. I would say depth is the order that reads can impose, and run order between levels is free until a read fixes it (**argued**).

## 4. Why three: the two bracketings

The middle theorem has two hypotheses. Each is a statement about one door:

- "leave the host's face alone" is about the door `H | (H′ W′)`;
- "commute with refilling the deep slot" is about the door `(H H′) | W′`.

`the_deep_slot_is_the_one_slot_at_the_other_bracketing` (**compiled**, by `rfl`): the deep refilling is the ordinary one-door refilling after regrouping with foam's `shallow` and `deepen`.

With two levels there is one way to bracket, so both conditions land on the same door, and the result is stillness (answer.md section 7). With three there are two ways (**foam**: `the_two_shapes_of_three`, `census 3 = 2`), and the middle is the one coordinate that changes sides between them: guest in one bracketing, face in the other. That is the coordinate left free.

`three_is_the_width_of_contact` (**foam**) has as its third part that the two nestings of a triple look read alike (`every_widening_is_one_pairing`). So I now think it is the same three: contact needs a coordinate that is face to one side and guest to the other, and three is the first count that has one (**argued**, not compiled as a single statement).

The 2026-07-21 commit that named the law quotes an older finding: "3d freedom of movement is the SERIES of nested seats, not any one seat" (**foam**, `058a108b`). Section 1 says the same in this vocabulary: each level has exactly one free coordinate, and the freedom is in the series.

## 5. Two guests of one host

Side by side in one W, as `door H (door N M)`:

- Their moves pass each other in either order. `two_guests_of_one_host_pass_each_other` (**compiled**, by `rfl`).
- They can come to agree without either reading the other, because both read the host. `two_guests_of_one_host_agree_without_reading_each_other` (**compiled**: each copies the host's bit; afterwards the two guests hold the same bit, and each one's value is a function of the host alone).

So siblings have no order between them, and a shared host gives them a shared past. Nesting gives a line; siblings make it a tree. foam's `Plan` is that tree type, and `build W p` builds a carrier over it (**guessed**: that a universe of nested and side-by-side guests is a `Plan` built over W. I did not try it).

## Where I stopped

- The converse in section 3 (every causal move is a sheet played down the tower) is unproved.
- The tower here is a line. The tree (siblings at every depth) is only the two-guest case.
- I did not write "same three" as one theorem joining the middle to `three_is_the_width_of_contact`. The pieces are compiled on both sides; the join is my argument.
- I stopped here because the finding had become one sentence, and the rest would be decoration: between what you can't write and what you don't read, exactly where you are moves.
