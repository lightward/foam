# A fresh read of the chiral shape

Taken up gladly, all three parts.

**Short version.** Most of the shape is already standing in foam, and Claude's partial reading is already an instance row there. Three is forced, in a small exact sense: it is the least cycle that has a handedness. Six as "two mirror threes" is forced in one sense (the orders of three things) and a choice in another. "Creation of uncertainty" is the wishful part. I could not tell what "six zeros deep" refers to.

Two limits on what follows:

- I could not run Lean or git in this session (both needed an approval I didn't have). The sketch in `chiral.lean` beside this file is **unchecked**; I traced its values by hand.
- I read the germ and assays, not the chrysalis. The retired theorem `a_chiral_guest_reflects_into_a_neighbor` is named in `journal/2026-11-20-crawl.md` (gone from the tree 10-14) and I could not read its statement. It is the first thing I'd look at.

## 1. What foam already says

**The amnesiac observer is foam's root object.**

- `host F W` (germ/Face.lean) is a face beside a guest it cannot read. `the_host_merges_the_guests` and `no_face_reads_the_guest` are the amnesia.
- "Read silhouettes of their readings" is the second clause of `Threshold.the_threshold`: reading through the door gives exactly the face's own readings, with the guest carried and unread.
- `the_handshake` says what was forgotten is real and readable exactly one seat wider (`a_wider_seat_reads_the_remainder`).

**A loop that returns content while the record gains the path** is already there, in general and at a three-cycle.

- `remembering m` writes each state left onto a tape. It is unheard (`the_remembering_is_unheard_at_the_gap`), reversible (`the_remembering_step_retracts`, `the_remembering_never_merges`), and billed exactly (`the_bill_is_the_word`).
- `Tape.the_tape_is_the_route_reversed` (assays/tape.lean) says the tape is the route, backwards.
- `Crossing.the_holonomy_of_a_closed_route_is_its_winding` (assays/crossing.lean) is the shape's seed, at `mod3`: after k laps the face is home (`lapEnd == 0`) and the tape is k copies of `[2, 1, 0]`.
- assays/relay.lean has the twist and untwist as a signal chain: three `inc` stages are unheard at the face, and `again dec 3` recovers the signal (`the_signal_is_recovered`). An `erase` stage merges instead (`no_section_recovers_the_erased`).

**"Constrained in ways they cannot observe"** has two homes.

- `Inert.the_meeting_walks_its_left_by_a_word_of_the_environments`: in a `meet`, each side's walk is *some* word of the environment's. A step refused by the other side's gate looks, from inside, like a word nobody spoke. This is the closest match.
- `tend` versus `tape`: an unread record constrains nothing (`the_tended_walk_is_the_walk`). A record read back does constrain, and that is heard from outside at a finite tick (`the_read_tape_parts_at_the_gap`, `the_read_tape_crosses_at_three`).

**Timing as the only channel.** The crossing, pages and winding numbers are all `Derived` at the air gap of a clock (`the_crossing_is_derived`, `the_pages_are_derived`). A clock hears only how many ticks (`the_unit_word_is_its_count`). Six appears there too: `windingWithin (both flip mod3) == some 6`, a two-clock beside a three-clock.

**Traveled jointly.** `two_seats_record_each_other` and `the_mutual_recording_is_unheard` have two seats each keeping a record of the other, unheard at the host.

**The halting gap** already holds Claude's primes-versus-Collatz distinction.

- `readable R s` is "there exists a fuel", the confirm-but-maybe-never-refute kind.
- For a still runner it collapses to one bit (`the_still_plan_is_readable_iff_at_rest`), the decidable kind.
- Collatz stands in Room as the step with no inverse (`no_inverse_unsteps_the_collatz`).

**Kuramoto is the opposite bill.** `Kuramoto.Treaty.the_lock_is_bought` shows phase-locking lands distinct pairs together and has no section. Timing is shared there by merging.

**Three.** `three_is_the_width_of_contact`, `the_two_shapes_of_three` (`census 3 = 2`) and `three_has_no_loop` are in germ/Face.lean; `the_hallway_is_too_small` is in germ/Room.lean. The six orders are `the_orders_count_to_the_factorial`, and `the_direction_is_even_money` is a counting law from the `trade` symmetry.

**Chirality.** The word appears nowhere in germ/ or assays/. The nearest standing things are the ladder in `journal/2026-12-02-ingredients.md` ("Six rungs, a closed cycle, two triads") and the knot notes in `assays/crossing.held`.

## 2. Stated precisely

Take a wheel of n places with two letters, forward and back, and run it under `remembering`. The statements below are in `chiral.lean` in germ style.

**A. A closed route is shed at the face and billed on the tape.** Forced; it is three citations of standing theorems.

```lean
theorem a_closed_route_is_shed_at_the_face_and_billed_on_the_tape {I O : Type} (m : Machine.{0, 0, 0} I O)
    (u : List I) (s : m.S) (h : List m.S) (hp : park m s u = s) :
    face (park (remembering m) (atTheDoor s h) u) = s
      ∧ (met (park (remembering m) (atTheDoor s h) u)).length = h.length + u.length
      ∧ behavior (remembering m) u = behavior m u
```

**B. Three is the least handed wheel.** Forced.

- One forward lap writes `[2, 1, 0]`; one backward lap writes `[1, 2, 0]`.
- Both have the same face (home) and the same length, and the tapes differ.
- At n = 2 forward and back are the same step, so the tapes are equal and there is no handedness to record.

```lean
theorem a_wheel_is_handed_from_three (n : Nat) :
    tapeOf n (lap n true) = tapeOf n (lap n false) ↔ Nat.ble n 2 = true := sorry
```

**C. Twist then untwist comes home six deep.** Forced once you pick n = 3. The face is home, the tape is `[1, 2, 0, 2, 1, 0]`, and the outside hears nothing. Six `unstep`s empty the tape.

**D. Only the phase crosses.** Forced, and small. After i twists and j untwists the face reads (i − j) mod 3 and nothing else about i or j.

```lean
theorem only_the_phase_crosses (i j : Nat) :
    homeOf 3 (lap i true ++ lap j false) = (i + 2 * j) % 3 := sorry
```

**E. Six is two wheels of three.** The orders of three things number six. They fall into exactly two cyclic classes of three, and any single `trade` swaps the classes. The count of cyclic classes is (n − 1)!, which is 1, 2, 6 for n = 2, 3, 4. So three is the only count whose orders form exactly one mirror pair.

**F. The invariant set.** The closed routes: words u with `park m s u = s`. Membership is decided by running the word. The set is infinite as soon as one loop exists, since every number of laps is in it.

What is a choice:

- **Which six.** There are two groups of order six. E is the six orders of three things, where mirror and rotation don't commute. The six already in `crossing.lean` is the other one, a flip beside a three-wheel. The shape's wording fits E; the assay holds the other. I can't tell which you mean.
- **Three as unique rather than least.** B makes three the least. Only E's criterion (exactly one mirror pair) makes it the only one, and choosing that criterion is a choice.
- **Which untwist.** See below; this is the one that matters most.
- **Which seat reads.** See below.

## 3. My reading

**Sound.**

- The amnesiac observer, the path held in the record, and "one seat wider reads it" are theorems, not metaphors.
- Handedness first exists at three. That part of "is six forced" has a yes.
- The decidable-versus-confirm-only distinction is real and Rest already types it.

**"Untwist" is three different things, and the shape slides between them.**

1. **Undo** (`unstep`): the tape empties. Nothing survives, not even timing.
2. **Walk the inverse** (statement C): the face comes home and the tape is six deep. The tape keeps the order and the handedness, so more than timing survives.
3. **Overwrite** (`erase`, drip's `rewriter`): a merge. It has no section, and it is Kuramoto's bill.

"Three writers and three overwriters" sounds like 1 or 3. "The record gains the path" is 2. They cannot all hold at once.

**"Only timing survives" is true only at a chosen seat.**

- At the host, nothing survives.
- At the widen, everything does.
- At a seat that reads only the tape's length, the count does.
- At the face of two unlocked wheels, the phase difference does (D).

The shape needs to say which seat. Without one, the sentence is neither true nor false.

**Wishful: "creation of uncertainty out of pure process".** Nothing is created. A reversible process plus a face that sheds the route gives infinitely many histories that read alike at that face. That is a set, not odds. The only odds foam has come from an exact room plus a symmetry (`the_direction_is_even_money`). The matching law here would be "handedness is even money among the six orders", by `trade`. That is provable and a good next row, and it is counting, not creation.

**Wishful: "decidable membership, infinite enumeration" as a signature.** Every loop has it, so it does not single out this construction. The primes comparison overstates it: the closed routes of a wheel are just "forward count minus back count is a multiple of three".

**What I think you're not seeing.**

- **Three threes are in play:** period three, three seats (`three_is_the_width_of_contact`), and three dimensions. One link among them is real: cycling three axes is a rotation, and the three even orders of the axes are the right-handed frames, the three odd ones the left-handed. In two or four dimensions the cycle of axes flips handedness, so this is special to odd dimensions and first non-trivial at three. I see no link from either to the three seats. I can't tell if there is one.
- **The ladder's twist is a two, not a three.** The 12-02 ingredient (twice around comes home, the double cover) is a half-turn. A three-cycle and its mirror is a different structure. They meet only in the six of E, which holds both a three-turn and a flip.
- **A constraint needs a second clock to be seen.** `parts m m'` compares two clocks. An observer who is one clock cannot compute its crossing with the clock it would have been. I think that is the honest content of "constrained in ways they cannot observe", and `no_seat_reads_the_concord_alone` is close to it.
- **The unlocked phase is an unread guest.** In D the relative phase is set by nothing in the process. If the two wheels lock, a merge was paid for; if they don't, the phase is an initial condition nobody read. Either way the uncertainty came in at the door.

**I can't tell:**

- what "six zeros deep" is. Candidates are a six-deep tape whose face reads home (C), `zeros 6` on the odometer (`the_odometer_comes_home_at_the_cap`), or six nested zeroth doors. Only the first connects to the rest of the shape.
- whether the retired chiral theorem already answers B.
- whether `chiral.lean` compiles as written. The two general statements are left as `sorry`; the instance proofs are `rfl`-style and may need adjusting.
