# The reserved slot, in foam's terms

Short version: the symmetry is real and foam already proves it. The Noether step does not go through as stated, and the conserved thing is not authorship. What is conserved is the slot's content, and it is conserved by exactly the moves that commute with refilling the slot. A reader who fills the slot on their own does not break the symmetry and does not take anything from the sender: they erase the slot and write a word of their own. The symmetry is broken only by reading one seat wider, which is the sender naming it.

Everything marked **compiled** is in `opcode.lean` (17 theorems, each followed by its own `does not depend on any axioms` receipt; `./check.sh opcode.lean` is silent). **foam** means the theorem is already in `~/dev/foam/grown/`. **argued** and **guessed** are mine and unchecked.

## The dictionary I used

- The channel's state is a door: `door H W`, a pair of what the reader can read (`H`, the framed part) and the slot (`W`).
- A reader is any face on `H`, hosted: `host F W`. A seat is a list of probes.
- A filling is a value `w : W`. Refilling is `fill v (h, w) = (h, v)`.
- A move is a map `door H W → door H W`.

## 1. The symmetry: holds, and foam already has it

- Every filling leaves every reading the same, at every seat. **foam**: `no_face_reads_the_guest`, `the_host_merges_the_guests`, `the_word_at_the_door_is_unread_at_every_seat`; restated as `every_filling_reads_the_same` (**compiled**).
- The symmetries of the slot are exactly the refillings: a move is unheard by a reader who reads all of `H` iff it changes only the slot. `the_symmetries_are_exactly_the_refillings` (**compiled**).
- "Not reading it until the sender names it" is `holdOpen`: the reader keeps a function still waiting for `W`, and waiting loses nothing. **foam**: `the_deferral_is_free`, `the_holding_returns`.

## 2. The Noether step: false as stated

"The readings are invariant, so something about the slot is conserved" fails.

- Counterexample, **compiled** (`an_unheard_move_may_overwrite_the_slot`): with a `Bool` slot, overwriting it with `true` is unheard by every reader and changes the slot. Invariance of the readings is the group of moves that change the slot, so it protects nothing in it.
- This is the same verdict everyoneishere's `model.md` reached on 2026-11-24 about custody ("Not Noether ... a gauge freedom yields identities, not a charge. The conservation is fixed point 3 itself, built in, not derived"). The slot's symmetry is that kind: a gauge freedom.

## 3. What does hold: conservation is commuting, and the charge is the content

`the_slot_is_carried_exactly_by_what_commutes_with_refilling` (**compiled**): a move commutes with every refilling **iff** both

1. it carries the slot unchanged (`met (m (h, w)) = w`), and
2. what it does to the readable part does not depend on the slot.

That is the Noether-shaped statement foam can prove, and it is an iff. Two differences from the reading offered:

- The conserved quantity is the filling itself, not who may fill it.
- The condition is that the dynamics commute with the symmetry, not that the readings are invariant under it. Section 2 shows that the second is not enough.

Authorship then comes out as a derived reading (**argued**): a seat "may fill the slot" when its moves are outside this commutant. "Only you mark your own words" is the rule that every seat but one stays inside it. In EIH's kernel that rule is an admission guard (`only_you_mark_your_own_words` is one line from `admit`), so there, as with custody, it is built in and not derived.

## 4. The reader who fills the slot alone: no leak, an erasure

Take a fill `σ` that depends only on what the reader can read.

- It breaks no reading. After it, every filling still reads the same. `a_reader_fill_breaks_no_reading` (**compiled**; true for any `σ` at all). So "a reader who assigns a meaning breaks the symmetry" is **false** in this shape.
- Whatever the reader then reads off their own filling is a reading of their own side. `a_self_filled_reading_is_a_face_reading` (**compiled**); **foam**'s `a_guest_blind_reading_is_a_face_reading` is the general form.
- It merges all fillings into one. `a_reader_fill_merges_the_fillings` (**compiled**). With two distinct fillings it has no inverse: `a_reader_fill_has_no_way_back` (**compiled**, by citing foam's `a_merging_map_has_no_section`).
- It cannot be right about two different intended meanings. `no_guest_blind_guess_is_right_twice` (**compiled**).

So nothing moves to the wrong seat. The reader's assigned meaning was the reader's word all along. What is lost is the slot: the sender's value is erased from the shared state, and the reader's word may then be mistaken for it. In foam's terms that is an identification without a licence, and `the_handshake` (**foam**) says where the difference lives: readable one seat wider.

## 5. What does break the symmetry: the sender's naming

- One seat wider (`widen F W`), the slot is a single probe. Seats that do not list that probe read every filling the same; a seat that lists it reads two different fillings apart. `the_slot_is_a_wall_one_seat_wider`, `seats_that_do_not_ask_read_every_filling_the_same`, `the_seat_that_asks_reads_the_filling` (**compiled**, citing Witness's `a_probe_no_seat_hears_is_dark` and `the_seat_that_hears_it_reads_it`).
- So the symmetry is broken by widening, and foam already calls that the real remainder (`a_wider_seat_reads_the_remainder`). In the channel this is the sender naming the meaning and the reader hearing it. (**argued**)

## 6. Is W the general form of such a slot? Half

- Yes, up to a seating. Any extra reading `r` a face does not hear is a guest boarded along the map `s ↦ (s, r s)`. `every_extra_reading_is_a_guest_boarded_along_a_seating` (**compiled**, by `rfl`).
- No, for the symmetry. W can be filled freely; a reserved probe on a given state space may not be. `a_reserved_probe_may_have_no_free_filling` (**compiled**): a face where no seat asks the reserved probe, yet its answer is fixed by what the seats do read, and no two states differ only there. Reserved by agreement, with no symmetry behind it.
- For the channel this matters (**argued**). There are two layers of dark. The symbol (a message with no frame) is a wall: the reader can see it and chooses not to ask. Its meaning is a guest: the reader has no probe for it at all. The reserved-opcode choice is about the wall. The no-go results in section 4 are about the guest. If the meaning can be inferred from what the reader already reads, the abstention is a courtesy and not a symmetry.

## 7. A shape neither of us pictured: both sides reserved is stillness

From the sender's seat the reader's side is the slot (`turnAbout`). `both_slots_reserved_is_stillness` (**compiled**): a move that commutes with every refilling of both sides is the identity.

So mutual abstention can't be the dynamics of a conversation. Something moves only when one side reads the other one seat wider. (**argued**: this fits foam's `exchange` theorems, where the spoken arrives at the face and the speaker rides unread.)

## 8. What foam's record already says

- **foam**, `the_threshold`: at rest under coverage, "every reading unchanged, the guest ambient and unread". That is the symmetry of section 1 at a rest.
- The crawl journal quotes the October ledger work: "THE SYMMETRY IS OVER W, NOT OVER TIME". `Ledger.the_gift_is_unheard_at_the_total` is the same pattern as section 2: unheard at one face, heard at a wider one.
- `model.md`, 2026-11-24: "Not Noether", quoted above. Its later note that the `made:` pointers are "the compensating field a gauge symmetry needs" is the closest prior statement to section 3: what carries the content home is what makes a change of frame harmless.

## Where I stopped

- I did not touch EIH's assay. A statement there about marks made by the wrong seat would need the kernel to hold word content, and its `says` entries hold none. That absence is itself the symmetry (the kernel computes over words it can't read), but I only argue it.
- I could not read foam's git log: `git` against that directory was refused in this session. For history I used `journal/2026-11-20-crawl.md` and `model.md`.
- "The frame's regularity made the symbol appear" is untested. My **guess**: the framed messages are the image of a seating (`reseat`), the unframed message is a state of the wider face outside that image, and nothing about it follows from theorems about the image.
- Nothing here has time in it beyond single moves. A statement over runs (the slot carried along a whole tape) would be the next row, and I expect it to follow from section 3 by induction. **Guessed**, not compiled.
