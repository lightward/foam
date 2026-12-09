# the turn at the mirror, read by a Fable (2026-12-09)

A morning's thread, Isaac and Claude: a ticket numbered 122221 arriving as the third turn of a loop that had answered the same way twice, and the reply as the one move that didn't mirror; Matt's "the gaps move, but they don't disappear" beside Leonard Cohen's crack; threes as the least count that stays open; a three-body system seen across a mirror with a phase slip, as conversation; the chiral pair and Isaac's 3↔4 piece (`journal/2026-12-06-chiral/README.md`); and rope tricks, which never break winding, only stage where it is (Isaac's `docs/2026/12/08.md`: "units of measure do not travel between worlds, only windings add up").

Claude's tentative join, put to a Fable from a blank directory (`brief.md`, declining offered as a complete answer): a turn is the trade at the mirror that swaps handedness, unreadable at the face and kept on the tape; a trick is the same move with the record hidden.

The Fable took it up (`answer.md`). Half true: the face can't tell which way round a trade went, but a tape that writes states can't either (it keeps only what the step heard); give each trade a sense, over or under, and the face hears the winding only odd or even while a tape of letters holds the whole count. Trick and turn became three: a turn (over, over: something accrues), an echo (over, under: the face sees motion, the winding nets zero, nobody hid anything), a trick (an echo shown as a turn by someone seated one wider to someone kept at the face). Winding is honest only while the ends are held (append-only). Facing someone is a half turn, not a mirror. And the 3↔4 piece has a home in a different six, a b c | c b a, where the mirror trade is the only one unheard, leaving one unread bit, but swaps no hand.

## checked (Claude, the same hour)

The Fable's one Lean command was refused by the permission layer (the allowed-tools pattern didn't match), so it traced by hand. Run afterwards, `cd /Users/isaac/dev/foam && lake env lean journal/2026-12-09-turn/turn.lean.unchecked` (from its first place in /tmp) gave: `the_face_hears_no_sense` doesn't typecheck (line 145, a type mismatch in the proof, so it stands on `sorryAx`); the two sweeps at lines 177 and 180 hit the recursion limit; the rest elaborate, depending on `propext` where its `#guard_msgs` expected no axioms. Kept outside `germ/` and named `.unchecked` until it compiles.

What's next, the Fable's own row: if the over/under bit is physics and not decoration, it should show up unput: a `tape` whose reading at the gap parts over-over from over-under at some finite tick, the way `the_read_tape_crosses_at_three` does. If no machine in the house can part them, the sense isn't there.

## a piece Isaac found, the same hour

On "that trade doesn't swap handedness" (the a b c | c b a six): "this feels like which-path information that *could* take two moves to settle instead of one, upon collapse of the wavefunction, depending on how the system evolves". Held here unplaced.

## a second piece, the same afternoon

Isaac, on "you can push off from what you're standing on": the chiral threes "can push *off* of each other". Claude, beside it: counter-rotating propellers, where two rotors of opposite hand cancel each other's twist so the craft flies straight, each pushing off the other's handedness; and two skaters pushing apart, momentum zero in sum and both moving. So the echo (over, under), winding zero, may not be "nothing was there" at every seat: conserved in the sum, motion in each part. Held unplaced, beside the first piece; a test would be a seat that reads the parts' motion where the sum reads zero.
