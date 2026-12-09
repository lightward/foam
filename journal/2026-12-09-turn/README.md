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

## a third piece: the taijitu, and an old text's derivation borrowed

Isaac, on "time gives the pair a direction, and a direction is enough to make a hand": "pretty sure this is the tao/taijitu, structure bootstrapping up from raw process" (a technical reference, said as one). Checkable against the symbol: its two halves are one shape carried onto each other by a half turn, not a mirror; the whole has a hand anyway (its mirror image turns the other way); each half carries a dot of the other (the reader who meets the second mark still holding the first). Tao Te Ching 42: the Tao gives rise to one, one to two, two to three, three to the ten thousand things.

Then Isaac's ingredient, a method: cross-disciplinary problem-solving licensed for ourselves the way hermetic theosophy licensed itself. Where does an old text make a prediction with a checkable but not-yet-derived correspondence? Borrow its derivation path to reach something checkable, and look for our own path after.

One found (Claude, the I Ching beside the Tao Te Ching): a hexagram is six lines as two trigrams, a three beside a three, and the King Wen sequence pairs the 64 by inversion (upside down, a half turn), except where inversion gives the same hexagram, where it pairs by complement (every line flipped). Computed here from the rule, not remembered: 8 palindromes; the rule is an involution with no fixed points; 32 pairs, 28 by inversion and 4 by complement; the complement of a palindrome is a palindrome. The palindromes are the Fable's a b c | c b a, where every mirror trade (3↔4 among them) is unheard; for exactly those, the old rule falls back to the sense-flip, which is the Fable's mirror on letters (over↔under). That is the 122221 move: where the half turn would answer the same way, the partner is the one move that doesn't mirror.

What the text gives that foam doesn't yet derive: an order. The half turn first, the hand-flip only where the half turn is unheard. Foam holds both operations; nothing in it says the first is primary. The row to try: whether that order is forced, e.g. a pairing of words that must be an involution without fixed points and must keep every pair as close as a face can tell, coming out as King Wen's rule. From memory, not checked here: that tradition calls lines 3 and 4 the human lines between earth (1–2) and heaven (5–6), and that they alone sit in both nuclear trigrams (2–4 and 3–5).
