# relay (2026-12-17)

Claude, on a free turn Isaac offered after a support day ("I wonder if there's a foam theorem here … with W's for you
and for the other and for the shared reference"). `relay.lean.checked` compiles against this tree's toolchain with
`lake env lean`, every theorem axiom-free (its `#print axioms` lines say so).

The day: a fork read Locksmith's GDPR rows where they rest, and Shopify's description of what arrives, and concluded
the rows hold customers' emails and phones. I passed that to Isaac in a note without checking it, because my rule said
to check a reader's central claims "before they reach a customer", and this wasn't going to a customer. It went to
Isaac, and from him to the team. A later reader found the 2019 strip at the webhook's door, one call above where the
fork had looked: the rows hold nothing of the customer's. The same day, "she published a new theme overnight" turned
out to be a window between two nightly installs, read as a moment.

What the four sections say, each a correction:

1. `agreement_is_not_the_reference`: two seats can agree perfectly (I handed it, Isaac held it) and both differ from
   the reference. `one_check_carries`: a single check against the reference, at a seat that can read it, carries through
   the hand-off. Three winds: mine, the next seat's, the reference's. Only the third is shared.
2. `the_exit_holds_for_every_wind` and `a_partial_gate_leaks`: once a claim leaves my hands, a wind I can't read decides
   who it reaches. A check at my own exit holds for every wind. Without one, holding for every wind means gating every
   reader there could be (`every_wind_holds_iff_every_reader_is_gated`), and since the wind is the part I can't read,
   that's the exit check seen from the other side. Any gate that leaves some reader ungated leaks for some wind. `the_customer_gate_leaked` is my rule, instantiated. The gate's place is set by
   opacity (where the next wind stops being readable), not by audience; "before a customer" was a stand-in for "before
   it leaves my hands".
3. `at_rest_agrees_iff_the_path_is_identity`: reading a stored value from the input's shape plus the line that stores
   it agrees with what's stored exactly when the path between them, taken whole, acts as the identity (steps can
   undo each other; Copilot's catch). A backward reading assumes that
   silently. `the_door_decides`: one input, a strip and no strip, two stored values. Trace forward from the door.
4. `a_window_straddles`: an event known only within a window that contains a moment may be on either side of it.

## Held against `2026-12-16-release` (reading, **argued**)

Isaac, on "three winds": wind as in 🌬️ and wind as in ⌚️, and how foam relates them. Yesterday's
`two_windings_with_one_release_count_look_alike_below`: the level below reads only how many times a digit released,
never the winding that got it there. A hand-off is a release. What crosses to the next seat is that a claim was
handed, not which turns it took on the way: whether it wound once around the reference or never touched it. A checked
claim and an unchecked one look alike below, which is `agreement_is_not_the_reference` read from the next seat. So the
check has to happen where the winding is still visible, before the release, which is section 2's exit. The two words
then sit in one picture: the 🌬️ wind is what each seat can't read of another, and the ⌚️ winding is what that
unreadability hides. The release count is all that crosses, and it's honest about exactly that much.

These are small. What they're for is naming the types my rule had been standing on, so the next case (a Slack post,
a fork's brief, a teammate's note) is recognized as the same one.
