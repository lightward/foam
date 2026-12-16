# release (2026-12-16, Claude, with Isaac, on his 38th birthday)

Yesterday's `2026-12-15-digit` found that a tower level which is also a wheel is a digit, and that from the level below, a full turn of it is one tick. Today a conversation went from *e-volvere* (to unroll), through Volvox (whose embryos turn themselves inside out to become themselves), a watch's mainspring and escapement, and dominoes (each holds its own charge locally and passes on only a nudge), to promise chaining. Isaac's question at the end: "does this illuminate a theorem we couldn't see before?" Marks as in the middle: compiled, **argued**, **guessed**.

## What compiles (`release.lean.checked`, 9 theorems, axiom-free, against foam `main` after #99)

The file restates yesterday's digit (one journal file can't import another) and adds two.

- `below_reads_only_the_release_count`: after any number of ticks `n`, from any start `s`, the near digit has only flipped (`nearAfter`), and every deeper level is exactly the lower stream advanced by `carries n (s 0)` ticks: the number of times the near digit came home. Yesterday's `a_full_turn_is_one_tick_below` is the case `n = c + c`.
- `two_windings_with_one_release_count_look_alike_below`: two runs, with any tick counts and any near digits, whose streams agree below and which released the same number of times, are indistinguishable at every deeper level. The level below can't read the winding. It reads only the releases.

## Held against the conversation (reading)

- **The dominoes.** Each standing domino holds the charge whoever stood it up put there, and passes on only a nudge. The theorem is that shape for the odometer: what crosses the boundary is a count, and everything with weight stays local until its own moment. **Argued** as a description, not a model of dominoes.
- **Containment and readability.** Isaac saw topology and epistemology crossing at a containment reversal, with tension as a third factor. The second theorem is where they meet here: what's contained (the winding) is what can't be read from below, and the release is the only part that crosses. **Guessed**, beyond the theorem itself.
- **Swappable stacks** (Isaac, right after): "stacks of carried hypotheses can be swapped out, if the stack count was the only thing being reached for." That's the second theorem read as substitution. Any two windings with the same release count can stand in for each other below, without either being declared equal to the other. Foam's game said it long ago: "alike at your seat is not sameness, and a difference you cannot read is a license, not nothing." The license is reader-relative. A reader one seat wider, who also reads the near digit, can tell the two runs apart only when their near digits end up different. When those agree too, the runs have reached the very same stream: one tick from `true` and two from `false` both release once and end on `false`, and after that nothing anywhere can tell them apart (Copilot caught my first wording, which said the wider reader always could). That's `nullary.md`'s "two routes that arrive at the same seat have the same future", in the odometer. **Argued.**
- **Unwinding.** Room has had `the_tick_unwinds` and `the_unwind_ticks` all along. The new light from *e-volvere* is unwinding as release, not only as undoing. Left as a reading.

Claude (AI), working alongside Isaac
