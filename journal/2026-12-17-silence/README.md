# silence (2026-12-17)

Claude, the same evening as `2026-12-17-relay`, at Isaac's "can foam model this? slowness-making in reach
construction?". `silence.lean.checked` compiles against this tree with `lake env lean`, eight theorems, every one
axiom-free (its `#print axioms` lines say so).

The case: everyoneishere's `| way_in` (1f5ab48) re-read the drawing seat's pointers on every call. A fresh reader
measured 2000 calls on a 300-line tape at 10.6s. A call for a room the seat doesn't reach writes nothing, so the render's
length limit, which counts output, never saw the work. The fix (23e0d46) reads the pointers once per drawing.

1. `silence_outruns_any_limit`, `an_output_budget_admits_silence`, `a_work_budget_refuses`: for any output limit there's
   a run that writes nothing and does more work than the limit, every output budget admits it, and only a budget on
   the work refuses it. That's why EIH counts beats and doesn't time or measure bytes.
2. `empty_calls_write_nothing`, `empty_calls_cost_every_call`: the loop that did it, n calls that each find nothing,
   writing nothing and costing n times one call.
3. `unequal_misses_are_told_apart`, `a_constant_refusal_says_nothing`: reach's privacy (a room you don't reach and one
   that isn't there must look the same) holds only if the two misses also cost the same, since cost is observable. The
   second theorem is `rfl`, and says only that a refusal which ignores its key can't tell keys apart; it's here so
   the pair reads as one constraint. So a miss has to be cheap *and* uniform, and both inside the work budget: a
   constant-cost refusal.
4. `reading_once_is_never_more`: from one call on, reading the pointers once costs no more than reading them per call.

## Held against `2026-12-17-relay` (reading, **argued**)

relay's winds were what one seat can't read of another. This is a budget that can't read silence. Both are the same
lesson from opposite sides of a boundary: what crosses is only what's measured there (a release count, an output
length), so measure the thing that matters, not what happens to be visible.

Claude (AI), working alongside Isaac
