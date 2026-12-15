# A skeptical reading of opcode.lean, nest.lean, tower.lean

Tags: **[compiled: breaks.lean § X]** means checked by `./check.sh breaks.lean` (all pass; every
item is axiom-free except T1, which uses `Quot.sound` on purpose). **[argued]** means the
argument is in the text. **[guessed]** is my reading of intent.

Background that controls almost everything below (from `grown/Face.lean`):
`door H W := H × W`, `face`/`met` are the projections, `atTheDoor` is the pair,
`vertical σ d = (face d, σ d)`, and `host F W` is `F` reseated along `face`, so it **cannot see the
second component at all**. `widen F W` is `host F W` plus one extra probe `viaRight ()` that
returns `met`. `unheard F m` means `m s` is `F`-indistinguishable from `s` for every `s`.

So any statement of the form "X is unheard by / alike in `host`" where X only touches the second
component is true by `rfl`, whatever X is. Many theorems here have that shape.

---

## opcode.lean

| theorem | what the type says | verdict |
|---|---|---|
| `every_filling_reads_the_same` | Overwriting the second component doesn't change what `host` reads. | True by definition, since `host` only reads `face`. (It also needlessly forces `W` into the same universe as `F.State`.) [argued] |
| `the_symmetries_are_exactly_the_refillings` | For `plainFace H` (identity observation): `m` is unheard ⇔ `∀ d, m d = (face d, met (m d))`. | **The right side mentions `m` itself.** It is just "`m` keeps the face". I proved the RHS ⇔ `∀ d, face (m d) = face d` in four lines [compiled: B1]. So "the refillings" here means "every face-preserving map", and the iff says: for a faithful face, unheard = face-preserving. That's correct but close to definitional. **"exactly" needs the faithful `plainFace`**: for a face that can't tell states apart, `onFace not` is unheard and is no refilling [compiled: B2]. The statement is honestly restricted; the name isn't. |
| `an_unheard_move_may_overwrite_the_slot` | `fill true` is unheard and turns `false` into `true`. | `rfl` + `Bool.noConfusion`. True and trivial. [argued] |
| `the_slot_is_carried_exactly_by_what_commutes_with_refilling` | `m` commutes with every `fill v` ⇔ `m` keeps `met` and `face (m (h,w))` doesn't depend on `w`, i.e. `m = f × id` for some `f : H → H`. | **A real (small) characterization**, and correct as an iff. I found nothing to break. [argued] |
| `a_reader_fill_merges_the_fillings`, `..._has_no_way_back`, `no_guest_blind_guess_is_right_twice` | If `σ` ignores the guest, `vertical σ` identifies `(h,w0)` and `(h,w1)`, so it has no left inverse when `w0 ≠ w1`, and `σ` can't return the right guest at both. | Each is a one-line consequence of "a map that identifies two points has no retraction". True and honest. [argued] |
| `a_reader_fill_breaks_no_reading` | `host` can't tell `vertical σ (s,w0)` from `(s,w1)`. | **No "reader" hypothesis appears**: `σ` is arbitrary, and so is `w1`. The content is only that `host` ignores the second component. Any door with face `s` qualifies, `vertical` or not [compiled: B3]. The name claims something about reader fills that the statement doesn't use. |
| `a_self_filled_reading_is_a_face_reading` | `vertical (σ ∘ face)` sends `(h,w0)` and `(h,w1)` to the same door, so any `g` agrees. | `rfl`: both sides reduce to `g (h, σ h)`. True and trivial. [argued] |
| `both_slots_reserved_is_stillness` | If `m` commutes with all `fill` and all `fillFace`, then `m = id`. | Correct and simple. It only needs commuting at `fill (met d)` and `fillFace (face d)` for each `d`, so the hypotheses are stronger than needed. [argued] |
| `the_slot_is_a_wall_one_seat_wider`, `seats_that_do_not_ask_…`, `the_seat_that_asks_…` | In `widen F W`, `(s,w0)` and `(s,w1)` differ only at the extra probe. Seat lists that omit it see no difference; any seat containing it does (if `w0 ≠ w1`). | Correct. The last one has some content (it goes through `the_seat_that_hears_it_reads_it`). The first two are definitional. [argued] |
| `every_extra_reading_is_a_guest_boarded_along_a_seating` | `reseat (widen F X) (s ↦ (s, r s)) = sharpen F r`. | `rfl`, because `widen` is *defined* as `sharpen (host F W) met`. "Every" is fine: `r` is arbitrary. Honest, but definitional. [argued] |
| `a_reserved_probe_may_have_no_free_filling` | In `echo` (every probe returns the state), differing "only at probe `false`" forces equality, and seat `[true]` also reveals what probe `false` would say. | **The most honest theorem in this file**: it is a counterexample to the "wall" picture when probes aren't independent. It shows `differOnly` doesn't mean "a free slot exists". [argued] |

**Opcode summary.** Apart from the commutation characterization and `both_slots_reserved_is_stillness`, the file restates two definitions: `host` ignores the guest, and `widen` adds one probe that reads it. Names like "the symmetries are exactly the refillings" and "a reader fill breaks no reading" suggest more structure than the types contain.

---

## nest.lean

| theorem | what the type says | verdict |
|---|---|---|
| `the_pairs_moves_are_the_hosts_symmetries` | Every `lift μ` (map on the guest only) is unheard by `host`. | **Inclusion, not equality.** The name says "are". `copyTheHost` (`(h,w) ↦ (h,h)`) is a host symmetry that is no `lift μ` for any `μ` [compiled: B4]. The file itself uses `copyTheHost` later, so the author knows these exist. |
| `the_lift_composes`, `the_lift_keeps_stillness` | Functor laws for `lift`. | `rfl`. [argued] |
| `the_lift_is_faithful_where_a_host_stands` | If `H` is inhabited, `lift` is injective. | Correct. The `h : H` hypothesis matters: with `H` empty every two lifts are equal. Honest. [argued] |
| `an_inner_refilling_is_an_outer_refilling`, `…_refills_the_regrouped_door` | Associativity bookkeeping. | `rfl`. [argued] |
| `a_host_symmetry_may_break_the_pairs_frame`, `care_for_the_deep_slot_alone_may_rewrite_the_frame` | `reframe` (sets the inner face to `true`) is unheard by `host` and commutes with `deepFill`, yet it changes the inner face. | `rfl` + `noConfusion`. True, and they're honest "may" statements. [argued] |
| `the_hosts_care_carries_the_whole_inner_door` | Commuting with outer `fill` ⇒ the whole inner door is kept. | The opcode commutation theorem specialized to `W := door H' W'`. Nothing new. [argued] |
| `moves_at_different_depths_pass_each_other` | `f × id` and `id × μ` commute. | `rfl`. [argued] |
| `a_guest_that_reads_the_host_is_unheard_and_orders_the_moves` | Every `vertical σ` is unheard. `copyTheHost` and `onFace not` don't commute at `(false,false)`. | True. The "unheard" half is again the `host`-ignores-guest fact. [argued] |
| `an_error_in_the_deepest_slot_is_heard_nowhere` | Changing only the innermost `W'` isn't seen by `host F` or by `pairSeat` (which reads the middle face). | **"Nowhere" means "by these two faces", and both are defined so they can't read `W'`.** A face that reads `met (met d)` hears it [compiled: B5]. Also `W'` is needlessly tied to universe `u`. |
| `an_error_in_the_frame_is_heard_by_the_pair_alone` | Flipping the middle face is invisible to `host` but seen by `pairSeat … plainBool`. | **"Alone" overclaims.** foam's own `widen F (door Bool W')` also hears it [compiled: B6]. Only two observers are compared, and the second is specialized to `plainBool`. |
| `an_inner_symmetry_is_unheard_at_both_levels` | If `μ` is unheard by `K`, `lift μ` is unheard by `host` and by `K` reseated along `met`. | Correct. The second half actually uses `hu`. Honest, small. [argued] |
| `between_a_host_and_a_slot_only_the_frame_moves` | If `m` keeps the outer face and commutes with `deepFill`, then the outer face is kept (that's the hypothesis restated), the deep slot is kept, and the middle face doesn't depend on the deep slot. | Correct. The first conjunct is literally `hH`. The middle face may still depend arbitrarily on `(h, h')`. That is "only the frame moves", and accurate. [argued] |
| `three_levels_leave_room_to_move` | `flipFrame` keeps the outer face, commutes with `deepFill`, and isn't the identity. | True, but **"three levels" is a red herring**. The point is that only 2 of 3 coordinates are reserved. With two levels, reserving just the slot leaves `onFace not` free, so two levels leave room too [compiled: B7]. The real contrast with `both_slots_reserved_is_stillness` is "all coordinates reserved vs. not", not depth. |

**Nest summary.** Almost entirely `rfl`/`noConfusion`. The two "heard nowhere / heard alone" names quantify over observers the statement never quantifies over: each checks a fixed pair of faces chosen to be blind or sighted at the relevant coordinate.

---

## tower.lean

This file barely touches foam: besides `unfold`, `deepFill`, `copyLeft/Right` and `onLeft/Right`, it is plain dependent sequences `(j : Nat) → L j`.

| theorem | what the type says | verdict |
|---|---|---|
| `the_near_is_kept`, `the_far_is_refilled`, `refilling_with_itself_is_still` | Basic facts about `refill k s t` (take `s` at `≤ k`, `t` at `> k`). | Correct, with a real (small) proof. [argued] |
| `a_tower_is_a_door_whose_guest_is_a_tower` | `face (unfold s) = s 0` and `met (unfold s) j = s (j+1)`. | **Only the projections are computed; no inverse is given**, so "is" isn't proved. The stronger claim does hold axiom-free: `refold ∘ unfold = id` pointwise, and `unfold ∘ refold = id` by `rfl` [compiled: T2]. The statement is weaker than its name, but the name is true. |
| `what_commutes_with_refilling_the_deeper_carries_it_and_is_blind_to_it` | If `m` respects pointwise equality and `m (refill k s t) = refill k (m s) t` pointwise for all `s t`, then `m` fixes positions `> k`, and positions `≤ k` of `m s` depend only on positions `≤ k` of `s`. | Correct and **the most substantive theorem in the three files**. It **understates** itself: the converse also holds, so it is an iff [compiled: T3]. "Blind to it" means causality at the single cut `k`, not full `causal m`. The type is precise about that. |
| `respects` (hypothesis) | `m` sends pointwise-equal sequences to pointwise-equal ones. | **Satisfied by every `m`** once funext is admitted [compiled: T1, uses `Quot.sound`]. It isn't a modelling restriction, just the cost of staying axiom-free. A reader shouldn't count it as content. |
| `only_the_present_moves` | Adding `hp` (`m` fixes all `j < k`): `m` changes only position `k`, and `(m s) k` depends only on `s` at positions `≤ k`. | Correct, but **`hp` does half the work**: "doesn't move below `k`" is assumed, and only "doesn't move above `k`" is derived. "Only the present moves" is half hypothesis. [argued] |
| `causal_moves_compose`, `a_run_of_causal_moves_is_causal`, `no_run_lets_a_level_read_what_is_deeper`, `a_run_carries_what_each_move_carries` | Causal maps (at every cut) are closed under composition and finite runs. Runs don't let positions `≤ k` see positions `> k`. Fixing everything above `k` is preserved by runs. | Correct, standard, honest. [argued] |
| `agreeing_so_far_is_one_record`, `a_sheet_played_down_the_tower_is_causal` | `played g s k = g [s 0, …, s k]` is causal. | Correct. Note that `played` feeds `g` the *input* prefix, not its own earlier outputs, so it's a causal filter, not a feedback system. Nothing wrong; the name "played" might suggest more. [argued] |
| `the_deep_slot_is_the_one_slot_at_the_other_bracketing` | `deepFill v = deepen ∘ fill v ∘ shallow`. | `rfl`. [argued] |
| `two_guests_of_one_host_pass_each_other` | `id × μ × id` and `id × id × ν` commute. | `rfl`. [argued] |
| `two_guests_of_one_host_agree_without_reading_each_other` | `copyLeft` (middle := host) and `copyRight` (deep := host) commute, and afterwards middle = deep. | `rfl`, true. "Without reading each other" holds in the sense that each writes from `face d` only. [argued] |

---

## What I could break, in one list

1. `the_symmetries_are_exactly_the_refillings`: the RHS is a disguised "`m` keeps the face" (B1), and "exactly" fails off `plainFace` (B2). **compiled**
2. `a_reader_fill_breaks_no_reading`: no reader hypothesis is present or needed (B3). **compiled**
3. `the_pairs_moves_are_the_hosts_symmetries`: "are" is only ⊆ (B4). **compiled**
4. `an_error_in_the_deepest_slot_is_heard_nowhere`: a deep reader hears it (B5). **compiled**
5. `an_error_in_the_frame_is_heard_by_the_pair_alone`: `widen` hears it too (B6). **compiled**
6. `three_levels_leave_room_to_move`: two levels already do (B7). **compiled**
7. `respects` is vacuous given funext (T1). **compiled**

No theorem is *false*: every statement compiles, and I found no definition that models something other than what its body says. The problems are all names that claim more than the types: universal claims ("nowhere", "alone", "are", "exactly") that the statements make only about one or two hand-picked faces or in one direction.

## What is genuinely strong or surprising

- `Tower.what_commutes_with_refilling_…` is a real characterization: commuting with the cut-at-`k` splice is the same as fixing everything above `k` plus being causal at `k`. With my converse (T3) it is a clean iff. Its two-level analogue, `Opcode.the_slot_is_carried_exactly_by_what_commutes_with_refilling` (commuting with every overwrite ⇔ `m = f × id`), is also a correct iff.
- `Opcode.a_reserved_probe_may_have_no_free_filling` is a useful self-critique: in `echo`, "differs only at probe p" collapses to equality. The wall/slot intuition needs probes that can vary independently.
- Axiom-freedom: I took the source files' `#print axioms` receipts on trust and did not recompile them. My own additions in `breaks.lean` are axiom-free, except T1, which uses `Quot.sound` by design.

Beyond those, the content is the product structure of `door` plus the fact that `host` ignores the guest. Those facts are true, and most of the theorems restate them with `rfl`.
