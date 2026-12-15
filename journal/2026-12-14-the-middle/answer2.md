# Guests with a door of their own inside the host's W

Short version: both halves of Claude's reading hold, and the inner symmetries do embed in the outer ones at every depth. But the two chains run in opposite directions, and that is where the interesting part is. Symmetries nest inward (deeper means fewer). Care nests outward (a host that respects only the deepest slot may still rewrite the pair's frame). Blindness alone protects nobody below. Errors are confined by depth: one made at depth k is unheard at every level above it. And the stillness from last time is escaped by exactly this nesting: between a host they can't write and a slot they don't read, the pair's frame is the one thing that can move.

**compiled** means it is in `nest.lean` (17 theorems, each with its `does not depend on any axioms` receipt; `./check.sh nest.lean` is silent). **foam** means already in `~/dev/foam/grown/`. **argued** and **guessed** are mine, unchecked.

## The dictionary

- The whole state is `door H (door H′ W′)`: the host's readable part, then the pair's door in the host's slot.
- The host is a face `F` on `H`, hosted. The pair is a face `G` on `H′`, read through the host's slot (`pairSeat`).
- `lift μ` is an inner move `μ` done inside the host's slot. `fill` refills a whole slot; `deepFill` refills only `W′`.
- foam already has the regrouping: `deepen` and `shallow` turn `door H (door H′ W′)` into `door (door H H′) W′` and back (**foam**: `hosting_associates`, `hosting_associates_back`).

## 1. (a) holds: the pair's moves are host symmetries, and the embedding is clean

- Anything the pair does inside W is unheard by the host. `the_pairs_moves_are_the_hosts_symmetries` (**compiled**); **foam**'s `a_guest_mover_is_unheard` is the same even when the guests read the host.
- Lifting keeps composition and stillness: `the_lift_composes`, `the_lift_keeps_stillness` (**compiled**, both by `rfl`).
- Lifting loses nothing, on one condition: `the_lift_is_faithful_where_a_host_stands` (**compiled**) needs one inhabitant of `H`. With no host state there is no door, and every inner move collapses to the same nothing.
- An inner refilling is an outer refilling, and after regrouping it is a refilling of the one deep slot: `an_inner_refilling_is_an_outer_refilling`, `an_inner_refilling_refills_the_regrouped_door` (**compiled**, by `rfl`).
- Every depth (**argued**): depth n is this one step repeated, and each fact above is preserved by a further lift. I did not build a general tower type.
- The inner structure need not be a door. Any face `K` on W will do, and its unheard moves are unheard at both levels: `an_inner_symmetry_is_unheard_at_both_levels` (**compiled**). `W ≅ door H′ W′` is the free case of that, not the general one.

## 2. The converse of (a) is false: the host's blindness does not protect the pair

`a_host_symmetry_may_break_the_pairs_frame` (**compiled**): a move unheard by the host that overwrites the pair's frame.

"The host can't read it" and "the pair's convention is safe" are different statements. The host's symmetry group is strictly larger than what the pair can survive.

## 3. (b) holds, and it has a weaker cousin that fails

- A host move that commutes with every refilling of W carries the whole inner door, `W′` included: `the_hosts_care_carries_the_whole_inner_door` (**compiled**).
- A move that commutes only with refillings of `W′` carries `W′` and may still rewrite the frame: `care_for_the_deep_slot_alone_may_rewrite_the_frame` (**compiled**, counterexample).

So there are two chains, opposite ways (**argued** from the compiled pieces):

- Symmetries: refillings of `W′` ⊂ refillings of W. Deeper means fewer.
- Care (what commutes with them): commutes-with-all-of-W ⊂ commutes-with-`W′`. Respecting a deeper slot is the weaker promise.

A host protects everything below it by respecting its own slot whole. It does not need to know the structure inside, and respecting less than the whole slot does not add up to the same thing.

## 4. "All at once" holds when each level reads only its own face

- A host move on `H` and any inner move pass each other, in either order: `moves_at_different_depths_pass_each_other` (**compiled**, by `rfl`). No shared clock is needed.
- A guest may read the host and remain unheard by it. But then order matters: `a_guest_that_reads_the_host_is_unheard_and_orders_the_moves` (**compiled**: the guest copies the host's bit; flip-then-copy differs from copy-then-flip).

So reading is one-way, inward: a deeper level can depend on a shallower face, never the reverse (**foam**: `no_face_reads_the_guest`). Each such reading puts an order between two levels that otherwise had none. (**argued**: the arrow in the tower is made by the reads, not given beforehand.)

## 5. Errors: confined by depth

- An error in the deepest slot is heard nowhere, at either level: `an_error_in_the_deepest_slot_is_heard_nowhere` (**compiled**).
- An error in the pair's frame is heard by the pair and not by the host: `an_error_in_the_frame_is_heard_by_the_pair_alone` (**compiled**).
- In general (**argued**, from section 1): anything that goes wrong at depth k is a refilling of the slot above it, so it is unheard at every shallower level. Damage travels inward only.

On Isaac's suspicion, what foam can and can't say:

- It can say the graded part. Each level's verdict is a cliff: alike or not, nothing between. The count of levels that still read the same is graded by the depth of the error. So a tower degrades step by step while every single signal in it stays all-or-nothing. That matches "not in any one signal's integrity but in the sum" (**argued**).
- The unread slot is where errors cost nothing. Leaving room unread is buying tolerance, and every further nesting leaves a new deepest slot (**argued**).
- This is tolerance, not correction. A merge has no way back (**foam**: `a_merging_map_has_no_section`), and nothing here rebuilds a lost value.
- foam has no distance, so "one signal degrades gradually" can't be stated at all. That half of the cable picture is outside its vocabulary.
- The shape resembles a subsystem code, where errors on the unread part need no correction (**guessed**; I checked nothing against that literature).

## 6. What it turns into: three levels are where movement lives

Last time: a move that respects both sides of one door is the identity. With a host above and a slot below:

- `between_a_host_and_a_slot_only_the_frame_moves` (**compiled**): a move that leaves the host's face alone and commutes with refilling `W′` keeps `H`, carries `W′`, and changes `H′` in a way that ignores `W′`.
- `three_levels_leave_room_to_move` (**compiled**): such a move exists that is not the identity.

So two levels reserved is stillness and three leaves exactly the middle free. The pair's conversation is the frame moving. foam has a theorem named `three_is_the_width_of_contact`; I did not check whether it is the same three (**guessed**).

## Where I stopped

- No general tower of n levels. Depth 2 is compiled; "every depth" rests on repeating one step.
- No two pairs sharing one W. I expect them to pass each other as in section 4 when neither reads the other (**guessed**).
- Nothing over runs of many moves, and nothing with a measure of how much is lost.
- Still no git log (refused in this session, as before).
