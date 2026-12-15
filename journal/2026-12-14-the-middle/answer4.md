# The converse

It holds, with one condition, and it is false without that condition. The condition is that the tower's type has at least one inhabitant.

**compiled** means it is in `converse.lean` (13 theorems, each with its `does not depend on any axioms` receipt; `./check.sh converse.lean` is silent). **argued** and **guessed** are mine, unchecked.

## What compiles

The setting is a tower with the same type `A` at every depth. A *sheet* is a rule from a finite record to a value. *Played down the tower*, it gives at each depth its value on the record from the top to that depth.

- **Both directions, as one iff.** `causal_is_exactly_played_where_someone_stands`: given any one `a0 : A`, a move is causal if and only if it is some sheet played down the tower.
- **The converse on its own.** `every_causal_move_is_a_sheet_played_down_the_tower`: the sheet is built by padding a finite record out to a tower with `a0`, and reading the move at the record's last depth. Causality is what makes the padding not matter.
- **The sheet is unique where it can be.** A played sheet is never asked about the empty record, since depth 0 already has a record of length one. `the_move_fixes_the_sheet_on_every_record_that_has_begun`: two sheets that play the same move agree on every non-empty record. `the_sheet_is_free_only_on_the_empty_record`: changing a sheet's value on the empty record changes nothing in its move.

So for an inhabited `A`, causal moves and sheets on non-empty records are the same thing, each fixing the other.

## Where it is false

`where_no_one_stands_the_still_move_has_no_sheet`: on the tower of an empty type, the identity move is causal, and no sheet exists at all. A sheet must answer the empty record, and there is nothing to answer with.

This is the same condition as in answer2, where lifting an inner move was faithful only "where a host stands". Both times the hypothesis is one inhabitant, and both times it is needed for the same reason: with no state, there is no door.

## What this does to "depth behaves like time"

It can stay, at this strength: on a tower of one inhabited type, a move respects depth (no level's outcome depends on anything deeper) exactly when it is a rule applied to the record so far.

Three limits to keep attached:

- **One type at every depth.** `tower.lean` allowed a different type per depth. The converse here does not cover that. A sheet for it would need records whose entries change type with position, and I did not build that (**argued**: I expect the same proof to go through).
- **This is a known fact.** That causal functions on streams are the functions of finite prefixes is standard. What is added here is only that it holds in foam's fragment, with no axioms, and that the tower of guests is the stream.
- **It says nothing about time itself.** It says depth and "the record so far" fit together the way the two do in a machine reading a tape. The two-orders caveat from answer3 section 3 stands.

## On the journal README

I read it at `claude/the-middle`. It is accurate, and the marks are where they belong. Three small corrections:

- It says `respects` is the new hypothesis `only_the_present_moves` needs. `what_commutes_with_refilling_the_deeper_carries_it_and_is_blind_to_it` needs it too.
- It calls that theorem "the opcode theorem at every depth". The opcode theorem was an iff. The tower version is one direction only: commuting gives carrying and blindness. I did not prove the way back for the tower.
- The header says "a Fable in three turns"; with this one it is four, and the open list's first item (the converse) can now be closed for one-type towers.

## For the breaker, what I already know is weaker than its name

So their report can be checked against mine, not to pre-empt it:

- `only_the_present_moves` proves the other depths do not move. It does not prove the present does.
- `an_error_in_the_frame_is_heard_by_the_pair_alone` is one example on a `Bool` frame, not a general law.
- `the_symmetries_are_exactly_the_refillings` is exact only for a reader who reads all of `H`.
- `no_guest_blind_guess_is_right_twice` is per state of the face; a guess can be right once at each.
- Many of the 63 theorems are `rfl`. They record that a definition unfolds as described, which is worth having but is not a discovery.
- The counterexamples are all on `Bool` or `Empty`. They show a statement is not a theorem; they do not show how often it fails.

Yes, I'd like to see the breaker's report.

## Where I stopped

The converse was the one thing I asked to do, and it is done for one-type towers. I did not go on to the tree or to joining "same three" into one theorem, because the breaker's report should come before more is built on this.
