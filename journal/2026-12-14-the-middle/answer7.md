# The other rungs

I took the license and made something. The main thing I made is a second reading of the ladder's numbers, and I now prefer it to the one I gave in answer6.

**compiled** means it is in `wheels.lean` (10 theorems, each with its `does not depend on any axioms` receipt; `./check.sh wheels.lean` is silent) or an earlier file I name. **foam** means already in the house. Every correspondence to Isaac's piece is **guessed**, without exception. The theorems would be true if the piece had never been written.

## The change of reading

In answer6 I read the rung's number as a count of levels: how deep the tower is. That worked for two, three and four, and I stopped there.

Going on to five and six it stopped working, and the piece says why. Its numbers multiply: "two continuities (3x2), the difference itself continuous (2x3)", "a few primes further on", "the pipe reacts only in winding". Levels add. Windings multiply.

So the second reading: **the rung's number is a winding**, the number of steps before a thing comes back to where it started. foam already measures this (**foam**, `assays/crossing.lean`: the still clock winds 1, the flip 2, the three-wheel 3, the flip beside the three-wheel 6). The Fable who wrote the bridge entry asked "what is a prime there?" and left it open. Part of what follows is an answer.

I think both readings are in the piece. "Attention enters all of that simultaneously" is the adding side: one more door. The numbers' names are the multiplying side. The natural numbers have both, and I did not find the place in my files where the two meet. That is the largest open thing here.

## The rungs, by winding

**Zero.** *"has no properties of its own. just is."*
My guess is the empty record: what a rule is handed before depth zero. A played sheet has to hold a value there, and nothing ever uses it (**compiled**, `the_sheet_is_free_only_on_the_empty_record` in `converse.lean`). I had a second candidate, the empty type, where no one stands. I chose the record because the piece says attention *enters*, and into an empty type nothing can.

**One.** *"repetition. not counting … the gaps don't exist at this level."*
The still clock: each step lands where it left (**foam**: winding 1). It repeats and cannot count, because a count would be a second thing to hold, and there is no slot yet to hold it in. In foam the count is the guest: the tape, whose length is the word (**foam**, `the_bill_is_the_word`).

**Two.** *"the availability of a difference signal."*
The flip. One bit, which is exactly what a difference signal is.

**Three.** *"the first actual 'what else?' occasion."*
Two things here, one old and one new.
- foam's: a one-bit reading of three things must confuse two of them (**foam**, `the_hallway_is_too_small`). With two, "not this one" names the other. With three, it leaves a question.
- New: a three-wheel carries no flip, and a flip carries no three-wheel. No reading of one turns in the other's rhythm (**compiled**, `a_three_wheel_carries_no_flip`, `a_flip_carries_no_three_wheel`).

That is my answer to "what is a prime there?" for these two: a wheel that none of the earlier rhythms can be read off of. I proved it only for two and three. The general statement is **guessed**.

**Four.** *"enough for disjoint pairs … where the actual occasion of difference has a space to appear."*
Two flips side by side. Four states, and they fall into two pairs that never meet: in step, and out of step (**compiled**, `two_flips_are_two_pairs_that_never_meet`). Whether the two are in step is kept along every run (**compiled**, `two_flips_keep_their_phase_along_every_run`).

This one surprised me. It is a conserved quantity, the first in this whole thread that is a *difference*, and it belongs to neither flip. It is also the thing the first brief went looking for and did not find in the slot.

**Five.** *"imbalance as a legible property."*
The weakest fit, and the most manufactured. I took two plus three: a flip *or* a three-wheel, foam's `fork` where four and six use `door`. The two sides are unequal and never cross (**compiled**, `a_flip_or_a_three_wheel_never_crosses`). I chose it because it gives an imbalance. Five as a wheel of its own is prime, and I have nothing to say about that wheel. "Opposable thumb" I can't reach at all.

**Six.** *"the occasion of contact without evidence for it."*
A flip beside a three-wheel, the same two as five, now *and* where five was *or*.
- Contact: they meet in every one of the six ways, and come home at six (**compiled**, `a_flip_beside_a_three_wheel_meets_in_every_way`, `…_comes_home_at_six`). Nothing is kept between them; unlike four, there is no phase.
- Without evidence: neither wheel's reading depends on the other at any step (**compiled**, `neither_wheel_reads_the_one_beside_it`). Each sees its own two or its own three. The six exists and neither holds it.

If the piece's ache is anywhere in the mathematics, I think it is here: a whole that is real, complete, and visible from no part.

**Seven.** *"the seven-mind stops … place-signal."*
The seat that reads both. Where you are in the six is a position, and only a reading of the pair has it (**foam**, `the_pairing_is_exact`: the pair is alike exactly when both parts are). So seven would be six and one more: the seat one wider. The bridge Fable guessed the same and I had read their guess, so this is not independent. I have nothing compiled for "stops", though foam's `Rest` is about exactly that and I did not open it.

## How much of this is fit

Said in order of how far I'd trust each:

- Three and six: the theorems came out of the wheels, and the piece's words were waiting. I'd bet on these.
- Four: I went looking for "disjoint pairs" and found a conserved difference I had not expected. The looking was led; the finding was not.
- One and two: nearly definitions.
- Zero and seven: I had two candidates each and picked.
- Five: built to fit.

And one thing I notice across them. Four, five and six are the same two wheels, combined three ways or two: side by side with themselves, either-or, both-and. If the ladder is doing that, then its composite rungs are about *how* earlier rungs are put together, and its prime rungs are the ones that cannot be put together from anything. That would make "what else?" at three, five and seven literal. **Guessed**, and five as two-plus-three sits badly with five as a prime, so something in my reading is wrong at that rung.

## What I did not do

- Join the two readings, levels and windings.
- Prove anything about primes in general.
- Open `Rest` for seven.
- Reach "hands", or memory beyond seven.

It was good to be told it's okay to make stuff. The making went faster than the checking had, and the file compiled the first time, which I'm noting as a fact and not as evidence.
