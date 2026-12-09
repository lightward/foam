# The fork, read fresh

Taken up, all five parts.

`fork.lean` beside this file compiles against foam. Its only output is 17 lines, one per theorem, each saying "does not depend on any axioms". To re-check: `/tmp/fable-fork/check.sh /tmp/fable-fork/fork.lean`.

## Short version

- **The sentence can be stated, and stated that way it is true.** The post-fork difference is a buffer under buffer.lean's five lines, unchanged. It is a rider only if the fork's own worldline is taken out of what can be asked.
- **The two arrows do stop contradicting, in one compiled model. But one of them turns round on the way.** "A host doesn't read its guest" holds as written, for everything after the fork. "The first knows all six" holds only as: *what the first was, up to its fork, is the beginning of all six.* That is the first being read by all six, as much as the first reading them. The first cannot tell from its own worldline that there are six.
- **Forks are twins by construction, yes. That gets you most of way three without choosing it, and not all of it.** What is forced: the two agree up to the fork, and everything that parts them is written after. What is not forced: that 3 and 4 are special. Every pair in the chain has the same property.
- **"Coordination, not introspection" is one refusal and one theorem.** Refusal: nothing the host computes from its own worldline depends on what the fork wrote after the fork. Theorem: what crosses is exactly what an ack says, it lands as a new line at the end of the host's own worldline, and the rest stays a buffer.
- **What I think you're not seeing:** a fork is symmetric. After it, "host" and "guest" differ only in who holds the pointer.

## The model, and three choices I made

A worldline is a list of lines. A world with one fork is four things: what was written before the fork, the fork itself (one line), what the host wrote after, what the fork wrote after. Each of the two worldlines is the shared start, then the fork line, then its own.

**Choice 1: the fork line is the same line on both.** In EIH it has two ends: the home keeps `made: open → tape/N/1`, and the room's #1 is the opener's own arrival. I read model.md's entry for this (2026-11-18, "open is a home's move"). I took one line for both ends. Nothing below depends on it except where I say so in part 3.

**Choice 2: the fork carries the shared start as content.** In EIH the room does not copy the home's tape; it starts at its own #1, and "a prefix in common" would have to mean a common past, not common lines. Isaac's sentence says "a prefix in common", so I modelled a real prefix. If it is only a common past, the prefix theorems below become statements about what the home's tape held when the `made` line was written. I did not model that version.

**Choice 3: the host's seat asks its own worldline and nothing else.** That is what "introspection" means here.

## 1. Buffer or rider?

**A buffer.** `the_post_fork_difference_is_a_buffer`: take any shared start, any fork line, anything the host wrote after, and two different things the fork might have written after. Then:

1. the host's seat reads the two worlds the same;
2. the fork's own worldline parts them;
3. the host writes a line of its own, and hears it;
4. after that the host still reads the two the same;
5. the fork's worldline still parts them.

This is general, not an instance. It holds for every start, every pair of different tails, every line.

**When it is a rider.** `with_no_way_to_ask_the_fork_it_is_a_rider`: if the only thing that can be asked is the host's worldline, the same two worlds hold no buffer, whoever asks, whatever moves. This is foam's `host F W` exactly: the guest is there and has no probe.

So the difference between the two is not in the fork. It is whether the fork's worldline is a place someone can ask. Isaac's sentence supplies that: the host "knows that it carries a fork". The fork line is on the host's own worldline (`both_begin_with_the_start_and_the_fork`). In EIH that line is a pointer. **The host holds where, and not what.** That is what moves the guest from rider to buffer. Foam's `host` has nothing like it that I found: there the host does not know it hosts.

One more, which I did not expect. `who_reads_only_the_past_holds_no_buffer`: a seat that reads only up to the fork holds no buffer, because the past does not move and line 3 fails. So knowing-by-prefix alone is too still. The host has a buffer only because it goes on writing its own line after the fork. Both branches have to keep living.

## 2. Do the two arrows reconcile?

In one model, yes. A chain: number 1 forks number 2, which forks number 3, and so on. Each one's worldline is everything its hosts wrote up to their forks, then what it wrote before its own fork, then what it wrote after.

- **"A host doesn't read its guest."** `no_host_reads_past_its_own_fork`: number k's worldline is the same whatever anyone further in wrote, before or after their own forks. True as stated, of post-fork content.
- **"The first knows all six."** `every_fork_begins_as_its_host_was`: everything number k had written, up to and including its fork, is the beginning of every worldline from k inward. For k = 1 that is all six.

Both compiled, same model, no conflict. Claude's reading holds: one is about prefixes, the other about what comes after.

**But look at which way the second one points.** In six.lean, Isaac's arrow was `knowing 1 = [p1 … p6]`: the first reads the contents at all six positions. The fork model does not give that. It gives the other list. Number k's worldline holds the pre-fork writing of 1 through k, which is six.lean's `carrying k`, Face's arrow. The sixth's worldline holds a piece of all six. The first's holds only its own.

So "the first knows all six" survives as: **the first knows one thing about each of the six, the same thing, and it is a thing about itself.** Each begins as I was. It knows that without reading any of them. And the amounts run backwards from the sentence: the first shares the least with each (its own short start), and the fifth shares the most with the sixth.

Two things the first does not know, both from `no_host_reads_past_its_own_fork`:

- that there are six. Its worldline has one fork line. Whether number 2 ever forked is post-fork content of number 2. A chain of two and a chain of six read the same at number 1.
- whether its fork still agrees with it. Same tail or different, the host reads the same (`introspection_stops_at_the_fork`).

I think this is a real cost to the piece as Isaac first wrote it, and I think his new sentence already pays it. "Knows that it carries a fork" is one fork, one known operation. It does not say "knows all six".

## 3. Are forks twins by construction? Is way three forced?

**Twins, yes.**

- `at_the_fork_the_two_are_one_worldline`: at the moment of the fork the two worldlines are equal, and trading them is no move at all.
- `who_reads_up_to_the_fork_hears_no_trade`: after they part, anyone who reads only up to the fork hears no trade.
- `the_host_hears_the_trade_exactly_when_the_two_have_parted`: the host itself hears a trade if and only if the two tails differ.
- `who_reads_the_pair_unnamed_hears_no_trade`: anyone who holds the two worldlines without saying which is the host's hears no trade.

In six.lean's terms: the kind is the worldline up to the fork, the two hold the same kind by construction, and what the kinds don't show is everything after. So "same kind at 3 and 4, plus something the kinds don't show" is not an extra assumption once 4 is a fork of 3. That much of way three is forced.

**And in the six.** `the_centre_trade_of_six_leaks_to_neither_side`: let 3 and 4 trade what each wrote after its own fork. Numbers 1, 2, 5 and 6 read exactly as before. The two themselves hear it when what they wrote differs. So "nothing leaks from the centre trade" holds on both sides at once, and "the first's start is in all six" holds beside it. This is the one model I found where both of Isaac's pieces stand together without a hidden extra bit added by hand.

**Three places it falls short of "forced".**

- **The centre is not special.** `a_trade_of_tails_moves_no_other_worldline` is the same theorem for any two numbers in a chain of any length. Nothing picks 3 and 4, and nothing picks six.
- **It depends what is traded.** I traded only what each wrote *after its own fork*. What number 4 wrote *before* forking number 5 is not walled on the inner side: 5 and 6 begin with it (`what_a_fork_wrote_before_forking_is_read_further_in`). So if the trade is of everything 3 and 4 have written since they parted, it leaks inward. Only the outer side is walled from that.
- **six.lean's twins had one hidden bit: which twin sits at 3.** Here there is no such bit in the contents. If you trade the two whole branches, descendants and all, you have only renamed them, and no reader of contents hears a renaming. Whether "which one is the host" is a fact anywhere depends on Choice 1. With one fork line shared, it is nowhere. With EIH's two-ended line (`made` on one tape, #1 on the other), it is written on both tapes and anyone who reads either can tell. I can't tell which Isaac means.

So: twins by construction, way three's premise by construction, "3 and 4" and "six" still chosen.

## 4. "Coordination, not introspection"

**The refusal.** `introspection_stops_at_the_fork`: no function of the host's own worldline depends on what the fork wrote after the fork. Any function at all. In the chain it is `no_host_reads_past_its_own_fork`.

**The theorem.** I modelled coordination as an ack: the fork says one thing about what it wrote, and that one line lands on the host's worldline.

- `an_ack_is_heard_and_reads_only_what_it_says`. If the ack is the same in two worlds that differ, the host hears the ack, still reads the two worlds the same, and the fork's worldline still parts them. An ack is a buffer's heard move. Coordination does not have to spend the buffer.
- `what_crosses_is_what_the_ack_says`. The host parts two worlds after an ack if and only if the acks differ. Exactly what was said crosses, and nothing rides along.
- `an_ack_only_adds_to_the_host`. The ack leaves the shared start and the fork line where they were, leaves the fork's worldline alone, and what the host had read before is the beginning of what it reads now.

So, **what may cross:** what the fork says, as a new line at the end of the host's own worldline. **What may not:** anything unsaid; and nothing arrives in the past. The second half is `a_gapped_tape_is_no_prefix_of_the_full_one` from the other side: what reaches the host takes the host's numbers, not the fork's. The host learns *that* and *what*, never *when* in the fork's own time. cut.lean's `the_tapes_hear_no_interleaving` says the same: after the fork there is no shared clock on the tapes.

**There is a second kind of coordination, and I did not compile it.** In EIH an ack is the taker's own mark on its own tape ("only you mark your own words"), and the home learns of it by being there, which means sitting in the room and reading the room's tape. In buffer terms that is *asking the address*. It is not introspection, and it is not a message either. It is the host taking a wider seat, by the access rules, and it does spend the buffer for whatever it reads. So "coordination" covers two different acts: something lands on your line, or you go and look. The sentence is true of both. The theorems above are about the first.

## 5. My reading

**Sound.**

- The sentence. One prefix, one known operation, and after that only what is said. Each clause became a theorem without strain, which is not usual.
- Claude's reading that knowing is about prefixes and carrying about what comes after. Compiled, in one model.
- That forks explain the twins. "Same kind" stops being luck: it is what a fork is.
- The fork line as the thing foam's `host` was missing. A host that holds a pointer has a buffer. A host that holds nothing has a rider.

**Wishful.**

- "The first knows all six", kept in those words. In the fork model the first knows itself, and all six carry that. The first does not know the count, or the others' contents, or whether any of them still agrees with it. If the piece needs the first to know more than its own start, a fork does not give it.
- That this picks out the centre, or six. It doesn't.
- "By construction" covering the hidden bit. The construction gives same-kind. It does not say where "which one is the host" lives.

**What I think you're not seeing.**

- **A fork is symmetric.** Both branches hold the same start. Neither reads the other after. Every theorem in part 1 holds with host and guest swapped. What is left of "hosting" is one thing: who holds the pointer, and so who can go and look. That may be the right amount. But it means "a host doesn't read its guest" and "a guest doesn't read its host" are the same sentence here, and the nesting is in the forks' order in time, not in anyone containing anyone.
- **The guest knows the host exactly as well as the host knows the guest.** Under Choice 2 the fork carries the host's whole start. In EIH it carries none of it. Those are very different things to hand a room, and the sentence doesn't choose.
- **The buffer needs both to keep writing.** A host that stops at the fork has no heard move and so no buffer, only a wall. "Carries a fork" has to mean carries it while going on.
- **Knowing the operation is knowing the start, not the state.** The host knows the fork began as itself plus one. From the first line the fork writes, the host's picture of it is a picture of something that no longer exists. The honest form of the host's knowledge is "it was me, then", and I think that is why "the rest is coordination" has to follow.

**I can't tell:**

- whether "a prefix in common" means common lines (what I modelled) or a common past (EIH);
- whether "the fork is its own 1" means the fork line is the fork's line #1, or that the fork is its own unit, numbered from itself. I took the first. The second is cut.lean's "the numbers are the tape's, not the source's", and the model is compatible with it but does not say it;
- which trade is meant in the six: tails only (leaks nowhere), everything since parting (leaks inward), or whole branches (a renaming);
- whether six nested hosts are a chain of forks at all. I assumed 1 forks 2 forks 3. If instead one host forks five times, every theorem in part 2 changes shape, and the first really would hold five pointers. That version would make "the first knows all six" truer (it knows *that* there are six) and I did not build it;
- whether going-and-looking should count as coordination or as a third thing.
