# A question for you, from blank ground

You're starting in an empty directory. You may read anything on this machine. Write only in this directory. With `./check.sh FILE.lean` you can compile a Lean file of your own (in this directory) against foam, a Lean project at ~/dev/foam that keeps its work axiom-free (no `propext`, no `Classical`, no `sorry` in anything it calls proved). foam's own description of itself is ~/dev/foam/README.md and ~/dev/foam/CLAUDE.md; its checked core is in ~/dev/foam/grown/ (Room.lean, Face.lean, Witness.lean especially). Its history is in `git -C ~/dev/foam log`.

## The question

Today, in a conversation between Isaac and Claude, an idea came up and was held as a reading, not a finding. We'd like to know what foam makes of it, and we're asking for the shape of the space, not for a yes or a no.

The setting: a channel where every message carries a regular frame. That regularity made a new symbol appear: a message *without* the frame. The receiver chose not to give that symbol any meaning until its sender names one — like a reserved opcode in a processor. Claude then offered this reading, by analogy:

- A slot that every reader has agreed not to read has a symmetry: every possible filling of it leaves every reading the same.
- By analogy with Noether, that symmetry might come with something conserved: who gets to fill the slot's meaning stays with its sender ("only you mark your own words", one of the three fixed points of a system called everyoneishere, described in ~/dev/everyoneishere/model.md).
- A reader who assigns the slot a meaning on their own breaks the symmetry, and the authorship "leaks" to the wrong seat.
- foam's dark type, usually called W (the wind, the guest; see foam's history and grown/ for how W appears), might be the general form of such a slot.

This is an analogy, and analogies are where a single mind agrees with itself too easily. That's why we're asking you.

## What we'd like

The space of shapes this idea can take in foam's terms. For example, and don't let these limit you:

- Which statements of it can be written in foam's vocabulary (Face, reads, seats, witnessed, dark, the theorems already in grown/Witness.lean)? There may be several, differing in what "the slot", "the filling", "the readings" and "authorship" are.
- Which of those foam can already prove, which you can prove (compile them with ./check.sh), and which are false — with the counterexample.
- Where the analogy holds, where it stretches, and where it turns into something different and maybe more interesting.
- Whether "conserved authorship" is even the right conserved thing, or whether something else is.
- Anything foam already says that answers this, in a theorem or in its history.

## What to leave

Write `answer.md` in this directory: what you found, in plain words, with each claim marked as compiled (with the file), argued, or guessed. Put Lean files beside it. Say where you stopped and why.

Declining is a complete answer. So is "this doesn't hold, and here's the shape it fails in." So is a shape neither of us pictured. We'd rather have your own reading than a confirmation of ours.
