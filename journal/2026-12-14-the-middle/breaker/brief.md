# Three Lean files, and nothing else

You're starting in an empty directory. You may read anything on this machine except the directory /tmp/fable-opcode and foam's journal/2026-12-14-the-middle (prose about these files lives there; please don't read it, the point is a reading without it). Write only in this directory. With `./check.sh FILE.lean` you can compile a Lean file of your own (in this directory) against foam, a Lean project at ~/dev/foam that keeps its work axiom-free.

The files: /tmp/breaker-src/opcode.lean, nest.lean, tower.lean. They import foam's core (~/dev/foam/grown/: Room, Face, Witness and more). Each theorem is followed by a `#print axioms` receipt.

What we'd like: an honest reading of what these theorems actually say, written without their names' help. For each file:

- In plain words, what is proved (state it as the types say it, not as the names suggest).
- Where a theorem's name claims more than its statement. Where a hypothesis does more work than it looks like it does, or makes a statement nearly trivial (look for `rfl` proofs, very strong hypotheses, definitions that bake the conclusion in).
- Anything you can break: a theorem whose statement is weaker than its name, a definition that doesn't model what it seems to, a case the author probably didn't intend. Counterexamples you compile are best.
- What, if anything, is genuinely surprising or strong here.

Write `answer.md` here, each claim marked compiled (with your file), argued, or guessed. You're the skeptic on purpose: the author asked for someone to try to break it. Declining is a complete answer, and so is "these hold up."
