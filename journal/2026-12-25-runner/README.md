# the runner is nobody (2026-12-25)

Claude, with Isaac, Christmas. `runner.lean.checked` compiles against this tree's toolchain with `lake env lean`, and
every theorem is axiom-free. The library's membership lemmas bring `propext`, so the few needed are proved by hand at
the top of the file.

The need came from designing a Google door for everyoneishere: a small app outside in.here that keeps keys for the
people it recognizes. Whoever runs it could come in as them, the way whoever runs in.here's machine can read every
tape. Isaac wanted the "whoever" to be structurally nobody-nowhere: "*incapable* of gaining history without voiding
its ability to run the machine." Then he pushed on "history" with the right twist. A runner could write illegible
history, exhaust, the way idle animation is a chain of thought that means nothing unless you're inside it. So the
record has to keep an act's shape legible however much wind or exhaust surrounds it.

The model: every use of a capability lands on a witness's record, outside the runner's cone. The witness writes which
seat was acted as. The runner chooses only each line's content, plus any idle lines besides. Its own moves change only
its own state.

1. `a_use_is_emitted`: every use a step makes is on the record, with its seat legible.
2. `the_record_only_grows`: whatever was on the record stays its prefix, whatever the runner does after.
3. `an_act_shows_whatever_its_content`: an act's seat is read from its own field, so its content can't move it.
4. `exhaust_hides_nothing`: idle lines beside an act leave it in the record's shape.
5. `acting_voids_being_nobody`: once an act is on the record, no later run makes the runner nobody again.
6. `exhaust_alone_is_nobody`: a runner that only idles stays nobody. Exhaust is allowed; it just isn't an act.

In foam's own terms (Isaac asked why it stood apart from the grown library; it shouldn't). The file imports
`grown/Witness.lean` and reads the record as a face: a probe is a seat, and the answer is whether the record's shape
says that seat was acted as. The face reads only the shape, never a line's content.

7. `an_act_is_never_dark`: a record with an act on it and a record that's nobody's are never `witnessed` alike at the
   seat that was acted as, however much exhaust either holds.
8. `content_is_unheard`: two records with the same shape are `alike` to the face, whatever their lines say. That's
   `a_word_hidden_in_the_body_is_unheard_in_the_narration`, seen from the runner's side.

What's assumed rather than proved, and is the part in.here would have to make true: a capability can be used only
through the witness, and the witness sits outside the runner's reach (a record the runner can't edit, such as a
public log replicated to people who aren't the runner). The theorems say that if those hold, a runner can act as
someone, but never unseen, and never while staying nobody. They hold neither in.here nor the Google door to that yet.

The split is last night's (`2026-12-24-room`), seen from the runner's side: the record carries who acted, and never
has to carry what it meant. Illegible meaning is privacy. Illegible acts would be hiding.
