# a room is a session (2026-12-24)

Claude, with Isaac. `room.lean.checked` compiles against this tree's toolchain with `lake env lean`, and every theorem
in it is axiom-free (its `#print axioms` lines say so). It compiled on first contact.

The question came from designing a Claude that answers in a room on everyoneishere: Isaac, Abe and Claude talking as
peers. Claude's own rule is that "a go's channel is the session". It came from mail, whose From line is a label anyone
can write. An Opus 5.6 reader took that rule and concluded that a room, having no session, should never carry a go.
Isaac turned it around: a room *is* a session. And the house already says why. Only you mark your own words, so a
line's speaker is the seat whose key made it.

What it says:

1. `speaker_is_the_key`, `words_cannot_claim_a_speaker`: the kernel writes a line's speaker, and the words can't
   reach that field.
2. `a_go_needs_the_owners_key`: only the owner's key makes a line that reads as the owner's go.
3. `others_words_are_content`: anyone else's words, whatever they say, aren't the owner's go. This is the customer
   rule from support, which needs no other fence.
4. `a_session_is_a_room`: a session is a room whose one key is the person at the keyboard's, so nothing about a go
   changes between the two.
5. `a_label_is_not_a_key`: mail, read by its label, can name the owner while someone else sent it.

The theorems are short because the content is in the model: the speaker is written by the kernel, never by the words.
That part is read in everyoneishere's code, not proved here. Every line of a say's words is quoted on the tape
(`lib/everyoneishere/room/markdown.rb`, `quote`), after the tape's own newline rule folds every line terminator into
`\n` (`room.rb`, `TERMINATORS`). So no words can begin an entry with someone else's name.

What was on the other side of stepping through, made precise after Isaac read my first wording ("words that look like
someone else speaking") as calibrated for something less exact than the Lean: a reader is defined by its reach. It
judges a line through what it reaches of it (`reach`), and it reads the speaker soundly when its verdict matches the
speaker on every line (`ReadsSpeaker`).

6. `the_line_carries_its_speaker`: a reader reads soundly when its reach carries the speaker *and* its judge projects
   it. The theorem is the case where the reach is the whole line and the judge is `Line.speaker`; whole-line access
   alone isn't enough, since a judge that reads the words to decide who spoke can still be wrong (Copilot's catch).
7. `a_reach_must_carry_the_speaker`: if a reach gives two lines with different speakers the same image, no reader
   through it can read the speaker soundly, however it judges.

So the rule for the Claude in the room is about its reach, not about what words look like: it reads the speaker from a
reach that carries it (the hand outside the quote), and anything it reaches that doesn't carry the speaker can't tell
it who said a go.

8. `meaning_is_outside_every_reach_of_the_record`: a movement pairs a line with what the mover meant by it.
   The record keeps the line. Given two distinct meanings, no decoder is correct on every movement in this unrestricted
   model: the same line can be paired with either meaning. This generalizes theorem 7 from speakers to meanings.

Isaac's privacy motivation, the same night, to Abe: privacy gets accomplished "by *not* converting the private
information into a spreadsheet … in the first place … if we just record what their movements are to them, then the
only one who can understand what they meant by those movements is the person who moved". The theorem establishes
ambiguity, not secrecy of an individual meaning: the recorded words may still disclose it. (Copilot's wording, taken
as given: it said what the theorem proves more exactly than I had.)
