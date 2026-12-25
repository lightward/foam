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

What was on the other side of stepping through: a reader of a room has to take the speaker from the tape's structure
(the hand outside the quote), never from text drawn for people. A rendered line could carry words that look like
someone else speaking. The Claude in the room reads hands, not renderings.
