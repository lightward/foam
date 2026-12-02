import Face
import Inert
open Room Face Inert
set_option autoImplicit false

-- Inert, at three small machines (2026-12-02). the species was asked for by a question about a product: what
-- "doesn't react, stable in any environment" is, in algebra. the candidate was the center (what commutes with
-- everything); these rows are where the candidate and the species part. (1) passing is not resting: at the tally
-- every word passes every word, and no state of it is inert, since every tick is heard. (2) the center does not
-- survive a meeting: a push central in a counter and silent at a gate is not central where the two meet, moving
-- together only on letters both admit, because the gate's refusal, heard by no one at the gate, is heard through the
-- counter. (3) inert states do survive it (Inert.two_inert_states_meet_inert), and the still counter beside the gate
-- is the row

namespace Inert.Treaty

def seenCount : Face := ⟨Nat, Unit, Nat, fun s _ => s⟩
def seenGate : Face := ⟨Bool, Unit, Bool, fun s _ => s⟩

def pushCounter : Machine Bool Nat := ⟨Nat, 0, fun s i => cond i (s + 1) s, fun s => s⟩
def gate : Machine Bool Bool := ⟨Bool, false, fun s i => cond i s (!s), fun s => s⟩
def always (_ : Nat) (_ : Bool) : Bool := true
def whenOpen (s : Bool) (i : Bool) : Bool := cond i s true

def met : Machine Bool (Nat × Bool) := meet pushCounter gate always whenOpen
def seenMet : Face := pairFace seenCount seenGate (fun s : Nat × Bool => s.1) (fun s : Nat × Bool => s.2)

def pushThenToggle : Nat × Bool := park met ((0 : Nat), false) [true, false]
def toggleThenPush : Nat × Bool := park met ((0 : Nat), false) [false, true]
def togglesOnly (i : Bool) : Bool := !i
def threeToggles : Nat × Bool := park met ((0 : Nat), false) [false, false, false]
def threeTicks : Nat := park tally (0 : Nat) [(), (), ()]
def wordOfToggles : Bool := among togglesOnly [false, false, false]
def wordWithAPush : Bool := among togglesOnly [false, true, false]

#guard pushThenToggle == (0, true)
#guard toggleThenPush == (1, true)
#guard threeToggles == (0, true)
#guard threeTicks == 3
#guard wordOfToggles == true
#guard wordWithAPush == false

theorem at_the_tally_every_word_passes_every_word (a : List Unit) :
    central seenCount tally (fun s => s) a := by
  intro b s t _
  show park tally s (a ++ (b ++ t)) = park tally s (b ++ (a ++ t))
  rw [the_tally_parks_at_its_count (a ++ (b ++ t)) s, the_tally_parks_at_its_count (b ++ (a ++ t)) s,
    lengths_add a (b ++ t), lengths_add b (a ++ t), lengths_add b t, lengths_add a t,
    Nat.add_left_comm a.length b.length t.length]

theorem yet_no_tick_goes_unheard : ¬ inert seenCount tally (fun s => s) (fun _ => true) (0 : Nat) :=
  fun h => nomatch h [()] rfl ()

theorem a_push_moves_through_the_counter : ∀ (w : List Bool) (s : Nat),
    park pushCounter (Nat.succ s) w = Nat.succ (park pushCounter s w)
  | [], _ => rfl
  | true :: w, s => a_push_moves_through_the_counter w (Nat.succ s)
  | false :: w, s => a_push_moves_through_the_counter w s

theorem the_push_is_central_in_the_counter : central seenCount pushCounter (fun s => s) [true] := by
  intro b s t _
  show park pushCounter (Nat.succ s) (b ++ t) = park pushCounter s (b ++ (true :: t))
  rw [the_park_resumes pushCounter b (Nat.succ s) t, the_park_resumes pushCounter b s (true :: t),
    a_push_moves_through_the_counter b s]
  rfl

theorem the_push_is_silent_at_the_gate : silent seenGate gate (fun s => s) [true] :=
  fun _ _ _ => rfl

theorem the_push_is_central_at_the_gate : central seenGate gate (fun s => s) [true] :=
  a_silent_word_passes_every_word seenGate gate (fun s => s) [true] the_push_is_silent_at_the_gate

theorem where_they_meet_the_refusal_is_heard : ¬ central seenMet met (fun s => s) [true] :=
  fun h => nomatch congrArg face (h [false] ((0 : Nat), false) [] (atTheDoor () ()))

theorem the_still_counter_is_inert_to_the_toggles (s : Nat) :
    inert seenCount pushCounter (fun s => s) togglesOnly s :=
  what_rests_at_every_step_is_inert seenCount pushCounter (fun s => s) togglesOnly (fun _ => True)
    (fun _ _ _ _ => True.intro)
    (fun s i _ hi _ => by
      cases i with
      | false => rfl
      | true => cases hi)
    s True.intro

theorem the_gate_is_inert_to_no_toggle : ¬ inert seenGate gate (fun s => s) togglesOnly false :=
  fun h => nomatch h [false] rfl ()

theorem what_is_inert_in_both_is_inert_where_they_meet (s : Nat) (g : Bool)
    (still : inert seenGate gate (fun s => s) togglesOnly g) :
    inert seenMet met (fun s => s) togglesOnly (s, g) :=
  two_inert_states_meet_inert seenCount seenGate pushCounter gate always whenOpen (fun s => s) (fun s => s)
    togglesOnly s g (the_still_counter_is_inert_to_the_toggles s) still

end Inert.Treaty
