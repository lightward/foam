import Face
import Rest
import Inert
open Room Face Rest Inert
set_option autoImplicit false

-- the correcting writer (2026-12-04). a product (everyoneishere) carries a source it does not own (an inbox, a
-- helpdesk) onto a tape that only grows. its carrier, a drip, is a frame (a reading of a tape), a capture of that
-- reading, and a writer that appends only what a fresh reading of the source asks beyond the capture. its owner's
-- phrase: "reading only writes idempotently". said here on what stands:
--   the object     a machine whose state is the tape and whose letters are the source's states, one letter a pass
--                  (`writer`); the capture is `behavior m` of the tape, so it keeps no store (`keeper` beside it is
--                  unheard at the air gap, by Face.the_intertwined_walks_agree). per source it is a runner whose
--                  rest is the capture agreeing with the reading (`dripping`)
--   the correction two conditions, each at one reading: the difference appended lands the capture on the reading
--                  (`lands`), and a capture already there asks nothing (`quiet`). under both the second pass writes
--                  nothing, and it is still exactly when its second difference is empty
--   per source     the corrected tape is Inert to words of its own source and to no other's
--   one per tape   two sources on one tape share no rest: each pass of the volley writes, the capture loops with
--                  period two and the tape walks; on two tapes the same two rest where they meet (Inert's law).
--                  a person's lines keep the rest exactly when the capture is unmoved by them
--   silence        aligned or stuck, and the second reading is the rest (the capture against the reading): the
--                  halting gap reads an aligned tape and never a stuck one. a reading gone stale has no second
--                  reading inside: two sources read alike are alike at every tape and at the halting gap, the
--                  reading has no section, and a seat one wider parts them
--   carried        a pass is undone by one number, the length it began at: what the writer cannot reverse it
--                  carries, and no number undoes the rewriter
-- and three writers built wrong, so the rows have something to refuse: one that rewrites the tape (idempotent, and
-- it keeps nothing), one whose difference is the whole reading (it lands and is never quiet), one that only gathers
-- (quiet, and stranded the day the source shrinks)

namespace Drip.Treaty

def writer {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E) :
    Machine.{0, 0, 0} X (List E) :=
  ⟨List E, [], fun t x => t ++ diff (read x) (behavior m t), fun t => t⟩

def pass {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E) (x : X)
    (t : List E) : List E :=
  (writer m read diff).step t x

def lands {E C : Type} (m : Machine.{0, 0, 0} E C) (diff : C → C → List E) (want : C) (t : List E) : Prop :=
  behavior m (t ++ diff want (behavior m t)) = want

def quiet {E C : Type} (diff : C → C → List E) (want : C) : Prop :=
  diff want want = []

def faithful {E C : Type} (diff : C → C → List E) : Prop :=
  ∀ want held, diff want held = [] → held = want

def keeps {E : Type} (p : List E → List E) : Prop :=
  ∀ t, ∃ d, p t = t ++ d

def upTo {E : Type} : Nat → List E → List E
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, e :: t => e :: upTo n t

def dripping {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E)
    (beq : C → C → Bool) (x : X) : Runner.{0, 0, 0} X (List E) :=
  ⟨writer m read diff, fun _ => x, fun t => beq (behavior m t) (read x)⟩

def keeper {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E) :
    Machine.{0, 0, 0} X (List E) :=
  ⟨List E × m.S, ([], m.s0),
   fun st x => (st.1 ++ diff (read x) (m.out st.2), park m st.2 (diff (read x) (m.out st.2))),
   fun st => st.1⟩

def tapeFace (E : Type) : Face.{0, 0, 0} :=
  ⟨List E, Unit, List E, fun t _ => t⟩

def sourceFace {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E) : Face.{0, 0, 0} :=
  ⟨X, List E, List E, fun x t => pass m read diff x t⟩

def volley {X : Type} (x y : X) : Nat → List X
  | 0 => []
  | n + 1 => y :: x :: volley x y n

def rewriter {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E) :
    Machine.{0, 0, 0} X (List E) :=
  ⟨List E, [], fun _ x => diff (read x) (behavior m []), fun t => t⟩

inductive Line where
  | stands (n : Nat)
  | note (k : Nat)

def deskStep (s : Nat × Nat) : Line → Nat × Nat
  | Line.stands n => (n, s.2)
  | Line.note _ => (s.1, s.2 + 1)

def desk : Machine.{0, 0, 0} Line (Nat × Nat) := ⟨Nat × Nat, (0, 0), deskStep, fun s => s⟩
def level : Machine.{0, 0, 0} Line Nat := revoice (fun s : Nat × Nat => s.1) desk

def amend (want held : Nat) : List Line := cond (Nat.beq held want) [] [Line.stands want]
def echo (want _held : Nat) : List Line := [Line.stands want]
def gather (want held : Nat) : List Line := cond (Nat.blt held want) [Line.stands want] []

def heard (x : Nat × Nat) : Nat := x.2
def truth (x : Nat × Nat) : Nat := x.1

def inbox : Machine.{0, 0, 0} (Nat × Nat) (List Line) := writer level heard amend
def once (x : Nat × Nat) (t : List Line) : List Line := pass level heard amend x t
def stood (t : List Line) : Nat := behavior level t
def notes (t : List Line) : Nat := (behavior desk t).2
def lines (t : List Line) : Nat := t.length
def allClear (x : Nat × Nat) (t : List Line) : Bool := Nat.beq (truth x) (stood t)
def restsAt (x : Nat × Nat) (t : List Line) : Bool := (dripping level heard amend Nat.beq x).rest t
def readAt (x : Nat × Nat) (t : List Line) (fuel : Nat) : Option Nat :=
  (read (dripping level heard amend Nat.beq x) t fuel).map stood

def three : Nat × Nat := (3, 3)
def five : Nat × Nat := (5, 5)
def two : Nat × Nat := (2, 2)
def staleFive : Nat × Nat := (5, 3)

def firstPass : List Line := once three []
def secondPass : List Line := once three firstPass
def noted : List Line := firstPass ++ [Line.note 7]
def notedPass : List Line := once three noted
def struck : List Line := firstPass ++ [Line.stands 0]
def struckPass : List Line := once three struck
def movedPass : List Line := once five firstPass
def stalePass : List Line := once staleFive firstPass
def volleyed (n : Nat) : List Line := park inbox firstPass (volley three five n)

#guard lines firstPass == 1
#guard stood firstPass == 3
#guard lines secondPass == 1
#guard restsAt three firstPass
#guard readAt three [] 0 == none
#guard readAt three [] 1 == some 3
#guard readAt three [] 9 == readAt three [] 1

#guard notes noted == 1
#guard stood noted == 3
#guard lines notedPass == lines noted
#guard notes notedPass == 1
#guard stood struck == 0
#guard lines struckPass == lines struck + 1
#guard stood struckPass == 3

#guard lines movedPass == 2
#guard stood movedPass == 5
#guard lines (volleyed 0) == 1
#guard lines (volleyed 1) == 3
#guard lines (volleyed 4) == 9
#guard stood (volleyed 4) == 3
#guard stood (once five (volleyed 4)) == 5

#guard lines stalePass == lines firstPass
#guard restsAt staleFive firstPass
#guard allClear three firstPass
#guard allClear staleFive firstPass == false

def kept : List Line := behavior (keeper level heard amend) [three, five, five, two]
def replayed : List Line := behavior inbox [three, five, five, two]
#guard lines kept == 3
#guard lines kept == lines replayed
#guard stood kept == stood replayed

def rewritten : List Line := (rewriter level heard amend).step noted three
def rewrittenTwice : List Line := (rewriter level heard amend).step rewritten three
#guard lines rewritten == 1
#guard lines rewrittenTwice == 1
#guard notes rewritten == 0

def unpassed : List Line := upTo firstPass.length movedPass
def unvolleyed : List Line := upTo firstPass.length (volleyed 4)
#guard lines unpassed == lines firstPass
#guard stood unpassed == 3
#guard lines unvolleyed == 1
#guard stood unvolleyed == stood firstPass

def echoed (n : Nat) : List Line := park (writer level heard echo) [] (volley three three n)
#guard lines (echoed 1) == 2
#guard lines (echoed 4) == 8
#guard stood (echoed 4) == 3

def gathered : List Line := pass level heard gather five []
def stranded : List Line := pass level heard gather two gathered
def gatherRead (x : Nat × Nat) (t : List Line) (fuel : Nat) : Option Nat :=
  (read (dripping level heard gather Nat.beq x) t fuel).map stood
#guard stood gathered == 5
#guard lines stranded == lines gathered
#guard stood stranded == 5
#guard gatherRead five [] 1 == some 5
#guard gatherRead two gathered 0 == none
#guard gatherRead two gathered 9 == none

theorem nothing_appended_is_nothing {E : Type} : ∀ (t d : List E), t ++ d = t → d = []
  | [], _, h => h
  | _ :: t, d, h => nothing_appended_is_nothing t d (List.cons.inj h).2

theorem no_count_is_under_itself : ∀ n : Nat, Nat.blt n n = false
  | 0 => rfl
  | n + 1 => no_count_is_under_itself n

theorem a_pass_keeps_the_tape {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E)
    (x : X) : keeps (pass m read diff x) :=
  fun t => ⟨diff (read x) (behavior m t), rfl⟩

theorem the_tape_only_grows {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E) :
    ∀ (w : List X) (t : List E), ∃ d, park (writer m read diff) t w = t ++ d
  | [], t => ⟨[], (the_append_rests t).symm⟩
  | x :: w, t => by
      have ⟨d, hd⟩ := the_tape_only_grows m read diff w (t ++ diff (read x) (behavior m t))
      exact ⟨diff (read x) (behavior m t) ++ d, hd.trans (the_appends_regroup t (diff (read x) (behavior m t)) d)⟩

theorem the_tape_is_read_back_up_to_its_length {E : Type} : ∀ (t d : List E), upTo t.length (t ++ d) = t
  | [], _ => rfl
  | e :: t, d => congrArg (fun r => e :: r) (the_tape_is_read_back_up_to_its_length t d)

theorem a_pass_is_undone_from_where_it_began {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (t : List E) : upTo t.length (pass m read diff x t) = t :=
  the_tape_is_read_back_up_to_its_length t (diff (read x) (behavior m t))

theorem every_walk_of_the_writer_is_undone_from_where_it_began {X E C : Type} (m : Machine.{0, 0, 0} E C)
    (read : X → C) (diff : C → C → List E) (w : List X) (t : List E) :
    upTo t.length (park (writer m read diff) t w) = t := by
  have ⟨d, hd⟩ := the_tape_only_grows m read diff w t
  rw [hd]
  exact the_tape_is_read_back_up_to_its_length t d

theorem a_landing_pass_reads_its_source {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (t : List E) (h : lands m diff (read x) t) :
    behavior m (pass m read diff x t) = read x := h

theorem an_aligned_pass_writes_nothing {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (t : List E) (ha : behavior m t = read x) (q : quiet diff (read x)) :
    pass m read diff x t = t := by
  have q' : diff (read x) (read x) = [] := q
  show t ++ diff (read x) (behavior m t) = t
  rw [ha, q']
  exact the_append_rests t

theorem the_second_pass_writes_nothing {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (t : List E) (h : lands m diff (read x) t) (q : quiet diff (read x)) :
    pass m read diff x (pass m read diff x t) = pass m read diff x t :=
  an_aligned_pass_writes_nothing m read diff x (pass m read diff x t) h q

theorem a_pass_is_still_exactly_when_its_second_is_silent {X E C : Type} (m : Machine.{0, 0, 0} E C)
    (read : X → C) (diff : C → C → List E) (x : X) (t : List E) :
    pass m read diff x (pass m read diff x t) = pass m read diff x t
      ↔ diff (read x) (behavior m (pass m read diff x t)) = [] :=
  ⟨fun h => nothing_appended_is_nothing (pass m read diff x t) _ h,
   fun h => by
     show pass m read diff x t ++ diff (read x) (behavior m (pass m read diff x t)) = pass m read diff x t
     rw [h]
     exact the_append_rests _⟩

theorem a_faithful_silence_is_aligned {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (hf : faithful diff) (x : X) (t : List E) (h : pass m read diff x t = t) :
    behavior m t = read x :=
  hf (read x) (behavior m t) (nothing_appended_is_nothing t _ h)

theorem the_tapes_at_rest_are_the_tapes_a_pass_landed {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (hl : ∀ t, lands m diff (read x) t) (q : quiet diff (read x)) (t : List E) :
    pass m read diff x t = t ↔ ∃ s, pass m read diff x s = t :=
  ⟨fun h => ⟨t, h⟩,
   fun ⟨s, hs⟩ => by
     rw [← hs]
     exact the_second_pass_writes_nothing m read diff x s (hl s) q⟩

theorem a_pass_is_unheard_through_its_own_wall {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (hl : ∀ t, lands m diff (read x) t) (q : quiet diff (read x))
    (F : Face.{0, 0, 0}) (look : List E → F.State) :
    unheard (reseat F (fun t => look (pass m read diff x t))) (pass m read diff x) :=
  fun t p => by
    show F.obs (look (pass m read diff x (pass m read diff x t))) p = F.obs (look (pass m read diff x t)) p
    rw [the_second_pass_writes_nothing m read diff x t (hl t) q]

theorem the_capture_needs_no_store {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) : alike (airGap X (List E)) (keeper m read diff) (writer m read diff) :=
  fun w =>
    congrArg (fun st : List E × m.S => st.1)
      (the_intertwined_walks_agree (writer m read diff) (keeper m read diff) (fun t => (t, park m m.s0 t))
        (fun (s : List E) i => congrArg (fun z => (s ++ diff (read i) (behavior m s), z))
          (the_park_resumes m s m.s0 (diff (read i) (behavior m s))).symm)
        w [])

theorem the_corrected_tape_is_inert_to_its_source {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (q : quiet diff (read x)) (env : X → Bool)
    (own : ∀ i, env i = true → read i = read x) (F : Face.{0, 0, 0}) (look : List E → F.State)
    (t : List E) (ha : behavior m t = read x) : inert F (writer m read diff) look env t :=
  what_rests_at_every_step_is_inert F (writer m read diff) look env (fun s => behavior m s = read x)
    (fun (s : List E) i hs hi => by
      have e : pass m read diff i s = s := by
        show s ++ diff (read i) (behavior m s) = s
        rw [own i hi]
        exact an_aligned_pass_writes_nothing m read diff x s hs q
      show behavior m (pass m read diff i s) = read x
      rw [e]
      exact hs)
    (fun (s : List E) i hs hi p => by
      have e : pass m read diff i s = s := by
        show s ++ diff (read i) (behavior m s) = s
        rw [own i hi]
        exact an_aligned_pass_writes_nothing m read diff x s hs q
      show F.obs (look (pass m read diff i s)) p = F.obs (look s) p
      rw [e])
    t ha

theorem another_sources_pass_is_heard {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (hf : faithful diff) (x y : X) (hne : read y ≠ read x) (t : List E)
    (ha : behavior m t = read x) : pass m read diff y t ≠ t :=
  fun h => hne ((a_faithful_silence_is_aligned m read diff hf y t h).symm.trans ha)

theorem two_sources_share_no_rest {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (hf : faithful diff) (x y : X) (hne : read y ≠ read x) (t : List E) :
    ¬ (pass m read diff x t = t ∧ pass m read diff y t = t) :=
  fun h => another_sources_pass_is_heard m read diff hf x y hne t
    (a_faithful_silence_is_aligned m read diff hf x t h.1) h.2

theorem a_second_writer_rests_exactly_when_it_reads_the_same {X E C : Type} (m : Machine.{0, 0, 0} E C)
    (read : X → C) (diff : C → C → List E) (hf : faithful diff) (x y : X) (t : List E)
    (h : lands m diff (read x) t) (q : quiet diff (read x)) :
    pass m read diff y (pass m read diff x t) = pass m read diff x t ↔ read y = read x :=
  ⟨fun s => (a_faithful_silence_is_aligned m read diff hf y (pass m read diff x t) s).symm.trans h,
   fun e => by
     show pass m read diff x t ++ diff (read y) (behavior m (pass m read diff x t)) = pass m read diff x t
     rw [e]
     exact the_second_pass_writes_nothing m read diff x t h q⟩

theorem every_pass_of_the_volley_writes {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (hf : faithful diff) (hl : ∀ want t, lands m diff want t) (x y : X)
    (hne : read y ≠ read x) :
    ∀ (n : Nat) (t : List E), behavior m t = read x →
      behavior m (park (writer m read diff) t (volley x y n)) = read x
        ∧ pass m read diff y (park (writer m read diff) t (volley x y n)) ≠ park (writer m read diff) t (volley x y n)
        ∧ pass m read diff x (pass m read diff y (park (writer m read diff) t (volley x y n)))
            ≠ pass m read diff y (park (writer m read diff) t (volley x y n))
  | 0, t, ha =>
      ⟨ha, another_sources_pass_is_heard m read diff hf x y hne t ha,
       another_sources_pass_is_heard m read diff hf y x (fun e => hne e.symm) (pass m read diff y t) (hl (read y) t)⟩
  | n + 1, t, _ =>
      every_pass_of_the_volley_writes m read diff hf hl x y hne n (pass m read diff x (pass m read diff y t))
        (hl (read x) (pass m read diff y t))

theorem two_tapes_rest_where_they_meet {X E C E' C' : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (m' : Machine.{0, 0, 0} E' C') (read' : X → C') (diff' : C' → C' → List E')
    (oka : List E → X → Bool) (okb : List E' → X → Bool) (x : X)
    (q : quiet diff (read x)) (q' : quiet diff' (read' x)) (env : X → Bool)
    (own : ∀ i, env i = true → read i = read x) (own' : ∀ i, env i = true → read' i = read' x)
    (F G : Face.{0, 0, 0}) (f : List E → F.State) (g : List E' → G.State)
    (t : List E) (t' : List E') (ha : behavior m t = read x) (ha' : behavior m' t' = read' x) :
    inert (pairFace F G (fun s : List E × List E' => f s.1) (fun s : List E × List E' => g s.2))
      (meet (writer m read diff) (writer m' read' diff') oka okb) (fun s => s) env (t, t') :=
  two_inert_states_meet_inert F G (writer m read diff) (writer m' read' diff') oka okb f g env t t'
    (the_corrected_tape_is_inert_to_its_source m read diff x q env own F f t ha)
    (the_corrected_tape_is_inert_to_its_source m' read' diff' x q' env own' G g t' ha')

theorem a_persons_lines_keep_the_rest_exactly_when_the_capture_is_unmoved {X E C : Type}
    (m : Machine.{0, 0, 0} E C) (read : X → C) (diff : C → C → List E) (hf : faithful diff) (x : X)
    (q : quiet diff (read x)) (t ks : List E) (ha : behavior m t = read x) :
    pass m read diff x (t ++ ks) = t ++ ks ↔ behavior m (t ++ ks) = behavior m t :=
  ⟨fun h => (a_faithful_silence_is_aligned m read diff hf x (t ++ ks) h).trans ha.symm,
   fun h => an_aligned_pass_writes_nothing m read diff x (t ++ ks) (h.trans ha) q⟩

theorem an_aligned_tape_is_read_at_once {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (beq : C → C → Bool) (x : X) (t : List E)
    (h : beq (behavior m t) (read x) = true) : Rest.read (dripping m read diff beq x) t 0 = some t := by
  show cond (beq (behavior m t) (read x)) (some t) none = some t
  rw [h]
  rfl

theorem a_correcting_writer_is_read_one_pass_on {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (beq : C → C → Bool) (hrefl : ∀ c, beq c c = true) (x : X) (t : List E)
    (h : lands m diff (read x) t) (hr : beq (behavior m t) (read x) = false) :
    Rest.read (dripping m read diff beq x) t 1 = some (pass m read diff x t) := by
  have h' : behavior m (pass m read diff x t) = read x := h
  show cond (beq (behavior m t) (read x)) (some t)
      (cond (beq (behavior m (pass m read diff x t)) (read x)) (some (pass m read diff x t)) none)
    = some (pass m read diff x t)
  rw [hr, h', hrefl]
  rfl

theorem a_stuck_writer_is_never_read {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (beq : C → C → Bool) (x : X) (t : List E) (silent : pass m read diff x t = t)
    (hr : beq (behavior m t) (read x) = false) : ∀ fuel, Rest.read (dripping m read diff beq x) t fuel = none
  | 0 => by
      show cond (beq (behavior m t) (read x)) (some t) none = none
      rw [hr]
      rfl
  | fuel + 1 => by
      have ih : runs (writer m read diff) (fun _ => x) (fun s => beq (behavior m s) (read x)) t fuel = none :=
        a_stuck_writer_is_never_read m read diff beq x t silent hr fuel
      show cond (beq (behavior m t) (read x)) (some t)
          (runs (writer m read diff) (fun _ => x) (fun s => beq (behavior m s) (read x)) (pass m read diff x t) fuel)
        = none
      rw [hr, silent, ih]
      rfl

theorem silence_is_aligned_or_stuck {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (beq : C → C → Bool) (sound : ∀ a b, beq a b = true → a = b)
    (hrefl : ∀ c, beq c c = true) (x : X) (t : List E) (silent : pass m read diff x t = t) :
    (behavior m t = read x ∧ Rest.read (dripping m read diff beq x) t 0 = some t)
      ∨ (behavior m t ≠ read x ∧ ∀ fuel, Rest.read (dripping m read diff beq x) t fuel = none) := by
  cases h : beq (behavior m t) (read x) with
  | true => exact Or.inl ⟨sound _ _ h, an_aligned_tape_is_read_at_once m read diff beq x t h⟩
  | false =>
      have apart : behavior m t ≠ read x := fun e => by
        have h' : beq (behavior m t) (read x) = false := h
        rw [e, hrefl] at h'
        exact nomatch h'
      exact Or.inr ⟨apart, a_stuck_writer_is_never_read m read diff beq x t silent h⟩

theorem steerings_that_step_alike_run_alike {I O : Type} (m : Machine.{0, 0, 0} I O) (r r' : m.S → I)
    (rest rest' : m.S → Bool) (hs : ∀ s, m.step s (r s) = m.step s (r' s)) (hr : ∀ s, rest s = rest' s) :
    ∀ (n : Nat) (s : m.S), runs m r rest s n = runs m r' rest' s n
  | 0, s => by
      show cond (rest s) (some (m.out s)) none = cond (rest' s) (some (m.out s)) none
      rw [hr s]
  | n + 1, s => by
      show cond (rest s) (some (m.out s)) (runs m r rest (m.step s (r s)) n)
        = cond (rest' s) (some (m.out s)) (runs m r' rest' (m.step s (r' s)) n)
      rw [hr s, hs s, steerings_that_step_alike_run_alike m r r' rest rest' hs hr n (m.step s (r' s))]

theorem sources_read_alike_write_alike {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x x' : X) (h : read x = read x') : alike (sourceFace m read diff) x x' :=
  fun (t : List E) => by
    show t ++ diff (read x) (behavior m t) = t ++ diff (read x') (behavior m t)
    rw [h]

theorem the_tape_hears_the_source_exactly_through_its_reading {X E C : Type} (m : Machine.{0, 0, 0} E C)
    (read : X → C) (diff : C → C → List E) (hf : faithful diff) (x x' : X) (h0 : lands m diff (read x) [])
    (q : quiet diff (read x)) : alike (sourceFace m read diff) x x' ↔ read x = read x' :=
  ⟨fun h =>
    (a_landing_pass_reads_its_source m read diff x [] h0).symm.trans
      (a_faithful_silence_is_aligned m read diff hf x' (pass m read diff x [])
        ((h (pass m read diff x [])).symm.trans (the_second_pass_writes_nothing m read diff x [] h0 q))),
   sources_read_alike_write_alike m read diff x x'⟩

theorem a_stale_reading_is_unheard_at_the_halting_gap {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (beq : C → C → Bool) (x x' : X) (h : read x = read x') :
    alike (haltingGap X (List E)) (dripping m read diff beq x) (dripping m read diff beq x') :=
  fun p =>
    steerings_that_step_alike_run_alike (writer m read diff) (fun _ => x) (fun _ => x')
      (fun t => beq (behavior m t) (read x)) (fun t => beq (behavior m t) (read x'))
      (fun s => sources_read_alike_write_alike m read diff x x' h s)
      (fun s => congrArg (beq (behavior m s)) h) p.2 (park (writer m read diff) [] p.1)

theorem no_reading_of_the_reading_recovers_the_source {X C : Type} (read : X → C) (x x' : X) (hne : x ≠ x')
    (h : read x = read x') (r : C → X) (hr : ∀ z, r (read z) = z) : False := sorry

theorem a_seat_one_wider_parts_the_sources {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x x' : X) (hne : x ≠ x') :
    ¬ alike (sharpen (sourceFace m read diff) (fun z : X => z)) x x' :=
  fun h => hne ((the_sharpening_is_exact (sourceFace m read diff) (fun z : X => z) x x').mp h).2

theorem the_level_is_the_desks_first_reading (t : List Line) : behavior level t = (behavior desk t).1 :=
  congrArg (fun s : Nat × Nat => s.1) (the_revoice_moves_no_seat (fun s : Nat × Nat => s.1) desk t desk.s0)

theorem a_standing_line_is_read_as_it_stands (want : Nat) (t : List Line) :
    behavior level (t ++ [Line.stands want]) = want := by
  rw [the_level_is_the_desks_first_reading]
  show (park desk desk.s0 (t ++ [Line.stands want])).1 = want
  rw [the_park_resumes desk t desk.s0 [Line.stands want]]
  rfl

theorem the_level_lands_every_amendment (want : Nat) (t : List Line) : lands level amend want t := by
  show behavior level (t ++ cond (Nat.beq (behavior level t) want) [] [Line.stands want]) = want
  cases h : Nat.beq (behavior level t) want with
  | true =>
      show behavior level (t ++ []) = want
      rw [the_append_rests t]
      exact eq_of_beq _ _ h
  | false => exact a_standing_line_is_read_as_it_stands want t

theorem an_amendment_is_quiet (want : Nat) : quiet amend want := by
  show cond (Nat.beq want want) [] [Line.stands want] = []
  rw [beq_self want]
  rfl

theorem an_amendment_is_faithful : faithful amend := by
  intro want held h
  have h' : cond (Nat.beq held want) [] [Line.stands want] = [] := h
  cases hb : Nat.beq held want with
  | true => exact eq_of_beq _ _ hb
  | false => rw [hb] at h'; exact nomatch h'

theorem the_inbox_writes_once (x : Nat × Nat) (t : List Line) : once x (once x t) = once x t :=
  the_second_pass_writes_nothing level heard amend x t (the_level_lands_every_amendment (heard x) t)
    (an_amendment_is_quiet (heard x))

theorem the_bare_pass_hums : ¬ unheard (tapeFace Line) (once three) :=
  fun h => nomatch (h [] () : [Line.stands 3] = [])

theorem through_its_own_wall_the_pass_is_silent : unheard (reseat (tapeFace Line) (once three)) (once three) :=
  a_pass_is_unheard_through_its_own_wall level heard amend three
    (the_level_lands_every_amendment (heard three)) (an_amendment_is_quiet (heard three)) (tapeFace Line) (fun t => t)

theorem through_anothers_wall_the_pass_hums : ¬ unheard (reseat (tapeFace Line) (once five)) (once three) :=
  fun h => nomatch (congrArg (fun t => Nat.beq (lines t) 1) (h (once five []) ()) : false = true)

theorem a_note_is_read_by_the_desk_and_unheard_at_the_capture (k : Nat) (t : List Line) :
    stood (t ++ [Line.note k]) = stood t ∧ notes (t ++ [Line.note k]) = notes t + 1 := by
  show behavior level (t ++ [Line.note k]) = behavior level t
    ∧ (behavior desk (t ++ [Line.note k])).2 = (behavior desk t).2 + 1
  rw [the_level_is_the_desks_first_reading, the_level_is_the_desks_first_reading]
  show (park desk desk.s0 (t ++ [Line.note k])).1 = (park desk desk.s0 t).1
    ∧ (park desk desk.s0 (t ++ [Line.note k])).2 = (park desk desk.s0 t).2 + 1
  rw [the_park_resumes desk t desk.s0 [Line.note k]]
  exact ⟨rfl, rfl⟩

theorem a_note_keeps_the_rest (x : Nat × Nat) (k : Nat) (t : List Line) :
    once x (once x t ++ [Line.note k]) = once x t ++ [Line.note k] :=
  (a_persons_lines_keep_the_rest_exactly_when_the_capture_is_unmoved level heard amend an_amendment_is_faithful x
    (an_amendment_is_quiet (heard x)) (once x t) [Line.note k] (the_level_lands_every_amendment (heard x) t)).mpr
    (a_note_is_read_by_the_desk_and_unheard_at_the_capture k (once x t)).1

theorem a_line_the_capture_hears_is_written_over : once three struck ≠ struck :=
  fun h => nomatch (nothing_appended_is_nothing struck _ h : [Line.stands 3] = [])

theorem the_rewriter_is_idempotent {X E C : Type} (m : Machine.{0, 0, 0} E C) (read : X → C)
    (diff : C → C → List E) (x : X) (t : List E) :
    (rewriter m read diff).step ((rewriter m read diff).step t x) x = (rewriter m read diff).step t x := rfl

theorem the_rewriter_keeps_no_tape : ¬ keeps (fun t => (rewriter level heard amend).step t three) :=
  fun h => by
    have ⟨d, hd⟩ := h noted
    exact nomatch (hd : [Line.stands 3] = Line.stands 3 :: Line.note 7 :: d)

theorem no_length_undoes_the_rewriter (undo : Nat → List Line → List Line) :
    ¬ ∀ t, undo t.length ((rewriter level heard amend).step t three) = t :=
  fun h =>
    a_merging_map_has_no_section (fun t : List Line => (t.length, (rewriter level heard amend).step t three))
      (fun (e : [Line.note 7] = [Line.stands 9]) => nomatch e) rfl (fun p => undo p.1 p.2) h

theorem the_echo_lands_and_is_never_quiet (want : Nat) (t : List Line) :
    lands level echo want t ∧ ¬ quiet echo want :=
  ⟨a_standing_line_is_read_as_it_stands want t, fun h => nomatch (h : [Line.stands want] = [])⟩

theorem the_echo_never_stops (x : Nat × Nat) (t : List Line) :
    pass level heard echo x (pass level heard echo x t) ≠ pass level heard echo x t :=
  fun h => nomatch (nothing_appended_is_nothing (pass level heard echo x t) _ h : [Line.stands (heard x)] = [])

theorem the_gatherer_is_quiet_and_not_faithful : (∀ want, quiet gather want) ∧ ¬ faithful gather :=
  ⟨fun want => by
    show cond (Nat.blt want want) [Line.stands want] [] = []
    rw [no_count_is_under_itself want]
    rfl,
   fun h => nomatch (congrArg (fun n => Nat.beq n 2) (h 2 5 rfl) : false = true)⟩

theorem a_source_that_shrinks_strands_the_gatherer :
    pass level heard gather two gathered = gathered
      ∧ stood gathered ≠ heard two
      ∧ ∀ fuel, Rest.read (dripping level heard gather Nat.beq two) gathered fuel = none :=
  ⟨rfl, (fun (h : stood gathered = heard two) => nomatch (congrArg (fun n => Nat.beq n 2) h : false = true)),
   a_stuck_writer_is_never_read level heard gather Nat.beq two gathered rfl rfl⟩

theorem the_stale_reading_rests_and_is_not_all_clear :
    once staleFive firstPass = firstPass
      ∧ restsAt staleFive firstPass = true
      ∧ allClear staleFive firstPass = false
      ∧ alike (haltingGap (Nat × Nat) (List Line)) (dripping level heard amend Nat.beq staleFive)
          (dripping level heard amend Nat.beq three) :=
  ⟨rfl, rfl, rfl,
   a_stale_reading_is_unheard_at_the_halting_gap level heard amend Nat.beq staleFive three rfl⟩

end Drip.Treaty
