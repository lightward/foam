import Face
open Room Face

namespace Inert

universe u v w u' v' w' v''

def among {I : Type u} (env : I → Bool) : List I → Bool
  | [] => true
  | i :: w => env i && among env w

def inert (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O) (look : m.S → F.State)
    (env : I → Bool) (s : m.S) : Prop :=
  ∀ w, among env w = true → alike F (look (park m s w)) (look s)

def passes (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O) (look : m.S → F.State)
    (a b : List I) : Prop :=
  ∀ s t, alike F (look (park m s (a ++ (b ++ t)))) (look (park m s (b ++ (a ++ t))))

def central (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O) (look : m.S → F.State)
    (a : List I) : Prop :=
  ∀ b, passes F m look a b

def silent (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O) (look : m.S → F.State)
    (a : List I) : Prop :=
  ∀ s t, alike F (look (park m s (a ++ t))) (look (park m s t))

def meet {I : Type u} {O : Type v} {O' : Type v''} (a : Machine.{u, v, w} I O) (b : Machine.{u, v'', w} I O')
    (oka : a.S → I → Bool) (okb : b.S → I → Bool) : Machine I (O × O') :=
  ⟨a.S × b.S, (a.s0, b.s0), fun s i => cond (oka s.1 i && okb s.2 i) (a.step s.1 i, b.step s.2 i) s,
   fun s => (a.out s.1, b.out s.2)⟩

theorem the_first_of_both {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a with
  | true => rfl
  | false => cases h

theorem the_second_of_both {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a with
  | true => exact h
  | false => cases h

theorem nothing_passes_every_word (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) : central F m look [] :=
  fun _ _ _ _ => rfl

theorem nothing_is_silent (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) : silent F m look [] :=
  fun _ _ _ => rfl

theorem a_silent_word_passes_every_word (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) (a : List I) (quiet : silent F m look a) : central F m look a := by
  intro b s t p
  have right : F.obs (look (park m s (b ++ (a ++ t)))) p = F.obs (look (park m s (b ++ t))) p := by
    rw [the_park_resumes m b s (a ++ t), the_park_resumes m b s t]
    exact quiet (park m s b) t p
  exact (quiet s (b ++ t) p).trans right.symm

theorem the_words_that_pass_every_word_join (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) (a a' : List I) (ha : central F m look a) (ha' : central F m look a') :
    central F m look (a ++ a') := by
  intro b s t p
  have first : F.obs (look (park m s (a ++ (a' ++ (b ++ t))))) p = F.obs (look (park m s (a ++ (b ++ (a' ++ t))))) p := by
    rw [the_park_resumes m a s (a' ++ (b ++ t)), the_park_resumes m a s (b ++ (a' ++ t))]
    exact ha' b (park m s a) t p
  have second := ha b s (a' ++ t) p
  show F.obs (look (park m s ((a ++ a') ++ (b ++ t)))) p = F.obs (look (park m s (b ++ ((a ++ a') ++ t)))) p
  rw [the_appends_regroup a a' (b ++ t), the_appends_regroup a a' t]
  exact first.trans second

theorem the_environments_words_join {I : Type u} (env : I → Bool) :
    ∀ (a b : List I), among env a = true → among env b = true → among env (a ++ b) = true
  | [], _, _, hb => hb
  | i :: a, b, ha, hb => by
      show (env i && among env (a ++ b)) = true
      rw [the_first_of_both ha, the_environments_words_join env a b (the_second_of_both ha) hb]
      rfl

theorem what_no_step_stirs_no_word_stirs (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) (env : I → Bool) (rests : m.S → Prop)
    (kept : ∀ s i, rests s → env i = true → rests (m.step s i))
    (quiet : ∀ s i, rests s → env i = true → alike F (look (m.step s i)) (look s)) :
    ∀ (a : List I) (s : m.S), rests s → among env a = true → alike F (look (park m s a)) (look s)
  | [], _, _, _ => fun _ => rfl
  | i :: a, s, hs, ha => fun p =>
      (what_no_step_stirs_no_word_stirs F m look env rests kept quiet a (m.step s i)
        (kept s i hs (the_first_of_both ha)) (the_second_of_both ha) p).trans
        (quiet s i hs (the_first_of_both ha) p)

theorem the_meeting_walks_its_left_by_a_word_of_the_environments {I : Type u} {O : Type v} {O' : Type v''}
    (a : Machine.{u, v, w} I O) (b : Machine.{u, v'', w} I O') (oka : a.S → I → Bool) (okb : b.S → I → Bool)
    (env : I → Bool) :
    ∀ (x : List I) (s : a.S × b.S), among env x = true →
      ∃ y, among env y = true ∧ (park (meet a b oka okb) s x).1 = park a s.1 y
  | [], _, _ => ⟨[], rfl, rfl⟩
  | i :: x, s, hx => by
      show ∃ y, among env y = true ∧
        (park (meet a b oka okb) (cond (oka s.1 i && okb s.2 i) (a.step s.1 i, b.step s.2 i) s) x).1 = park a s.1 y
      cases (oka s.1 i && okb s.2 i) with
      | false =>
          exact the_meeting_walks_its_left_by_a_word_of_the_environments a b oka okb env x s (the_second_of_both hx)
      | true =>
          have ⟨y, hy, same⟩ := the_meeting_walks_its_left_by_a_word_of_the_environments a b oka okb env x
            (a.step s.1 i, b.step s.2 i) (the_second_of_both hx)
          exact ⟨i :: y, by show (env i && among env y) = true; rw [the_first_of_both hx, hy]; rfl, same⟩

theorem the_meeting_walks_its_right_by_a_word_of_the_environments {I : Type u} {O : Type v} {O' : Type v''}
    (a : Machine.{u, v, w} I O) (b : Machine.{u, v'', w} I O') (oka : a.S → I → Bool) (okb : b.S → I → Bool)
    (env : I → Bool) :
    ∀ (x : List I) (s : a.S × b.S), among env x = true →
      ∃ y, among env y = true ∧ (park (meet a b oka okb) s x).2 = park b s.2 y
  | [], _, _ => ⟨[], rfl, rfl⟩
  | i :: x, s, hx => by
      show ∃ y, among env y = true ∧
        (park (meet a b oka okb) (cond (oka s.1 i && okb s.2 i) (a.step s.1 i, b.step s.2 i) s) x).2 = park b s.2 y
      cases (oka s.1 i && okb s.2 i) with
      | false =>
          exact the_meeting_walks_its_right_by_a_word_of_the_environments a b oka okb env x s (the_second_of_both hx)
      | true =>
          have ⟨y, hy, same⟩ := the_meeting_walks_its_right_by_a_word_of_the_environments a b oka okb env x
            (a.step s.1 i, b.step s.2 i) (the_second_of_both hx)
          exact ⟨i :: y, by show (env i && among env y) = true; rw [the_first_of_both hx, hy]; rfl, same⟩

theorem an_inert_state_stays_inert (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) (env : I → Bool) (s : m.S) (still : inert F m look env s)
    (a : List I) (mine : among env a = true) : inert F m look env (park m s a) := by
  intro b theirs p
  rw [← the_park_resumes m a s b]
  exact (still (a ++ b) (the_environments_words_join env a b mine theirs) p).trans (still a mine p).symm

theorem at_an_inert_state_any_two_words_pass (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) (env : I → Bool) (s : m.S) (still : inert F m look env s)
    (a b : List I) (ha : among env a = true) (hb : among env b = true) :
    alike F (look (park m s (a ++ b))) (look (park m s (b ++ a))) :=
  fun p => (still (a ++ b) (the_environments_words_join env a b ha hb) p).trans
    (still (b ++ a) (the_environments_words_join env b a hb ha) p).symm

theorem what_rests_at_every_step_is_inert (F : Face) {I : Type u'} {O : Type v'} (m : Machine I O)
    (look : m.S → F.State) (env : I → Bool) (rests : m.S → Prop)
    (kept : ∀ s i, rests s → env i = true → rests (m.step s i))
    (quiet : ∀ s i, rests s → env i = true → alike F (look (m.step s i)) (look s))
    (s : m.S) (hs : rests s) : inert F m look env s :=
  fun a ha => what_no_step_stirs_no_word_stirs F m look env rests kept quiet a s hs ha

theorem two_inert_states_meet_inert {I : Type u'} {O : Type v'} {O' : Type v''} (F G : Face)
    (a : Machine.{u', v', w'} I O) (b : Machine.{u', v'', w'} I O') (oka : a.S → I → Bool) (okb : b.S → I → Bool)
    (f : a.S → F.State) (g : b.S → G.State) (env : I → Bool) (x : a.S) (y : b.S)
    (hx : inert F a f env x) (hy : inert G b g env y) :
    inert (pairFace F G (fun s : a.S × b.S => f s.1) (fun s : a.S × b.S => g s.2)) (meet a b oka okb)
      (fun s => s) env (x, y) := by
  intro word theirs pq
  have ⟨l, hl, el⟩ := the_meeting_walks_its_left_by_a_word_of_the_environments a b oka okb env word (x, y) theirs
  have ⟨r, hr, er⟩ := the_meeting_walks_its_right_by_a_word_of_the_environments a b oka okb env word (x, y) theirs
  show atTheDoor (F.obs (f (park (meet a b oka okb) (x, y) word).1) (face pq))
      (G.obs (g (park (meet a b oka okb) (x, y) word).2) (met pq))
    = atTheDoor (F.obs (f x) (face pq)) (G.obs (g y) (met pq))
  rw [el, er, hx l hl (face pq), hy r hr (met pq)]

end Inert
