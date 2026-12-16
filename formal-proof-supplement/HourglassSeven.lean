import UpperEight

namespace No33

set_option profiler true
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

-- No.33 v0.2 Section 4: the equality case of the four-event count.
-- The finite palette facts below concern only colors, never strategies.
def hit7 (g x : Fin 7) : Nat := if g = x then 1 else 0

theorem fourHits_bound (g x y z w : Fin 7)
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
    (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    hit7 g x + hit7 g y + hit7 g z + hit7 g w ≤ 1 := by
  by_cases hx : g = x
  · subst g
    simp [hit7, hxy, hxz, hxw]
  · by_cases hy : g = y
    · subst g
      simp [hit7, hx, hyz, hyw]
    · by_cases hz : g = z
      · subst g
        simp [hit7, hx, hy, hzw]
      · by_cases hw : g = w <;> simp [hit7, hx, hy, hz, hw, Ne.symm hxw, Ne.symm hyw, Ne.symm hzw]

#print axioms fourHits_bound

def fresh7 (excluded : List (Fin 7)) : Fin 7 :=
  (([0,1,2,3,4,5,6] : List (Fin 7)).filter (fun c => !(excluded.contains c))).headD 0

def complete7 (a b x y : Fin 7) (j : Fin 5) : Fin 7 :=
  let c := fresh7 [a,b,x,y]
  let d := fresh7 [a,b,x,y,c]
  let e := fresh7 [a,b,x,y,c,d]
  if j = 0 then x else if j = 1 then y else if j = 2 then c else if j = 3 then d else e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem complete7_spec : ∀ a b x y : Fin 7,
    a ≠ b → x ≠ a → y ≠ a → x ≠ y → x ≠ b → y ≠ b →
    (∀ j : Fin 5, complete7 a b x y j ≠ a ∧ complete7 a b x y j ≠ b) ∧
    (∀ j k : Fin 5, j ≠ k → complete7 a b x y j ≠ complete7 a b x y k) := by
  intro a b
  have cases7 : ∀ c : Fin 7, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by decide
  rcases cases7 a with h | h | h | h | h | h | h <;> subst a <;>
    rcases cases7 b with h | h | h | h | h | h | h <;> subst b <;> decide

#print axioms complete7_spec

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem fresh7_spec : ∀ a b y : Fin 7,
    a ≠ b → y ≠ a → y ≠ b →
    fresh7 [a,b,y] ≠ a ∧ fresh7 [a,b,y] ≠ b ∧ fresh7 [a,b,y] ≠ y := by
  decide

#print axioms fresh7_spec

theorem cell7_lower {r : Nat} (s : Strategy r 7) (i : Fin r)
    (a b x y : Fin 7) (hc : Covers s i a b)
    (ha : LocalProper a x y) (hb : LocalProper b x y) :
    1 ≤ hit7 (s.left i a y) x + hit7 (s.right i a x) y +
        hit7 (s.left i b y) x + hit7 (s.right i b x) y := by
  rcases hc x y ha hb with h | h | h | h <;>
    simp only [hit7, h, if_true] <;> omega

#print axioms cell7_lower

private theorem sat_cap_arith (x y : Nat)
    (h : x ≤ 1) (hr : y ≤ 19) (hl : 20 ≤ x + y) : x = 1 := by omega

private theorem sat_cell_arith (x y : Nat)
    (h : 1 ≤ x) (hr : 19 ≤ y) (hu : x + y ≤ 20) : x = 1 := by omega

private theorem four_zero_arith (x a b c d : Nat)
    (h : x + a + b + c + d ≤ 7)
    (ha : a = 1) (hb : b = 1) (hc : c = 1) (hd : d = 1) : x ≤ 3 := by omega

private theorem edges_arith (x : Nat) (h : x + x ≤ 21) : x ≤ 10 := by omega

private theorem two_petals_arith (x y : Nat)
    (hx : x ≤ 10) (hy : y ≤ 10) (h : 21 ≤ x + y) : False := by omega

private theorem saturation_nat
    (al01 al02 al03 al04 al10 al12 al13 al14 al20 al21 al23 al24 al30 al31 al32 al34 al40 al41 al42 al43 ar01 ar02 ar03 ar04 ar10 ar12 ar13 ar14 ar20 ar21 ar23 ar24 ar30 ar31 ar32 ar34 ar40 ar41 ar42 ar43 bl01 bl02 bl03 bl04 bl10 bl12 bl13 bl14 bl20 bl21 bl23 bl24 bl30 bl31 bl32 bl34 bl40 bl41 bl42 bl43 br01 br02 br03 br04 br10 br12 br13 br14 br20 br21 br23 br24 br30 br31 br32 br34 br40 br41 br42 br43 : Nat)
    (c01 : 1 ≤ (al01 + ar10 + bl01 + br10))
    (c02 : 1 ≤ (al02 + ar20 + bl02 + br20))
    (c03 : 1 ≤ (al03 + ar30 + bl03 + br30))
    (c04 : 1 ≤ (al04 + ar40 + bl04 + br40))
    (c10 : 1 ≤ (al10 + ar01 + bl10 + br01))
    (c12 : 1 ≤ (al12 + ar21 + bl12 + br21))
    (c13 : 1 ≤ (al13 + ar31 + bl13 + br31))
    (c14 : 1 ≤ (al14 + ar41 + bl14 + br41))
    (c20 : 1 ≤ (al20 + ar02 + bl20 + br02))
    (c21 : 1 ≤ (al21 + ar12 + bl21 + br12))
    (c23 : 1 ≤ (al23 + ar32 + bl23 + br32))
    (c24 : 1 ≤ (al24 + ar42 + bl24 + br42))
    (c30 : 1 ≤ (al30 + ar03 + bl30 + br03))
    (c31 : 1 ≤ (al31 + ar13 + bl31 + br13))
    (c32 : 1 ≤ (al32 + ar23 + bl32 + br23))
    (c34 : 1 ≤ (al34 + ar43 + bl34 + br43))
    (c40 : 1 ≤ (al40 + ar04 + bl40 + br04))
    (c41 : 1 ≤ (al41 + ar14 + bl41 + br14))
    (c42 : 1 ≤ (al42 + ar24 + bl42 + br24))
    (c43 : 1 ≤ (al43 + ar34 + bl43 + br34))
    (cap_a_left_0 : (al10 + al20 + al30 + al40) ≤ 1)
    (cap_a_left_1 : (al01 + al21 + al31 + al41) ≤ 1)
    (cap_a_left_2 : (al02 + al12 + al32 + al42) ≤ 1)
    (cap_a_left_3 : (al03 + al13 + al23 + al43) ≤ 1)
    (cap_a_left_4 : (al04 + al14 + al24 + al34) ≤ 1)
    (cap_a_right_0 : (ar10 + ar20 + ar30 + ar40) ≤ 1)
    (cap_a_right_1 : (ar01 + ar21 + ar31 + ar41) ≤ 1)
    (cap_a_right_2 : (ar02 + ar12 + ar32 + ar42) ≤ 1)
    (cap_a_right_3 : (ar03 + ar13 + ar23 + ar43) ≤ 1)
    (cap_a_right_4 : (ar04 + ar14 + ar24 + ar34) ≤ 1)
    (cap_b_left_0 : (bl10 + bl20 + bl30 + bl40) ≤ 1)
    (cap_b_left_1 : (bl01 + bl21 + bl31 + bl41) ≤ 1)
    (cap_b_left_2 : (bl02 + bl12 + bl32 + bl42) ≤ 1)
    (cap_b_left_3 : (bl03 + bl13 + bl23 + bl43) ≤ 1)
    (cap_b_left_4 : (bl04 + bl14 + bl24 + bl34) ≤ 1)
    (cap_b_right_0 : (br10 + br20 + br30 + br40) ≤ 1)
    (cap_b_right_1 : (br01 + br21 + br31 + br41) ≤ 1)
    (cap_b_right_2 : (br02 + br12 + br32 + br42) ≤ 1)
    (cap_b_right_3 : (br03 + br13 + br23 + br43) ≤ 1)
    (cap_b_right_4 : (br04 + br14 + br24 + br34) ≤ 1)
    : (al01 + al21 + al31 + al41) = 1 ∧
    (ar01 + ar21 + ar31 + ar41) = 1 ∧
    (al01 + ar10 + bl01 + br10) = 1 := by
  have lower : 20 ≤ (al01 + ar10 + bl01 + br10) + (al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34) := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c01 c02) c03) c04) c10) c12) c13) c14) c20) c21) c23) c24) c30) c31) c32) c34) c40) c41) c42) c43)
  have upperCap : (al10 + al20 + al30 + al40) + (al01 + al21 + al31 + al41) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar01 + ar21 + ar31 + ar41) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34) ≤ 20 := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cap_a_left_0 cap_a_left_1) cap_a_left_2) cap_a_left_3) cap_a_left_4) cap_a_right_0) cap_a_right_1) cap_a_right_2) cap_a_right_3) cap_a_right_4) cap_b_left_0) cap_b_left_1) cap_b_left_2) cap_b_left_3) cap_b_left_4) cap_b_right_0) cap_b_right_1) cap_b_right_2) cap_b_right_3) cap_b_right_4)
  have upper : (al01 + ar10 + bl01 + br10) + (al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34) ≤ 20 := by
    calc
      (al01 + ar10 + bl01 + br10) + (al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34) = (al10 + al20 + al30 + al40) + (al01 + al21 + al31 + al41) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar01 + ar21 + ar31 + ar41) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34) := by first | ac_rfl | simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ 20 := upperCap
  have rest0 : (al10 + al20 + al30 + al40) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar01 + ar21 + ar31 + ar41) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34) ≤ 19 := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cap_a_left_0 cap_a_left_2) cap_a_left_3) cap_a_left_4) cap_a_right_0) cap_a_right_1) cap_a_right_2) cap_a_right_3) cap_a_right_4) cap_b_left_0) cap_b_left_1) cap_b_left_2) cap_b_left_3) cap_b_left_4) cap_b_right_0) cap_b_right_1) cap_b_right_2) cap_b_right_3) cap_b_right_4)
  have lo0 : 20 ≤ (al01 + al21 + al31 + al41) + ((al10 + al20 + al30 + al40) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar01 + ar21 + ar31 + ar41) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34)) := by
    calc
      20 ≤ (al01 + ar10 + bl01 + br10) + (al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34) := lower
      _ = (al01 + al21 + al31 + al41) + ((al10 + al20 + al30 + al40) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar01 + ar21 + ar31 + ar41) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34)) := by first | ac_rfl | simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have eq0 := sat_cap_arith (al01 + al21 + al31 + al41) ((al10 + al20 + al30 + al40) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar01 + ar21 + ar31 + ar41) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34)) cap_a_left_1 rest0 lo0
  have rest1 : (al10 + al20 + al30 + al40) + (al01 + al21 + al31 + al41) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34) ≤ 19 := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add cap_a_left_0 cap_a_left_1) cap_a_left_2) cap_a_left_3) cap_a_left_4) cap_a_right_0) cap_a_right_2) cap_a_right_3) cap_a_right_4) cap_b_left_0) cap_b_left_1) cap_b_left_2) cap_b_left_3) cap_b_left_4) cap_b_right_0) cap_b_right_1) cap_b_right_2) cap_b_right_3) cap_b_right_4)
  have lo1 : 20 ≤ (ar01 + ar21 + ar31 + ar41) + ((al10 + al20 + al30 + al40) + (al01 + al21 + al31 + al41) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34)) := by
    calc
      20 ≤ (al01 + ar10 + bl01 + br10) + (al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34) := lower
      _ = (ar01 + ar21 + ar31 + ar41) + ((al10 + al20 + al30 + al40) + (al01 + al21 + al31 + al41) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34)) := by first | ac_rfl | simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  have eq1 := sat_cap_arith (ar01 + ar21 + ar31 + ar41) ((al10 + al20 + al30 + al40) + (al01 + al21 + al31 + al41) + (al02 + al12 + al32 + al42) + (al03 + al13 + al23 + al43) + (al04 + al14 + al24 + al34) + (ar10 + ar20 + ar30 + ar40) + (ar02 + ar12 + ar32 + ar42) + (ar03 + ar13 + ar23 + ar43) + (ar04 + ar14 + ar24 + ar34) + (bl10 + bl20 + bl30 + bl40) + (bl01 + bl21 + bl31 + bl41) + (bl02 + bl12 + bl32 + bl42) + (bl03 + bl13 + bl23 + bl43) + (bl04 + bl14 + bl24 + bl34) + (br10 + br20 + br30 + br40) + (br01 + br21 + br31 + br41) + (br02 + br12 + br32 + br42) + (br03 + br13 + br23 + br43) + (br04 + br14 + br24 + br34)) cap_a_right_1 rest1 lo1
  have rest2 : 19 ≤ (al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34) := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c02 c03) c04) c10) c12) c13) c14) c20) c21) c23) c24) c30) c31) c32) c34) c40) c41) c42) c43)
  have up2 : (al01 + ar10 + bl01 + br10) + ((al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34)) ≤ 20 := by
    calc
      (al01 + ar10 + bl01 + br10) + ((al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34)) = (al01 + ar10 + bl01 + br10) + (al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34) := by first | ac_rfl | simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ 20 := upper
  have eq2 := sat_cell_arith (al01 + ar10 + bl01 + br10) ((al02 + ar20 + bl02 + br20) + (al03 + ar30 + bl03 + br30) + (al04 + ar40 + bl04 + br40) + (al10 + ar01 + bl10 + br01) + (al12 + ar21 + bl12 + br21) + (al13 + ar31 + bl13 + br31) + (al14 + ar41 + bl14 + br41) + (al20 + ar02 + bl20 + br02) + (al21 + ar12 + bl21 + br12) + (al23 + ar32 + bl23 + br32) + (al24 + ar42 + bl24 + br42) + (al30 + ar03 + bl30 + br03) + (al31 + ar13 + bl31 + br13) + (al32 + ar23 + bl32 + br23) + (al34 + ar43 + bl34 + br43) + (al40 + ar04 + bl40 + br04) + (al41 + ar14 + bl41 + br14) + (al42 + ar24 + bl42 + br24) + (al43 + ar34 + bl43 + br34)) c01 rest2 up2
  exact ⟨eq0, eq1, eq2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem pair7_saturation {r : Nat} (s : Strategy r 7) (i : Fin r)
    (a b : Fin 7) (t : Fin 5 → Fin 7) (hc : Covers s i a b)
    (hout : ∀ j, t j ≠ a ∧ t j ≠ b)
    (hinj : ∀ j k, j ≠ k → t j ≠ t k) :
    (hit7 (s.left i a (t 1)) (t 0) + hit7 (s.left i a (t 1)) (t 2) + hit7 (s.left i a (t 1)) (t 3) + hit7 (s.left i a (t 1)) (t 4) = 1) ∧
    (hit7 (s.right i a (t 1)) (t 0) + hit7 (s.right i a (t 1)) (t 2) + hit7 (s.right i a (t 1)) (t 3) + hit7 (s.right i a (t 1)) (t 4) = 1) ∧
    (hit7 (s.left i a (t 1)) (t 0) + hit7 (s.right i a (t 0)) (t 1) + hit7 (s.left i b (t 1)) (t 0) + hit7 (s.right i b (t 0)) (t 1) = 1) := by
  have c01 := cell7_lower s i a b (t 0) (t 1) hc ⟨(hout 0).1, (hout 1).1, hinj 0 1 (by decide)⟩ ⟨(hout 0).2, (hout 1).2, hinj 0 1 (by decide)⟩
  have c02 := cell7_lower s i a b (t 0) (t 2) hc ⟨(hout 0).1, (hout 2).1, hinj 0 2 (by decide)⟩ ⟨(hout 0).2, (hout 2).2, hinj 0 2 (by decide)⟩
  have c03 := cell7_lower s i a b (t 0) (t 3) hc ⟨(hout 0).1, (hout 3).1, hinj 0 3 (by decide)⟩ ⟨(hout 0).2, (hout 3).2, hinj 0 3 (by decide)⟩
  have c04 := cell7_lower s i a b (t 0) (t 4) hc ⟨(hout 0).1, (hout 4).1, hinj 0 4 (by decide)⟩ ⟨(hout 0).2, (hout 4).2, hinj 0 4 (by decide)⟩
  have c10 := cell7_lower s i a b (t 1) (t 0) hc ⟨(hout 1).1, (hout 0).1, hinj 1 0 (by decide)⟩ ⟨(hout 1).2, (hout 0).2, hinj 1 0 (by decide)⟩
  have c12 := cell7_lower s i a b (t 1) (t 2) hc ⟨(hout 1).1, (hout 2).1, hinj 1 2 (by decide)⟩ ⟨(hout 1).2, (hout 2).2, hinj 1 2 (by decide)⟩
  have c13 := cell7_lower s i a b (t 1) (t 3) hc ⟨(hout 1).1, (hout 3).1, hinj 1 3 (by decide)⟩ ⟨(hout 1).2, (hout 3).2, hinj 1 3 (by decide)⟩
  have c14 := cell7_lower s i a b (t 1) (t 4) hc ⟨(hout 1).1, (hout 4).1, hinj 1 4 (by decide)⟩ ⟨(hout 1).2, (hout 4).2, hinj 1 4 (by decide)⟩
  have c20 := cell7_lower s i a b (t 2) (t 0) hc ⟨(hout 2).1, (hout 0).1, hinj 2 0 (by decide)⟩ ⟨(hout 2).2, (hout 0).2, hinj 2 0 (by decide)⟩
  have c21 := cell7_lower s i a b (t 2) (t 1) hc ⟨(hout 2).1, (hout 1).1, hinj 2 1 (by decide)⟩ ⟨(hout 2).2, (hout 1).2, hinj 2 1 (by decide)⟩
  have c23 := cell7_lower s i a b (t 2) (t 3) hc ⟨(hout 2).1, (hout 3).1, hinj 2 3 (by decide)⟩ ⟨(hout 2).2, (hout 3).2, hinj 2 3 (by decide)⟩
  have c24 := cell7_lower s i a b (t 2) (t 4) hc ⟨(hout 2).1, (hout 4).1, hinj 2 4 (by decide)⟩ ⟨(hout 2).2, (hout 4).2, hinj 2 4 (by decide)⟩
  have c30 := cell7_lower s i a b (t 3) (t 0) hc ⟨(hout 3).1, (hout 0).1, hinj 3 0 (by decide)⟩ ⟨(hout 3).2, (hout 0).2, hinj 3 0 (by decide)⟩
  have c31 := cell7_lower s i a b (t 3) (t 1) hc ⟨(hout 3).1, (hout 1).1, hinj 3 1 (by decide)⟩ ⟨(hout 3).2, (hout 1).2, hinj 3 1 (by decide)⟩
  have c32 := cell7_lower s i a b (t 3) (t 2) hc ⟨(hout 3).1, (hout 2).1, hinj 3 2 (by decide)⟩ ⟨(hout 3).2, (hout 2).2, hinj 3 2 (by decide)⟩
  have c34 := cell7_lower s i a b (t 3) (t 4) hc ⟨(hout 3).1, (hout 4).1, hinj 3 4 (by decide)⟩ ⟨(hout 3).2, (hout 4).2, hinj 3 4 (by decide)⟩
  have c40 := cell7_lower s i a b (t 4) (t 0) hc ⟨(hout 4).1, (hout 0).1, hinj 4 0 (by decide)⟩ ⟨(hout 4).2, (hout 0).2, hinj 4 0 (by decide)⟩
  have c41 := cell7_lower s i a b (t 4) (t 1) hc ⟨(hout 4).1, (hout 1).1, hinj 4 1 (by decide)⟩ ⟨(hout 4).2, (hout 1).2, hinj 4 1 (by decide)⟩
  have c42 := cell7_lower s i a b (t 4) (t 2) hc ⟨(hout 4).1, (hout 2).1, hinj 4 2 (by decide)⟩ ⟨(hout 4).2, (hout 2).2, hinj 4 2 (by decide)⟩
  have c43 := cell7_lower s i a b (t 4) (t 3) hc ⟨(hout 4).1, (hout 3).1, hinj 4 3 (by decide)⟩ ⟨(hout 4).2, (hout 3).2, hinj 4 3 (by decide)⟩
  have cap_a_left_0 : hit7 (s.left i a (t 0)) (t 1) + hit7 (s.left i a (t 0)) (t 2) + hit7 (s.left i a (t 0)) (t 3) + hit7 (s.left i a (t 0)) (t 4) ≤ 1 := fourHits_bound (s.left i a (t 0)) (t 1) (t 2) (t 3) (t 4) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_a_left_1 : hit7 (s.left i a (t 1)) (t 0) + hit7 (s.left i a (t 1)) (t 2) + hit7 (s.left i a (t 1)) (t 3) + hit7 (s.left i a (t 1)) (t 4) ≤ 1 := fourHits_bound (s.left i a (t 1)) (t 0) (t 2) (t 3) (t 4) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_a_left_2 : hit7 (s.left i a (t 2)) (t 0) + hit7 (s.left i a (t 2)) (t 1) + hit7 (s.left i a (t 2)) (t 3) + hit7 (s.left i a (t 2)) (t 4) ≤ 1 := fourHits_bound (s.left i a (t 2)) (t 0) (t 1) (t 3) (t 4) (hinj 0 1 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 3 4 (by decide))
  have cap_a_left_3 : hit7 (s.left i a (t 3)) (t 0) + hit7 (s.left i a (t 3)) (t 1) + hit7 (s.left i a (t 3)) (t 2) + hit7 (s.left i a (t 3)) (t 4) ≤ 1 := fourHits_bound (s.left i a (t 3)) (t 0) (t 1) (t 2) (t 4) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 4 (by decide)) (hinj 1 2 (by decide)) (hinj 1 4 (by decide)) (hinj 2 4 (by decide))
  have cap_a_left_4 : hit7 (s.left i a (t 4)) (t 0) + hit7 (s.left i a (t 4)) (t 1) + hit7 (s.left i a (t 4)) (t 2) + hit7 (s.left i a (t 4)) (t 3) ≤ 1 := fourHits_bound (s.left i a (t 4)) (t 0) (t 1) (t 2) (t 3) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have cap_a_right_0 : hit7 (s.right i a (t 0)) (t 1) + hit7 (s.right i a (t 0)) (t 2) + hit7 (s.right i a (t 0)) (t 3) + hit7 (s.right i a (t 0)) (t 4) ≤ 1 := fourHits_bound (s.right i a (t 0)) (t 1) (t 2) (t 3) (t 4) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_a_right_1 : hit7 (s.right i a (t 1)) (t 0) + hit7 (s.right i a (t 1)) (t 2) + hit7 (s.right i a (t 1)) (t 3) + hit7 (s.right i a (t 1)) (t 4) ≤ 1 := fourHits_bound (s.right i a (t 1)) (t 0) (t 2) (t 3) (t 4) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_a_right_2 : hit7 (s.right i a (t 2)) (t 0) + hit7 (s.right i a (t 2)) (t 1) + hit7 (s.right i a (t 2)) (t 3) + hit7 (s.right i a (t 2)) (t 4) ≤ 1 := fourHits_bound (s.right i a (t 2)) (t 0) (t 1) (t 3) (t 4) (hinj 0 1 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 3 4 (by decide))
  have cap_a_right_3 : hit7 (s.right i a (t 3)) (t 0) + hit7 (s.right i a (t 3)) (t 1) + hit7 (s.right i a (t 3)) (t 2) + hit7 (s.right i a (t 3)) (t 4) ≤ 1 := fourHits_bound (s.right i a (t 3)) (t 0) (t 1) (t 2) (t 4) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 4 (by decide)) (hinj 1 2 (by decide)) (hinj 1 4 (by decide)) (hinj 2 4 (by decide))
  have cap_a_right_4 : hit7 (s.right i a (t 4)) (t 0) + hit7 (s.right i a (t 4)) (t 1) + hit7 (s.right i a (t 4)) (t 2) + hit7 (s.right i a (t 4)) (t 3) ≤ 1 := fourHits_bound (s.right i a (t 4)) (t 0) (t 1) (t 2) (t 3) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have cap_b_left_0 : hit7 (s.left i b (t 0)) (t 1) + hit7 (s.left i b (t 0)) (t 2) + hit7 (s.left i b (t 0)) (t 3) + hit7 (s.left i b (t 0)) (t 4) ≤ 1 := fourHits_bound (s.left i b (t 0)) (t 1) (t 2) (t 3) (t 4) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_b_left_1 : hit7 (s.left i b (t 1)) (t 0) + hit7 (s.left i b (t 1)) (t 2) + hit7 (s.left i b (t 1)) (t 3) + hit7 (s.left i b (t 1)) (t 4) ≤ 1 := fourHits_bound (s.left i b (t 1)) (t 0) (t 2) (t 3) (t 4) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_b_left_2 : hit7 (s.left i b (t 2)) (t 0) + hit7 (s.left i b (t 2)) (t 1) + hit7 (s.left i b (t 2)) (t 3) + hit7 (s.left i b (t 2)) (t 4) ≤ 1 := fourHits_bound (s.left i b (t 2)) (t 0) (t 1) (t 3) (t 4) (hinj 0 1 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 3 4 (by decide))
  have cap_b_left_3 : hit7 (s.left i b (t 3)) (t 0) + hit7 (s.left i b (t 3)) (t 1) + hit7 (s.left i b (t 3)) (t 2) + hit7 (s.left i b (t 3)) (t 4) ≤ 1 := fourHits_bound (s.left i b (t 3)) (t 0) (t 1) (t 2) (t 4) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 4 (by decide)) (hinj 1 2 (by decide)) (hinj 1 4 (by decide)) (hinj 2 4 (by decide))
  have cap_b_left_4 : hit7 (s.left i b (t 4)) (t 0) + hit7 (s.left i b (t 4)) (t 1) + hit7 (s.left i b (t 4)) (t 2) + hit7 (s.left i b (t 4)) (t 3) ≤ 1 := fourHits_bound (s.left i b (t 4)) (t 0) (t 1) (t 2) (t 3) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  have cap_b_right_0 : hit7 (s.right i b (t 0)) (t 1) + hit7 (s.right i b (t 0)) (t 2) + hit7 (s.right i b (t 0)) (t 3) + hit7 (s.right i b (t 0)) (t 4) ≤ 1 := fourHits_bound (s.right i b (t 0)) (t 1) (t 2) (t 3) (t 4) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_b_right_1 : hit7 (s.right i b (t 1)) (t 0) + hit7 (s.right i b (t 1)) (t 2) + hit7 (s.right i b (t 1)) (t 3) + hit7 (s.right i b (t 1)) (t 4) ≤ 1 := fourHits_bound (s.right i b (t 1)) (t 0) (t 2) (t 3) (t 4) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 2 3 (by decide)) (hinj 2 4 (by decide)) (hinj 3 4 (by decide))
  have cap_b_right_2 : hit7 (s.right i b (t 2)) (t 0) + hit7 (s.right i b (t 2)) (t 1) + hit7 (s.right i b (t 2)) (t 3) + hit7 (s.right i b (t 2)) (t 4) ≤ 1 := fourHits_bound (s.right i b (t 2)) (t 0) (t 1) (t 3) (t 4) (hinj 0 1 (by decide)) (hinj 0 3 (by decide)) (hinj 0 4 (by decide)) (hinj 1 3 (by decide)) (hinj 1 4 (by decide)) (hinj 3 4 (by decide))
  have cap_b_right_3 : hit7 (s.right i b (t 3)) (t 0) + hit7 (s.right i b (t 3)) (t 1) + hit7 (s.right i b (t 3)) (t 2) + hit7 (s.right i b (t 3)) (t 4) ≤ 1 := fourHits_bound (s.right i b (t 3)) (t 0) (t 1) (t 2) (t 4) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 4 (by decide)) (hinj 1 2 (by decide)) (hinj 1 4 (by decide)) (hinj 2 4 (by decide))
  have cap_b_right_4 : hit7 (s.right i b (t 4)) (t 0) + hit7 (s.right i b (t 4)) (t 1) + hit7 (s.right i b (t 4)) (t 2) + hit7 (s.right i b (t 4)) (t 3) ≤ 1 := fourHits_bound (s.right i b (t 4)) (t 0) (t 1) (t 2) (t 3) (hinj 0 1 (by decide)) (hinj 0 2 (by decide)) (hinj 0 3 (by decide)) (hinj 1 2 (by decide)) (hinj 1 3 (by decide)) (hinj 2 3 (by decide))
  exact saturation_nat (hit7 (s.left i a (t 1)) (t 0)) (hit7 (s.left i a (t 2)) (t 0)) (hit7 (s.left i a (t 3)) (t 0)) (hit7 (s.left i a (t 4)) (t 0)) (hit7 (s.left i a (t 0)) (t 1)) (hit7 (s.left i a (t 2)) (t 1)) (hit7 (s.left i a (t 3)) (t 1)) (hit7 (s.left i a (t 4)) (t 1)) (hit7 (s.left i a (t 0)) (t 2)) (hit7 (s.left i a (t 1)) (t 2)) (hit7 (s.left i a (t 3)) (t 2)) (hit7 (s.left i a (t 4)) (t 2)) (hit7 (s.left i a (t 0)) (t 3)) (hit7 (s.left i a (t 1)) (t 3)) (hit7 (s.left i a (t 2)) (t 3)) (hit7 (s.left i a (t 4)) (t 3)) (hit7 (s.left i a (t 0)) (t 4)) (hit7 (s.left i a (t 1)) (t 4)) (hit7 (s.left i a (t 2)) (t 4)) (hit7 (s.left i a (t 3)) (t 4)) (hit7 (s.right i a (t 1)) (t 0)) (hit7 (s.right i a (t 2)) (t 0)) (hit7 (s.right i a (t 3)) (t 0)) (hit7 (s.right i a (t 4)) (t 0)) (hit7 (s.right i a (t 0)) (t 1)) (hit7 (s.right i a (t 2)) (t 1)) (hit7 (s.right i a (t 3)) (t 1)) (hit7 (s.right i a (t 4)) (t 1)) (hit7 (s.right i a (t 0)) (t 2)) (hit7 (s.right i a (t 1)) (t 2)) (hit7 (s.right i a (t 3)) (t 2)) (hit7 (s.right i a (t 4)) (t 2)) (hit7 (s.right i a (t 0)) (t 3)) (hit7 (s.right i a (t 1)) (t 3)) (hit7 (s.right i a (t 2)) (t 3)) (hit7 (s.right i a (t 4)) (t 3)) (hit7 (s.right i a (t 0)) (t 4)) (hit7 (s.right i a (t 1)) (t 4)) (hit7 (s.right i a (t 2)) (t 4)) (hit7 (s.right i a (t 3)) (t 4)) (hit7 (s.left i b (t 1)) (t 0)) (hit7 (s.left i b (t 2)) (t 0)) (hit7 (s.left i b (t 3)) (t 0)) (hit7 (s.left i b (t 4)) (t 0)) (hit7 (s.left i b (t 0)) (t 1)) (hit7 (s.left i b (t 2)) (t 1)) (hit7 (s.left i b (t 3)) (t 1)) (hit7 (s.left i b (t 4)) (t 1)) (hit7 (s.left i b (t 0)) (t 2)) (hit7 (s.left i b (t 1)) (t 2)) (hit7 (s.left i b (t 3)) (t 2)) (hit7 (s.left i b (t 4)) (t 2)) (hit7 (s.left i b (t 0)) (t 3)) (hit7 (s.left i b (t 1)) (t 3)) (hit7 (s.left i b (t 2)) (t 3)) (hit7 (s.left i b (t 4)) (t 3)) (hit7 (s.left i b (t 0)) (t 4)) (hit7 (s.left i b (t 1)) (t 4)) (hit7 (s.left i b (t 2)) (t 4)) (hit7 (s.left i b (t 3)) (t 4)) (hit7 (s.right i b (t 1)) (t 0)) (hit7 (s.right i b (t 2)) (t 0)) (hit7 (s.right i b (t 3)) (t 0)) (hit7 (s.right i b (t 4)) (t 0)) (hit7 (s.right i b (t 0)) (t 1)) (hit7 (s.right i b (t 2)) (t 1)) (hit7 (s.right i b (t 3)) (t 1)) (hit7 (s.right i b (t 4)) (t 1)) (hit7 (s.right i b (t 0)) (t 2)) (hit7 (s.right i b (t 1)) (t 2)) (hit7 (s.right i b (t 3)) (t 2)) (hit7 (s.right i b (t 4)) (t 2)) (hit7 (s.right i b (t 0)) (t 3)) (hit7 (s.right i b (t 1)) (t 3)) (hit7 (s.right i b (t 2)) (t 3)) (hit7 (s.right i b (t 4)) (t 3)) (hit7 (s.right i b (t 0)) (t 4)) (hit7 (s.right i b (t 1)) (t 4)) (hit7 (s.right i b (t 2)) (t 4)) (hit7 (s.right i b (t 3)) (t 4))
    c01 c02 c03 c04 c10 c12 c13 c14 c20 c21 c23 c24 c30 c31 c32 c34 c40 c41 c42 c43 cap_a_left_0 cap_a_left_1 cap_a_left_2 cap_a_left_3 cap_a_left_4 cap_a_right_0 cap_a_right_1 cap_a_right_2 cap_a_right_3 cap_a_right_4 cap_b_left_0 cap_b_left_1 cap_b_left_2 cap_b_left_3 cap_b_left_4 cap_b_right_0 cap_b_right_1 cap_b_right_2 cap_b_right_3 cap_b_right_4

-- Saturation forces omission of the other hub color, and disjointness.
#print axioms pair7_saturation

theorem pair7_rigid_cell {r : Nat} (s : Strategy r 7) (i : Fin r)
    (a b x y : Fin 7) (hab : a ≠ b) (hc : Covers s i a b)
    (ha : LocalProper a x y) (hb : LocalProper b x y) :
    s.left i a y ≠ b ∧ s.right i a y ≠ b ∧
    ¬ (s.left i a y = x ∧ s.right i a x = y) := by
  let t := complete7 a b x y
  have ht0 : t 0 = x := rfl
  have ht1 : t 1 = y := rfl
  have hs := complete7_spec a b x y hab ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1
  have hout : ∀ j, t j ≠ a ∧ t j ≠ b := hs.1
  have hinj : ∀ j k, j ≠ k → t j ≠ t k := hs.2
  rcases pair7_saturation s i a b t hc hout hinj with ⟨hl, hr, hcell⟩
  have ne0 : b ≠ t 0 := Ne.symm (hout 0).2
  have ne2 : b ≠ t 2 := Ne.symm (hout 2).2
  have ne3 : b ≠ t 3 := Ne.symm (hout 3).2
  have ne4 : b ≠ t 4 := Ne.symm (hout 4).2
  constructor
  · intro h
    have hg : s.left i a (t 1) = b := by rw [ht1, h]
    simp [hit7, hg, ne0, ne2, ne3, ne4] at hl
  constructor
  · intro h
    have hg : s.right i a (t 1) = b := by rw [ht1, h]
    simp [hit7, hg, ne0, ne2, ne3, ne4] at hr
  · rintro ⟨hL,hR⟩
    rw [ht0,ht1] at hcell
    simp only [hit7, hL, hR, if_true] at hcell
    omega

#print axioms pair7_rigid_cell

theorem pair7_omits {r : Nat} (s : Strategy r 7) (i : Fin r)
    (a b y : Fin 7) (hab : a ≠ b) (hc : Covers s i a b)
    (hl : LegalLeaves s) (hy : y ≠ a) :
    s.left i a y ≠ b ∧ s.right i a y ≠ b := by
  by_cases hyb : y = b
  · subst y
    exact ⟨(hl.1 i a b hab).2, (hl.2 i a b hab).2⟩
  · let x := fresh7 [a,b,y]
    have hx := fresh7_spec a b y hab hy hyb
    have h := pair7_rigid_cell s i a b x y hab hc ⟨hx.1,hy,hx.2.2⟩ ⟨hx.2.1,hyb,hx.2.2⟩
    exact ⟨h.1,h.2.1⟩

#print axioms pair7_omits

noncomputable def edgeFlag7 {r : Nat} (s : Strategy r 7) (i : Fin r) (a b : Fin 7) : Nat := by
  classical
  exact if a ≠ b ∧ Covers s i a b then 1 else 0

theorem edgeFlag7_le {r : Nat} (s : Strategy r 7) (i : Fin r) (a b : Fin 7) : edgeFlag7 s i a b ≤ 1 := by
  classical
  unfold edgeFlag7
  split <;> omega

#print axioms edgeFlag7_le

theorem edgeFlag7_zero {r : Nat} (s : Strategy r 7) (i : Fin r) (a b : Fin 7)
    (hn : ¬ (a ≠ b ∧ Covers s i a b)) : edgeFlag7 s i a b = 0 := by
  classical
  simp [edgeFlag7, hn]

#print axioms edgeFlag7_zero

theorem edgeFlag7_one {r : Nat} (s : Strategy r 7) (i : Fin r) (a b : Fin 7)
    (hab : a ≠ b) (hc : Covers s i a b) : edgeFlag7 s i a b = 1 := by
  classical
  simp [edgeFlag7, hab, hc]

#print axioms edgeFlag7_one

theorem covers7_symm {r : Nat} (s : Strategy r 7) (i : Fin r) (a b : Fin 7)
    (hc : Covers s i a b) : Covers s i b a := by
  intro x y hb ha
  rcases hc x y ha hb with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

#print axioms covers7_symm

theorem edgeFlag7_symm {r : Nat} (s : Strategy r 7) (i : Fin r) (a b : Fin 7) :
    edgeFlag7 s i a b = edgeFlag7 s i b a := by
  classical
  by_cases h : a ≠ b ∧ Covers s i a b
  · rw [edgeFlag7_one s i a b h.1 h.2, edgeFlag7_one s i b a (Ne.symm h.1) (covers7_symm s i a b h.2)]
  · have hh : ¬ (b ≠ a ∧ Covers s i b a) := fun k => h ⟨Ne.symm k.1,covers7_symm s i b a k.2⟩
    rw [edgeFlag7_zero s i a b h, edgeFlag7_zero s i b a hh]

#print axioms edgeFlag7_symm

theorem oneHit7 (a : Fin 7) : hit7 a 0 + hit7 a 1 + hit7 a 2 + hit7 a 3 + hit7 a 4 + hit7 a 5 + hit7 a 6 = 1 := by
  have h : ∀ x : Fin 7, hit7 x 0 + hit7 x 1 + hit7 x 2 + hit7 x 3 + hit7 x 4 + hit7 x 5 + hit7 x 6 = 1 := by decide
  exact h a

#print axioms oneHit7

theorem fourZero_cell (f : Fin 7 → Nat) (hf : ∀ b, f b ≤ 1)
    (a x y z : Fin 7) (ha : f a = 0) (hx : f x = 0) (hy : f y = 0) (hz : f z = 0)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (b : Fin 7) : f b + hit7 a b + hit7 x b + hit7 y b + hit7 z b ≤ 1 := by
  by_cases h1 : b = a
  · subst b
    simp [hit7, ha, Ne.symm hax, Ne.symm hay, Ne.symm haz]
  · by_cases h2 : b = x
    · subst b
      simp [hit7, hx, hax, Ne.symm hxy, Ne.symm hxz]
    · by_cases h3 : b = y
      · subst b
        simp [hit7, hy, hay, hxy, Ne.symm hyz]
      · by_cases h4 : b = z
        · subst b
          simp [hit7, hz, haz, hxz, hyz]
        · simpa [hit7, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] using hf b

#print axioms fourZero_cell

private theorem four_zero_nat
    (v0 v1 v2 v3 v4 v5 v6 a0 a1 a2 a3 a4 a5 a6 x0 x1 x2 x3 x4 x5 x6 y0 y1 y2 y3 y4 y5 y6 z0 z1 z2 z3 z4 z5 z6 : Nat)
    (h0 : (v0 + a0 + x0 + y0 + z0) ≤ 1)
    (h1 : (v1 + a1 + x1 + y1 + z1) ≤ 1)
    (h2 : (v2 + a2 + x2 + y2 + z2) ≤ 1)
    (h3 : (v3 + a3 + x3 + y3 + z3) ≤ 1)
    (h4 : (v4 + a4 + x4 + y4 + z4) ≤ 1)
    (h5 : (v5 + a5 + x5 + y5 + z5) ≤ 1)
    (h6 : (v6 + a6 + x6 + y6 + z6) ≤ 1)
    (hA : (a0 + a1 + a2 + a3 + a4 + a5 + a6) = 1)
    (hX : (x0 + x1 + x2 + x3 + x4 + x5 + x6) = 1)
    (hY : (y0 + y1 + y2 + y3 + y4 + y5 + y6) = 1)
    (hZ : (z0 + z1 + z2 + z3 + z4 + z5 + z6) = 1)
    : (v0 + v1 + v2 + v3 + v4 + v5 + v6) ≤ 3 := by
  have h : (v0 + a0 + x0 + y0 + z0) + (v1 + a1 + x1 + y1 + z1) + (v2 + a2 + x2 + y2 + z2) + (v3 + a3 + x3 + y3 + z3) + (v4 + a4 + x4 + y4 + z4) + (v5 + a5 + x5 + y5 + z5) + (v6 + a6 + x6 + y6 + z6) ≤ 7 := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h0 h1) h2) h3) h4) h5) h6)
  have hh : (v0 + v1 + v2 + v3 + v4 + v5 + v6) + (a0 + a1 + a2 + a3 + a4 + a5 + a6) + (x0 + x1 + x2 + x3 + x4 + x5 + x6) + (y0 + y1 + y2 + y3 + y4 + y5 + y6) + (z0 + z1 + z2 + z3 + z4 + z5 + z6) ≤ 7 := by
    calc
      (v0 + v1 + v2 + v3 + v4 + v5 + v6) + (a0 + a1 + a2 + a3 + a4 + a5 + a6) + (x0 + x1 + x2 + x3 + x4 + x5 + x6) + (y0 + y1 + y2 + y3 + y4 + y5 + y6) + (z0 + z1 + z2 + z3 + z4 + z5 + z6) = (v0 + a0 + x0 + y0 + z0) + (v1 + a1 + x1 + y1 + z1) + (v2 + a2 + x2 + y2 + z2) + (v3 + a3 + x3 + y3 + z3) + (v4 + a4 + x4 + y4 + z4) + (v5 + a5 + x5 + y5 + z5) + (v6 + a6 + x6 + y6 + z6) := by first | ac_rfl | simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ 7 := h
  exact four_zero_arith (v0 + v1 + v2 + v3 + v4 + v5 + v6) (a0 + a1 + a2 + a3 + a4 + a5 + a6) (x0 + x1 + x2 + x3 + x4 + x5 + x6) (y0 + y1 + y2 + y3 + y4 + y5 + y6) (z0 + z1 + z2 + z3 + z4 + z5 + z6) hh hA hX hY hZ

theorem fourZero_sum (f : Fin 7 → Nat) (hf : ∀ b, f b ≤ 1)
    (a x y z : Fin 7) (ha : f a = 0) (hx : f x = 0) (hy : f y = 0) (hz : f z = 0)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 ≤ 3 := by
  have h0 := fourZero_cell f hf a x y z ha hx hy hz hax hay haz hxy hxz hyz 0
  have h1 := fourZero_cell f hf a x y z ha hx hy hz hax hay haz hxy hxz hyz 1
  have h2 := fourZero_cell f hf a x y z ha hx hy hz hax hay haz hxy hxz hyz 2
  have h3 := fourZero_cell f hf a x y z ha hx hy hz hax hay haz hxy hxz hyz 3
  have h4 := fourZero_cell f hf a x y z ha hx hy hz hax hay haz hxy hxz hyz 4
  have h5 := fourZero_cell f hf a x y z ha hx hy hz hax hay haz hxy hxz hyz 5
  have h6 := fourZero_cell f hf a x y z ha hx hy hz hax hay haz hxy hxz hyz 6
  have hA := oneHit7 a
  have hX := oneHit7 x
  have hY := oneHit7 y
  have hZ := oneHit7 z
  exact four_zero_nat (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (hit7 a 0) (hit7 a 1) (hit7 a 2) (hit7 a 3) (hit7 a 4) (hit7 a 5) (hit7 a 6) (hit7 x 0) (hit7 x 1) (hit7 x 2) (hit7 x 3) (hit7 x 4) (hit7 x 5) (hit7 x 6) (hit7 y 0) (hit7 y 1) (hit7 y 2) (hit7 y 3) (hit7 y 4) (hit7 y 5) (hit7 y 6) (hit7 z 0) (hit7 z 1) (hit7 z 2) (hit7 z 3) (hit7 z 4) (hit7 z 5) (hit7 z 6)
    h0 h1 h2 h3 h4 h5 h6 hA hX hY hZ

#print axioms fourZero_sum

noncomputable def degree7 {r : Nat} (s : Strategy r 7) (i : Fin r) (a : Fin 7) : Nat :=
  edgeFlag7 s i a 0 + edgeFlag7 s i a 1 + edgeFlag7 s i a 2 + edgeFlag7 s i a 3 + edgeFlag7 s i a 4 + edgeFlag7 s i a 5 + edgeFlag7 s i a 6

-- Equivalent contrapositive of the two-remaining-colors argument:
-- a neighbor forces three distinct non-neighbor output colors outside a.
theorem degree7_bound {r : Nat} (s : Strategy r 7) (i : Fin r) (a : Fin 7)
    (hl : LegalLeaves s) : degree7 s i a ≤ 3 := by
  classical
  let f := edgeFlag7 s i a
  have hf : ∀ c, f c ≤ 1 := edgeFlag7_le s i a
  have ha : f a = 0 := edgeFlag7_zero s i a a (fun h => h.1 rfl)
  by_cases h : ∃ b : Fin 7, a ≠ b ∧ Covers s i a b
  · rcases h with ⟨b,hab,hcov⟩
    let x := s.left i a b
    have hxa : x ≠ a := (hl.1 i a b hab).1
    have hxb : x ≠ b := (hl.1 i a b hab).2
    let y := s.left i a x
    have hya : y ≠ a := (hl.1 i a x (Ne.symm hxa)).1
    have hyx : y ≠ x := (hl.1 i a x (Ne.symm hxa)).2
    have hyb : y ≠ b := (pair7_omits s i a b x hab hcov hl hxa).1
    let z := s.right i a y
    have hza : z ≠ a := (hl.2 i a y (Ne.symm hya)).1
    have hzy : z ≠ y := (hl.2 i a y (Ne.symm hya)).2
    have hzx : z ≠ x := by
      intro he
      have hr := pair7_rigid_cell s i a b y x hab hcov ⟨hya,hxa,hyx⟩ ⟨hyb,hxb,hyx⟩
      exact hr.2.2 ⟨rfl,he⟩
    have hx : f x = 0 := edgeFlag7_zero s i a x (fun k => (pair7_omits s i a x b k.1 k.2 hl (Ne.symm hab)).1 rfl)
    have hy : f y = 0 := edgeFlag7_zero s i a y (fun k => (pair7_omits s i a y x k.1 k.2 hl hxa).1 rfl)
    have hz : f z = 0 := edgeFlag7_zero s i a z (fun k => (pair7_omits s i a z y k.1 k.2 hl hya).2 rfl)
    exact fourZero_sum f hf a x y z ha hx hy hz (Ne.symm hxa) (Ne.symm hya) (Ne.symm hza) (Ne.symm hyx) (Ne.symm hzx) (Ne.symm hzy)
  · have hz : ∀ b : Fin 7, edgeFlag7 s i a b = 0 := fun b => edgeFlag7_zero s i a b (fun k => h ⟨b,k⟩)
    simp [degree7, hz]

#print axioms degree7_bound

noncomputable def edges7 {r : Nat} (s : Strategy r 7) (i : Fin r) : Nat :=
  edgeFlag7 s i 0 1 + edgeFlag7 s i 0 2 + edgeFlag7 s i 0 3 + edgeFlag7 s i 0 4 + edgeFlag7 s i 0 5 + edgeFlag7 s i 0 6 + edgeFlag7 s i 1 2 + edgeFlag7 s i 1 3 + edgeFlag7 s i 1 4 + edgeFlag7 s i 1 5 + edgeFlag7 s i 1 6 + edgeFlag7 s i 2 3 + edgeFlag7 s i 2 4 + edgeFlag7 s i 2 5 + edgeFlag7 s i 2 6 + edgeFlag7 s i 3 4 + edgeFlag7 s i 3 5 + edgeFlag7 s i 3 6 + edgeFlag7 s i 4 5 + edgeFlag7 s i 4 6 + edgeFlag7 s i 5 6

private theorem edges_nat
    (e01 e02 e03 e04 e05 e06 e12 e13 e14 e15 e16 e23 e24 e25 e26 e34 e35 e36 e45 e46 e56 : Nat)
    (dd0 : (e01 + e02 + e03 + e04 + e05 + e06) ≤ 3)
    (dd1 : (e01 + e12 + e13 + e14 + e15 + e16) ≤ 3)
    (dd2 : (e02 + e12 + e23 + e24 + e25 + e26) ≤ 3)
    (dd3 : (e03 + e13 + e23 + e34 + e35 + e36) ≤ 3)
    (dd4 : (e04 + e14 + e24 + e34 + e45 + e46) ≤ 3)
    (dd5 : (e05 + e15 + e25 + e35 + e45 + e56) ≤ 3)
    (dd6 : (e06 + e16 + e26 + e36 + e46 + e56) ≤ 3)
    : (e01 + e02 + e03 + e04 + e05 + e06 + e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56) ≤ 10 := by
  have h : (e01 + e02 + e03 + e04 + e05 + e06) + (e01 + e12 + e13 + e14 + e15 + e16) + (e02 + e12 + e23 + e24 + e25 + e26) + (e03 + e13 + e23 + e34 + e35 + e36) + (e04 + e14 + e24 + e34 + e45 + e46) + (e05 + e15 + e25 + e35 + e45 + e56) + (e06 + e16 + e26 + e36 + e46 + e56) ≤ 21 := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add dd0 dd1) dd2) dd3) dd4) dd5) dd6)
  have hh : (e01 + e02 + e03 + e04 + e05 + e06 + e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56) + (e01 + e02 + e03 + e04 + e05 + e06 + e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56) ≤ 21 := by
    calc
      (e01 + e02 + e03 + e04 + e05 + e06 + e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56) + (e01 + e02 + e03 + e04 + e05 + e06 + e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56) = (e01 + e02 + e03 + e04 + e05 + e06) + (e01 + e12 + e13 + e14 + e15 + e16) + (e02 + e12 + e23 + e24 + e25 + e26) + (e03 + e13 + e23 + e34 + e35 + e36) + (e04 + e14 + e24 + e34 + e45 + e46) + (e05 + e15 + e25 + e35 + e45 + e56) + (e06 + e16 + e26 + e36 + e46 + e56) := by first | ac_rfl | simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤ 21 := h
  exact edges_arith (e01 + e02 + e03 + e04 + e05 + e06 + e12 + e13 + e14 + e15 + e16 + e23 + e24 + e25 + e26 + e34 + e35 + e36 + e45 + e46 + e56) hh

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem edges7_bound {r : Nat} (s : Strategy r 7) (i : Fin r) (hl : LegalLeaves s) : edges7 s i ≤ 10 := by
  have d0 := degree7_bound s i 0 hl
  unfold degree7 at d0
  have z0 := edgeFlag7_zero s i 0 0 (fun h => h.1 rfl)
  have d1 := degree7_bound s i 1 hl
  unfold degree7 at d1
  have z1 := edgeFlag7_zero s i 1 1 (fun h => h.1 rfl)
  have d2 := degree7_bound s i 2 hl
  unfold degree7 at d2
  have z2 := edgeFlag7_zero s i 2 2 (fun h => h.1 rfl)
  have d3 := degree7_bound s i 3 hl
  unfold degree7 at d3
  have z3 := edgeFlag7_zero s i 3 3 (fun h => h.1 rfl)
  have d4 := degree7_bound s i 4 hl
  unfold degree7 at d4
  have z4 := edgeFlag7_zero s i 4 4 (fun h => h.1 rfl)
  have d5 := degree7_bound s i 5 hl
  unfold degree7 at d5
  have z5 := edgeFlag7_zero s i 5 5 (fun h => h.1 rfl)
  have d6 := degree7_bound s i 6 hl
  unfold degree7 at d6
  have z6 := edgeFlag7_zero s i 6 6 (fun h => h.1 rfl)
  have sym01 := edgeFlag7_symm s i 0 1
  have sym02 := edgeFlag7_symm s i 0 2
  have sym03 := edgeFlag7_symm s i 0 3
  have sym04 := edgeFlag7_symm s i 0 4
  have sym05 := edgeFlag7_symm s i 0 5
  have sym06 := edgeFlag7_symm s i 0 6
  have sym12 := edgeFlag7_symm s i 1 2
  have sym13 := edgeFlag7_symm s i 1 3
  have sym14 := edgeFlag7_symm s i 1 4
  have sym15 := edgeFlag7_symm s i 1 5
  have sym16 := edgeFlag7_symm s i 1 6
  have sym23 := edgeFlag7_symm s i 2 3
  have sym24 := edgeFlag7_symm s i 2 4
  have sym25 := edgeFlag7_symm s i 2 5
  have sym26 := edgeFlag7_symm s i 2 6
  have sym34 := edgeFlag7_symm s i 3 4
  have sym35 := edgeFlag7_symm s i 3 5
  have sym36 := edgeFlag7_symm s i 3 6
  have sym45 := edgeFlag7_symm s i 4 5
  have sym46 := edgeFlag7_symm s i 4 6
  have sym56 := edgeFlag7_symm s i 5 6
  have dd0 : (edgeFlag7 s i 0 1 + edgeFlag7 s i 0 2 + edgeFlag7 s i 0 3 + edgeFlag7 s i 0 4 + edgeFlag7 s i 0 5 + edgeFlag7 s i 0 6) ≤ 3 := by
    simpa only [z0, Nat.zero_add, Nat.add_zero] using d0
  have dd1 : (edgeFlag7 s i 0 1 + edgeFlag7 s i 1 2 + edgeFlag7 s i 1 3 + edgeFlag7 s i 1 4 + edgeFlag7 s i 1 5 + edgeFlag7 s i 1 6) ≤ 3 := by
    simpa only [z1, Nat.zero_add, Nat.add_zero, ← sym01] using d1
  have dd2 : (edgeFlag7 s i 0 2 + edgeFlag7 s i 1 2 + edgeFlag7 s i 2 3 + edgeFlag7 s i 2 4 + edgeFlag7 s i 2 5 + edgeFlag7 s i 2 6) ≤ 3 := by
    simpa only [z2, Nat.zero_add, Nat.add_zero, ← sym02, ← sym12] using d2
  have dd3 : (edgeFlag7 s i 0 3 + edgeFlag7 s i 1 3 + edgeFlag7 s i 2 3 + edgeFlag7 s i 3 4 + edgeFlag7 s i 3 5 + edgeFlag7 s i 3 6) ≤ 3 := by
    simpa only [z3, Nat.zero_add, Nat.add_zero, ← sym03, ← sym13, ← sym23] using d3
  have dd4 : (edgeFlag7 s i 0 4 + edgeFlag7 s i 1 4 + edgeFlag7 s i 2 4 + edgeFlag7 s i 3 4 + edgeFlag7 s i 4 5 + edgeFlag7 s i 4 6) ≤ 3 := by
    simpa only [z4, Nat.zero_add, Nat.add_zero, ← sym04, ← sym14, ← sym24, ← sym34] using d4
  have dd5 : (edgeFlag7 s i 0 5 + edgeFlag7 s i 1 5 + edgeFlag7 s i 2 5 + edgeFlag7 s i 3 5 + edgeFlag7 s i 4 5 + edgeFlag7 s i 5 6) ≤ 3 := by
    simpa only [z5, Nat.zero_add, Nat.add_zero, ← sym05, ← sym15, ← sym25, ← sym35, ← sym45] using d5
  have dd6 : (edgeFlag7 s i 0 6 + edgeFlag7 s i 1 6 + edgeFlag7 s i 2 6 + edgeFlag7 s i 3 6 + edgeFlag7 s i 4 6 + edgeFlag7 s i 5 6) ≤ 3 := by
    simpa only [z6, Nat.zero_add, Nat.add_zero, ← sym06, ← sym16, ← sym26, ← sym36, ← sym46, ← sym56] using d6
  unfold edges7
  exact edges_nat (edgeFlag7 s i 0 1) (edgeFlag7 s i 0 2) (edgeFlag7 s i 0 3) (edgeFlag7 s i 0 4) (edgeFlag7 s i 0 5) (edgeFlag7 s i 0 6) (edgeFlag7 s i 1 2) (edgeFlag7 s i 1 3) (edgeFlag7 s i 1 4) (edgeFlag7 s i 1 5) (edgeFlag7 s i 1 6) (edgeFlag7 s i 2 3) (edgeFlag7 s i 2 4) (edgeFlag7 s i 2 5) (edgeFlag7 s i 2 6) (edgeFlag7 s i 3 4) (edgeFlag7 s i 3 5) (edgeFlag7 s i 3 6) (edgeFlag7 s i 4 5) (edgeFlag7 s i 4 6) (edgeFlag7 s i 5 6)
    dd0 dd1 dd2 dd3 dd4 dd5 dd6

-- Every unordered hub pair must occur in one of the two petals.
#print axioms edges7_bound

theorem two_petals7_pair {s : Strategy 2 7} (hc : PairCover s) (a b : Fin 7)
    (hab : a ≠ b) : 1 ≤ edgeFlag7 s 0 a b + edgeFlag7 s 1 a b := by
  rcases hc a b hab with ⟨i, hi⟩
  have h : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases h i with h0 | h1
  · subst i
    rw [edgeFlag7_one s 0 a b hab hi]
    omega
  · subst i
    rw [edgeFlag7_one s 1 a b hab hi]
    omega

#print axioms two_petals7_pair

private theorem two_petals_nat
    (e001 e002 e003 e004 e005 e006 e012 e013 e014 e015 e016 e023 e024 e025 e026 e034 e035 e036 e045 e046 e056 e101 e102 e103 e104 e105 e106 e112 e113 e114 e115 e116 e123 e124 e125 e126 e134 e135 e136 e145 e146 e156 : Nat)
    (b0 : (e001 + e002 + e003 + e004 + e005 + e006 + e012 + e013 + e014 + e015 + e016 + e023 + e024 + e025 + e026 + e034 + e035 + e036 + e045 + e046 + e056) ≤ 10)
    (b1 : (e101 + e102 + e103 + e104 + e105 + e106 + e112 + e113 + e114 + e115 + e116 + e123 + e124 + e125 + e126 + e134 + e135 + e136 + e145 + e146 + e156) ≤ 10)
    (p01 : 1 ≤ (e001 + e101))
    (p02 : 1 ≤ (e002 + e102))
    (p03 : 1 ≤ (e003 + e103))
    (p04 : 1 ≤ (e004 + e104))
    (p05 : 1 ≤ (e005 + e105))
    (p06 : 1 ≤ (e006 + e106))
    (p12 : 1 ≤ (e012 + e112))
    (p13 : 1 ≤ (e013 + e113))
    (p14 : 1 ≤ (e014 + e114))
    (p15 : 1 ≤ (e015 + e115))
    (p16 : 1 ≤ (e016 + e116))
    (p23 : 1 ≤ (e023 + e123))
    (p24 : 1 ≤ (e024 + e124))
    (p25 : 1 ≤ (e025 + e125))
    (p26 : 1 ≤ (e026 + e126))
    (p34 : 1 ≤ (e034 + e134))
    (p35 : 1 ≤ (e035 + e135))
    (p36 : 1 ≤ (e036 + e136))
    (p45 : 1 ≤ (e045 + e145))
    (p46 : 1 ≤ (e046 + e146))
    (p56 : 1 ≤ (e056 + e156))
    : False := by
  have h : 21 ≤ (e001 + e101) + (e002 + e102) + (e003 + e103) + (e004 + e104) + (e005 + e105) + (e006 + e106) + (e012 + e112) + (e013 + e113) + (e014 + e114) + (e015 + e115) + (e016 + e116) + (e023 + e123) + (e024 + e124) + (e025 + e125) + (e026 + e126) + (e034 + e134) + (e035 + e135) + (e036 + e136) + (e045 + e145) + (e046 + e146) + (e056 + e156) := by
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add p01 p02) p03) p04) p05) p06) p12) p13) p14) p15) p16) p23) p24) p25) p26) p34) p35) p36) p45) p46) p56)
  have hh : 21 ≤ (e001 + e002 + e003 + e004 + e005 + e006 + e012 + e013 + e014 + e015 + e016 + e023 + e024 + e025 + e026 + e034 + e035 + e036 + e045 + e046 + e056) + (e101 + e102 + e103 + e104 + e105 + e106 + e112 + e113 + e114 + e115 + e116 + e123 + e124 + e125 + e126 + e134 + e135 + e136 + e145 + e146 + e156) := by
    calc
      21 ≤ (e001 + e101) + (e002 + e102) + (e003 + e103) + (e004 + e104) + (e005 + e105) + (e006 + e106) + (e012 + e112) + (e013 + e113) + (e014 + e114) + (e015 + e115) + (e016 + e116) + (e023 + e123) + (e024 + e124) + (e025 + e125) + (e026 + e126) + (e034 + e134) + (e035 + e135) + (e036 + e136) + (e045 + e145) + (e046 + e146) + (e056 + e156) := h
      _ = (e001 + e002 + e003 + e004 + e005 + e006 + e012 + e013 + e014 + e015 + e016 + e023 + e024 + e025 + e026 + e034 + e035 + e036 + e045 + e046 + e056) + (e101 + e102 + e103 + e104 + e105 + e106 + e112 + e113 + e114 + e115 + e116 + e123 + e124 + e125 + e126 + e134 + e135 + e136 + e145 + e146 + e156) := by first | ac_rfl | simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  exact two_petals_arith (e001 + e002 + e003 + e004 + e005 + e006 + e012 + e013 + e014 + e015 + e016 + e023 + e024 + e025 + e026 + e034 + e035 + e036 + e045 + e046 + e056) (e101 + e102 + e103 + e104 + e105 + e106 + e112 + e113 + e114 + e115 + e116 + e123 + e124 + e125 + e126 + e134 + e135 + e136 + e145 + e146 + e156) b0 b1 hh

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem no_winning_hourglass_seven : ¬ ∃ s : Strategy 2 7, Winning s := by
  intro hw
  rcases (winning_iff_legal_winning (r := 2) (q := 7) (by decide)).1 hw with ⟨s,hl,hs⟩
  have hc := pairCover_of_winning s hs
  have b0 := edges7_bound s 0 hl
  have b1 := edges7_bound s 1 hl
  have p01 := two_petals7_pair hc 0 1 (by decide)
  have p02 := two_petals7_pair hc 0 2 (by decide)
  have p03 := two_petals7_pair hc 0 3 (by decide)
  have p04 := two_petals7_pair hc 0 4 (by decide)
  have p05 := two_petals7_pair hc 0 5 (by decide)
  have p06 := two_petals7_pair hc 0 6 (by decide)
  have p12 := two_petals7_pair hc 1 2 (by decide)
  have p13 := two_petals7_pair hc 1 3 (by decide)
  have p14 := two_petals7_pair hc 1 4 (by decide)
  have p15 := two_petals7_pair hc 1 5 (by decide)
  have p16 := two_petals7_pair hc 1 6 (by decide)
  have p23 := two_petals7_pair hc 2 3 (by decide)
  have p24 := two_petals7_pair hc 2 4 (by decide)
  have p25 := two_petals7_pair hc 2 5 (by decide)
  have p26 := two_petals7_pair hc 2 6 (by decide)
  have p34 := two_petals7_pair hc 3 4 (by decide)
  have p35 := two_petals7_pair hc 3 5 (by decide)
  have p36 := two_petals7_pair hc 3 6 (by decide)
  have p45 := two_petals7_pair hc 4 5 (by decide)
  have p46 := two_petals7_pair hc 4 6 (by decide)
  have p56 := two_petals7_pair hc 5 6 (by decide)
  unfold edges7 at b0 b1
  exact two_petals_nat (edgeFlag7 s 0 0 1) (edgeFlag7 s 0 0 2) (edgeFlag7 s 0 0 3) (edgeFlag7 s 0 0 4) (edgeFlag7 s 0 0 5) (edgeFlag7 s 0 0 6) (edgeFlag7 s 0 1 2) (edgeFlag7 s 0 1 3) (edgeFlag7 s 0 1 4) (edgeFlag7 s 0 1 5) (edgeFlag7 s 0 1 6) (edgeFlag7 s 0 2 3) (edgeFlag7 s 0 2 4) (edgeFlag7 s 0 2 5) (edgeFlag7 s 0 2 6) (edgeFlag7 s 0 3 4) (edgeFlag7 s 0 3 5) (edgeFlag7 s 0 3 6) (edgeFlag7 s 0 4 5) (edgeFlag7 s 0 4 6) (edgeFlag7 s 0 5 6) (edgeFlag7 s 1 0 1) (edgeFlag7 s 1 0 2) (edgeFlag7 s 1 0 3) (edgeFlag7 s 1 0 4) (edgeFlag7 s 1 0 5) (edgeFlag7 s 1 0 6) (edgeFlag7 s 1 1 2) (edgeFlag7 s 1 1 3) (edgeFlag7 s 1 1 4) (edgeFlag7 s 1 1 5) (edgeFlag7 s 1 1 6) (edgeFlag7 s 1 2 3) (edgeFlag7 s 1 2 4) (edgeFlag7 s 1 2 5) (edgeFlag7 s 1 2 6) (edgeFlag7 s 1 3 4) (edgeFlag7 s 1 3 5) (edgeFlag7 s 1 3 6) (edgeFlag7 s 1 4 5) (edgeFlag7 s 1 4 6) (edgeFlag7 s 1 5 6)
    b0 b1 p01 p02 p03 p04 p05 p06 p12 p13 p14 p15 p16 p23 p24 p25 p26 p34 p35 p36 p45 p46 p56

#print axioms no_winning_hourglass_seven

theorem no_winning_hourglass_ge_seven (q : Nat) (hq : 7 ≤ q) :
    ¬ ∃ s : Strategy 2 q, Winning s := by
  rintro ⟨s, hs⟩
  exact no_winning_hourglass_seven ⟨restrictStrategy hq (by decide) s,
    restrict_winning hq (by decide) s hs⟩


#print axioms no_winning_hourglass_ge_seven

end No33
