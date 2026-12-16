import LowerBounds

namespace No33

-- No.33 v0.2 Section 7: the known triangle value, using its stated counting proof.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def sumSix (f : Fin 6 → Nat) : Nat :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5

theorem sumSix_mono (f g : Fin 6 → Nat) (h : ∀ i, f i ≤ g i) :
    sumSix f ≤ sumSix g := by
  unfold sumSix
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (h 0) (h 1)) (h 2)) (h 3)) (h 4)) (h 5)

theorem sumSix_add (f g : Fin 6 → Nat) :
    sumSix (fun i => f i + g i) = sumSix f + sumSix g := by
  change (f 0 + g 0) + (f 1 + g 1) + (f 2 + g 2) + (f 3 + g 3) + (f 4 + g 4) + (f 5 + g 5) = (f 0 + f 1 + f 2 + f 3 + f 4 + f 5) + (g 0 + g 1 + g 2 + g 3 + g 4 + g 5)
  omega

theorem sumSix_swap (f : Fin 6 → Fin 6 → Nat) :
    sumSix (fun a => sumSix (fun b => f a b)) =
      sumSix (fun b => sumSix (fun a => f a b)) := by
  change (f 0 0 + f 0 1 + f 0 2 + f 0 3 + f 0 4 + f 0 5) + (f 1 0 + f 1 1 + f 1 2 + f 1 3 + f 1 4 + f 1 5) + (f 2 0 + f 2 1 + f 2 2 + f 2 3 + f 2 4 + f 2 5) + (f 3 0 + f 3 1 + f 3 2 + f 3 3 + f 3 4 + f 3 5) + (f 4 0 + f 4 1 + f 4 2 + f 4 3 + f 4 4 + f 4 5) + (f 5 0 + f 5 1 + f 5 2 + f 5 3 + f 5 4 + f 5 5) = (f 0 0 + f 1 0 + f 2 0 + f 3 0 + f 4 0 + f 5 0) + (f 0 1 + f 1 1 + f 2 1 + f 3 1 + f 4 1 + f 5 1) + (f 0 2 + f 1 2 + f 2 2 + f 3 2 + f 4 2 + f 5 2) + (f 0 3 + f 1 3 + f 2 3 + f 3 3 + f 4 3 + f 5 3) + (f 0 4 + f 1 4 + f 2 4 + f 3 4 + f 4 4 + f 5 4) + (f 0 5 + f 1 5 + f 2 5 + f 3 5 + f 4 5 + f 5 5)
  omega

def cubeSix (f : Fin 6 → Fin 6 → Fin 6 → Nat) : Nat :=
  sumSix (fun a => sumSix (fun x => sumSix (fun y => f a x y)))

theorem cubeSix_mono (f g : Fin 6 → Fin 6 → Fin 6 → Nat)
    (h : ∀ a x y, f a x y ≤ g a x y) : cubeSix f ≤ cubeSix g := by
  unfold cubeSix
  apply sumSix_mono
  intro a
  apply sumSix_mono
  intro x
  exact sumSix_mono _ _ (h a x)

theorem cubeSix_add (f g : Fin 6 → Fin 6 → Fin 6 → Nat) :
    cubeSix (fun a x y => f a x y + g a x y) = cubeSix f + cubeSix g := by
  unfold cubeSix
  simp only [sumSix_add]

theorem cubeSix_swap12 (f : Fin 6 → Fin 6 → Fin 6 → Nat) :
    cubeSix f = cubeSix (fun x a y => f a x y) := by
  exact sumSix_swap (fun a x => sumSix (fun y => f a x y))

theorem cubeSix_swap23 (f : Fin 6 → Fin 6 → Fin 6 → Nat) :
    cubeSix f = cubeSix (fun a y x => f a x y) := by
  unfold cubeSix
  apply congrArg sumSix
  funext a
  exact sumSix_swap (f a)

def triangleFlag (a x y : Fin 6) : Nat :=
  if x ≠ a ∧ y ≠ a ∧ x ≠ y then 1 else 0

def triangleHit (g actual : Fin 6) : Nat := if g = actual then 1 else 0

theorem triangleHit_sum : ∀ g : Fin 6, sumSix (triangleHit g) = 1 := by decide

theorem triangle_coloring_count : cubeSix triangleFlag = 120 := by decide

def triHub (s : Strategy 1 6) (a x y : Fin 6) : Nat :=
  if x ≠ a ∧ y ≠ a ∧ x ≠ y then
    triangleHit (s.hub (fun _ => x) (fun _ => y)) a else 0

def triLeft (s : Strategy 1 6) (a x y : Fin 6) : Nat :=
  if x ≠ a ∧ y ≠ a ∧ x ≠ y then triangleHit (s.left 0 a y) x else 0

def triRight (s : Strategy 1 6) (a x y : Fin 6) : Nat :=
  if x ≠ a ∧ y ≠ a ∧ x ≠ y then triangleHit (s.right 0 a x) y else 0

theorem triangle_view_capacity
    (f : Fin 6 → Fin 6 → Fin 6 → Nat)
    (h : ∀ u v, sumSix (fun w => f u v w) ≤ (if u = v then 0 else 1)) :
    cubeSix f ≤ 30 := by
  calc
    cubeSix f ≤ sumSix (fun u => sumSix (fun v => if u = v then 0 else 1)) := by
      unfold cubeSix
      apply sumSix_mono
      intro u
      exact sumSix_mono _ _ (h u)
    _ = 30 := by decide

theorem triangle_hub_capacity (s : Strategy 1 6) : cubeSix (triHub s) ≤ 30 := by
  rw [cubeSix_swap12 (triHub s), cubeSix_swap23 (fun x a y => triHub s a x y)]
  apply triangle_view_capacity
  intro x y
  by_cases e : x = y
  · subst y
    simp [triHub, sumSix]
  · simp only [e, if_false]
    calc
      sumSix (fun a => triHub s a x y) ≤
          sumSix (triangleHit (s.hub (fun _ => x) (fun _ => y))) := by
        apply sumSix_mono
        intro a
        unfold triHub
        split <;> omega
      _ = 1 := triangleHit_sum _

theorem triangle_left_capacity (s : Strategy 1 6) : cubeSix (triLeft s) ≤ 30 := by
  rw [cubeSix_swap23 (triLeft s)]
  apply triangle_view_capacity
  intro a y
  by_cases e : a = y
  · subst y
    simp [triLeft, sumSix]
  · simp only [e, if_false]
    calc
      sumSix (fun x => triLeft s a x y) ≤ sumSix (triangleHit (s.left 0 a y)) := by
        apply sumSix_mono
        intro x
        unfold triLeft
        split <;> omega
      _ = 1 := triangleHit_sum _

theorem triangle_right_capacity (s : Strategy 1 6) : cubeSix (triRight s) ≤ 30 := by
  apply triangle_view_capacity
  intro a x
  by_cases e : a = x
  · subst x
    simp [triRight, sumSix]
  · simp only [e, if_false]
    calc
      sumSix (fun y => triRight s a x y) ≤ sumSix (triangleHit (s.right 0 a x)) := by
        apply sumSix_mono
        intro y
        unfold triRight
        split <;> omega
      _ = 1 := triangleHit_sum _

theorem triangle_winning_cell (s : Strategy 1 6) (hw : Winning s) (a x y : Fin 6) :
    triangleFlag a x y ≤ triHub s a x y + triLeft s a x y + triRight s a x y := by
  by_cases hp : x ≠ a ∧ y ≠ a ∧ x ≠ y
  · let c : Coloring 1 6 := ⟨a, fun _ => x, fun _ => y⟩
    have hc : Proper c := fun _ => hp
    rcases hw c hc with h | h | h
    · change s.hub (fun _ => x) (fun _ => y) = a at h
      simp [triangleFlag, triHub, triLeft, triRight, triangleHit, hp, h] <;> omega
    · rcases h with ⟨i, hi⟩
      change s.left i a y = x at hi
      have ei : i = 0 := Fin.ext (by have hb := i.isLt; omega)
      subst i
      simp [triangleFlag, triHub, triLeft, triRight, triangleHit, hp, hi] <;> omega
    · rcases h with ⟨i, hi⟩
      change s.right i a x = y at hi
      have ei : i = 0 := Fin.ext (by have hb := i.isLt; omega)
      subst i
      simp [triangleFlag, triHub, triLeft, triRight, triangleHit, hp, hi] <;> omega
  · simp [triangleFlag, hp]

theorem no_winning_triangle_six : ¬ ∃ s : Strategy 1 6, Winning s := by
  rintro ⟨s, hw⟩
  have lo := cubeSix_mono triangleFlag
    (fun a x y => triHub s a x y + triLeft s a x y + triRight s a x y)
    (triangle_winning_cell s hw)
  rw [triangle_coloring_count,
    cubeSix_add (fun a x y => triHub s a x y + triLeft s a x y) (triRight s),
    cubeSix_add (triHub s) (triLeft s)] at lo
  have h := triangle_hub_capacity s
  have l := triangle_left_capacity s
  have r := triangle_right_capacity s
  omega

theorem no_winning_triangle_ge_six (q : Nat) (hq : 6 ≤ q) :
    ¬ ∃ s : Strategy 1 q, Winning s := by
  rintro ⟨s, hw⟩
  exact no_winning_triangle_six ⟨restrictStrategy hq (by decide) s,
    restrict_winning hq (by decide) s hw⟩

-- Section 6: retain the original three petals and ignore all added petals.
def extendSeven (r : Nat) : Strategy r 7 where
  hub := fun _ _ => 0
  left := fun i a y => if h : i.val < 3 then lower7.left ⟨i.val,h⟩ a y else 0
  right := fun i a x => if h : i.val < 3 then lower7.right ⟨i.val,h⟩ a x else 0

theorem lower7_extended_pairCover (r : Nat) (hr : 3 ≤ r) :
    PairCover (extendSeven r) := by
  intro a b hab
  rcases lower7_pairCover a b hab with ⟨i, hi⟩
  let j : Fin r := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩
  refine ⟨j, ?_⟩
  intro x y hx hy
  have h := hi x y hx hy
  simpa [extendSeven, j, i.isLt] using h

theorem lower7_extended (r : Nat) (hr : 3 ≤ r) :
    ∃ s : Strategy r 7, Winning s := by
  exact ⟨withHub (extendSeven r) (completingHub (by decide) (extendSeven r)),
    winning_of_pairCover (by decide) (extendSeven r) (lower7_extended_pairCover r hr)⟩

-- Existence at k and exclusion of every larger palette is exactly the maximum.
def ExactValue (r k : Nat) : Prop :=
  (∃ s : Strategy r k, Winning s) ∧
    ∀ q : Nat, k < q → ¬ ∃ s : Strategy r q, Winning s

theorem friendship_exact_one : ExactValue 1 5 := by
  exact ⟨lower5_winning, fun q h => no_winning_triangle_ge_six q (by omega)⟩

theorem friendship_exact_two : ExactValue 2 6 := by
  exact ⟨lower6_winning, fun q h => no_winning_hourglass_ge_seven q (by omega)⟩

theorem friendship_exact_ge_three (r : Nat) (hr : 3 ≤ r) : ExactValue r 7 := by
  exact ⟨lower7_extended r hr, fun q h => no_winning_ge_eight r q (by omega)⟩

theorem friendship_exact (r : Nat) (hr : 1 ≤ r) :
    ExactValue r (if r = 1 then 5 else if r = 2 then 6 else 7) := by
  by_cases h1 : r = 1
  · subst r
    simpa using friendship_exact_one
  · by_cases h2 : r = 2
    · subst r
      simpa using friendship_exact_two
    · simpa [h1, h2] using friendship_exact_ge_three r (by omega)

#print axioms sumSix_mono
#print axioms sumSix_add
#print axioms sumSix_swap
#print axioms cubeSix_mono
#print axioms cubeSix_add
#print axioms cubeSix_swap12
#print axioms cubeSix_swap23
#print axioms triangleHit_sum
#print axioms triangle_coloring_count
#print axioms triangle_view_capacity
#print axioms triangle_hub_capacity
#print axioms triangle_left_capacity
#print axioms triangle_right_capacity
#print axioms triangle_winning_cell
#print axioms no_winning_triangle_six
#print axioms no_winning_triangle_ge_six
#print axioms lower7_extended_pairCover
#print axioms lower7_extended
#print axioms friendship_exact_one
#print axioms friendship_exact_two
#print axioms friendship_exact_ge_three
#print axioms friendship_exact

end No33
