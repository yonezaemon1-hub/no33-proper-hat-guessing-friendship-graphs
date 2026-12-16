import HourglassSeven

namespace No33

-- Exact tables from the frozen public No.33 v0.2 witness.json.
-- Values on difference zero are immaterial on proper local views.
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def lowerDiff {q : Nat} (a y : Fin q) : Nat :=
  (y.val + q - a.val) % q

def lowerGuess {q : Nat} (hq : 0 < q) (a : Fin q) (d : Nat) : Fin q :=
  ⟨(a.val + d) % q, Nat.mod_lt _ hq⟩

def lower5L : Nat → Nat
  | 1 => 2
  | 2 => 4
  | 3 => 4
  | 4 => 3
  | _ => 0

def lower5R : Nat → Nat
  | 1 => 3
  | 2 => 3
  | 3 => 1
  | 4 => 1
  | _ => 0

def lower6A : Nat → Nat
  | 1 => 4
  | 2 => 3
  | 3 => 1
  | 4 => 3
  | 5 => 3
  | _ => 0

def lower6B : Nat → Nat
  | 1 => 4
  | 2 => 5
  | 3 => 4
  | 4 => 5
  | 5 => 1
  | _ => 0

def lower7H : Nat → Nat
  | 1 => 3
  | 2 => 5
  | 3 => 2
  | 4 => 5
  | 5 => 3
  | 6 => 2
  | _ => 0

def lower5 : Strategy 1 5 where
  hub := fun _ _ => 0
  left := fun _ a y => lowerGuess (by decide) a (lower5L (lowerDiff a y))
  right := fun _ a y => lowerGuess (by decide) a (lower5R (lowerDiff a y))

def lower6Rule (i : Fin 2) (a y : Fin 6) : Fin 6 :=
  lowerGuess (by decide) a
    (if i = 0 then lower6A (lowerDiff a y) else lower6B (lowerDiff a y))

def lower6 : Strategy 2 6 where
  hub := fun _ _ => 0
  left := lower6Rule
  right := lower6Rule

def lower7Rule (i : Fin 3) (a y : Fin 7) : Fin 7 :=
  let d := i.val + 1
  let inv := if i = 0 then 1 else if i = 1 then 4 else 5
  lowerGuess (by decide) a (d * lower7H ((inv * lowerDiff a y) % 7))

def lower7 : Strategy 3 7 where
  hub := fun _ _ => 0
  left := lower7Rule
  right := lower7Rule

private theorem palette5_cases : ∀ c : Fin 5, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by decide

theorem lower5_legal : LegalLeaves lower5 := by
  unfold LegalLeaves
  constructor <;> decide

theorem lower5_pairCover : PairCover lower5 := by
  intro a b hab
  rcases palette5_cases a with h | h | h | h | h <;> subst a
  · rcases palette5_cases b with h | h | h | h | h <;> subst b
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette5_cases b with h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette5_cases b with h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette5_cases b with h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette5_cases b with h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim

theorem lower5_winning : ∃ s : Strategy 1 5, Winning s := by
  exact ⟨withHub lower5 (completingHub (by decide) lower5),
    winning_of_pairCover (by decide) lower5 lower5_pairCover⟩

private theorem palette6_cases : ∀ c : Fin 6, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 := by decide

theorem lower6_legal : LegalLeaves lower6 := by
  unfold LegalLeaves
  constructor <;> decide

theorem lower6_pairCover : PairCover lower6 := by
  intro a b hab
  rcases palette6_cases a with h | h | h | h | h | h <;> subst a
  · rcases palette6_cases b with h | h | h | h | h | h <;> subst b
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette6_cases b with h | h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette6_cases b with h | h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
  · rcases palette6_cases b with h | h | h | h | h | h <;> subst b
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette6_cases b with h | h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette6_cases b with h | h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim

theorem lower6_winning : ∃ s : Strategy 2 6, Winning s := by
  exact ⟨withHub lower6 (completingHub (by decide) lower6),
    winning_of_pairCover (by decide) lower6 lower6_pairCover⟩

private theorem palette7_cases : ∀ c : Fin 7, c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by decide

theorem lower7_legal : LegalLeaves lower7 := by
  unfold LegalLeaves
  constructor <;> decide

theorem lower7_pairCover : PairCover lower7 := by
  intro a b hab
  rcases palette7_cases a with h | h | h | h | h | h | h <;> subst a
  · rcases palette7_cases b with h | h | h | h | h | h | h <;> subst b
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette7_cases b with h | h | h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
  · rcases palette7_cases b with h | h | h | h | h | h | h <;> subst b
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
  · rcases palette7_cases b with h | h | h | h | h | h | h <;> subst b
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
  · rcases palette7_cases b with h | h | h | h | h | h | h <;> subst b
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
  · rcases palette7_cases b with h | h | h | h | h | h | h <;> subst b
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
  · rcases palette7_cases b with h | h | h | h | h | h | h <;> subst b
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨2, by unfold Covers LocalProper; decide⟩
    · exact ⟨1, by unfold Covers LocalProper; decide⟩
    · exact ⟨0, by unfold Covers LocalProper; decide⟩
    · exact (hab rfl).elim

theorem lower7_winning : ∃ s : Strategy 3 7, Winning s := by
  exact ⟨withHub lower7 (completingHub (by decide) lower7),
    winning_of_pairCover (by decide) lower7 lower7_pairCover⟩

#print axioms lower5_legal
#print axioms lower5_pairCover
#print axioms lower5_winning
#print axioms lower6_legal
#print axioms lower6_pairCover
#print axioms lower6_winning
#print axioms lower7_legal
#print axioms lower7_pairCover
#print axioms lower7_winning

end No33
