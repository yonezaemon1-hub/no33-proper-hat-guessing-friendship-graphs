import Lean

namespace No33

-- Independent formalization of the normalization argument in No.33 v0.2, §2.
-- No external proof or strategy table is imported.

def legalVal (a b : Nat) : Nat :=
  if a ≠ 0 ∧ b ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 then 1
  else 2

theorem legalVal_spec (a b : Nat) :
    legalVal a b < 3 ∧ legalVal a b ≠ a ∧ legalVal a b ≠ b := by
  unfold legalVal
  split
  · omega
  · split <;> omega

def fallback {q : Nat} (hq : 3 ≤ q) (a b : Fin q) : Fin q :=
  ⟨legalVal a.val b.val, Nat.lt_of_lt_of_le (legalVal_spec a.val b.val).1 hq⟩

theorem fallback_legal {q : Nat} (hq : 3 ≤ q) (a b : Fin q) :
    fallback hq a b ≠ a ∧ fallback hq a b ≠ b := by
  constructor
  · intro e
    exact (legalVal_spec a.val b.val).2.1 (congrArg Fin.val e)
  · intro e
    exact (legalVal_spec a.val b.val).2.2 (congrArg Fin.val e)

def normalizeGuess {q : Nat} (hq : 3 ≤ q) (g a b : Fin q) : Fin q :=
  if g ≠ a ∧ g ≠ b then g else fallback hq a b

theorem normalizeGuess_legal {q : Nat} (hq : 3 ≤ q) (g a b : Fin q) :
    normalizeGuess hq g a b ≠ a ∧ normalizeGuess hq g a b ≠ b := by
  unfold normalizeGuess
  split
  · assumption
  · exact fallback_legal hq a b

theorem normalizeGuess_preserves_correct {q : Nat} (hq : 3 ≤ q)
    (g a b actual : Fin q) (ha : actual ≠ a) (hb : actual ≠ b)
    (hg : g = actual) : normalizeGuess hq g a b = actual := by
  subst g
  simp [normalizeGuess, ha, hb]

-- All possible deterministic local strategies, not just symmetric ones.
structure Coloring (r q : Nat) where
  hub : Fin q
  left : Fin r → Fin q
  right : Fin r → Fin q

def Proper {r q : Nat} (c : Coloring r q) : Prop :=
  ∀ i, c.left i ≠ c.hub ∧ c.right i ≠ c.hub ∧ c.left i ≠ c.right i

structure Strategy (r q : Nat) where
  hub : (Fin r → Fin q) → (Fin r → Fin q) → Fin q
  left : Fin r → Fin q → Fin q → Fin q
  right : Fin r → Fin q → Fin q → Fin q

def Wins {r q : Nat} (s : Strategy r q) (c : Coloring r q) : Prop :=
  s.hub c.left c.right = c.hub ∨
  (∃ i, s.left i c.hub (c.right i) = c.left i) ∨
  (∃ i, s.right i c.hub (c.left i) = c.right i)

def Winning {r q : Nat} (s : Strategy r q) : Prop :=
  ∀ c, Proper c → Wins s c

def LegalLeaves {r q : Nat} (s : Strategy r q) : Prop :=
  (∀ i a b, a ≠ b → s.left i a b ≠ a ∧ s.left i a b ≠ b) ∧
  (∀ i a b, a ≠ b → s.right i a b ≠ a ∧ s.right i a b ≠ b)

def normalize {r q : Nat} (hq : 3 ≤ q) (s : Strategy r q) : Strategy r q where
  hub := s.hub
  left := fun i a b => normalizeGuess hq (s.left i a b) a b
  right := fun i a b => normalizeGuess hq (s.right i a b) a b

theorem normalize_hub_unchanged {r q : Nat} (hq : 3 ≤ q) (s : Strategy r q) :
    (normalize hq s).hub = s.hub := rfl

theorem normalize_legal {r q : Nat} (hq : 3 ≤ q) (s : Strategy r q) :
    LegalLeaves (normalize hq s) := by
  constructor
  · intro i a b _
    exact normalizeGuess_legal hq (s.left i a b) a b
  · intro i a b _
    exact normalizeGuess_legal hq (s.right i a b) a b

theorem normalize_preserves_wins {r q : Nat} (hq : 3 ≤ q)
    (s : Strategy r q) (c : Coloring r q) (hp : Proper c) (hw : Wins s c) :
    Wins (normalize hq s) c := by
  rcases hw with h | h | h
  · exact Or.inl h
  · rcases h with ⟨i, hi⟩
    exact Or.inr (Or.inl ⟨i, normalizeGuess_preserves_correct hq _ _ _ _ (hp i).1 (hp i).2.2 hi⟩)
  · rcases h with ⟨i, hi⟩
    exact Or.inr (Or.inr ⟨i, normalizeGuess_preserves_correct hq _ _ _ _ (hp i).2.1 (Ne.symm (hp i).2.2) hi⟩)

theorem winning_iff_legal_winning {r q : Nat} (hq : 3 ≤ q) :
    (∃ s : Strategy r q, Winning s) ↔
    (∃ s : Strategy r q, LegalLeaves s ∧ Winning s) := by
  constructor
  · intro h
    rcases h with ⟨s, hs⟩
    exact ⟨normalize hq s, normalize_legal hq s,
      fun c hp => normalize_preserves_wins hq s c hp (hs c hp)⟩
  · intro h
    rcases h with ⟨s, _, hs⟩
    exact ⟨s, hs⟩

#print axioms legalVal_spec
#print axioms normalize_hub_unchanged
#print axioms normalize_preserves_wins
#print axioms winning_iff_legal_winning

end No33
