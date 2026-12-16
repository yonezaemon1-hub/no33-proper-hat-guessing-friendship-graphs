import Normalization

namespace No33

-- No.33 v0.2, Section 2. Arbitrary local rules; no symmetry or legality
-- assumptions on guesses. All vertices make one simultaneous guess.
def LocalProper {q : Nat} (a x y : Fin q) : Prop :=
  x ≠ a ∧ y ≠ a ∧ x ≠ y

def Misses {r q : Nat} (s : Strategy r q) (i : Fin r)
    (a x y : Fin q) : Prop :=
  s.left i a y ≠ x ∧ s.right i a x ≠ y

def Covers {r q : Nat} (s : Strategy r q) (i : Fin r)
    (a b : Fin q) : Prop :=
  ∀ x y : Fin q, LocalProper a x y → LocalProper b x y →
    s.left i a y = x ∨ s.right i a x = y ∨
    s.left i b y = x ∨ s.right i b x = y

def PairCover {r q : Nat} (s : Strategy r q) : Prop :=
  ∀ a b : Fin q, a ≠ b → ∃ i : Fin r, Covers s i a b

def Survives {r q : Nat} (s : Strategy r q) (a : Fin q)
    (l rr : Fin r → Fin q) : Prop :=
  ∀ i, LocalProper a (l i) (rr i) ∧ Misses s i a (l i) (rr i)

-- An uncovered pair has one common local view defeating all four guesses.
theorem uncovered_witness {r q : Nat} (s : Strategy r q) (i : Fin r)
    (a b : Fin q) (hn : ¬ Covers s i a b) :
    ∃ p : Fin q × Fin q,
      LocalProper a p.1 p.2 ∧ LocalProper b p.1 p.2 ∧
      Misses s i a p.1 p.2 ∧ Misses s i b p.1 p.2 := by
  classical
  apply Classical.byContradiction
  intro hnone
  apply hn
  intro x y hpa hpb
  by_cases h1 : s.left i a y = x
  · exact Or.inl h1
  · by_cases h2 : s.right i a x = y
    · exact Or.inr (Or.inl h2)
    · by_cases h3 : s.left i b y = x
      · exact Or.inr (Or.inr (Or.inl h3))
      · by_cases h4 : s.right i b x = y
        · exact Or.inr (Or.inr (Or.inr h4))
        · exact False.elim (hnone ⟨(x,y), hpa, hpb, ⟨h1,h2⟩, ⟨h3,h4⟩⟩)

theorem covers_excludes_common_miss {r q : Nat} (s : Strategy r q)
    (i : Fin r) (a b x y : Fin q) (hc : Covers s i a b)
    (hpa : LocalProper a x y) (hpb : LocalProper b x y)
    (hma : Misses s i a x y) (hmb : Misses s i b x y) : False := by
  rcases hc x y hpa hpb with h | h | h | h
  · exact hma.1 h
  · exact hma.2 h
  · exact hmb.1 h
  · exact hmb.2 h

theorem winning_hub_eq_survivor {r q : Nat} (s : Strategy r q)
    (hw : Winning s) (a : Fin q) (l rr : Fin r → Fin q)
    (hs : Survives s a l rr) : s.hub l rr = a := by
  let c : Coloring r q := ⟨a,l,rr⟩
  have hp : Proper c := fun i => (hs i).1
  rcases hw c hp with h | h | h
  · exact h
  · rcases h with ⟨i, hi⟩
    exact False.elim ((hs i).2.1 hi)
  · rcases h with ⟨i, hi⟩
    exact False.elim ((hs i).2.2 hi)

-- Necessity: the same full outer view cannot force two distinct hub colors.
theorem pairCover_of_winning {r q : Nat} (s : Strategy r q)
    (hw : Winning s) : PairCover s := by
  classical
  intro a b hab
  by_cases h : ∃ i : Fin r, Covers s i a b
  · exact h
  · have hex : ∀ i : Fin r, ∃ p : Fin q × Fin q,
        LocalProper a p.1 p.2 ∧ LocalProper b p.1 p.2 ∧
        Misses s i a p.1 p.2 ∧ Misses s i b p.1 p.2 :=
      fun i => uncovered_witness s i a b (fun hi => h ⟨i,hi⟩)
    let pick : Fin r → Fin q × Fin q := fun i => Classical.choose (hex i)
    have hpick (i : Fin r) :
        LocalProper a (pick i).1 (pick i).2 ∧
        LocalProper b (pick i).1 (pick i).2 ∧
        Misses s i a (pick i).1 (pick i).2 ∧
        Misses s i b (pick i).1 (pick i).2 := Classical.choose_spec (hex i)
    let l : Fin r → Fin q := fun i => (pick i).1
    let rr : Fin r → Fin q := fun i => (pick i).2
    have ha : Survives s a l rr := fun i => ⟨(hpick i).1,(hpick i).2.2.1⟩
    have hb : Survives s b l rr := fun i => ⟨(hpick i).2.1,(hpick i).2.2.2⟩
    have ea := winning_hub_eq_survivor s hw a l rr ha
    have eb := winning_hub_eq_survivor s hw b l rr hb
    exact False.elim (hab (ea.symm.trans eb))

theorem survives_unique {r q : Nat} (s : Strategy r q)
    (hc : PairCover s) (a b : Fin q) (l rr : Fin r → Fin q)
    (ha : Survives s a l rr) (hb : Survives s b l rr) : a = b := by
  classical
  by_cases h : a = b
  · exact h
  · rcases hc a b h with ⟨i,hi⟩
    exact False.elim (covers_excludes_common_miss s i a b (l i) (rr i)
      hi (ha i).1 (hb i).1 (ha i).2 (hb i).2)

abbrev HubRule (r q : Nat) := (Fin r → Fin q) → (Fin r → Fin q) → Fin q

def withHub {r q : Nat} (s : Strategy r q) (h : HubRule r q) : Strategy r q where
  hub := h
  left := s.left
  right := s.right

-- Logical construction. It need not be an efficient executable search.
noncomputable def completingHub {r q : Nat} (hq : 0 < q)
    (s : Strategy r q) (l rr : Fin r → Fin q) : Fin q := by
  classical
  exact if h : ∃ a : Fin q, Survives s a l rr then Classical.choose h else ⟨0,hq⟩

theorem completingHub_correct {r q : Nat} (hq : 0 < q) (s : Strategy r q)
    (hc : PairCover s) (a : Fin q) (l rr : Fin r → Fin q)
    (ha : Survives s a l rr) : completingHub hq s l rr = a := by
  classical
  unfold completingHub
  split
  · rename_i h
    exact survives_unique s hc (Classical.choose h) a l rr (Classical.choose_spec h) ha
  · rename_i h
    exact False.elim (h ⟨a,ha⟩)

-- Sufficiency: retaining the leaf rules and completing only the hub wins.
theorem winning_of_pairCover {r q : Nat} (hq : 0 < q)
    (s : Strategy r q) (hc : PairCover s) :
    Winning (withHub s (completingHub hq s)) := by
  classical
  intro c hp
  by_cases hl : ∃ i, s.left i c.hub (c.right i) = c.left i
  · exact Or.inr (Or.inl hl)
  · by_cases hr : ∃ i, s.right i c.hub (c.left i) = c.right i
    · exact Or.inr (Or.inr hr)
    · have hs : Survives s c.hub c.left c.right := by
        intro i
        exact ⟨hp i, ⟨fun h => hl ⟨i,h⟩,fun h => hr ⟨i,h⟩⟩⟩
      exact Or.inl (completingHub_correct hq s hc c.hub c.left c.right hs)

-- Exact No.33 Lemma 1, stated for arbitrary fixed leaf rules and q > 0.
theorem pairCover_iff_exists_winning_hub {r q : Nat} (hq : 0 < q)
    (s : Strategy r q) :
    PairCover s ↔ ∃ h : HubRule r q, Winning (withHub s h) := by
  constructor
  · intro hc
    exact ⟨completingHub hq s, winning_of_pairCover hq s hc⟩
  · rintro ⟨h,hw⟩
    exact pairCover_of_winning (withHub s h) hw

#print axioms uncovered_witness
#print axioms covers_excludes_common_miss
#print axioms winning_hub_eq_survivor
#print axioms pairCover_of_winning
#print axioms survives_unique
#print axioms completingHub_correct
#print axioms winning_of_pairCover
#print axioms pairCover_iff_exists_winning_hub

end No33
