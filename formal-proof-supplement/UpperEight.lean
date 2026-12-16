import PairCover

namespace No33

-- No.33 v0.2, Section 3. The four correctness events on the 30
-- ordered pairs of the six colors outside {0,1} have total capacity 24.
-- This is a proof about arbitrary strategies, not a strategy enumeration.
def hit (g x : Fin 8) : Nat := if g = x then 1 else 0

theorem sixHits_bound (g : Fin 8) :
    hit g 2 + hit g 3 + hit g 4 + hit g 5 + hit g 6 + hit g 7 ≤ 1 := by
  have h : ∀ v : Fin 8,
      hit v 2 + hit v 3 + hit v 4 + hit v 5 + hit v 6 + hit v 7 ≤ 1 := by
    decide
  exact h g

theorem covered_cell_has_hit {r : Nat} (s : Strategy r 8) (i : Fin r)
    (x y : Fin 8) (hc : Covers s i 0 1)
    (hp0 : LocalProper 0 x y) (hp1 : LocalProper 1 x y) :
    1 ≤ hit (s.left i 0 y) x + hit (s.right i 0 x) y +
        hit (s.left i 1 y) x + hit (s.right i 1 x) y := by
  rcases hc x y hp0 hp1 with h | h | h | h <;>
    simp only [hit, h, if_true] <;> omega

-- The following arithmetic certificate expands just six rows and columns.
-- Each row/column capacity is established by sixHits_bound.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem no_cover_eight {r : Nat} (s : Strategy r 8) (i : Fin r) :
    ¬ Covers s i 0 1 := by
  intro hc
  have c23 := covered_cell_has_hit s i 2 3 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c24 := covered_cell_has_hit s i 2 4 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c25 := covered_cell_has_hit s i 2 5 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c26 := covered_cell_has_hit s i 2 6 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c27 := covered_cell_has_hit s i 2 7 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c32 := covered_cell_has_hit s i 3 2 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c34 := covered_cell_has_hit s i 3 4 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c35 := covered_cell_has_hit s i 3 5 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c36 := covered_cell_has_hit s i 3 6 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c37 := covered_cell_has_hit s i 3 7 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c42 := covered_cell_has_hit s i 4 2 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c43 := covered_cell_has_hit s i 4 3 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c45 := covered_cell_has_hit s i 4 5 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c46 := covered_cell_has_hit s i 4 6 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c47 := covered_cell_has_hit s i 4 7 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c52 := covered_cell_has_hit s i 5 2 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c53 := covered_cell_has_hit s i 5 3 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c54 := covered_cell_has_hit s i 5 4 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c56 := covered_cell_has_hit s i 5 6 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c57 := covered_cell_has_hit s i 5 7 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c62 := covered_cell_has_hit s i 6 2 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c63 := covered_cell_has_hit s i 6 3 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c64 := covered_cell_has_hit s i 6 4 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c65 := covered_cell_has_hit s i 6 5 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c67 := covered_cell_has_hit s i 6 7 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c72 := covered_cell_has_hit s i 7 2 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c73 := covered_cell_has_hit s i 7 3 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c74 := covered_cell_has_hit s i 7 4 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c75 := covered_cell_has_hit s i 7 5 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have c76 := covered_cell_has_hit s i 7 6 hc (by unfold LocalProper; decide) (by unfold LocalProper; decide)
  have b0l2 := sixHits_bound (s.left i 0 2)
  have b0l3 := sixHits_bound (s.left i 0 3)
  have b0l4 := sixHits_bound (s.left i 0 4)
  have b0l5 := sixHits_bound (s.left i 0 5)
  have b0l6 := sixHits_bound (s.left i 0 6)
  have b0l7 := sixHits_bound (s.left i 0 7)
  have b0r2 := sixHits_bound (s.right i 0 2)
  have b0r3 := sixHits_bound (s.right i 0 3)
  have b0r4 := sixHits_bound (s.right i 0 4)
  have b0r5 := sixHits_bound (s.right i 0 5)
  have b0r6 := sixHits_bound (s.right i 0 6)
  have b0r7 := sixHits_bound (s.right i 0 7)
  have b1l2 := sixHits_bound (s.left i 1 2)
  have b1l3 := sixHits_bound (s.left i 1 3)
  have b1l4 := sixHits_bound (s.left i 1 4)
  have b1l5 := sixHits_bound (s.left i 1 5)
  have b1l6 := sixHits_bound (s.left i 1 6)
  have b1l7 := sixHits_bound (s.left i 1 7)
  have b1r2 := sixHits_bound (s.right i 1 2)
  have b1r3 := sixHits_bound (s.right i 1 3)
  have b1r4 := sixHits_bound (s.right i 1 4)
  have b1r5 := sixHits_bound (s.right i 1 5)
  have b1r6 := sixHits_bound (s.right i 1 6)
  have b1r7 := sixHits_bound (s.right i 1 7)
  have low2 : 5 ≤ hit (s.left i 0 3) 2 + hit (s.right i 0 2) 3 + hit (s.left i 1 3) 2 + hit (s.right i 1 2) 3 + hit (s.left i 0 4) 2 + hit (s.right i 0 2) 4 + hit (s.left i 1 4) 2 + hit (s.right i 1 2) 4 + hit (s.left i 0 5) 2 + hit (s.right i 0 2) 5 + hit (s.left i 1 5) 2 + hit (s.right i 1 2) 5 + hit (s.left i 0 6) 2 + hit (s.right i 0 2) 6 + hit (s.left i 1 6) 2 + hit (s.right i 1 2) 6 + hit (s.left i 0 7) 2 + hit (s.right i 0 2) 7 + hit (s.left i 1 7) 2 + hit (s.right i 1 2) 7 := by 
    clear c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7
    omega
  have low3 : 5 ≤ hit (s.left i 0 2) 3 + hit (s.right i 0 3) 2 + hit (s.left i 1 2) 3 + hit (s.right i 1 3) 2 + hit (s.left i 0 4) 3 + hit (s.right i 0 3) 4 + hit (s.left i 1 4) 3 + hit (s.right i 1 3) 4 + hit (s.left i 0 5) 3 + hit (s.right i 0 3) 5 + hit (s.left i 1 5) 3 + hit (s.right i 1 3) 5 + hit (s.left i 0 6) 3 + hit (s.right i 0 3) 6 + hit (s.left i 1 6) 3 + hit (s.right i 1 3) 6 + hit (s.left i 0 7) 3 + hit (s.right i 0 3) 7 + hit (s.left i 1 7) 3 + hit (s.right i 1 3) 7 := by 
    clear c23 c24 c25 c26 c27 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2
    omega
  have low4 : 5 ≤ hit (s.left i 0 2) 4 + hit (s.right i 0 4) 2 + hit (s.left i 1 2) 4 + hit (s.right i 1 4) 2 + hit (s.left i 0 3) 4 + hit (s.right i 0 4) 3 + hit (s.left i 1 3) 4 + hit (s.right i 1 4) 3 + hit (s.left i 0 5) 4 + hit (s.right i 0 4) 5 + hit (s.left i 1 5) 4 + hit (s.right i 1 4) 5 + hit (s.left i 0 6) 4 + hit (s.right i 0 4) 6 + hit (s.left i 1 6) 4 + hit (s.right i 1 4) 6 + hit (s.left i 0 7) 4 + hit (s.right i 0 4) 7 + hit (s.left i 1 7) 4 + hit (s.right i 1 4) 7 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3
    omega
  have low5 : 5 ≤ hit (s.left i 0 2) 5 + hit (s.right i 0 5) 2 + hit (s.left i 1 2) 5 + hit (s.right i 1 5) 2 + hit (s.left i 0 3) 5 + hit (s.right i 0 5) 3 + hit (s.left i 1 3) 5 + hit (s.right i 1 5) 3 + hit (s.left i 0 4) 5 + hit (s.right i 0 5) 4 + hit (s.left i 1 4) 5 + hit (s.right i 1 5) 4 + hit (s.left i 0 6) 5 + hit (s.right i 0 5) 6 + hit (s.left i 1 6) 5 + hit (s.right i 1 5) 6 + hit (s.left i 0 7) 5 + hit (s.right i 0 5) 7 + hit (s.left i 1 7) 5 + hit (s.right i 1 5) 7 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4
    omega
  have low6 : 5 ≤ hit (s.left i 0 2) 6 + hit (s.right i 0 6) 2 + hit (s.left i 1 2) 6 + hit (s.right i 1 6) 2 + hit (s.left i 0 3) 6 + hit (s.right i 0 6) 3 + hit (s.left i 1 3) 6 + hit (s.right i 1 6) 3 + hit (s.left i 0 4) 6 + hit (s.right i 0 6) 4 + hit (s.left i 1 4) 6 + hit (s.right i 1 6) 4 + hit (s.left i 0 5) 6 + hit (s.right i 0 6) 5 + hit (s.left i 1 5) 6 + hit (s.right i 1 6) 5 + hit (s.left i 0 7) 6 + hit (s.right i 0 6) 7 + hit (s.left i 1 7) 6 + hit (s.right i 1 6) 7 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4 low5
    omega
  have low7 : 5 ≤ hit (s.left i 0 2) 7 + hit (s.right i 0 7) 2 + hit (s.left i 1 2) 7 + hit (s.right i 1 7) 2 + hit (s.left i 0 3) 7 + hit (s.right i 0 7) 3 + hit (s.left i 1 3) 7 + hit (s.right i 1 7) 3 + hit (s.left i 0 4) 7 + hit (s.right i 0 7) 4 + hit (s.left i 1 4) 7 + hit (s.right i 1 7) 4 + hit (s.left i 0 5) 7 + hit (s.right i 0 7) 5 + hit (s.left i 1 5) 7 + hit (s.right i 1 7) 5 + hit (s.left i 0 6) 7 + hit (s.right i 0 7) 6 + hit (s.left i 1 6) 7 + hit (s.right i 1 7) 6 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4 low5 low6
    omega
  have low : 30 ≤ hit (s.left i 0 3) 2 + hit (s.right i 0 2) 3 + hit (s.left i 1 3) 2 + hit (s.right i 1 2) 3 + hit (s.left i 0 4) 2 + hit (s.right i 0 2) 4 + hit (s.left i 1 4) 2 + hit (s.right i 1 2) 4 + hit (s.left i 0 5) 2 + hit (s.right i 0 2) 5 + hit (s.left i 1 5) 2 + hit (s.right i 1 2) 5 + hit (s.left i 0 6) 2 + hit (s.right i 0 2) 6 + hit (s.left i 1 6) 2 + hit (s.right i 1 2) 6 + hit (s.left i 0 7) 2 + hit (s.right i 0 2) 7 + hit (s.left i 1 7) 2 + hit (s.right i 1 2) 7 + hit (s.left i 0 2) 3 + hit (s.right i 0 3) 2 + hit (s.left i 1 2) 3 + hit (s.right i 1 3) 2 + hit (s.left i 0 4) 3 + hit (s.right i 0 3) 4 + hit (s.left i 1 4) 3 + hit (s.right i 1 3) 4 + hit (s.left i 0 5) 3 + hit (s.right i 0 3) 5 + hit (s.left i 1 5) 3 + hit (s.right i 1 3) 5 + hit (s.left i 0 6) 3 + hit (s.right i 0 3) 6 + hit (s.left i 1 6) 3 + hit (s.right i 1 3) 6 + hit (s.left i 0 7) 3 + hit (s.right i 0 3) 7 + hit (s.left i 1 7) 3 + hit (s.right i 1 3) 7 + hit (s.left i 0 2) 4 + hit (s.right i 0 4) 2 + hit (s.left i 1 2) 4 + hit (s.right i 1 4) 2 + hit (s.left i 0 3) 4 + hit (s.right i 0 4) 3 + hit (s.left i 1 3) 4 + hit (s.right i 1 4) 3 + hit (s.left i 0 5) 4 + hit (s.right i 0 4) 5 + hit (s.left i 1 5) 4 + hit (s.right i 1 4) 5 + hit (s.left i 0 6) 4 + hit (s.right i 0 4) 6 + hit (s.left i 1 6) 4 + hit (s.right i 1 4) 6 + hit (s.left i 0 7) 4 + hit (s.right i 0 4) 7 + hit (s.left i 1 7) 4 + hit (s.right i 1 4) 7 + hit (s.left i 0 2) 5 + hit (s.right i 0 5) 2 + hit (s.left i 1 2) 5 + hit (s.right i 1 5) 2 + hit (s.left i 0 3) 5 + hit (s.right i 0 5) 3 + hit (s.left i 1 3) 5 + hit (s.right i 1 5) 3 + hit (s.left i 0 4) 5 + hit (s.right i 0 5) 4 + hit (s.left i 1 4) 5 + hit (s.right i 1 5) 4 + hit (s.left i 0 6) 5 + hit (s.right i 0 5) 6 + hit (s.left i 1 6) 5 + hit (s.right i 1 5) 6 + hit (s.left i 0 7) 5 + hit (s.right i 0 5) 7 + hit (s.left i 1 7) 5 + hit (s.right i 1 5) 7 + hit (s.left i 0 2) 6 + hit (s.right i 0 6) 2 + hit (s.left i 1 2) 6 + hit (s.right i 1 6) 2 + hit (s.left i 0 3) 6 + hit (s.right i 0 6) 3 + hit (s.left i 1 3) 6 + hit (s.right i 1 6) 3 + hit (s.left i 0 4) 6 + hit (s.right i 0 6) 4 + hit (s.left i 1 4) 6 + hit (s.right i 1 6) 4 + hit (s.left i 0 5) 6 + hit (s.right i 0 6) 5 + hit (s.left i 1 5) 6 + hit (s.right i 1 6) 5 + hit (s.left i 0 7) 6 + hit (s.right i 0 6) 7 + hit (s.left i 1 7) 6 + hit (s.right i 1 6) 7 + hit (s.left i 0 2) 7 + hit (s.right i 0 7) 2 + hit (s.left i 1 2) 7 + hit (s.right i 1 7) 2 + hit (s.left i 0 3) 7 + hit (s.right i 0 7) 3 + hit (s.left i 1 3) 7 + hit (s.right i 1 7) 3 + hit (s.left i 0 4) 7 + hit (s.right i 0 7) 4 + hit (s.left i 1 4) 7 + hit (s.right i 1 7) 4 + hit (s.left i 0 5) 7 + hit (s.right i 0 7) 5 + hit (s.left i 1 5) 7 + hit (s.right i 1 7) 5 + hit (s.left i 0 6) 7 + hit (s.right i 0 7) 6 + hit (s.left i 1 6) 7 + hit (s.right i 1 7) 6 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7
    omega
  have cap0l : hit (s.left i 0 2) 2 + hit (s.left i 0 3) 2 + hit (s.left i 0 4) 2 + hit (s.left i 0 5) 2 + hit (s.left i 0 6) 2 + hit (s.left i 0 7) 2 + hit (s.left i 0 2) 3 + hit (s.left i 0 3) 3 + hit (s.left i 0 4) 3 + hit (s.left i 0 5) 3 + hit (s.left i 0 6) 3 + hit (s.left i 0 7) 3 + hit (s.left i 0 2) 4 + hit (s.left i 0 3) 4 + hit (s.left i 0 4) 4 + hit (s.left i 0 5) 4 + hit (s.left i 0 6) 4 + hit (s.left i 0 7) 4 + hit (s.left i 0 2) 5 + hit (s.left i 0 3) 5 + hit (s.left i 0 4) 5 + hit (s.left i 0 5) 5 + hit (s.left i 0 6) 5 + hit (s.left i 0 7) 5 + hit (s.left i 0 2) 6 + hit (s.left i 0 3) 6 + hit (s.left i 0 4) 6 + hit (s.left i 0 5) 6 + hit (s.left i 0 6) 6 + hit (s.left i 0 7) 6 + hit (s.left i 0 2) 7 + hit (s.left i 0 3) 7 + hit (s.left i 0 4) 7 + hit (s.left i 0 5) 7 + hit (s.left i 0 6) 7 + hit (s.left i 0 7) 7 ≤ 6 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4 low5 low6 low7 low
    omega
  have cap0r : hit (s.right i 0 2) 2 + hit (s.right i 0 2) 3 + hit (s.right i 0 2) 4 + hit (s.right i 0 2) 5 + hit (s.right i 0 2) 6 + hit (s.right i 0 2) 7 + hit (s.right i 0 3) 2 + hit (s.right i 0 3) 3 + hit (s.right i 0 3) 4 + hit (s.right i 0 3) 5 + hit (s.right i 0 3) 6 + hit (s.right i 0 3) 7 + hit (s.right i 0 4) 2 + hit (s.right i 0 4) 3 + hit (s.right i 0 4) 4 + hit (s.right i 0 4) 5 + hit (s.right i 0 4) 6 + hit (s.right i 0 4) 7 + hit (s.right i 0 5) 2 + hit (s.right i 0 5) 3 + hit (s.right i 0 5) 4 + hit (s.right i 0 5) 5 + hit (s.right i 0 5) 6 + hit (s.right i 0 5) 7 + hit (s.right i 0 6) 2 + hit (s.right i 0 6) 3 + hit (s.right i 0 6) 4 + hit (s.right i 0 6) 5 + hit (s.right i 0 6) 6 + hit (s.right i 0 6) 7 + hit (s.right i 0 7) 2 + hit (s.right i 0 7) 3 + hit (s.right i 0 7) 4 + hit (s.right i 0 7) 5 + hit (s.right i 0 7) 6 + hit (s.right i 0 7) 7 ≤ 6 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4 low5 low6 low7 low cap0l
    omega
  have cap1l : hit (s.left i 1 2) 2 + hit (s.left i 1 3) 2 + hit (s.left i 1 4) 2 + hit (s.left i 1 5) 2 + hit (s.left i 1 6) 2 + hit (s.left i 1 7) 2 + hit (s.left i 1 2) 3 + hit (s.left i 1 3) 3 + hit (s.left i 1 4) 3 + hit (s.left i 1 5) 3 + hit (s.left i 1 6) 3 + hit (s.left i 1 7) 3 + hit (s.left i 1 2) 4 + hit (s.left i 1 3) 4 + hit (s.left i 1 4) 4 + hit (s.left i 1 5) 4 + hit (s.left i 1 6) 4 + hit (s.left i 1 7) 4 + hit (s.left i 1 2) 5 + hit (s.left i 1 3) 5 + hit (s.left i 1 4) 5 + hit (s.left i 1 5) 5 + hit (s.left i 1 6) 5 + hit (s.left i 1 7) 5 + hit (s.left i 1 2) 6 + hit (s.left i 1 3) 6 + hit (s.left i 1 4) 6 + hit (s.left i 1 5) 6 + hit (s.left i 1 6) 6 + hit (s.left i 1 7) 6 + hit (s.left i 1 2) 7 + hit (s.left i 1 3) 7 + hit (s.left i 1 4) 7 + hit (s.left i 1 5) 7 + hit (s.left i 1 6) 7 + hit (s.left i 1 7) 7 ≤ 6 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4 low5 low6 low7 low cap0l cap0r
    omega
  have cap1r : hit (s.right i 1 2) 2 + hit (s.right i 1 2) 3 + hit (s.right i 1 2) 4 + hit (s.right i 1 2) 5 + hit (s.right i 1 2) 6 + hit (s.right i 1 2) 7 + hit (s.right i 1 3) 2 + hit (s.right i 1 3) 3 + hit (s.right i 1 3) 4 + hit (s.right i 1 3) 5 + hit (s.right i 1 3) 6 + hit (s.right i 1 3) 7 + hit (s.right i 1 4) 2 + hit (s.right i 1 4) 3 + hit (s.right i 1 4) 4 + hit (s.right i 1 4) 5 + hit (s.right i 1 4) 6 + hit (s.right i 1 4) 7 + hit (s.right i 1 5) 2 + hit (s.right i 1 5) 3 + hit (s.right i 1 5) 4 + hit (s.right i 1 5) 5 + hit (s.right i 1 5) 6 + hit (s.right i 1 5) 7 + hit (s.right i 1 6) 2 + hit (s.right i 1 6) 3 + hit (s.right i 1 6) 4 + hit (s.right i 1 6) 5 + hit (s.right i 1 6) 6 + hit (s.right i 1 6) 7 + hit (s.right i 1 7) 2 + hit (s.right i 1 7) 3 + hit (s.right i 1 7) 4 + hit (s.right i 1 7) 5 + hit (s.right i 1 7) 6 + hit (s.right i 1 7) 7 ≤ 6 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 low2 low3 low4 low5 low6 low7 low cap0l cap0r cap1l
    omega
  have high : hit (s.left i 0 2) 2 + hit (s.right i 0 2) 2 + hit (s.left i 1 2) 2 + hit (s.right i 1 2) 2 + hit (s.left i 0 3) 2 + hit (s.right i 0 2) 3 + hit (s.left i 1 3) 2 + hit (s.right i 1 2) 3 + hit (s.left i 0 4) 2 + hit (s.right i 0 2) 4 + hit (s.left i 1 4) 2 + hit (s.right i 1 2) 4 + hit (s.left i 0 5) 2 + hit (s.right i 0 2) 5 + hit (s.left i 1 5) 2 + hit (s.right i 1 2) 5 + hit (s.left i 0 6) 2 + hit (s.right i 0 2) 6 + hit (s.left i 1 6) 2 + hit (s.right i 1 2) 6 + hit (s.left i 0 7) 2 + hit (s.right i 0 2) 7 + hit (s.left i 1 7) 2 + hit (s.right i 1 2) 7 + hit (s.left i 0 2) 3 + hit (s.right i 0 3) 2 + hit (s.left i 1 2) 3 + hit (s.right i 1 3) 2 + hit (s.left i 0 3) 3 + hit (s.right i 0 3) 3 + hit (s.left i 1 3) 3 + hit (s.right i 1 3) 3 + hit (s.left i 0 4) 3 + hit (s.right i 0 3) 4 + hit (s.left i 1 4) 3 + hit (s.right i 1 3) 4 + hit (s.left i 0 5) 3 + hit (s.right i 0 3) 5 + hit (s.left i 1 5) 3 + hit (s.right i 1 3) 5 + hit (s.left i 0 6) 3 + hit (s.right i 0 3) 6 + hit (s.left i 1 6) 3 + hit (s.right i 1 3) 6 + hit (s.left i 0 7) 3 + hit (s.right i 0 3) 7 + hit (s.left i 1 7) 3 + hit (s.right i 1 3) 7 + hit (s.left i 0 2) 4 + hit (s.right i 0 4) 2 + hit (s.left i 1 2) 4 + hit (s.right i 1 4) 2 + hit (s.left i 0 3) 4 + hit (s.right i 0 4) 3 + hit (s.left i 1 3) 4 + hit (s.right i 1 4) 3 + hit (s.left i 0 4) 4 + hit (s.right i 0 4) 4 + hit (s.left i 1 4) 4 + hit (s.right i 1 4) 4 + hit (s.left i 0 5) 4 + hit (s.right i 0 4) 5 + hit (s.left i 1 5) 4 + hit (s.right i 1 4) 5 + hit (s.left i 0 6) 4 + hit (s.right i 0 4) 6 + hit (s.left i 1 6) 4 + hit (s.right i 1 4) 6 + hit (s.left i 0 7) 4 + hit (s.right i 0 4) 7 + hit (s.left i 1 7) 4 + hit (s.right i 1 4) 7 + hit (s.left i 0 2) 5 + hit (s.right i 0 5) 2 + hit (s.left i 1 2) 5 + hit (s.right i 1 5) 2 + hit (s.left i 0 3) 5 + hit (s.right i 0 5) 3 + hit (s.left i 1 3) 5 + hit (s.right i 1 5) 3 + hit (s.left i 0 4) 5 + hit (s.right i 0 5) 4 + hit (s.left i 1 4) 5 + hit (s.right i 1 5) 4 + hit (s.left i 0 5) 5 + hit (s.right i 0 5) 5 + hit (s.left i 1 5) 5 + hit (s.right i 1 5) 5 + hit (s.left i 0 6) 5 + hit (s.right i 0 5) 6 + hit (s.left i 1 6) 5 + hit (s.right i 1 5) 6 + hit (s.left i 0 7) 5 + hit (s.right i 0 5) 7 + hit (s.left i 1 7) 5 + hit (s.right i 1 5) 7 + hit (s.left i 0 2) 6 + hit (s.right i 0 6) 2 + hit (s.left i 1 2) 6 + hit (s.right i 1 6) 2 + hit (s.left i 0 3) 6 + hit (s.right i 0 6) 3 + hit (s.left i 1 3) 6 + hit (s.right i 1 6) 3 + hit (s.left i 0 4) 6 + hit (s.right i 0 6) 4 + hit (s.left i 1 4) 6 + hit (s.right i 1 6) 4 + hit (s.left i 0 5) 6 + hit (s.right i 0 6) 5 + hit (s.left i 1 5) 6 + hit (s.right i 1 6) 5 + hit (s.left i 0 6) 6 + hit (s.right i 0 6) 6 + hit (s.left i 1 6) 6 + hit (s.right i 1 6) 6 + hit (s.left i 0 7) 6 + hit (s.right i 0 6) 7 + hit (s.left i 1 7) 6 + hit (s.right i 1 6) 7 + hit (s.left i 0 2) 7 + hit (s.right i 0 7) 2 + hit (s.left i 1 2) 7 + hit (s.right i 1 7) 2 + hit (s.left i 0 3) 7 + hit (s.right i 0 7) 3 + hit (s.left i 1 3) 7 + hit (s.right i 1 7) 3 + hit (s.left i 0 4) 7 + hit (s.right i 0 7) 4 + hit (s.left i 1 4) 7 + hit (s.right i 1 7) 4 + hit (s.left i 0 5) 7 + hit (s.right i 0 7) 5 + hit (s.left i 1 5) 7 + hit (s.right i 1 7) 5 + hit (s.left i 0 6) 7 + hit (s.right i 0 7) 6 + hit (s.left i 1 6) 7 + hit (s.right i 1 7) 6 + hit (s.left i 0 7) 7 + hit (s.right i 0 7) 7 + hit (s.left i 1 7) 7 + hit (s.right i 1 7) 7 ≤ 24 := by 
    clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4 low5 low6 low7 low
    omega
  clear c23 c24 c25 c26 c27 c32 c34 c35 c36 c37 c42 c43 c45 c46 c47 c52 c53 c54 c56 c57 c62 c63 c64 c65 c67 c72 c73 c74 c75 c76 b0l2 b0l3 b0l4 b0l5 b0l6 b0l7 b0r2 b0r3 b0r4 b0r5 b0r6 b0r7 b1l2 b1l3 b1l4 b1l5 b1l6 b1l7 b1r2 b1r3 b1r4 b1r5 b1r6 b1r7 low2 low3 low4 low5 low6 low7 cap0l cap0r cap1l cap1r
  omega

-- Pair-cover necessity eliminates all strategies at eight colors.
theorem no_winning_eight (r : Nat) : ¬ ∃ s : Strategy r 8, Winning s := by
  rintro ⟨s, hw⟩
  rcases pairCover_of_winning s hw (0 : Fin 8) (1 : Fin 8) (by decide) with ⟨i, hi⟩
  exact no_cover_eight s i hi

-- Palette restriction: restrict all local functions to the smaller palette.
-- Any guess outside that palette is replaced by 0; a correct guess is preserved.
def embedColor {k q : Nat} (hk : k ≤ q) (x : Fin k) : Fin q :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt hk⟩

theorem embedColor_injective {k q : Nat} (hk : k ≤ q) {x y : Fin k}
    (h : embedColor hk x = embedColor hk y) : x = y :=
  Fin.ext (congrArg (fun z : Fin q => z.val) h)

def projectColor {k q : Nat} (hp : 0 < k) (x : Fin q) : Fin k :=
  if h : x.val < k then ⟨x.val,h⟩ else ⟨0,hp⟩

theorem project_embed {k q : Nat} (hk : k ≤ q) (hp : 0 < k) (x : Fin k) :
    projectColor hp (embedColor hk x) = x := by
  apply Fin.ext
  simp [projectColor, embedColor, x.isLt]

def liftColoring {r k q : Nat} (hk : k ≤ q) (c : Coloring r k) : Coloring r q where
  hub := embedColor hk c.hub
  left := fun i => embedColor hk (c.left i)
  right := fun i => embedColor hk (c.right i)

theorem lift_proper {r k q : Nat} (hk : k ≤ q) (c : Coloring r k)
    (hc : Proper c) : Proper (liftColoring hk c) := by
  intro i
  exact ⟨fun h => (hc i).1 (embedColor_injective hk h),
    fun h => (hc i).2.1 (embedColor_injective hk h),
    fun h => (hc i).2.2 (embedColor_injective hk h)⟩

def restrictStrategy {r k q : Nat} (hk : k ≤ q) (hp : 0 < k)
    (s : Strategy r q) : Strategy r k where
  hub := fun l rr => projectColor hp (s.hub (fun i => embedColor hk (l i))
    (fun i => embedColor hk (rr i)))
  left := fun i a y => projectColor hp (s.left i (embedColor hk a) (embedColor hk y))
  right := fun i a x => projectColor hp (s.right i (embedColor hk a) (embedColor hk x))

theorem restrict_winning {r k q : Nat} (hk : k ≤ q) (hp : 0 < k)
    (s : Strategy r q) (hw : Winning s) : Winning (restrictStrategy hk hp s) := by
  intro c hc
  rcases hw (liftColoring hk c) (lift_proper hk c hc) with h | h | h
  · exact Or.inl (by
      simpa only [restrictStrategy, liftColoring, project_embed] using congrArg (projectColor hp) h)
  · rcases h with ⟨i, hi⟩
    exact Or.inr (Or.inl ⟨i, by
      simpa only [restrictStrategy, liftColoring, project_embed] using congrArg (projectColor hp) hi⟩)
  · rcases h with ⟨i, hi⟩
    exact Or.inr (Or.inr ⟨i, by
      simpa only [restrictStrategy, liftColoring, project_embed] using congrArg (projectColor hp) hi⟩)

theorem no_winning_ge_eight (r q : Nat) (hq : 8 ≤ q) :
    ¬ ∃ s : Strategy r q, Winning s := by
  rintro ⟨s, hs⟩
  exact no_winning_eight r ⟨restrictStrategy hq (by decide) s,
    restrict_winning hq (by decide) s hs⟩

#print axioms sixHits_bound
#print axioms covered_cell_has_hit
#print axioms no_cover_eight
#print axioms no_winning_eight
#print axioms embedColor_injective
#print axioms project_embed
#print axioms lift_proper
#print axioms restrict_winning
#print axioms no_winning_ge_eight

end No33
