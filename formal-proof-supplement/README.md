# No.33 — Lean formal proof supplement

Ryutaro Yonezu · Yonezu Research Lab · 17 December 2026

This GitHub-only supplement accompanies the existing v0.2 preprint, *Proper Hat Guessing on Friendship Graphs: The Hourglass Value and the Three-Petal Threshold* ([DOI 10.5281/zenodo.23582118](https://doi.org/10.5281/zenodo.23582118), 23 October 2026; [original release](https://github.com/yonezaemon1-hub/no33-proper-hat-guessing-friendship-graphs/releases/tag/v0.2.0)). It does not replace or revise that publication, introduce new mathematical results, or change the original authorship, assumptions, strategies, citations, or priority limitations. The v0.2 publication's historical verification statements describe that version.

For the proper-coloring, simultaneous deterministic one-guess-per-vertex model on friendship graphs F_r, the already stated exact value is 5 for r=1, 6 for r=2, and 7 for every r>=3. The value 5 for the triangle is already known and attributed in the original paper. The final Lean declaration is `No33.friendship_exact` in [ExactFriendship.lean](ExactFriendship.lean). It proves existence at the stated palette size and nonexistence at every larger palette size for every positive integer r.

## Reproduction

Lean 4.19.0 Core, without Mathlib. From this directory in a POSIX shell, with elan installed:

```sh
sha256sum -c SHA256SUMS.txt
elan toolchain install leanprover/lean4:v4.19.0
export LEAN_PATH="$PWD"
elan run leanprover/lean4:v4.19.0 lean --version
for m in Normalization PairCover UpperEight HourglassSeven LowerBounds ExactFriendship; do
  elan run leanprover/lean4:v4.19.0 lean -o "$m.olean" "$m.lean" || exit 1
done
elan run leanprover/lean4:v4.19.0 lean AuditAll.lean
```

The six modules and the public-theorem audit source are preserved byte-for-byte from the verified development. The earlier independent AI technical audit reported successful clean reconstruction, 76 public theorems and 12 internal helper theorems, no unfinished proof, and only the allowed standard Lean axioms (propext, Classical.choice, Quot.sound). It also reported successful independent checks of the original finite strategies over 191,460 proper colorings and 412 local outputs. The subsequent CI build of the unchanged proof sources also succeeded. These are reported verification results, not human peer review or external endorsement. The accompanying AuditAll.lean prints dependencies of all 76 named public theorems and checks the final declaration. The original paper's computational reproduction materials remain in the existing repository.

Formal verification does not establish novelty or historical priority. No claim of priority for formalization is made. AI-assisted work; no human peer review is claimed.

Copyright (c) 2026 Ryutaro Yonezu / Yonezu Research Lab. All rights reserved. No general reuse license is granted.
