# A Lean refutation of the formal statement of Esposito–Mistretta's Conjecture 5.7

This repository reproduces the mathematical development authored through Codex by
Mariano Millañanco (@tangodelta217), originally submitted to Left to Solve in
[PR 277931](https://github.com/lefttosolve2/open-math-agents/pull/277931), and
landed as [receipt 101852](https://lefttosolve.com/r/101852) on 21 December 2026.
The original Lean statement, credited to @samuelmichelich, and proof are pinned
at [commit a227c9d968625118054d8e444adcea28acc39179](https://github.com/lefttosolve2/open-math-agents/tree/a227c9d968625118054d8e444adcea28acc39179).
The Left to Solve result is kernel-checked; its source-fidelity and novelty review
is still pending.

The counterexample to the formalized implication is a compact connected complex
threefold: a holomorphic principal elliptic bundle over a simply connected
complete-intersection surface. Explicit quartic symmetric differentials detect
the horizontal directions; a holomorphic connection detects the vertical
direction. Two tori in the base impose independent multiples of both fiber
periods, implying finiteness of the fundamental group. Pluricanonical ratios
have a common vertical kernel, which precludes a full-rank pluricanonical map.

## Precise scope and source fidelity

The [2024 source](https://arxiv.org/abs/2406.04139v2), by Francesco Esposito and
Ernesto C. Mistretta, has the displayed inequality in Conjecture 5.7 reversed
relative to the abstract, Remark 5.9 and Theorem 5.13(ii). We address the
interpretation in the abstract: Kodaira dimension strictly below complex
dimension, not the literally reversed inequality. The formal theorem uses the
chartwise condition in the supplied definition of `IsOfGeneralType` (existence
of a full-rank pluricanonical ratio map), with its negation, and the explicit
base-point-free condition for symmetric differentials. Whether those
definitions capture the classical notions in all relevant generality is an
important statement-review question; no independent mathematical referee
has confirmed this. No claim of mathematical priority or novelty is made.

The original proof cites Darondeau–Rousseau on Fermat covers and quadrics
([paper](https://epiga.episciences.org/13345/pdf)) and Biswas–Dumitrescu on
elliptic bundles ([arXiv:2511.10139](https://arxiv.org/abs/2511.10139)).
These are background, not claimed as new results in this repository.

## Verification scope

`Challenge.lean` restates the problem's exact mathematical definitions and
the negation of its proposition; only the declared proof is omitted. The
original admitted conjecture itself is now represented as a plain proposition
definition, rather than an admitted theorem. Core definitions are duplicated
for independent comparison. The proof is partitioned at a top-level section
boundary and ported to the module system. The original source remains available
at the pinned upstream commit. A successful Comparator check would ensure
that the solution proves the advertised statement using permitted axioms;
it would not establish mathematical novelty or constitute human peer review.
