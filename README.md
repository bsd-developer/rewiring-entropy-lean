# Entropy production in locally rewiring networks

The paper *Entropy Production in Locally Rewiring Networks* and the Lean 4 proofs of its main results.

Read the paper: [PDF](paper/entropy-production-rewiring.pdf) · [Markdown source](paper/manuscript/main.md)

## What is proved

Take connected simple graphs on `n` labelled sites, with every degree at most `D ≥ 3` and a fixed finite set of site colours. Three kinds of move are allowed, each with its reverse: exchanges of attachments along a path of four sites, edge slides, and triangle toggles. Every legal move has a rate in `[u, U]` with `0 < u ≤ U`. The rate of an exchange depends only on a bounded coloured neighbourhood. The other rates may depend on the whole graph.

**Theorem F** ([`theorem_f`](PhysicsLab/Repair/TheoremF.lean)). Fix `D`, the colours, the neighbourhood radius, `h ≥ 3`, `ρ > 0`, `u` and `U`. There are `c > 0` and `n₀` such that for every `n ≥ n₀`, every allowed choice of rates and every probability law on the graphs: if the expected number of sites that have a spare slot or lie on a cycle of length at most `h` is at least `ρn`, then the entropy production rate is at least `4cn`.

**Mean ball volume** ([`ball_flux`](PhysicsLab/Repair/BallFlux.lean)). The same conclusion holds if the mean number of sites within `r` steps falls a fixed fraction below its value in the `D`-regular tree.

The law need not be stationary, and no energy function is assumed.

## What is not proved

- The theorems say that `c` and `n₀` exist. The values that the argument gives are of no practical use: `n₀` is astronomically large.
- All three kinds of move must stay available. Chains that use exchanges only are not covered.
- Nothing here says that a stationary law with many short cycles or spare slots exists.
- "Entropy production" is the standard quantity for a Markov jump process. Reading it as heat needs a physical model of the rates.

## Where to look

| Part | Files |
| --- | --- |
| States, moves and rates | `GraphEdits`, `LocalRates` |
| Fluxes and entropy production | `PathFlux`, `Production` |
| Two journeys from the same network | `Rail`, `Tether`, `Views`, `RouteOdds` |
| Counting pendant triangles and journeys | `MarkerPairs`, `Decode`, `MarkerRoutes`, `MarkerFlux` |
| From short cycles and spare slots to pendant triangles | `CycleCover`, `EligibleDensity`, `Patch*`, `Attachment`, `ShortMarker`, `EligibleFlux` |
| Main results | `TheoremF`, `BallFlux` |

All are in `PhysicsLab/Repair/`.

Comments in the files number the steps: F1 is the moves and the entropy inequality, F2 the route comparison, F3 the two journeys, and F4 the step from short cycles and spare slots to pendant triangles.

## Check the proofs

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command fails if any theorem named in the paper is missing, or uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`. The Lean version and all dependencies are pinned.

## Build the paper

With Python 3, [Pandoc](https://pandoc.org) and XeLaTeX installed, run:

```sh
./paper/build.sh
```

This writes `paper/entropy-production-rewiring.pdf`. The figures are TikZ sources in `paper/viz/`.

## Licence

Everything in this repository is under the [Apache License 2.0](LICENSE).
