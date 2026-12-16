# Replaying the checks

Run the commands below in this directory. The full set of Python checks was run with CPython 3.15.2. The paper was built with pdfTeX 1.40.29 (TeX Live 2026). All Python scripts use only the standard library. Leave Python assertions enabled.

## Exact arithmetic

```sh
set -e
unset PYTHONOPTIMIZE
mkdir -p ../build
python3 -B check-envelope.py > ../build/envelope.txt
python3 -B check_constants.py > ../build/constants.txt
python3 -B check_examples.py > ../build/examples.txt
python3 -B check_four_mass.py > ../build/four-mass.txt
python3 -B check_five.py > ../build/five.txt
python3 -B check_transition.py > ../build/transition.txt
python3 -B check_matching.py > ../build/matching.txt
for name in envelope constants examples four-mass five transition matching
do
  cmp "$name-report.txt" "../build/$name.txt"
done
```

| Source | Purpose | Expected result |
| --- | --- | --- |
| [check-envelope.py](check-envelope.py) | The final two-variable exclusion in [Appendix A](../paper/cat-appendix.tex). Integers and fractions, outward square roots and recursive subdivision. An unproved box causes failure. | [6,667 boxes](envelope-report.txt) |
| [check_constants.py](check_constants.py) | Endpoint inequalities for the [diameter estimates](../paper/diameter.tex), [threshold](../paper/threshold.tex), [isolated cut estimates](../paper/ptolemy.tex) and [tree reduction](../paper/remainder.tex). | [96 checks](constants-report.txt) |
| [check_examples.py](check_examples.py) | Schläfli graph, partition, separation, 29-vertex specialization, joint uniformity of the lift, three small unit examples and 28 comparisons at the sharp boundary, including \(k=n^2\). | [Finite checks](examples-report.txt) |
| [check_four_mass.py](check_four_mass.py) | Rational series bounds in [Appendix C](../paper/four-mass.tex). | [Four-label constant](four-mass-report.txt) |
| [check_five.py](check_five.py) | Graph enumeration and rational enclosures for the [five-vertex obstruction](../paper/examples.tex). | [Two specializations](five-report.txt) |
| [check_transition.py](check_transition.py) | [Theorem 4.1](../paper/examples.tex). Checks the unconditional comparison, strict loss for suboptimal mergers and the maximizing partitions. Includes the gap counterexample, both ties at \(W=23\) and rational perturbations of the four-vertex book. | [95,543 nonbipartite weightings and 8,091 book cases](transition-report.txt) |
| [check_matching.py](check_matching.py) | [Section 3.5](../paper/threshold.tex). Enumerates integral pairings on all subgraphs of \(K_{2,2}\), with capacities from zero to two and one outside label. Retains all or half the constrained mass and checks the mean, support, height coefficients and reconstructed marginals. | [3,872 instances and 20,380 component laws](matching-report.txt) |

The transition script uses every weighting in \(\{0,\ldots,5\}\) on four vertices and \(\{0,1,2\}\) on five vertices. It represents all completions of a partial cut by a bit mask and tests the whole mask against the maximizing cuts. It checks all partitions up to color permutation, including empty blocks. Of 54,331 instances satisfying Theorem 4.1, 3,244 have \(W_*\le W<4b\) and 847 have \(W<W_*\). The latter use the gap condition alone.

Only the first computation is part of a proof. The others provide regression tests. The matching tests do not check the CAT(0) distance bounds, arbitrary capacities or the general flow argument. The transition tests do not optimize over distance tables. These finite checks do not justify passing from a numerical endpoint to a full interval, establish the general asymptotic claims or certify CAT(0) curvature.

## Lean 4

Use Lean 4.24.0 at `797c613eb9b6d4ec95db23e3e00af9ac6657f24b` and Mathlib at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. The exact transitive dependency revisions are in that checkout's `lake-manifest.json` and at the start of [lean-report.txt](lean-report.txt). No third-party libraries or compiled Lean objects are redistributed here.

If these are already installed, set `MATHLIB_ROOT` to the directory containing Mathlib's manifest and built `.lake` tree, and `LEAN4_ROOT` to the prefix containing `bin/lean`. Otherwise the following optional one-time setup uses Git, elan and the public Mathlib binary cache. Use an empty directory outside this package for `DEPS`. The download is large.

```sh
set -e
DEPS="$(mktemp -d)"
git clone https://github.com/leanprover-community/mathlib4.git "$DEPS/mathlib"
export MATHLIB_ROOT="$DEPS/mathlib"
git -C "$MATHLIB_ROOT" checkout --detach f897ebcf72cd16f89ab4577d0c826cd14afaafc7
(cd "$MATHLIB_ROOT" && lake exe cache get)
export LEAN4_ROOT="$(cd "$MATHLIB_ROOT" && lean --print-prefix)"
```

Once the dependencies are present, verification is offline.

```sh
set -e
mkdir -p ../build
python3 -B check_lean.py > ../build/lean.txt
tail -1 ../build/lean.txt
cmp lean-report.txt ../build/lean.txt
```

The script checks the Lean revision, the Git revisions and tracked cleanliness of Mathlib and its dependencies. It trusts Lean and those external compiled libraries. It copies the 33 local Lean sources into a new temporary directory, resolves their import order and compiles each with one worker. It checks source hashes for changes during the run, rejects unexpected diagnostics and validates all 77 `#print axioms` reports. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. If the Mathlib checkout has a different directory name, the second report line will differ in that name.

### Formal statements

* [DomGraph](lean/DomGraph.lean) and [DomMetric](lean/DomMetric.lean) define the objects. [DomParameters](lean/DomParameters.lean) proves existence of the cut parameters and the bound on the free degree, and handles the bipartite case.
* In [DomExact](lean/DomExact.lean), `Dominant.Graph.maximum` provides an optimizer satisfying all mass tests and an upper bound for every four-label Ptolemy table. `Dominant.Graph.rigidity` gives the equivalence with a maximizing free-set placement on positive-degree vertices. Translate `F` to \(2H\), `G.total-M` to \(b\), and `33554432` to \(2^{25}\). These prove the large-threshold case of [Section 5](../paper/ptolemy.tex). [DomExample](lean/DomExample.lean) verifies a positive free-degree example.
* [FiveMatch](lean/FiveMatch.lean) checks six real inequalities in the mass-test argument of [Section 3](../paper/threshold.tex). The declarations in the MassComparison namespace cover the two-site square, the pair-to-third-site comparison, and the three possible pair configurations after the matching reduction. The bounds in `two_site` and `pair_high` retain the factor \(3\beta^\prime L\) in the height error. The six statements start from the coordinate, distance and height inequalities in that section. The geometry, matching construction and decomposition, the estimate \(t^2 a\le94\beta\lambda^2 q\) and the final threshold argument are written proofs.
* [ParEnergy](lean/ParEnergy.lean) proves `SignedEnergy.energy_bound` for every finite signed ultrametric similarity and probability vector. [ParKernel](lean/ParKernel.lean) contains ingredients for the equality analysis. The full extremal description and geometric transfer in [Appendix B](../paper/energy.tex) and [Section 8](../paper/support.tex) are hand proofs.

No claim of full formal verification extends to either sharp leading threshold, the five-label refinement, the two smaller thresholds for isolated maximum cuts, the error laws, the three-block transition and the constructions in Sections 4 and 6, the Appendix A certificate or the cited tensor results.
