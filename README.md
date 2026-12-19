# When three blocks determine the asymptotic rank of a graph tensor

**Mack Grenfell · 16 December 2026**

[Paper](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Verification guide](verification/README.md) · [Checksums](SHA256SUMS) · [Citation](#citation)

> **Review correction · 19 December 2026.** Mack Grenfell did not personally check the mathematical arguments in this or any earlier draft. The earlier README incorrectly reported human checks. The human checking reported on Hexagon for [2612.03430v1](https://hexagonmath.org/2612.03430v1) was entered in error.

**Primarily AI-generated, unrefereed preprint.** AI systems contributed to the mathematical investigation, exposition, programming, formalization and critical review. The additions in this revision, including the uniform five-label estimate, sharp three-block comparison and four-vertex construction, have had AI review only.

## Main result

Let a finite weighted graph have total weight \(W\), maximum cut \(M\), deficit \(b=W-M>0\) and \(0<g\le b\) such that every suboptimal cut loses at least \(g\). A set is free if its vertices can be recolored independently while the others stay fixed and every resulting cut is optimal. Write \(2H\) for the largest total degree of a free set.

The full CAT(0) relaxation and the three-block value both equal
\[
M+\frac{H^2}{4(M-H)}
\]
when \(W\ge b(b-H)/g+8192b\). Five-label mass tests suffice for the geometric conclusion, including at \(H=b\). Every maximizing distance table on nonisolated vertices comes from two fixed shores and a maximizing free set. The leading term is sharp even on connected simple unweighted graphs with \(H>0\).

**The tensor conclusion is conditional.** Under the spectral and rectangular matrix multiplication inputs in [Section 1.2](paper/intro.tex), the formula also gives the asymptotic rank exponent over every field. A separation of the geometric bounds does not prove a separation for tensor rank.

## Which threshold applies?

Put \(\beta=1-H/b\). The support limit counts the labels in each quadratic mass test. CAT(0) realization always concerns the whole table.

| Result | Sufficient condition | Conclusion |
| --- | --- | --- |
| [Theorem 1.1](paper/intro.tex) | \(W\ge b^2/g+8192b\) or \(W\ge\max\{8192b,\beta b^2/g+96b\sqrt{b/g}\}\) | CAT(0) value and rigidity from four labels |
| [Theorem 3.3](paper/threshold.tex) | \(W\ge\beta b^2/g+8192b\) | CAT(0) value and rigidity from five labels |
| [Theorem 4.1](paper/examples.tex) | \(W\ge W_*=\beta b^2/g+3b+g\) or \(b(b-H)\le g^2\) | Exact three-block value. For \(H>0\) a second partition type can tie at the boundary |
| [Theorem 5.2](paper/ptolemy.tex) | \(H=0,\ b/g\ge1024,\ W\ge b^2/g+3b+g\) | Exact uniform cutoff for the maximum cut, even with Ptolemy and four labels |
| [Theorem A.1](paper/cat-appendix.tex) | \(H=b,\ W\ge20b\) | CAT(0) value and rigidity from four labels |

For \(H/b\to h<1\), the leading coefficient \(1-h\) is optimal. [Section 4](paper/examples.tex) gives a five-vertex obstruction to a linear remainder for four labels. Five labels allow a uniform linear remainder. Its order is necessary even along sequences with \(H/b\to1\) and \(H<b\). The best linear coefficient for the full CAT(0) value at \(0<H<b\) remains open.

The largest admissible gap gives the weakest size requirements in Theorems 1.1 and 3.3. For \(H<b\), the numerical boundary \(W_*\) is smallest at \(\min\{g_{\max},\sqrt{b(b-H)}\}\). The second alternative in Theorem 4.1 needs no lower bound on \(W\).

[Theorem 4.1](paper/examples.tex) also bounds \(L_3\) for every \(b>0\). For every \(M\ge2b+2g\) a four-vertex graph attains the upper bound. Figure 2 shows the tie at \(W=23\), where the partitions with weights \((12,5,5)\) and \((9,8,6)\) both score \(841/48\).

Without a gap condition, [Section 6](paper/remainder.tex) bounds the excess of the full CAT(0) relaxation over the three-block value by \(4096b^{5/2}/W^{3/2}\) and proves the order sharp. The examples include a 27-vertex counterexample to the geometric semidefinite comparison, a 29-vertex weighted graph approaching bipartiteness and a simple unweighted lift. [Section 7](paper/books.tex), [Section 8](paper/support.tex) and [Appendix C](paper/four-mass.tex) quantify the cost of restricting the tests or dropping curvature.

## Reproduce the paper

From this directory, with a standard TeX Live installation including Palatino, CM-Super, TikZ, AMS packages, mathtools, booktabs, fancyhdr, microtype and hyperref, run

```sh
set -e
mkdir -p build
(
  cd paper
  export SOURCE_DATE_EPOCH=1797379200
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -halt-on-error -file-line-error \
      -interaction=nonstopmode -output-directory=../build main.tex
  done
)
```

Open `build/main.pdf`. No bibliography tool, network access, external figures or shell escape are needed. All three figures are drawn by TikZ. To verify the distributed files before building, run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

## Verification scope

The [verification guide](verification/README.md) gives the seven Python checks and the pinned Lean replay. Only the rational enclosure in Appendix A is required for a proof. The other Python checks exercise finite examples and particular reductions. All scripts use the Python standard library.

The 33 Lean files prove the coarser Ptolemy theorem at \(W\ge 2^{25}b^2/g\), six scalar comparisons used in Section 3, and the signed energy upper bound in Appendix B. The sharp thresholds, the matching reduction, the three-block equality classification and the tensor inputs are outside this formal guarantee.

## Citation

[Mack Grenfell](https://orcid.org/0009-0009-6690-5121) (contributor). *When three blocks determine the asymptotic rank of a graph tensor*. Preprint, 2026. [GitHub release v1](https://github.com/macklpgr/three-block-graph-tensors/releases/tag/v1).

The text is primarily AI-generated. The [citation file](CITATION.cff) lists names for contributor credit only.

[Source and checks at `72509288b60e`](https://github.com/macklpgr/three-block-graph-tensors/tree/72509288b60ea8db3dbdf3c1edcb8660a6fa1acf) · [Original release PDF](https://github.com/macklpgr/three-block-graph-tensors/releases/download/v1/three-block-graph-tensors.pdf)

SHA-256 of the release PDF

`d9711ded4a124e70fa3809f0904c05b6cd4f1302f752779e3fd6448e99038f9a`
