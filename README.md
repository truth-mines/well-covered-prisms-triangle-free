# Characterization of Well-Covered Prisms of Triangle-Free Graphs (Lean 4)

A standalone Lean 4.35.0 formalization over Mathlib proving **Conjecture 4.1 of Hartnell, Rall,
and Wash** (*Graphs and Combinatorics* 34(6) (2018), 1259–1268; `arXiv:1703.08716`) and giving a
complete characterization of well-covered prisms of finite triangle-free simple graphs.

A finite simple graph is *well-covered* when all of its maximal independent sets have the same
size. The *prism* of $G$ is the Cartesian product $G \mathbin{\square} K_2$. A vertex $x$ of $G$
is *isolatable* when some independent set $J$ of $G$ satisfies $V(G) \setminus N[J] = \{x\}$.

## Headline theorems (`Challenge.lean`)

All four headline theorems are listed in `comparator.json` and checked against `Solution.lean` by
Palomar Comparator:

| Theorem | Statement |
| :--- | :--- |
| `WellCoveredPrisms.not_adj_of_isIsolatable_of_isWellCovered_prism` | **Theorem A:** If $G$ is triangle-free and $G \mathbin{\square} K_2$ is well-covered, every isolatable vertex of $G$ has no neighbour. |
| `WellCoveredPrisms.not_isIsolatable_of_isWellCovered_prism` | **Corollary B (Conjecture 4.1):** If $G$ is connected, triangle-free, with $|V(G)| \ge 2$ and $G \mathbin{\square} K_2$ well-covered, then $G$ has no isolatable vertex (without requiring a $4$-cycle). |
| `WellCoveredPrisms.isWellCovered_prism_iff` | **Theorem C:** For triangle-free $G$, $G \mathbin{\square} K_2$ is well-covered iff every isolatable vertex of $G$ is isolated. |
| `WellCoveredPrisms.isWellCovered_prism_iff_of_connected` | **Theorem C (connected):** For connected triangle-free $G$ with $|V(G)| \ge 2$, $G \mathbin{\square} K_2$ is well-covered iff $G$ has no isolatable vertex. |

The "if" direction (`isWellCovered_prism_of_isolatable_imp_isolated`, Proposition 12 in
`WellCoveredPrisms/Classification.lean`) generalizes Theorems 2.3 and 3.9 of Hartnell, Rall, and
Wash (2018) to allow isolated vertices. The main addition beyond the 2018 paper is the unrestricted
"only if" direction covering all finite triangle-free graphs (including girth-4 graphs containing
4-cycles with minimum degree at least 2).

## Literature search and priority status

On 2026-12-06, an uncached search across 12 public venues (arXiv, OpenAlex, Hexagon Math, Zenodo,
Palomar Registry, GitHub repositories, GitHub code, GitHub issues and PRs,
`google-deepmind/formal-conjectures` issues and PRs, `lefttosolve2/open-math-agents`,
`isitsolved.com`, and five public AI-math repository indexes, excluding this repository) ran both
targeted queries (`"well-covered prism triangle-free"`, `"well-covered Cartesian product K_2
triangle-free"`, `"Hartnell Rall well-covered prism"`, `"Topp Volkmann well-covered prism"`,
returning 0 hits across all 12 venues) and broader phrase queries (`"well-covered Cartesian
products"`, `"well-covered prism"`, `"isolatable vertex"`, `"1703.08716"`, returning Hartnell, Rall,
and Wash 2018, Hartnell and Rall 2013, related post-2018 product papers, and unrelated matches, with
no proof or formalization of Conjecture 4.1). A direct OpenAlex
citation check for `doi:10.1007/s00373-018-1943-3` on 2026-12-06 returned 8 citing works
(2020-2026), none of which resolves Conjecture 4.1. Because unindexed or paywalled journals,
MathSciNet, zbMATH, Google Scholar, and manuscripts not citing the 2018 paper were not exhaustively
checked, mathematical priority and novelty outside the searched venues and literature are unknown.
Literature searches and statement-fidelity checks are separate automated external checks and are not
verified by Lean's kernel.

## Module layout

- `Challenge.lean` — self-contained challenge statements (`sorry`-stubbed for Palomar Comparator).
- `WellCoveredPrisms/ChallengeDefs.lean` — shared core definitions (`IsWellCovered`,
  `IsIsolatable`), byte-identical with `Challenge.lean`.
- `WellCoveredPrisms/Regions.lean` — induced-region maximal independent sets (`MaxIndepIn`,
  `WellCoveredIn`) and the swap certificate lemma (`not_wellCoveredIn_of_swap`).
- `WellCoveredPrisms/Classification.lean` — five prism-certificate lemmas (vertical, twins, shared,
  star, alternating), maximal far-part reduction, proof of Theorems A and C, Corollary B, and
  Proposition 12.
- `WellCoveredPrisms.lean` / `Solution.lean` — umbrella library and Palomar solution module.

## Building and verification

Requires Lean `v4.35.0` (see `lean-toolchain`):

```bash
lake build Challenge Solution
```

Lean's kernel (`v4.35.0`) and Palomar Comparator verify the formal Lean proofs in `Solution.lean`
and `WellCoveredPrisms/` against the four theorem types in `Challenge.lean`. All formal proofs use
only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`
outside `Challenge.lean` and zero `native_decide`. Separate automated literature and
statement-fidelity checks are external checks and are not verified by Lean's kernel.

## References

- M. D. Plummer, *Some covering concepts in graphs*, J. Combin. Theory 8 (1970), 91–98,
  [DOI:10.1016/s0021-9800(70)80011-4](https://doi.org/10.1016/s0021-9800%2870%2980011-4).
- J. Topp and L. Volkmann, *On the well-coveredness of products of graphs*, Ars Combinatoria 33
  (1992), 199–215.
- A. Finbow, B. L. Hartnell, and R. J. Nowakowski, *A characterization of well covered graphs of
  girth 5 or greater*, J. Combin. Theory Ser. B 57 (1993), 44–68,
  [DOI:10.1006/jctb.1993.1005](https://doi.org/10.1006/jctb.1993.1005).
- B. L. Hartnell and D. F. Rall, *On the Cartesian product of non well-covered graphs*, Electron.
  J. Combin. 20(2) (2013), #P21,
  [DOI:10.37236/2299](https://doi.org/10.37236/2299)
  ([arXiv:1204.6681](https://arxiv.org/abs/1204.6681)).
- B. L. Hartnell, D. F. Rall, and K. Wash, *On well-covered Cartesian products*, Graphs and
  Combinatorics 34(6) (2018), 1259–1268,
  [DOI:10.1007/s00373-018-1943-3](https://doi.org/10.1007/s00373-018-1943-3)
  ([arXiv:1703.08716](https://arxiv.org/abs/1703.08716)).
- K. Kuenzel and D. F. Rall, *A characterization of well-dominated Cartesian products*, Discrete
  Mathematics 347 (2024), 113904,
  [DOI:10.1016/j.disc.2024.113904](https://doi.org/10.1016/j.disc.2024.113904)
  ([arXiv:2306.04105](https://arxiv.org/abs/2306.04105)).
- H. Ma, T. Vu, and W. Zhang, *Well-Covered Powers: Cartesian Products and Cayley Graphs*,
  [arXiv:2611.03956](https://arxiv.org/abs/2611.03956) (2026).

## License

MIT License (see `LICENSE`).
