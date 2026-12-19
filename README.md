# Edge deletion in vertex-critical graphs of prescribed order and degree

**[Paper (PDF)](https://zenodo.org/records/25395596/files/CriticalSets.pdf)** · **[Zenodo](https://zenodo.org/records/25395596)** · **[Formal proofs](#statements-and-proof-files)** &nbsp; [![DOI: 10.5281/zenodo.25395596](https://zenodo.org/badge/DOI/10.5281/zenodo.25395596.svg)](https://doi.org/10.5281/zenodo.25395596)

Lean 4 formalization of Theorems 1.1 and 1.2 in [Yuhang Shi](https://orcid.org/0009-0006-3180-4767), *[Edge deletion in vertex-critical graphs of prescribed order and degree](https://doi.org/10.5281/zenodo.25395596)*.

How many edges can one delete from a vertex-critical graph before its chromatic number drops? Write $b(G)$ for the minimum size of a set of edges whose removal lowers $\chi(G)$. A $k$-vertex-critical graph has chromatic number $k$, and deleting any one vertex lowers it to $k-1$.

The four-color case is related to [Erdős Problem 944](https://www.erdosproblems.com/944). The question here is quantitative. We fix $k \ge 4$ and prescribe the number of vertices.

## Statements and proof files

**Theorem 1.1.** Let $f_k(n)$ be the maximum of $b(G)-1$ over $n$-vertex $k$-vertex-critical graphs, with zero included in the set of possible values. For every fixed $k \ge 4$ and every sufficiently large $n$,

$$
f_k(n) = \Theta_k\!\left(n^{(k-3)/(k-2)}\right).
$$

The same order of growth holds for triangle-free graphs. For example, when $k=4$ the threshold grows as $\sqrt{n}$.

**Theorem 1.2.** Put $p_k=(k-2)/(k-3)$ and let $\omega_k(s)$ equal $\log(2s)$ for $k=4$ and $1$ for $k\ge 5$. There are positive constants $a_k,A_k$ with the following properties.

- A $k$-vertex-critical graph on $n$ vertices with $b(G)=s$ and minimum degree $D$ satisfies $D\ge (k-1)s$ and $n\ge a_k(s^{p_k}+D\omega_k(s))$.
- For positive integers $s,D,n$ with $D\ge A_k s$, $n\ge A_k(s^{p_k}+D\omega_k(s))$ and $nD$ even, there is a triangle-free $D$-regular $k$-vertex-critical graph on exactly $n$ vertices with $b(G)=s$.

All declarations below are in the `CriticalSets` namespace.

| Paper | Lean declaration | What to check |
| --- | --- | --- |
| Theorem 1.1 | [`main`](CriticalSets.lean#L55) | Two-sided bounds with real powers |
| Theorem 1.1, triangle-free case | [`triangle_main`](CriticalSets.lean#L75) | Triangle-free witnesses at every sufficiently large order |
| Integer form | [`order_of_growth`](CriticalSets/Orders.lean#L74) | Attainment and bounds using natural powers |
| Theorem 1.2(i) | [`Regular.necessary`](CriticalSets/RegularNecessary.lean#L35) | Minimum degree and order constraints |
| Theorem 1.2(ii) | [`Regular.sufficient`](CriticalSets/Prescribed.lean#L12) | Existence for prescribed order, degree and threshold |
| Theorem 1.2, both directions | [`Regular.theorem_1_2`](CriticalSets/Statement.lean#L10) | Full statement in terms of Mathlib's simple graphs |

The parameter shift matters. [`Qualifies G q s`](CriticalSets/Parameters.lean#L15) takes $q=k-1$ and requires that deleting **fewer than** $s$ edges preserves the chromatic number. Thus the guaranteed tolerance is $r=s-1$. [`Regular.Exact`](CriticalSets/RegularExact.lean#L49) also requires a set of exactly $s$ edges that lowers the chromatic number. The [final statement](CriticalSets/Statement.lean) expresses this minimum directly with `IsLeast`.

The formal proofs use variants of the constructions in the paper. In particular, the regular construction uses groups of size $2s$ and sends only the first $s$ members to each ordinary core grid. The paper's *Formal verification* section explains the correspondence.

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan), Git, Bash and Python 3. Run these commands from a shell with Elan on the path.

```sh
git clone https://github.com/yuhangshi888/erdos-944-lean.git
cd erdos-944-lean
bash verify.sh
```

[The toolchain](lean-toolchain) selects Lean 4.35.0. [The manifest](lake-manifest.json) pins Mathlib at [`56a005855e`](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and records all dependency revisions. The first run downloads dependencies and the Mathlib cache. To reuse a matching local cache, set `MATHLIB_PACKAGES` to the absolute path of its `.lake/packages` directory.

[`verify.sh`](verify.sh) checks the dependency revisions, compiles 80 library modules in a fresh temporary directory with warnings treated as errors, runs [`Audit.lean`](Audit.lean), and replays the project with `leanchecker`. The audit checks the axiom dependencies of 62 declarations against explicit expected lists drawn from `propext`, `Classical.choice` and `Quot.sound`.

The following command adds a paranoid replay and a fresh replay of the complete dependency closure.

```sh
REPLAY_PARANOID=1 REPLAY_FRESH=1 bash verify.sh
```

To inspect the proofs in a Lean editor, build the library in place.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

## Citation

For the mathematical results, cite the [preprint](https://doi.org/10.5281/zenodo.25395596). To cite the formalization, use the metadata in [CITATION.cff](CITATION.cff) and include the commit hash of the version you checked. Run `git rev-parse HEAD` to obtain it.
