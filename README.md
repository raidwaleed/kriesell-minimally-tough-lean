# Minimally Tough Graphs in Lean 4 (MathOverflow 210811)

Machine-checked Lean 4 proofs of the two solved theorems in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/Mathoverflow/210811.lean`, commit `339eb89`):

1. **`Mathoverflow210811.kriesell_conjecture.variants.katona_soltesz_varga`**
   (Katona–Soltész–Varga, *Discrete Math.* 341 (2018), Theorem 1.7; [arXiv:1604.02746](https://arxiv.org/abs/1604.02746)):
   Every minimally $1$-tough finite simple graph on $n$ vertices has a vertex of degree at most $n/3 + 1$.
2. **`Mathoverflow210811.generalized_kriesell_conjecture_false`**
   (disproof of Katona–Varga 2018; cf. Zheng–Sun 2024 and Hasanvand [arXiv:2505.08131](https://arxiv.org/abs/2505.08131)):
   It is not true that every minimally $t$-tough graph ($t > 0$) has a vertex of degree $\lceil 2t \rceil$.

The two genuinely open problems in `210811.lean` (`mathoverflow_210811` and `kriesell_conjecture`) remain open and are not claimed here.

## Proof Highlights

* **Generalized Kriesell disproof (`KriesellToughness/GeneralizedKriesell.lean`):**
  Uses the 10-vertex, 4-regular $2$-blowup of $C_5$ on `ZMod 5 × Bool` (isomorphic to $\operatorname{Circ}(10, \{1, 4\})$), which is edge-transitive and minimally $4/3$-tough ($\delta = 4 > 3 = \lceil 2 \cdot 4/3 \rceil$). Toughness is proved conceptually by case-splitting on the number of surviving parts in $\mathbb{Z}/5\mathbb{Z}$, and both the upper bound and edge-minimality follow from explicit cutsets leaving isolated vertices.
* **Katona–Soltész–Varga theorem (`KriesellToughness/KatonaSolteszVarga.lean`):**
  Follows the structure of [arXiv:1604.02746] (Claim 2.1, Lemma 2.3, Lemma 2.5, and the open-neighborhood / component-representative finale), with two simplifications:
  * In Case 1 of Lemma 2.3 ($2 \le k \le n/3$), monotonicity of $f_n(k)$ is replaced by a direct quadratic inequality.
  * In Case 2 of Lemma 2.3 ($k(e) = 1$), the appeal to the general Häggkvist–Nicoghossian theorem (1981) is bypassed completely: under $\delta(G) > n/3 + 1$, both components $C_1, C_2$ of $(G - e) - \{w\}$ satisfy $|C_i| < 2n/3 - 2$, forcing $\deg_{G[C_i]}(x) + \deg_{G[C_i]}(y) \ge |C_i| + 1$ for every distinct pair in $C_i$. We formalize **Ore's Hamilton-connectedness theorem (1963)** directly and glue Hamiltonian paths across $C_1$ and $C_2$ into a Hamiltonian cycle of $G$, contradicting minimal $1$-toughness.

## Repository Layout (Palomar-ready)

* `Challenge.lean` — Minimal, self-contained statement of record (verbatim definitions and statements from `FormalConjectures/Mathoverflow/210811.lean`).
* `Solution.lean` — Sorry-free proofs of the exact `Challenge.lean` declarations.
* `KriesellToughness/Defs.lean` — Definitions of `numComponents`, `IsTough`, `HasToughness`, `IsMinimallyTough`.
* `KriesellToughness/GeneralizedKriesell.lean` — Proof of `generalized_kriesell_conjecture_false`.
* `KriesellToughness/KatonaSolteszVarga.lean` — Proof of `kriesell_conjecture.variants.katona_soltesz_varga` (including Ore's Hamilton-connectedness theorem).
* `formalization.yaml` — Palomar metadata (fill in `authors` and `responsible_maintainers` before submitting).
* `comparator.json` — Configuration for `leanprover/comparator`.

## Building & Verifying

```bash
lake exe cache get
lake build
```

Verify axioms:

```bash
printf 'import Solution\n#print axioms Mathoverflow210811.generalized_kriesell_conjecture_false\n#print axioms Mathoverflow210811.kriesell_conjecture.variants.katona_soltesz_varga\n' | lake env lean --stdin
```

Both theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Next Steps for Palomar + `formal-conjectures`

1. Update `authors` and `responsible_maintainers` in `formalization.yaml` (and add any AI-assistance disclosure you prefer).
2. Push this repository to a public GitHub repo and submit the commit hash at <https://submit.palomar-registry.org/>.
3. Once registered, open a small PR on `google-deepmind/formal-conjectures` adding `@[formal_proof using lean4 at "https://palomar-registry.org/entry.html?id=..."]` to the two solved theorems in `FormalConjectures/Mathoverflow/210811.lean`.
