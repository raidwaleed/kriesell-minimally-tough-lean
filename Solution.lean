module

public import KriesellToughness.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import KriesellToughness.GeneralizedKriesell
import KriesellToughness.KatonaSolteszVarga

/-!
# Solution: Minimally Tough Graphs (MathOverflow 210811)

Machine-checked, sorry-free proofs of the two solved theorems from `Challenge.lean`
(corresponding to `FormalConjectures/Mathoverflow/210811.lean` in
`google-deepmind/formal-conjectures`, commit `339eb89`).

*References:*
- [mathoverflow/210811](https://mathoverflow.net/questions/210811)
  asked by user [*Daniel Soltész*](https://mathoverflow.net/users/38267/daniel-solt%c3%a9sz)
- [KSV18] Katona, Gyula Y. and Soltész, Dániel and Varga, Kitti, *Properties of minimally
  $t$-tough graphs*. Discrete Math. 341 (2018), 221–231.
  [arXiv:1604.02746](https://arxiv.org/abs/1604.02746)
- [KaVa18] Katona, Gyula Y. and Varga, Kitti, *Minimal toughness in special graph classes*.
  [arXiv:1802.00055](https://arxiv.org/abs/1802.00055)
- [ZhSu24] Zheng, Wei and Sun, Lei, *Disproof of a conjecture on minimally $t$-tough graphs*.
  Discrete Math. 347 (2024), 113982.
- [Ha25] Hasanvand, Morteza, *On the existence of minimally tough graphs having large minimum
  degrees*. [arXiv:2505.08131](https://arxiv.org/abs/2505.08131)
-/

@[expose] public section

open SimpleGraph

namespace Mathoverflow210811

/--
Katona, Soltész and Varga [KSV18, Theorem 1.7] proved that every minimally $1$-tough graph on
$n$ vertices has a vertex of degree at most $\frac{n}{3} + 1$.
-/
theorem kriesell_conjecture.variants.katona_soltesz_varga (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1 :=
  katona_soltesz_varga_proof V G hG

/--
The generalised Kriesell conjecture of Katona and Varga [KaVa18] says that every minimally
$t$-tough graph has a vertex of degree $\lceil 2t \rceil$, for every $t > 0$. Zheng and Sun
[ZhSu24] disproved it (see also [Ha25]).
-/
theorem generalized_kriesell_conjecture_false :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ :=
  generalized_kriesell_conjecture_false_proof

end Mathoverflow210811
