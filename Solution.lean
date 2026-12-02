import KriesellToughness.Defs
import KriesellToughness.GeneralizedKriesell
import KriesellToughness.KatonaSolteszVarga

/-!
# Solution: Minimally Tough Graphs (MathOverflow 210811)

Machine-checked, sorry-free proofs of the two solved theorems from `Challenge.lean`
(corresponding to `FormalConjectures/Mathoverflow/210811.lean` in
`google-deepmind/formal-conjectures`).
-/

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
