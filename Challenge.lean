module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Challenge: Minimally Tough Graphs (MathOverflow 210811)

Verbatim definitions and solved theorem statements from
`google-deepmind/formal-conjectures` (`FormalConjectures/Mathoverflow/210811.lean`,
commit `339eb89`):

1. **Katona–Soltész–Varga [KSV18, Theorem 1.7]**: every minimally $1$-tough graph on
   $n$ vertices has a vertex of degree at most $n / 3 + 1$.
2. **Disproof of the generalized Kriesell conjecture [ZhSu24, Ha25]**: it is not true
   that every minimally $t$-tough graph ($t > 0$) has a vertex of degree $\lceil 2t \rceil$.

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

variable {V : Type*}

/-- The number of connected components of the graph $G - S$ obtained from $G$ by deleting the
vertices in $S$. -/
noncomputable def numComponents (G : SimpleGraph V) (S : Set V) : ℕ :=
  Nat.card (G.induce Sᶜ).ConnectedComponent

/-- A graph $G$ is $t$-tough if deleting any set $S$ of vertices that disconnects the graph
leaves at most $|S| / t$ components, that is, $t \cdot c(G - S) \leq |S|$ whenever
$c(G - S) > 1$ [KaVa18]. -/
def IsTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∀ S : Set V, 1 < numComponents G S → t * numComponents G S ≤ S.ncard

/-- The toughness of $G$ is $t$: the graph is $t$-tough, but not $t'$-tough for any $t' > t$. -/
def HasToughness (G : SimpleGraph V) (t : ℝ) : Prop :=
  IsTough G t ∧ ∀ t' > t, ¬ IsTough G t'

/-- A graph $G$ is minimally $t$-tough if the toughness of $G$ is $t$ and the deletion of any
edge from $G$ decreases the toughness [KSV18]. -/
def IsMinimallyTough (G : SimpleGraph V) (t : ℝ) : Prop :=
  HasToughness G t ∧ ∀ e ∈ G.edgeSet, ¬ IsTough (G.deleteEdges {e}) t

/--
Katona, Soltész and Varga [KSV18, Theorem 1.7] proved that every minimally $1$-tough graph on
$n$ vertices has a vertex of degree at most $\frac{n}{3} + 1$.
-/
theorem kriesell_conjecture.variants.katona_soltesz_varga (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1 := by
  sorry

/--
The generalised Kriesell conjecture of Katona and Varga [KaVa18] says that every minimally
$t$-tough graph has a vertex of degree $\lceil 2t \rceil$, for every $t > 0$. Zheng and Sun
[ZhSu24] disproved it (see also [Ha25]).
-/
theorem generalized_kriesell_conjecture_false :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ := by
  sorry

end Mathoverflow210811
