module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Card

/-!
# Definitions for Minimally Tough Graphs

Exact definitions matching `Challenge.lean` and `FormalConjectures/Mathoverflow/210811.lean`.

*References:*
- [KSV18] Katona, Gyula Y. and Soltész, Dániel and Varga, Kitti, *Properties of minimally
  $t$-tough graphs*. Discrete Math. 341 (2018), 221–231.
  [arXiv:1604.02746](https://arxiv.org/abs/1604.02746)
- [KaVa18] Katona, Gyula Y. and Varga, Kitti, *Minimal toughness in special graph classes*.
  [arXiv:1802.00055](https://arxiv.org/abs/1802.00055)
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

lemma natCard_le_one_of_subsingleton {α : Type*} [Subsingleton α] : Nat.card α ≤ 1 := by
  by_cases h : Nonempty α
  · obtain ⟨a⟩ := h
    have : Unique α := { default := a, uniq := fun _ => Subsingleton.elim _ _ }
    rw [Nat.card_unique]
  · have : IsEmpty α := not_nonempty_iff.mp h
    simp

lemma isTough_top (t : ℝ) : IsTough (⊤ : SimpleGraph V) t := by
  intro S hS
  exfalso
  have hsub : Subsingleton ((⊤ : SimpleGraph V).induce Sᶜ).ConnectedComponent := by
    refine ⟨fun c d => ?_⟩
    induction c using ConnectedComponent.ind with | _ v =>
    induction d using ConnectedComponent.ind with | _ w =>
    by_cases hvw : v = w
    · rw [hvw]
    · exact ConnectedComponent.sound
        (Adj.reachable (by simpa [Subtype.ext_iff] using hvw))
  have : numComponents (⊤ : SimpleGraph V) S ≤ 1 := natCard_le_one_of_subsingleton
  omega

lemma not_isMinimallyTough_top (t : ℝ) : ¬ IsMinimallyTough (⊤ : SimpleGraph V) t :=
  fun h => h.1.2 (t + 1) (lt_add_one t) (isTough_top (t + 1))

end Mathoverflow210811
