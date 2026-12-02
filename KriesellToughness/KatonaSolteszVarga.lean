module

public import KriesellToughness.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Quotient
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Katona–Soltész–Varga [KSV18, Theorem 1.7]

Every minimally $1$-tough graph on $n$ vertices has a vertex of degree at most $n / 3 + 1$.

Rather than formalizing the full Häggkvist–Nicoghossian theorem (1981), we handle Case 2 of
Lemma 2.3 ($k(e) = 1$) directly via Ore's Hamilton-connectedness theorem (1963), gluing
Hamiltonian paths in the two components of $(G - e) - \{w\}$ into a Hamiltonian cycle of $G$.
-/

open SimpleGraph

namespace Mathoverflow210811

private def HasHamCycle {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (hn : 3 ≤ n) (c : Fin n ≃ V),
    ∀ i : Fin n, G.Adj (c i) (c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)

private lemma isTough_one_of_hasHamCycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hC : HasHamCycle G) : IsTough G 1 := by
  classical
  obtain ⟨n, hn, c, hadj⟩ := hC
  intro S hS
  rw [one_mul]
  have hS_ne : S.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    subst hE
    have hsub : Subsingleton (G.induce (∅ : Set V)ᶜ).ConnectedComponent := by
      refine ⟨fun x y => ?_⟩
      induction x using ConnectedComponent.ind with | _ u =>
      induction y using ConnectedComponent.ind with | _ v =>
      -- Every vertex is reachable from c 0 along the cycle
      have hreach0 : ∀ k : ℕ, (hk : k < n) →
          (G.induce (∅ : Set V)ᶜ).Reachable ⟨c ⟨0, by omega⟩, by simp⟩ ⟨c ⟨k, hk⟩, by simp⟩ := by
        intro k
        induction k with
        | zero => intro _; exact Reachable.refl _
        | succ k ih =>
          intro hk
          have hk' : k < n := by omega
          have hstep : (G.induce (∅ : Set V)ᶜ).Adj ⟨c ⟨k, hk'⟩, by simp⟩ ⟨c ⟨k + 1, hk⟩, by simp⟩ := by
            have := hadj ⟨k, hk'⟩
            have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt hk
            simpa [hmod] using this
          exact (ih hk').trans hstep.reachable
      have hu := hreach0 (c.symm u.1).val (c.symm u.1).isLt
      have hv := hreach0 (c.symm v.1).val (c.symm v.1).isLt
      have hu' : (⟨c (c.symm u.1), by simp⟩ : ↥(∅ : Set V)ᶜ) = u := Subtype.ext (c.apply_symm_apply u.1)
      have hv' : (⟨c (c.symm v.1), by simp⟩ : ↥(∅ : Set V)ᶜ) = v := Subtype.ext (c.apply_symm_apply v.1)
      rw [Fin.eta, hu'] at hu
      rw [Fin.eta, hv'] at hv
      exact ConnectedComponent.sound (hu.symm.trans hv)
    have : numComponents G ∅ ≤ 1 := natCard_le_one_of_subsingleton
    omega
  -- For each component of G - S, walk forward along c until hitting S for the first time.
  let H := G.induce Sᶜ
  have hex : ∀ comp : H.ConnectedComponent,
      ∃ i : Fin n, ∃ hi : c i ∉ S,
        H.connectedComponentMk ⟨c i, hi⟩ = comp ∧
        c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ ∈ S := by
    intro comp
    induction comp using ConnectedComponent.ind with | _ u =>
    obtain ⟨s₀, hs₀⟩ := hS_ne
    let i₀ := (c.symm u.1).val
    let j₀ := (c.symm s₀).val
    have hex_m : ∃ m : ℕ, c ⟨(i₀ + m) % n, Nat.mod_lt _ (by omega)⟩ ∈ S := by
      refine ⟨(j₀ + n - i₀) % n, ?_⟩
      have hmod : (i₀ + (j₀ + n - i₀) % n) % n = j₀ := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hi0 : i₀ < n := (c.symm u.1).isLt
        have hj0 : j₀ < n := (c.symm s₀).isLt
        have heq : i₀ + (j₀ + n - i₀) = j₀ + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
      have hfin : (⟨(i₀ + (j₀ + n - i₀) % n) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = c.symm s₀ :=
        Fin.ext hmod
      rw [hfin, c.apply_symm_apply]
      exact hs₀
    let m := Nat.find hex_m
    have hm_mem : c ⟨(i₀ + m) % n, Nat.mod_lt _ (by omega)⟩ ∈ S := Nat.find_spec hex_m
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have hfin : (⟨(i₀ + m) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = c.symm u.1 := by
        apply Fin.ext; dsimp only
        rw [hm0, Nat.add_zero, Nat.mod_eq_of_lt (c.symm u.1).isLt]
      rw [hfin, c.apply_symm_apply] at hm_mem
      exact u.2 hm_mem
    have hreach : ∀ t : ℕ, t < m →
        ∃ ht : c ⟨(i₀ + t) % n, Nat.mod_lt _ (by omega)⟩ ∉ S,
          H.Reachable u ⟨c ⟨(i₀ + t) % n, Nat.mod_lt _ (by omega)⟩, ht⟩ := by
      intro t
      induction t with
      | zero =>
        intro _
        have hfin : (⟨(i₀ + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = c.symm u.1 := by
          apply Fin.ext; dsimp only
          rw [Nat.add_zero, Nat.mod_eq_of_lt (c.symm u.1).isLt]
        have heq : c ⟨(i₀ + 0) % n, Nat.mod_lt _ (by omega)⟩ = u.1 := by
          rw [hfin, c.apply_symm_apply]
        refine ⟨by rw [heq]; exact u.2, ?_⟩
        have : (⟨c ⟨(i₀ + 0) % n, Nat.mod_lt _ (by omega)⟩, by rw [heq]; exact u.2⟩ : ↥Sᶜ) = u :=
          Subtype.ext heq
        rw [this]
      | succ t ih =>
        intro ht
        obtain ⟨ht', hr⟩ := ih (by omega)
        have hnot : c ⟨(i₀ + (t + 1)) % n, Nat.mod_lt _ (by omega)⟩ ∉ S :=
          Nat.find_min hex_m ht
        refine ⟨hnot, hr.trans (Adj.reachable ?_)⟩
        have hstep := hadj ⟨(i₀ + t) % n, Nat.mod_lt _ (by omega)⟩
        have hmod : ((i₀ + t) % n + 1) % n = (i₀ + (t + 1)) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [H, hmod] using hstep
    obtain ⟨hm1_not, hr⟩ := hreach (m - 1) (by omega)
    refine ⟨⟨(i₀ + (m - 1)) % n, Nat.mod_lt _ (by omega)⟩, hm1_not,
      (ConnectedComponent.sound hr).symm, ?_⟩
    have hmod : ((i₀ + (m - 1)) % n + 1) % n = (i₀ + m) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    simpa [hmod] using hm_mem
  let φ : H.ConnectedComponent → ↥S := fun comp =>
    let i := (hex comp).choose
    ⟨c ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩, (hex comp).choose_spec.choose_spec.2⟩
  have hφ_inj : Function.Injective φ := by
    intro comp₁ comp₂ heq
    have hval : c ⟨((hex comp₁).choose.val + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        c ⟨((hex comp₂).choose.val + 1) % n, Nat.mod_lt _ (by omega)⟩ :=
      congrArg Subtype.val heq
    have hfin : (⟨((hex comp₁).choose.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨((hex comp₂).choose.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := c.injective hval
    have hmod : ((hex comp₁).choose.val + 1) % n = ((hex comp₂).choose.val + 1) % n :=
      congrArg Fin.val hfin
    have hi : (hex comp₁).choose = (hex comp₂).choose := by
      apply Fin.ext
      have h1 := (hex comp₁).choose.isLt
      have h2 := (hex comp₂).choose.isLt
      by_cases h1' : (hex comp₁).choose.val + 1 < n <;>
        by_cases h2' : (hex comp₂).choose.val + 1 < n
      · rw [Nat.mod_eq_of_lt h1', Nat.mod_eq_of_lt h2'] at hmod; omega
      · have : (hex comp₂).choose.val + 1 = n := by omega
        rw [Nat.mod_eq_of_lt h1', this, Nat.mod_self] at hmod; omega
      · have : (hex comp₁).choose.val + 1 = n := by omega
        rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2'] at hmod; omega
      · omega
    have h1 := (hex comp₁).choose_spec.choose_spec.1
    have h2 := (hex comp₂).choose_spec.choose_spec.1
    rw [← h1, ← h2]
    congr 1
    exact Subtype.ext (congrArg c hi)
  have hcard : numComponents G S ≤ S.ncard := by
    have := Nat.card_le_card_of_injective φ hφ_inj
    exact this
  exact_mod_cast hcard

private lemma not_hasHamCycle_of_minTough {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) (hdeg : ∀ v, 3 ≤ G.degree v) :
    ¬ HasHamCycle G := by
  classical
  rintro ⟨n, hn, c, hadj⟩
  let v₀ := c ⟨0, by omega⟩
  let v₁ := c ⟨1, by omega⟩
  let vn := c ⟨n - 1, by omega⟩
  have h3 : 3 ≤ (G.neighborFinset v₀).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg v₀
  have hsub : ¬ G.neighborFinset v₀ ⊆ ({v₁, vn} : Finset V) := by
    intro h
    have := (Finset.card_le_card h).trans (Finset.card_le_two)
    omega
  rw [Finset.not_subset] at hsub
  obtain ⟨u, hu_mem, hu_not⟩ := hsub
  have huv : G.Adj v₀ u := (SimpleGraph.mem_neighborFinset G v₀ u).mp hu_mem
  have hu1 : u ≠ v₁ := by intro h; exact hu_not (by simp [h])
  have hun : u ≠ vn := by intro h; exact hu_not (by simp [h])
  have hC' : HasHamCycle (G.deleteEdges {s(v₀, u)}) := by
    refine ⟨n, hn, c, fun i => ⟨hadj i, ?_⟩⟩
    intro hbad
    rw [SimpleGraph.fromEdgeSet_adj] at hbad
    rcases Set.mem_singleton_iff.mp hbad.1 with heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hi0, hi1⟩ | ⟨hi1, hi0⟩
    · have hi : i = ⟨0, by omega⟩ := c.injective hi0
      subst hi
      have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      have : v₁ = u := by simpa [v₁, hmod] using hi1
      exact hu1 this.symm
    · have hi' : (⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨0, by omega⟩ :=
        c.injective hi0
      have hmod : (i.val + 1) % n = 0 := congrArg Fin.val hi'
      have hi_val : i.val = n - 1 := by
        have := i.isLt
        by_cases hlt : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
        · omega
      have hi : i = ⟨n - 1, by omega⟩ := Fin.ext hi_val
      rw [hi] at hi1
      exact hun hi1.symm
  exact hG.2 s(v₀, u) huv (isTough_one_of_hasHamCycle hC')

private def HasHamPath {W : Type*} [Fintype W] (H : SimpleGraph W) (s t : W) : Prop :=
  ∃ (m : ℕ) (hm : 2 ≤ m) (p : Fin m ≃ W),
    p ⟨0, by omega⟩ = s ∧
    p ⟨m - 1, by omega⟩ = t ∧
    ∀ i : ℕ, (hi : i + 1 < m) → H.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩)

private def revSeg (m a b : ℕ) (hb : b < m) : Equiv.Perm (Fin m) :=
  Function.Involutive.toPerm
    (fun x : Fin m => if h : a ≤ x.val ∧ x.val ≤ b then ⟨a + b - x.val, by omega⟩ else x)
    (by
      intro x
      by_cases h : a ≤ x.val ∧ x.val ≤ b
      · simp only [dif_pos h]
        have h' : a ≤ a + b - x.val ∧ a + b - x.val ≤ b := by omega
        simp only [dif_pos h']
        apply Fin.ext; dsimp only; omega
      · simp only [dif_neg h])

private lemma revSeg_apply (m a b : ℕ) (hb : b < m) (x : Fin m) :
    revSeg m a b hb x = if h : a ≤ x.val ∧ x.val ≤ b then ⟨a + b - x.val, by omega⟩ else x :=
  rfl

private theorem ore_hamilton_connected {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : 3 ≤ Fintype.card W)
    (hore : ∀ x y : W, x ≠ y → ¬ H.Adj x y → Fintype.card W + 1 ≤ H.degree x + H.degree y) :
    ∀ s t : W, s ≠ t → HasHamPath H s t := by
  classical
  -- Generalize H so we can do strong induction on missing edges (using ncard to avoid DecidableRel mismatches)
  intro s t hst
  suffices ∀ (d : ℕ) (G : SimpleGraph W),
      Fintype.card (Sym2 W) - G.edgeSet.ncard = d →
      (∀ x y : W, x ≠ y → ¬ G.Adj x y →
        Fintype.card W + 1 ≤ (G.neighborSet x).ncard + (G.neighborSet y).ncard) →
      HasHamPath G s t by
    refine this _ H rfl (fun x y hxy hn => ?_)
    have hnx : (H.neighborSet x).ncard = H.degree x := by
      rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1
    have hny : (H.neighborSet y).ncard = H.degree y := by
      rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1
    rw [hnx, hny]
    exact hore x y hxy hn
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro G hd hGore
    by_contra hno
    -- If G = ⊤, construct a Hamiltonian path directly from s to t.
    by_cases htop : ∀ x y : W, x ≠ y → G.Adj x y
    · let m := Fintype.card W
      have hm : 3 ≤ m := hcard
      let e0 : Fin m ≃ W := (Fintype.equivFin W).symm
      -- Swap s to 0, then t to m - 1
      let e1 : Fin m ≃ W := (Equiv.swap ⟨0, by omega⟩ (e0.symm s)).trans e0
      have he1_0 : e1 ⟨0, by omega⟩ = s := by simp [e1]
      have ht_ne0 : e1.symm t ≠ ⟨0, by omega⟩ := by
        intro h
        have := congrArg e1 h
        rw [e1.apply_symm_apply, he1_0] at this
        exact hst this.symm
      let e2 : Fin m ≃ W := (Equiv.swap ⟨m - 1, by omega⟩ (e1.symm t)).trans e1
      have he2_0 : e2 ⟨0, by omega⟩ = s := by
        have h0ne1 : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp only at this; omega
        simp only [e2, Equiv.trans_apply]
        rw [Equiv.swap_apply_of_ne_of_ne h0ne1 ht_ne0.symm, he1_0]
      have he2_last : e2 ⟨m - 1, by omega⟩ = t := by simp [e2]
      refine hno ⟨m, by omega, e2, he2_0, he2_last, fun i hi => htop _ _ ?_⟩
      intro h
      have := congrArg Fin.val (e2.injective h)
      dsimp only at this; omega
    · push Not at htop
      obtain ⟨a, b, hab_ne, hab_nadj⟩ := htop
      -- Add edge s(a, b) to G to form G'
      let G' : SimpleGraph W := G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}
      have hG_le : G ≤ G' := le_sup_left
      have hG'_adj : ∀ x y, G'.Adj x y ↔ G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        intro x y
        simp only [G', SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff,
          Sym2.eq_iff]
        constructor
        · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab_ne⟩
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab_ne.symm⟩
      have hstrict : G.edgeSet ⊂ G'.edgeSet := by
        rw [Set.ssubset_iff_subset_ne]
        refine ⟨SimpleGraph.edgeSet_mono hG_le, fun heq => ?_⟩
        have hmem : s(a, b) ∈ G'.edgeSet := (hG'_adj a b).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        rw [← heq] at hmem
        exact hab_nadj hmem
      have hcard_lt : G.edgeSet.ncard < G'.edgeSet.ncard :=
        Set.ncard_lt_ncard hstrict (Set.toFinite _)
      have hcard_le : G'.edgeSet.ncard ≤ Fintype.card (Sym2 W) := by
        rw [Set.ncard_eq_toFinset_card']; exact Finset.card_le_univ _
      have hd' : Fintype.card (Sym2 W) - G'.edgeSet.ncard < d := by omega
      have hG'ore : ∀ x y : W, x ≠ y → ¬ G'.Adj x y →
          Fintype.card W + 1 ≤ (G'.neighborSet x).ncard + (G'.neighborSet y).ncard := by
        intro x y hxy hnadj
        have h1 : (G.neighborSet x).ncard ≤ (G'.neighborSet x).ncard :=
          Set.ncard_le_ncard (fun z hz => hG_le hz) (Set.toFinite _)
        have h2 : (G.neighborSet y).ncard ≤ (G'.neighborSet y).ncard :=
          Set.ncard_le_ncard (fun z hz => hG_le hz) (Set.toFinite _)
        have h3 := hGore x y hxy (fun h => hnadj (hG_le h))
        omega
      obtain ⟨m, hm, p, hp0, hplast, hpadj⟩ := ih _ hd' G' rfl hG'ore
      have hm_eq : m = Fintype.card W := by
        have := Fintype.card_congr p
        simpa using this
      -- The Hamiltonian path p in G' cannot live entirely in G, so some step uses edge {a, b}.
      have hex_k : ∃ k : ℕ, ∃ hk : k + 1 < m, ¬ G.Adj (p ⟨k, by omega⟩) (p ⟨k + 1, hk⟩) := by
        by_contra hall
        push Not at hall
        exact hno ⟨m, hm, p, hp0, hplast, hall⟩
      obtain ⟨k, hk, hk_nadj⟩ := hex_k
      -- WLOG p k = a and p (k+1) = b (since p k and p (k+1) are {a, b}).
      have hstep_ab : (p ⟨k, by omega⟩ = a ∧ p ⟨k + 1, hk⟩ = b) ∨
          (p ⟨k, by omega⟩ = b ∧ p ⟨k + 1, hk⟩ = a) := by
        rcases (hG'_adj _ _).mp (hpadj k hk) with h | h | h
        · exact absurd h hk_nadj
        · exact Or.inl h
        · exact Or.inr h
      -- Every OTHER step i ≠ k of p is an edge of G!
      have hother : ∀ i : ℕ, (hi : i + 1 < m) → i ≠ k →
          G.Adj (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩) := by
        intro i hi hik
        rcases (hG'_adj _ _).mp (hpadj i hi) with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        · exfalso
          rcases hstep_ab with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
          · have : i = k := congrArg Fin.val (p.injective (h1.trans hk1.symm))
            exact hik this
          · have hi1 : i = k + 1 := congrArg Fin.val (p.injective (h1.trans hk2.symm))
            have hi2 : i + 1 = k := congrArg Fin.val (p.injective (h2.trans hk1.symm))
            omega
        · exfalso
          rcases hstep_ab with ⟨hk1, hk2⟩ | ⟨hk1, hk2⟩
          · have hi1 : i = k + 1 := congrArg Fin.val (p.injective (h1.trans hk2.symm))
            have hi2 : i + 1 = k := congrArg Fin.val (p.injective (h2.trans hk1.symm))
            omega
          · have : i = k := congrArg Fin.val (p.injective (h1.trans hk1.symm))
            exact hik this
      -- Rename u := p k, v := p (k+1) so we don't duplicate the two cases of hstep_ab
      let u := p ⟨k, by omega⟩
      let v := p ⟨k + 1, hk⟩
      have huv_ne : u ≠ v := by
        intro h; have := congrArg Fin.val (p.injective h); dsimp only at this; omega
      have huv_nadj : ¬ G.Adj u v := hk_nadj
      have hdeg_sum : m + 1 ≤ G.degree u + G.degree v := by
        have hnu : (G.neighborSet u).ncard = G.degree u := by
          rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1
        have hnv : (G.neighborSet v).ncard = G.degree v := by
          rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]; congr 1
        rw [hm_eq, ← hnu, ← hnv]; exact hGore u v huv_ne huv_nadj
      -- Left sets A_L, B_L ⊆ Finset.range k
      let AL := (Finset.range k).filter (fun i => ∃ hi : i < m, G.Adj (p ⟨i, hi⟩) u)
      let BL := (Finset.range k).filter (fun i => ∃ hi : i + 1 < m, G.Adj (p ⟨i + 1, hi⟩) v)
      -- Right sets A_R, B_R ⊆ Finset.Ico (k + 2) m
      let AR := (Finset.Ico (k + 2) m).filter (fun i => ∃ hi : i - 1 < m, G.Adj (p ⟨i - 1, hi⟩) u)
      let BR := (Finset.Ico (k + 2) m).filter (fun i => ∃ hi : i < m, G.Adj (p ⟨i, hi⟩) v)
      -- Disjointness of AL and BL via revSeg m (i + 1) k
      have hdisjL : Disjoint AL BL := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hiA).1
        obtain ⟨hi1, hadjA⟩ := (Finset.mem_filter.mp hiA).2
        obtain ⟨hi2, hadjB⟩ := (Finset.mem_filter.mp hiB).2
        let σ := revSeg m (i + 1) k (by omega)
        let q : Fin m ≃ W := σ.trans p
        refine hno ⟨m, hm, q, ?_, ?_, ?_⟩
        · simp only [q, Equiv.trans_apply, σ, revSeg_apply]
          have h0 : ¬ (i + 1 ≤ (⟨0, by omega⟩ : Fin m).val ∧ (⟨0, by omega⟩ : Fin m).val ≤ k) := by
            simp
          rw [dif_neg h0]; exact hp0
        · simp only [q, Equiv.trans_apply, σ, revSeg_apply]
          have hlast : ¬ (i + 1 ≤ (⟨m - 1, by omega⟩ : Fin m).val ∧
              (⟨m - 1, by omega⟩ : Fin m).val ≤ k) := by
            simp; omega
          rw [dif_neg hlast]; exact hplast
        · intro j hj
          simp only [q, Equiv.trans_apply, σ, revSeg_apply]
          by_cases hj1 : j < i
          · have ha : ¬ (i + 1 ≤ j ∧ j ≤ k) := by omega
            have hb : ¬ (i + 1 ≤ j + 1 ∧ j + 1 ≤ k) := by omega
            rw [dif_neg ha, dif_neg hb]
            exact hother j hj (by omega)
          · by_cases hj2 : j = i
            · have ha : ¬ (i + 1 ≤ j ∧ j ≤ k) := by omega
              have hb : i + 1 ≤ j + 1 ∧ j + 1 ≤ k := by omega
              rw [dif_neg ha, dif_pos hb]
              have hidx1 : (⟨j, by omega⟩ : Fin m) = ⟨i, hi1⟩ := Fin.ext (by dsimp only; omega)
              have hidx2 : (⟨i + 1 + k - (j + 1), by omega⟩ : Fin m) = ⟨k, by omega⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx1, hidx2]; exact hadjA
            · by_cases hj3 : j < k
              · have ha : i + 1 ≤ j ∧ j ≤ k := by omega
                have hb : i + 1 ≤ j + 1 ∧ j + 1 ≤ k := by omega
                rw [dif_pos ha, dif_pos hb]
                have hstep := hother (i + 1 + k - (j + 1)) (by omega) (by omega)
                have hidx1 : (⟨i + 1 + k - (j + 1) + 1, by omega⟩ : Fin m) =
                    ⟨i + 1 + k - j, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx1] at hstep
                exact hstep.symm
              · by_cases hj4 : j = k
                · have ha : i + 1 ≤ j ∧ j ≤ k := by omega
                  have hb : ¬ (i + 1 ≤ j + 1 ∧ j + 1 ≤ k) := by omega
                  rw [dif_pos ha, dif_neg hb]
                  have hidx1 : (⟨i + 1 + k - j, by omega⟩ : Fin m) = ⟨i + 1, hi2⟩ :=
                    Fin.ext (by dsimp only; omega)
                  have hidx2 : (⟨j + 1, hj⟩ : Fin m) = ⟨k + 1, hk⟩ :=
                    Fin.ext (by dsimp only; omega)
                  rw [hidx1, hidx2]; exact hadjB
                · have ha : ¬ (i + 1 ≤ j ∧ j ≤ k) := by omega
                  have hb : ¬ (i + 1 ≤ j + 1 ∧ j + 1 ≤ k) := by omega
                  rw [dif_neg ha, dif_neg hb]
                  exact hother j hj (by omega)
      -- Disjointness of AR and BR via revSeg m (k + 1) (i - 1)
      have hdisjR : Disjoint AR BR := by
        rw [Finset.disjoint_left]
        intro i hiA hiB
        have him : k + 2 ≤ i ∧ i < m := Finset.mem_Ico.mp (Finset.mem_filter.mp hiA).1
        obtain ⟨hi1, hadjA⟩ := (Finset.mem_filter.mp hiA).2
        obtain ⟨hi2, hadjB⟩ := (Finset.mem_filter.mp hiB).2
        let σ := revSeg m (k + 1) (i - 1) (by omega)
        let q : Fin m ≃ W := σ.trans p
        refine hno ⟨m, hm, q, ?_, ?_, ?_⟩
        · simp only [q, Equiv.trans_apply, σ, revSeg_apply]
          have h0 : ¬ (k + 1 ≤ (⟨0, by omega⟩ : Fin m).val ∧
              (⟨0, by omega⟩ : Fin m).val ≤ i - 1) := by simp
          rw [dif_neg h0]; exact hp0
        · simp only [q, Equiv.trans_apply, σ, revSeg_apply]
          have hlast : ¬ (k + 1 ≤ (⟨m - 1, by omega⟩ : Fin m).val ∧
              (⟨m - 1, by omega⟩ : Fin m).val ≤ i - 1) := by simp; omega
          rw [dif_neg hlast]; exact hplast
        · intro j hj
          simp only [q, Equiv.trans_apply, σ, revSeg_apply]
          by_cases hj1 : j < k
          · have ha : ¬ (k + 1 ≤ j ∧ j ≤ i - 1) := by omega
            have hb : ¬ (k + 1 ≤ j + 1 ∧ j + 1 ≤ i - 1) := by omega
            rw [dif_neg ha, dif_neg hb]
            exact hother j hj (by omega)
          · by_cases hj2 : j = k
            · have ha : ¬ (k + 1 ≤ j ∧ j ≤ i - 1) := by omega
              have hb : k + 1 ≤ j + 1 ∧ j + 1 ≤ i - 1 := by omega
              rw [dif_neg ha, dif_pos hb]
              have hidx1 : (⟨j, by omega⟩ : Fin m) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
              have hidx2 : (⟨k + 1 + (i - 1) - (j + 1), by omega⟩ : Fin m) = ⟨i - 1, hi1⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hidx1, hidx2]; exact hadjA.symm
            · by_cases hj3 : j < i - 1
              · have ha : k + 1 ≤ j ∧ j ≤ i - 1 := by omega
                have hb : k + 1 ≤ j + 1 ∧ j + 1 ≤ i - 1 := by omega
                rw [dif_pos ha, dif_pos hb]
                have hstep := hother (k + 1 + (i - 1) - (j + 1)) (by omega) (by omega)
                have hidx1 : (⟨k + 1 + (i - 1) - (j + 1) + 1, by omega⟩ : Fin m) =
                    ⟨k + 1 + (i - 1) - j, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hidx1] at hstep
                exact hstep.symm
              · by_cases hj4 : j = i - 1
                · have ha : k + 1 ≤ j ∧ j ≤ i - 1 := by omega
                  have hb : ¬ (k + 1 ≤ j + 1 ∧ j + 1 ≤ i - 1) := by omega
                  rw [dif_pos ha, dif_neg hb]
                  have hidx1 : (⟨k + 1 + (i - 1) - j, by omega⟩ : Fin m) =
                      ⟨k + 1, hk⟩ := Fin.ext (by dsimp only; omega)
                  have hidx2 : (⟨j + 1, hj⟩ : Fin m) = ⟨i, hi2⟩ := Fin.ext (by dsimp only; omega)
                  rw [hidx1, hidx2]; exact hadjB.symm
                · have ha : ¬ (k + 1 ≤ j ∧ j ≤ i - 1) := by omega
                  have hb : ¬ (k + 1 ≤ j + 1 ∧ j + 1 ≤ i - 1) := by omega
                  rw [dif_neg ha, dif_neg hb]
                  exact hother j hj (by omega)
      -- Now bound G.degree u ≤ AL.card + AR.card + 1 and G.degree v ≤ BL.card + BR.card + 1
      have hdeg_u : G.degree u ≤ AL.card + AR.card + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        -- Map each neighbor w of u to Finset: either in AL, AR (shifted +1), or {m}
        let f : W → ℕ := fun w =>
          let idx := (p.symm w).val
          if idx < k then idx else if idx < m - 1 then idx + 1 else m
        have hf_maps : ∀ w ∈ G.neighborFinset u, f w ∈ AL ∪ AR ∪ {m} := by
          intro w hw
          have hadj : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw
          let idx := (p.symm w).val
          have hidx_lt : idx < m := (p.symm w).isLt
          have hne_k : idx ≠ k := by
            intro h
            have : w = u := by
              rw [← p.apply_symm_apply w]; exact congrArg p (Fin.ext h)
            exact G.loopless.irrefl u (this ▸ hadj)
          have hne_k1 : idx ≠ k + 1 := by
            intro h
            have : w = v := by
              rw [← p.apply_symm_apply w]; exact congrArg p (Fin.ext h)
            exact huv_nadj (this ▸ hadj)
          have hpw : p ⟨idx, hidx_lt⟩ = w := by simp [idx]
          simp only [f, Finset.mem_union, Finset.mem_singleton]
          by_cases h1 : idx < k
          · rw [if_pos h1]
            left; left
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, hidx_lt, ?_⟩
            rw [hpw]; exact hadj.symm
          · rw [if_neg h1]
            by_cases h2 : idx < m - 1
            · rw [if_pos h2]
              left; right
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
              have hsub : (⟨idx + 1 - 1, by omega⟩ : Fin m) = ⟨idx, hidx_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hsub, hpw]; exact hadj.symm
            · rw [if_neg h2]; right; rfl
        have hf_inj : Set.InjOn f (G.neighborFinset u) := by
          intro w₁ hw₁ w₂ hw₂ heq
          have hadj1 : G.Adj u w₁ := (SimpleGraph.mem_neighborFinset G u w₁).mp hw₁
          have hadj2 : G.Adj u w₂ := (SimpleGraph.mem_neighborFinset G u w₂).mp hw₂
          have hne1 : (p.symm w₁).val ≠ k := by
            intro h
            have hw : w₁ = u := by rw [← p.apply_symm_apply w₁]; exact congrArg p (Fin.ext h)
            exact G.loopless.irrefl u (hw ▸ hadj1)
          have hne2 : (p.symm w₂).val ≠ k := by
            intro h
            have hw : w₂ = u := by rw [← p.apply_symm_apply w₂]; exact congrArg p (Fin.ext h)
            exact G.loopless.irrefl u (hw ▸ hadj2)
          have hlt1 := (p.symm w₁).isLt
          have hlt2 := (p.symm w₂).isLt
          have hval : (p.symm w₁).val = (p.symm w₂).val := by
            simp only [f] at heq
            split_ifs at heq <;> omega
          exact p.symm.injective (Fin.ext hval)
        calc (G.neighborFinset u).card
            ≤ (AL ∪ AR ∪ {m}).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
          _ ≤ (AL ∪ AR).card + ({m} : Finset ℕ).card := Finset.card_union_le _ _
          _ ≤ AL.card + AR.card + 1 := by
              have := Finset.card_union_le AL AR
              simp only [Finset.card_singleton]; omega
      have hdeg_v : G.degree v ≤ BL.card + BR.card + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        let f : W → ℕ := fun w =>
          let idx := (p.symm w).val
          if idx = 0 then m else if idx < k then idx - 1 else idx
        have hf_maps : ∀ w ∈ G.neighborFinset v, f w ∈ BL ∪ BR ∪ {m} := by
          intro w hw
          have hadj : G.Adj v w := (SimpleGraph.mem_neighborFinset G v w).mp hw
          let idx := (p.symm w).val
          have hidx_lt : idx < m := (p.symm w).isLt
          have hne_k : idx ≠ k := by
            intro h
            have : w = u := by
              rw [← p.apply_symm_apply w]; exact congrArg p (Fin.ext h)
            exact huv_nadj (this ▸ hadj).symm
          have hne_k1 : idx ≠ k + 1 := by
            intro h
            have : w = v := by
              rw [← p.apply_symm_apply w]; exact congrArg p (Fin.ext h)
            exact G.loopless.irrefl v (this ▸ hadj)
          have hpw : p ⟨idx, hidx_lt⟩ = w := by simp [idx]
          simp only [f, Finset.mem_union, Finset.mem_singleton]
          by_cases h0 : idx = 0
          · rw [if_pos h0]; right; rfl
          · rw [if_neg h0]
            by_cases h1 : idx < k
            · rw [if_pos h1]
              left; left
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, ?_⟩
              have hsub : (⟨idx - 1 + 1, by omega⟩ : Fin m) = ⟨idx, hidx_lt⟩ :=
                Fin.ext (by dsimp only; omega)
              rw [hsub, hpw]; exact hadj.symm
            · rw [if_neg h1]
              left; right
              refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hidx_lt⟩, hidx_lt, ?_⟩
              rw [hpw]; exact hadj.symm
        have hf_inj : Set.InjOn f (G.neighborFinset v) := by
          intro w₁ hw₁ w₂ hw₂ heq
          have hadj1 : G.Adj v w₁ := (SimpleGraph.mem_neighborFinset G v w₁).mp hw₁
          have hadj2 : G.Adj v w₂ := (SimpleGraph.mem_neighborFinset G v w₂).mp hw₂
          have hne1k : (p.symm w₁).val ≠ k := by
            intro h
            have hw : w₁ = u := by rw [← p.apply_symm_apply w₁]; exact congrArg p (Fin.ext h)
            exact huv_nadj (hw ▸ hadj1).symm
          have hne2k : (p.symm w₂).val ≠ k := by
            intro h
            have hw : w₂ = u := by rw [← p.apply_symm_apply w₂]; exact congrArg p (Fin.ext h)
            exact huv_nadj (hw ▸ hadj2).symm
          have hne1k1 : (p.symm w₁).val ≠ k + 1 := by
            intro h
            have hw : w₁ = v := by rw [← p.apply_symm_apply w₁]; exact congrArg p (Fin.ext h)
            exact G.loopless.irrefl v (hw ▸ hadj1)
          have hne2k1 : (p.symm w₂).val ≠ k + 1 := by
            intro h
            have hw : w₂ = v := by rw [← p.apply_symm_apply w₂]; exact congrArg p (Fin.ext h)
            exact G.loopless.irrefl v (hw ▸ hadj2)
          have hlt1 := (p.symm w₁).isLt
          have hlt2 := (p.symm w₂).isLt
          have hval : (p.symm w₁).val = (p.symm w₂).val := by
            simp only [f] at heq
            split_ifs at heq <;> omega
          exact p.symm.injective (Fin.ext hval)
        calc (G.neighborFinset v).card
            ≤ (BL ∪ BR ∪ {m}).card := Finset.card_le_card_of_injOn f hf_maps hf_inj
          _ ≤ (BL ∪ BR).card + ({m} : Finset ℕ).card := Finset.card_union_le _ _
          _ ≤ BL.card + BR.card + 1 := by
              have := Finset.card_union_le BL BR
              simp only [Finset.card_singleton]; omega
      have hL_le : AL.card + BL.card ≤ k := by
        rw [← Finset.card_union_of_disjoint hdisjL]
        calc (AL ∪ BL).card ≤ (Finset.range k).card :=
              Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          _ = k := Finset.card_range k
      have hR_le : AR.card + BR.card ≤ m - (k + 2) := by
        rw [← Finset.card_union_of_disjoint hdisjR]
        calc (AR ∪ BR).card ≤ (Finset.Ico (k + 2) m).card :=
              Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          _ = m - (k + 2) := Nat.card_Ico (k + 2) m
      omega


private lemma walk_deleteEdge_dichotomy {V : Type*} (G : SimpleGraph V) (u v : V) (S : Set V)
    (hu : u ∉ S) (hv : v ∉ S) {x y : ↥Sᶜ} (p : (G.induce Sᶜ).Walk x y) :
    ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable x y ∨
      ((((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable x ⟨u, hu⟩ ∨
        ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable x ⟨v, hv⟩) ∧
       (((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable y ⟨u, hu⟩ ∨
        ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable y ⟨v, hv⟩)) := by
  let H₀ := (G.deleteEdges {s(u, v)}).induce Sᶜ
  induction p with
  | nil => exact Or.inl (Reachable.refl _)
  | @cons a b c hadj q ih =>
    by_cases h0 : H₀.Adj a b
    · rcases ih with hbc | ⟨hb, hc⟩
      · exact Or.inl (h0.reachable.trans hbc)
      · exact Or.inr ⟨hb.imp h0.reachable.trans h0.reachable.trans, hc⟩
    · have hab_eq : (a = ⟨u, hu⟩ ∧ b = ⟨v, hv⟩) ∨ (a = ⟨v, hv⟩ ∧ b = ⟨u, hu⟩) := by
        have hnot : ¬ (G.Adj a.1 b.1 ∧ ¬ (SimpleGraph.fromEdgeSet {s(u, v)}).Adj a.1 b.1) := h0
        have hfe : (SimpleGraph.fromEdgeSet {s(u, v)}).Adj a.1 b.1 := by
          by_contra h; exact hnot ⟨hadj, h⟩
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hfe
        rcases hfe.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
        · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
      have ha_uv : H₀.Reachable a ⟨u, hu⟩ ∨ H₀.Reachable a ⟨v, hv⟩ := by
        rcases hab_eq with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Reachable.refl _)
        · exact Or.inr (Reachable.refl _)
      have hb_uv : H₀.Reachable b ⟨u, hu⟩ ∨ H₀.Reachable b ⟨v, hv⟩ := by
        rcases hab_eq with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Reachable.refl _)
        · exact Or.inl (Reachable.refl _)
      rcases ih with hbc | ⟨_, hc⟩
      · exact Or.inr ⟨ha_uv, hb_uv.imp hbc.symm.trans hbc.symm.trans⟩
      · exact Or.inr ⟨ha_uv, hc⟩

private lemma numComponents_deleteEdge_of_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (u v : V)
    (S : Set V) (h : u ∈ S ∨ v ∈ S) :
    numComponents (G.deleteEdges {s(u, v)}) S = numComponents G S := by
  have heq : (G.deleteEdges {s(u, v)}).induce Sᶜ = G.induce Sᶜ := by
    ext x y
    simp only [SimpleGraph.induce_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Sym2.eq_iff, and_iff_left_iff_imp]
    intro _ hbad
    rcases hbad with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases h with hu | hv
      · exact x.2 (h1 ▸ hu)
      · exact y.2 (h2 ▸ hv)
    · rcases h with hu | hv
      · exact y.2 (h2 ▸ hu)
      · exact x.2 (h1 ▸ hv)
  unfold numComponents
  rw [heq]

private lemma numComponents_deleteEdge_le_add_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) (S : Set V) :
    numComponents (G.deleteEdges {s(u, v)}) S ≤ numComponents G S + 1 := by
  classical
  by_cases huv : u ∈ S ∨ v ∈ S
  · rw [numComponents_deleteEdge_of_mem G u v S huv]; omega
  · push Not at huv
    obtain ⟨hu, hv⟩ := huv
    let H₀ := (G.deleteEdges {s(u, v)}).induce Sᶜ
    let H₁ := G.induce Sᶜ
    let π : H₀.ConnectedComponent → H₁.ConnectedComponent :=
      ConnectedComponent.map (Hom.ofLE (fun _ _ hadj => hadj.1))
    let ψ : H₀.ConnectedComponent → Option H₁.ConnectedComponent := fun c =>
      if c = H₀.connectedComponentMk ⟨v, hv⟩ then none else some (π c)
    have hψ_inj : Function.Injective ψ := by
      intro c₁ c₂ heq
      by_cases h1 : c₁ = H₀.connectedComponentMk ⟨v, hv⟩
      · simp only [ψ, if_pos h1] at heq
        by_cases h2 : c₂ = H₀.connectedComponentMk ⟨v, hv⟩
        · exact h1.trans h2.symm
        · simp [if_neg h2] at heq
      · by_cases h2 : c₂ = H₀.connectedComponentMk ⟨v, hv⟩
        · simp [ψ, if_neg h1, if_pos h2] at heq
        · simp only [ψ, if_neg h1, if_neg h2, Option.some.injEq] at heq
          induction c₁ using ConnectedComponent.ind with | _ x =>
          induction c₂ using ConnectedComponent.ind with | _ y =>
          have hreach₁ : H₁.Reachable x y := ConnectedComponent.exact heq
          obtain ⟨p⟩ := hreach₁
          rcases walk_deleteEdge_dichotomy G u v S hu hv p with hxy | ⟨hx, hy⟩
          · exact ConnectedComponent.sound hxy
          · rcases hx with hxu | hxv
            · rcases hy with hyu | hyv
              · exact ConnectedComponent.sound (hxu.trans hyu.symm)
              · exact absurd (ConnectedComponent.sound hyv) h2
            · exact absurd (ConnectedComponent.sound hxv) h1
    have hcard := Nat.card_le_card_of_injective ψ hψ_inj
    have hopt : Nat.card (Option H₁.ConnectedComponent) = Nat.card H₁.ConnectedComponent + 1 := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]
    exact hcard.trans_eq hopt

private lemma numComponents_deleteEdge_of_reachable {V : Type*} [Fintype V] (G : SimpleGraph V)
    (u v : V) (S : Set V) (hu : u ∉ S) (hv : v ∉ S)
    (hr : ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    numComponents (G.deleteEdges {s(u, v)}) S = numComponents G S := by
  classical
  let H₀ := (G.deleteEdges {s(u, v)}).induce Sᶜ
  let H₁ := G.induce Sᶜ
  let π : H₀.ConnectedComponent → H₁.ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE (fun _ _ hadj => hadj.1))
  have hπ_bij : Function.Bijective π := by
    refine ⟨?_, ?_⟩
    · intro c₁ c₂ heq
      induction c₁ using ConnectedComponent.ind with | _ x =>
      induction c₂ using ConnectedComponent.ind with | _ y =>
      obtain ⟨p⟩ := ConnectedComponent.exact heq
      rcases walk_deleteEdge_dichotomy G u v S hu hv p with hxy | ⟨hx, hy⟩
      · exact ConnectedComponent.sound hxy
      · rcases hx with hxu | hxv <;> rcases hy with hyu | hyv
        · exact ConnectedComponent.sound (hxu.trans hyu.symm)
        · exact ConnectedComponent.sound ((hxu.trans hr).trans hyv.symm)
        · exact ConnectedComponent.sound ((hxv.trans hr.symm).trans hyu.symm)
        · exact ConnectedComponent.sound (hxv.trans hyv.symm)
    · intro c
      induction c using ConnectedComponent.ind with | _ x =>
      exact ⟨H₀.connectedComponentMk x, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective π hπ_bij)

private lemma exists_tough_cutset_of_edge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) (hdeg : ∀ x, 3 ≤ G.degree x)
    {u v : V} (huv : G.Adj u v) :
    ∃ S : Set V, 1 ≤ S.ncard ∧ numComponents G S = S.ncard ∧
      numComponents (G.deleteEdges {s(u, v)}) S = S.ncard + 1 ∧
      ∃ (hu : u ∉ S) (hv : v ∉ S),
        ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  have hnt : ¬ IsTough (G.deleteEdges {s(u, v)}) 1 := hG.2 s(u, v) huv
  unfold IsTough at hnt
  push Not at hnt
  obtain ⟨S, hS1, hSlt⟩ := hnt
  rw [one_mul] at hSlt
  have hSlt_nat : S.ncard < numComponents (G.deleteEdges {s(u, v)}) S := by exact_mod_cast hSlt
  have hub := numComponents_deleteEdge_le_add_one G u v S
  have hG_ge : S.ncard ≤ numComponents G S := by omega
  have hu : u ∉ S := by
    intro huS
    have heq := numComponents_deleteEdge_of_mem G u v S (Or.inl huS)
    have hG_le : numComponents G S ≤ S.ncard := by
      have h1 := hG.1.1 S (by omega)
      rw [one_mul] at h1
      exact_mod_cast h1
    omega
  have hv : v ∉ S := by
    intro hvS
    have heq := numComponents_deleteEdge_of_mem G u v S (Or.inr hvS)
    have hG_le : numComponents G S ≤ S.ncard := by
      have h1 := hG.1.1 S (by omega)
      rw [one_mul] at h1
      exact_mod_cast h1
    omega
  have hnr : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro hr
    have heq := numComponents_deleteEdge_of_reachable G u v S hu hv hr
    have hG_le : numComponents G S ≤ S.ncard := by
      have h1 := hG.1.1 S (by omega)
      rw [one_mul] at h1
      exact_mod_cast h1
    omega
  have hS_pos : 1 ≤ S.ncard := by
    by_contra h0
    have hS0 : S.ncard = 0 := by omega
    have hSempty : S = ∅ := (Set.ncard_eq_zero (Set.toFinite S)).mp hS0
    subst hSempty
    -- Since deg u ≥ 3, pick neighbor w ≠ v of u
    have h3 : 3 ≤ (G.neighborFinset u).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
    have hex_w : ∃ w ∈ G.neighborFinset u, w ≠ v := by
      by_contra hno
      push Not at hno
      have hsub : G.neighborFinset u ⊆ {v} := fun w hw => Finset.mem_singleton.mpr (hno w hw)
      have := (Finset.card_le_card hsub).trans (by simp : ({v} : Finset V).card ≤ 1)
      omega
    obtain ⟨w, hw_mem, hwv⟩ := hex_w
    have huw : G.Adj u w := (SimpleGraph.mem_neighborFinset G u w).mp hw_mem
    have hwu_ne : w ≠ u := huw.ne.symm
    have hvu_ne : v ≠ u := huv.ne.symm
    -- In G - {u}, w and v are not reachable (any walk avoids u, hence avoids edge s(u, v))
    have hnr_u : ¬ (G.induce ({u} : Set V)ᶜ).Reachable ⟨w, hwu_ne⟩ ⟨v, hvu_ne⟩ := by
      rintro ⟨p⟩
      have hreach_wv : ((G.deleteEdges {s(u, v)}).induce (∅ : Set V)ᶜ).Reachable
          ⟨w, by simp⟩ ⟨v, by simp⟩ := by
        let hom : G.induce ({u} : Set V)ᶜ →g (G.deleteEdges {s(u, v)}).induce (∅ : Set V)ᶜ := {
          toFun := fun x => ⟨x.1, by simp⟩
          map_rel' := fun {x y} hxy => by
            refine ⟨hxy, ?_⟩
            intro hbad
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hbad
            rcases hbad.1 with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact x.2 h1
            · exact y.2 h2
        }
        exact ⟨p.map hom⟩
      have hadj_uw : ((G.deleteEdges {s(u, v)}).induce (∅ : Set V)ᶜ).Adj
          ⟨u, by simp⟩ ⟨w, by simp⟩ := by
        refine ⟨huw, ?_⟩
        intro hbad
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hbad
        rcases hbad.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hwv h2
        · exact huv.ne h1
      exact hnr (hadj_uw.reachable.trans hreach_wv)
    let f : Fin 2 → (G.induce ({u} : Set V)ᶜ).ConnectedComponent := ![
      (G.induce ({u} : Set V)ᶜ).connectedComponentMk ⟨w, hwu_ne⟩,
      (G.induce ({u} : Set V)ᶜ).connectedComponentMk ⟨v, hvu_ne⟩
    ]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact hnr_u hij
      · exact hnr_u hij.symm
    have h2 : 2 ≤ numComponents G {u} := by
      have := Nat.card_le_card_of_injective f hfinj
      rwa [Nat.card_fin] at this
    have hle := hG.1.1 {u} (by omega)
    rw [one_mul, Set.ncard_singleton] at hle
    have hle_nat : numComponents G {u} ≤ 1 := by exact_mod_cast hle
    omega
  have hG_le : numComponents G S ≤ S.ncard := by
    by_cases h1 : 1 < numComponents G S
    · have := hG.1.1 S h1
      rw [one_mul] at this
      exact_mod_cast this
    · omega
  exact ⟨S, hS_pos, by omega, by omega, hu, hv, hnr⟩


private lemma three_le_card_of_minTough {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : IsMinimallyTough G 1) : 3 ≤ Fintype.card V := by
  classical
  have hntop : G ≠ ⊤ := fun h => not_isMinimallyTough_top 1 (h ▸ hG)
  have hex : ∃ x y : V, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall
    push Not at hall
    apply hntop
    ext x y
    simp only [SimpleGraph.top_adj]
    exact ⟨fun h => h.ne, hall x y⟩
  obtain ⟨x, y, hxy, hnadj⟩ := hex
  have h2 : 2 ≤ Fintype.card V := by
    have : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy
    exact this ▸ Finset.card_le_univ _
  by_contra hlt
  have hcard2 : Fintype.card V = 2 := by omega
  have hbot : ∀ a b : V, ¬ G.Adj a b := by
    intro a b hab
    have hpair : ({x, y} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_pair hxy, hcard2])
    have ha : a = x ∨ a = y := by
      have : a ∈ ({x, y} : Finset V) := hpair ▸ Finset.mem_univ a
      simpa using this
    have hb : b = x ∨ b = y := by
      have : b ∈ ({x, y} : Finset V) := hpair ▸ Finset.mem_univ b
      simpa using this
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab.ne rfl
    · exact hnadj hab
    · exact hnadj hab.symm
    · exact hab.ne rfl
  let f : Fin 2 → (G.induce (∅ : Set V)ᶜ).ConnectedComponent := ![
    (G.induce (∅ : Set V)ᶜ).connectedComponentMk ⟨x, by simp⟩,
    (G.induce (∅ : Set V)ᶜ).connectedComponentMk ⟨y, by simp⟩
  ]
  have hfinj : Function.Injective f := by
    intro i j hij
    have hnr : ¬ (G.induce (∅ : Set V)ᶜ).Reachable ⟨x, by simp⟩ ⟨y, by simp⟩ := by
      rintro ⟨p⟩
      cases p with
      | nil => exact hxy rfl
      | cons hadj _ => exact hbot _ _ hadj
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact hnr hij
    · exact hnr hij.symm
  have hnc : 2 ≤ numComponents G ∅ := by
    have := Nat.card_le_card_of_injective f hfinj
    rwa [Nat.card_fin] at this
  have hle := hG.1.1 ∅ (by omega)
  simp at hle
  omega

private lemma glue_ham_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {C₁ C₂ : Set V} [Fintype C₁] [Fintype C₂] {w u w₁ w₂ v : V}
    (hw1 : w ∉ C₁) (hw2 : w ∉ C₂) (hdisj : Disjoint C₁ C₂)
    (hcov : ∀ x : V, x ∈ C₁ ∨ x ∈ C₂ ∨ x = w)
    (hu : u ∈ C₁) (hw1_mem : w₁ ∈ C₁) (hw2_mem : w₂ ∈ C₂) (hv : v ∈ C₂)
    (hP1 : HasHamPath (G.induce C₁) ⟨u, hu⟩ ⟨w₁, hw1_mem⟩)
    (hP2 : HasHamPath (G.induce C₂) ⟨w₂, hw2_mem⟩ ⟨v, hv⟩)
    (hadj1 : G.Adj w₁ w) (hadj2 : G.Adj w w₂) (hadj3 : G.Adj v u) :
    HasHamCycle G := by
  classical
  obtain ⟨m₁, hm₁, p₁, hp₁0, hp₁last, hp₁adj⟩ := hP1
  obtain ⟨m₂, hm₂, p₂, hp₂0, hp₂last, hp₂adj⟩ := hP2
  let N := m₁ + 1 + m₂
  have hN : 3 ≤ N := by omega
  let toFun : Fin N → V := fun i =>
    if h1 : i.val < m₁ then (p₁ ⟨i.val, h1⟩).1
    else if h2 : i.val = m₁ then w
    else (p₂ ⟨i.val - (m₁ + 1), by omega⟩).1
  let invFun : V → Fin N := fun x =>
    if h1 : x ∈ C₁ then ⟨(p₁.symm ⟨x, h1⟩).val, by omega⟩
    else if h2 : x = w then ⟨m₁, by omega⟩
    else ⟨m₁ + 1 + (p₂.symm ⟨x, by
      rcases hcov x with hx | hx | hx
      · exact absurd hx h1
      · exact hx
      · exact absurd hx h2⟩).val, by omega⟩
  have hleft : Function.LeftInverse invFun toFun := by
    intro i
    apply Fin.ext
    simp only [toFun, invFun]
    by_cases h1 : i.val < m₁
    · rw [dif_pos h1, dif_pos (p₁ ⟨i.val, h1⟩).2]
      simp
    · rw [dif_neg h1]
      by_cases h2 : i.val = m₁
      · rw [dif_pos h2, dif_neg hw1, dif_pos rfl]
        exact h2.symm
      · rw [dif_neg h2]
        have hmem2 : (p₂ ⟨i.val - (m₁ + 1), by omega⟩).1 ∈ C₂ := (p₂ _).2
        have hnot1 : (p₂ ⟨i.val - (m₁ + 1), by omega⟩).1 ∉ C₁ :=
          Set.disjoint_right.mp hdisj hmem2
        have hnotw : (p₂ ⟨i.val - (m₁ + 1), by omega⟩).1 ≠ w := fun heq => hw2 (heq ▸ hmem2)
        rw [dif_neg hnot1, dif_neg hnotw]
        dsimp only
        have hsymm : p₂.symm ⟨(p₂ ⟨i.val - (m₁ + 1), by omega⟩).1, hmem2⟩ =
            ⟨i.val - (m₁ + 1), by omega⟩ := by
          simp
        rw [hsymm]
        dsimp only; omega
  have hright : Function.RightInverse invFun toFun := by
    intro x
    simp only [toFun, invFun]
    by_cases h1 : x ∈ C₁
    · rw [dif_pos h1]
      have hlt : (p₁.symm ⟨x, h1⟩).val < m₁ := (p₁.symm ⟨x, h1⟩).isLt
      rw [dif_pos hlt]
      simp
    · rw [dif_neg h1]
      by_cases h2 : x = w
      · rw [dif_pos h2]
        have hlt : ¬ (m₁ < m₁) := by omega
        rw [dif_neg hlt, dif_pos rfl]
        exact h2.symm
      · rw [dif_neg h2]
        have hmem2 : x ∈ C₂ := by
          rcases hcov x with hx | hx | hx
          · exact absurd hx h1
          · exact hx
          · exact absurd hx h2
        have hlt1 : ¬ (m₁ + 1 + (p₂.symm ⟨x, hmem2⟩).val < m₁) := by omega
        have hne1 : ¬ (m₁ + 1 + (p₂.symm ⟨x, hmem2⟩).val = m₁) := by omega
        rw [dif_neg hlt1, dif_neg hne1]
        have hidx : (⟨m₁ + 1 + (p₂.symm ⟨x, hmem2⟩).val - (m₁ + 1), by omega⟩ : Fin m₂) =
            p₂.symm ⟨x, hmem2⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hidx]
        exact congrArg Subtype.val (p₂.apply_symm_apply ⟨x, hmem2⟩)
  let c : Fin N ≃ V := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨N, hN, c, fun i => ?_⟩
  show G.Adj (toFun i) (toFun ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩)
  have hi_lt : i.val < N := i.isLt
  by_cases h1 : i.val + 1 < m₁
  · have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [toFun, hmod]
    rw [dif_pos (by omega), dif_pos h1]
    exact hp₁adj i.val h1
  · by_cases h2 : i.val + 1 = m₁
    · have hmod : (i.val + 1) % N = m₁ := by rw [h2]; exact Nat.mod_eq_of_lt (by omega)
      simp only [toFun, hmod]
      rw [dif_pos (by omega), dif_neg (by omega), dif_pos trivial]
      have hidx : (⟨i.val, by omega⟩ : Fin m₁) = ⟨m₁ - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, hp₁last]
      exact hadj1
    · by_cases h3 : i.val = m₁
      · have hmod : (i.val + 1) % N = m₁ + 1 := by rw [h3]; exact Nat.mod_eq_of_lt (by omega)
        simp only [toFun, hmod]
        rw [dif_neg (by omega), dif_pos h3, dif_neg (by omega), dif_neg (by omega)]
        have hidx : (⟨m₁ + 1 - (m₁ + 1), by omega⟩ : Fin m₂) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, hp₂0]
        exact hadj2
      · by_cases h4 : i.val + 1 < N
        · have hmod : (i.val + 1) % N = i.val + 1 := Nat.mod_eq_of_lt h4
          simp only [toFun, hmod]
          rw [dif_neg (by omega), dif_neg h3, dif_neg (by omega), dif_neg (by omega)]
          have hstep := hp₂adj (i.val - (m₁ + 1)) (by omega)
          have hidx : (⟨i.val - (m₁ + 1) + 1, by omega⟩ : Fin m₂) =
              ⟨i.val + 1 - (m₁ + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hidx] at hstep
          exact hstep
        · have hi_end : i.val + 1 = N := by omega
          have hmod : (i.val + 1) % N = 0 := by rw [hi_end, Nat.mod_self]
          simp only [toFun, hmod]
          rw [dif_neg (by omega), dif_neg h3, dif_pos (by omega)]
          have hidx : (⟨i.val - (m₁ + 1), by omega⟩ : Fin m₂) = ⟨m₂ - 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hidx, hp₂last, hp₁0]
          exact hadj3

private lemma cutset_gt_n_div_three {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : IsMinimallyTough G 1)
    (hdeg : ∀ v, (Fintype.card V : ℝ) / 3 + 1 < (G.degree v : ℝ))
    {u v : V} (huv : G.Adj u v) {S : Set V}
    (hS_pos : 1 ≤ S.ncard)
    (hGS : numComponents G S = S.ncard)
    (hGeS : numComponents (G.deleteEdges {s(u, v)}) S = S.ncard + 1)
    (hu : u ∉ S) (hv : v ∉ S)
    (hnr : ¬ ((G.deleteEdges {s(u, v)}).induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    Fintype.card V < 3 * S.ncard := by
  classical
  let n := Fintype.card V
  let k := S.ncard
  have hn3 : 3 ≤ n := three_le_card_of_minTough hG
  have hdeg3 : ∀ x : V, 3 ≤ G.degree x := by
    intro x
    have hx := hdeg x
    have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have : (2 : ℝ) < (G.degree x : ℝ) := by linarith
    have : 2 < G.degree x := by exact_mod_cast this
    omega
  by_contra hnk
  have h3k : 3 * k ≤ n := by omega
  let Ge := G.deleteEdges {s(u, v)}
  let H := Ge.induce Sᶜ
  have hHcard : Fintype.card H.ConnectedComponent = k + 1 := by
    rw [← Nat.card_eq_fintype_card]; exact hGeS
  by_cases hk2 : 2 ≤ k
  · -- Case 1: 2 ≤ k ≤ n / 3
    let compSet : H.ConnectedComponent → Finset V := fun c =>
      Finset.univ.filter (fun x => ∃ hx : x ∉ S, H.connectedComponentMk ⟨x, hx⟩ = c)
    have hdisj_comp : Set.PairwiseDisjoint (↑(Finset.univ : Finset H.ConnectedComponent)) compSet := by
      intro c₁ _ c₂ _ hne
      change Disjoint (compSet c₁) (compSet c₂)
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨hx, h1⟩ := (Finset.mem_filter.mp hx₁).2
      obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hx₂).2
      exact hne (h1.symm.trans h2)
    have hbiUnion : Finset.univ.biUnion compSet = (Sᶜ).toFinset := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter,
        Set.mem_toFinset, Set.mem_compl_iff]
      exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨H.connectedComponentMk ⟨x, hx⟩, hx, rfl⟩⟩
    have hsum_comp : ∑ c : H.ConnectedComponent, (compSet c).card = n - k := by
      rw [← Finset.card_biUnion hdisj_comp, hbiUnion]
      have hadd : S.ncard + (Sᶜ).ncard = n := by
        rw [Set.ncard_add_ncard_compl S, Nat.card_eq_fintype_card]
      rw [← Set.ncard_eq_toFinset_card']
      omega
    -- By pigeonhole, there is a component c with (k + 1) * |compSet c| ≤ n - k
    have hex_c : ∃ c : H.ConnectedComponent, (k + 1) * (compSet c).card ≤ n - k := by
      by_contra hall
      push Not at hall
      have hsum_gt : ∑ _c : H.ConnectedComponent, (n - k) <
          ∑ c : H.ConnectedComponent, (k + 1) * (compSet c).card := by
        refine Finset.sum_lt_sum_of_nonempty ?_ (fun c _ => hall c)
        exact ⟨H.connectedComponentMk ⟨u, hu⟩, Finset.mem_univ _⟩
      rw [Finset.sum_const, Finset.card_univ, hHcard, smul_eq_mul, ← Finset.mul_sum,
        hsum_comp] at hsum_gt
      omega
    obtain ⟨c, hc_le⟩ := hex_c
    have hc_ne : (compSet c).Nonempty := by
      induction c using ConnectedComponent.ind with | _ w =>
      exact ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, rfl⟩⟩
    have hc_pos : 1 ≤ (compSet c).card := Finset.card_pos.mpr hc_ne
    by_cases hc1 : (compSet c).card = 1
    · obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
      have hx_mem : x ∈ compSet c := hx_eq ▸ Finset.mem_singleton_self x
      obtain ⟨hxS, hxc⟩ := (Finset.mem_filter.mp hx_mem).2
      have hsub : G.neighborFinset x ⊆ S.toFinset ∪ (if x = u then {v} else {u}) := by
        intro y hy
        have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
        rw [Finset.mem_union]
        by_cases hyS : y ∈ S
        · exact Or.inl (Set.mem_toFinset.mpr hyS)
        · right
          by_cases he : s(x, y) = s(u, v)
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · simp
            · rw [if_neg huv.ne.symm]; simp
          · exfalso
            have hadjH : H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := ⟨hxy, fun hbad => by
              rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hbad
              exact he hbad.1⟩
            have hyc : y ∈ compSet c :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS,
                (ConnectedComponent.sound hadjH.reachable).symm.trans hxc⟩
            rw [hx_eq, Finset.mem_singleton] at hyc
            exact hxy.ne hyc.symm
      have hdeg_le : G.degree x ≤ k + 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc (G.neighborFinset x).card
            ≤ (S.toFinset ∪ (if x = u then {v} else {u})).card := Finset.card_le_card hsub
          _ ≤ S.toFinset.card + (if x = u then ({v} : Finset V) else {u}).card :=
              Finset.card_union_le _ _
          _ ≤ k + 1 := by
              rw [← Set.ncard_eq_toFinset_card']
              split_ifs <;> simp [k]
      have hx_gt := hdeg x
      have h3kr : (3 : ℝ) * k ≤ n := by exact_mod_cast h3k
      have hdegr : (G.degree x : ℝ) ≤ k + 1 := by exact_mod_cast hdeg_le
      linarith
    · have hc2 : 2 ≤ (compSet c).card := by omega
      -- compSet c cannot contain both u and v since hnr
      have hnot_both : ¬ (u ∈ compSet c ∧ v ∈ compSet c) := by
        rintro ⟨hu_c, hv_c⟩
        obtain ⟨_, huc⟩ := (Finset.mem_filter.mp hu_c).2
        obtain ⟨_, hvc⟩ := (Finset.mem_filter.mp hv_c).2
        exact hnr (ConnectedComponent.exact (huc.trans hvc.symm))
      obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (compSet c).card)
      have hex_x : ∃ x ∈ compSet c, x ≠ u ∧ x ≠ v := by
        by_cases h1u : x₁ = u
        · refine ⟨x₂, hx₂, fun h => hx12 (h1u.trans h.symm), fun h => hnot_both ⟨h1u ▸ hx₁, h ▸ hx₂⟩⟩
        · by_cases h1v : x₁ = v
          · refine ⟨x₂, hx₂, fun h => hnot_both ⟨h ▸ hx₂, h1v ▸ hx₁⟩, fun h => hx12 (h1v.trans h.symm)⟩
          · exact ⟨x₁, hx₁, h1u, h1v⟩
      obtain ⟨x, hx_c, hxu, hxv⟩ := hex_x
      obtain ⟨hxS, hxc⟩ := (Finset.mem_filter.mp hx_c).2
      have hsub : G.neighborFinset x ⊆ S.toFinset ∪ (compSet c).erase x := by
        intro y hy
        have hxy : G.Adj x y := (SimpleGraph.mem_neighborFinset G x y).mp hy
        rw [Finset.mem_union]
        by_cases hyS : y ∈ S
        · exact Or.inl (Set.mem_toFinset.mpr hyS)
        · right
          refine Finset.mem_erase.mpr ⟨hxy.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS, ?_⟩⟩
          have hadjH : H.Adj ⟨x, hxS⟩ ⟨y, hyS⟩ := ⟨hxy, fun hbad => by
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hbad
            rcases hbad.1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hxu h1
            · exact hxv h1⟩
          exact (ConnectedComponent.sound hadjH.reachable).symm.trans hxc
      have hdeg_le : G.degree x ≤ k + ((compSet c).card - 1) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        calc (G.neighborFinset x).card
            ≤ (S.toFinset ∪ (compSet c).erase x).card := Finset.card_le_card hsub
          _ ≤ S.toFinset.card + ((compSet c).erase x).card := Finset.card_union_le _ _
          _ = k + ((compSet c).card - 1) := by
              rw [← Set.ncard_eq_toFinset_card', Finset.card_erase_of_mem hx_c]
      have hx_gt := hdeg x
      have hkn_le : (3 : ℝ) * (k : ℝ) ≤ n := by exact_mod_cast h3k
      have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      have hc_ler : ((k : ℝ) + 1) * ((compSet c).card : ℝ) ≤ (n : ℝ) - k := by
        have hle_n : k ≤ n := by omega
        have : (k + 1) * (compSet c).card + k ≤ n := by omega
        have h' : ((k : ℝ) + 1) * ((compSet c).card : ℝ) + k ≤ n := by exact_mod_cast this
        linarith
      have hdegr : (G.degree x : ℝ) ≤ (k : ℝ) + ((compSet c).card : ℝ) - 1 := by
        have h1 : G.degree x + 1 ≤ k + (compSet c).card := by omega
        have h2 : (G.degree x : ℝ) + 1 ≤ (k : ℝ) + ((compSet c).card : ℝ) := by exact_mod_cast h1
        linarith
      -- (k + 1)(n + 3) < 3(k + 1) deg(x) ≤ 3(k + 1)|C| + 3(k + 1)(k - 1) ≤ 3(n - k) + 3(k^2 - 1),
      -- contradicting (k - 2)n + 6k + 6 ≥ 3k^2 + 6 > 3k^2!
      nlinarith
  · -- Case 2: k = 1! Use Ore's Hamilton-connectedness on C₁ and C₂ and glue into a Ham cycle!
    have hk1 : k = 1 := by omega
    obtain ⟨w, hSw⟩ := Set.ncard_eq_one.mp hk1
    subst hSw
    have huw : u ≠ w := fun h => hu (Set.mem_singleton_iff.mpr h)
    have hvw : v ≠ w := fun h => hv (Set.mem_singleton_iff.mpr h)
    let H2 := Ge.induce ({w} : Set V)ᶜ
    have hHcard2 : Fintype.card H2.ConnectedComponent = 2 := by
      rw [← Nat.card_eq_fintype_card]
      change numComponents Ge {w} = 2
      simpa [k, hk1] using hGeS
    let c₁ := H2.connectedComponentMk ⟨u, hu⟩
    let c₂ := H2.connectedComponentMk ⟨v, hv⟩
    have hc12 : c₁ ≠ c₂ := fun h => hnr (ConnectedComponent.exact h)
    have hc_univ : ∀ c : H2.ConnectedComponent, c = c₁ ∨ c = c₂ := by
      have hpair : ({c₁, c₂} : Finset H2.ConnectedComponent) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hc12, hHcard2])
      intro c
      have : c ∈ ({c₁, c₂} : Finset H2.ConnectedComponent) := hpair ▸ Finset.mem_univ c
      simpa using this
    let C₁ : Set V := {x | ∃ hx : x ∉ ({w} : Set V), H2.connectedComponentMk ⟨x, hx⟩ = c₁}
    let C₂ : Set V := {x | ∃ hx : x ∉ ({w} : Set V), H2.connectedComponentMk ⟨x, hx⟩ = c₂}
    have hw1 : w ∉ C₁ := fun ⟨hx, _⟩ => hx (Set.mem_singleton w)
    have hw2 : w ∉ C₂ := fun ⟨hx, _⟩ => hx (Set.mem_singleton w)
    have hdisj : Disjoint C₁ C₂ := by
      rw [Set.disjoint_left]
      rintro x ⟨hx, h1⟩ ⟨_, h2⟩
      exact hc12 (h1.symm.trans h2)
    have hcov : ∀ x : V, x ∈ C₁ ∨ x ∈ C₂ ∨ x = w := by
      intro x
      by_cases hxw : x = w
      · exact Or.inr (Or.inr hxw)
      · have hx : x ∉ ({w} : Set V) := hxw
        rcases hc_univ (H2.connectedComponentMk ⟨x, hx⟩) with h1 | h2
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr (Or.inl ⟨hx, h2⟩)
    have hu1 : u ∈ C₁ := ⟨hu, rfl⟩
    have hv2 : v ∈ C₂ := ⟨hv, rfl⟩
    have hcard_sum : Fintype.card C₁ + Fintype.card C₂ = n - 1 := by
      have hd12 : Disjoint C₁.toFinset C₂.toFinset := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        exact Set.disjoint_left.mp hdisj (Set.mem_toFinset.mp hx1) (Set.mem_toFinset.mp hx2)
      have hunion : C₁.toFinset ∪ C₂.toFinset = Finset.univ.erase w := by
        ext x
        simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro (h | h)
          · intro hxw; exact hw1 (hxw ▸ h)
          · intro hxw; exact hw2 (hxw ▸ h)
        · intro hxw
          rcases hcov x with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact absurd h hxw
      have hcard_u := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd12, Finset.card_erase_of_mem (Finset.mem_univ w),
        Finset.card_univ] at hcard_u
      have hc1 : C₁.toFinset.card = Fintype.card C₁ := by
        rw [Set.toFinset_card]
      have hc2 : C₂.toFinset.card = Fintype.card C₂ := by
        rw [Set.toFinset_card]
      omega
    -- Neighbors of x ∈ C₁ \ {u} stay in C₁ ∪ {w}; neighbors of u stay in C₁ ∪ {w, v}.
    have hnhd1 : ∀ x ∈ C₁, ∀ y : V, G.Adj x y → y ∈ C₁ ∨ y = w ∨ (x = u ∧ y = v) := by
      intro x hx y hxy
      by_cases hyw : y = w
      · exact Or.inr (Or.inl hyw)
      · by_cases he : s(x, y) = s(u, v)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact absurd hx (Set.disjoint_right.mp hdisj hv2)
        · obtain ⟨hxw, hxc⟩ := hx
          have hadjH : H2.Adj ⟨x, hxw⟩ ⟨y, hyw⟩ := ⟨hxy, fun hbad => by
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hbad
            exact he hbad.1⟩
          exact Or.inl ⟨hyw, (ConnectedComponent.sound hadjH.reachable).symm.trans hxc⟩
    have hnhd2 : ∀ x ∈ C₂, ∀ y : V, G.Adj x y → y ∈ C₂ ∨ y = w ∨ (x = v ∧ y = u) := by
      intro x hx y hxy
      by_cases hyw : y = w
      · exact Or.inr (Or.inl hyw)
      · by_cases he : s(x, y) = s(u, v)
        · rw [Sym2.eq_iff] at he
          rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd hx (Set.disjoint_left.mp hdisj hu1)
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · obtain ⟨hxw, hxc⟩ := hx
          have hadjH : H2.Adj ⟨x, hxw⟩ ⟨y, hyw⟩ := ⟨hxy, fun hbad => by
            rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hbad
            exact he hbad.1⟩
          exact Or.inl ⟨hyw, (ConnectedComponent.sound hadjH.reachable).symm.trans hxc⟩
    -- Both C₁ and C₂ have cardinality > n / 3 + 1
    have hC1_gt : (n : ℝ) / 3 + 1 < (Fintype.card C₁ : ℝ) := by
      have hex_x : ∃ x ∈ C₁, x ≠ u := by
        by_contra hno
        push Not at hno
        have hsub : G.neighborFinset u ⊆ {w, v} := by
          intro y hy
          rcases hnhd1 u hu1 y ((SimpleGraph.mem_neighborFinset G u y).mp hy) with h | h | ⟨_, h⟩
          · exact absurd (hno y h) ((SimpleGraph.mem_neighborFinset G u y).mp hy).ne.symm
          · simp [h]
          · simp [h]
        have hle : G.degree u ≤ 2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have := hdeg3 u; omega
      obtain ⟨x, hx1, hxu⟩ := hex_x
      have hsub : G.neighborFinset x ⊆ C₁.toFinset.erase x ∪ {w} := by
        intro y hy
        have hxy := (SimpleGraph.mem_neighborFinset G x y).mp hy
        rcases hnhd1 x hx1 y hxy with h | h | ⟨h, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxy.ne.symm, Set.mem_toFinset.mpr h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
        · exact absurd h hxu
      have hle : G.degree x ≤ Fintype.card C₁ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hcard1 : C₁.toFinset.card = Fintype.card C₁ := Set.toFinset_card C₁
        have hpos : 1 ≤ C₁.toFinset.card := Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr hx1⟩
        calc (G.neighborFinset x).card
            ≤ (C₁.toFinset.erase x ∪ {w}).card := Finset.card_le_card hsub
          _ ≤ (C₁.toFinset.erase x).card + 1 := Finset.card_union_le _ _
          _ = C₁.toFinset.card - 1 + 1 := by rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hx1)]
          _ = Fintype.card C₁ := by omega
      have hler : (G.degree x : ℝ) ≤ Fintype.card C₁ := by exact_mod_cast hle
      linarith [hdeg x]
    have hC2_gt : (n : ℝ) / 3 + 1 < (Fintype.card C₂ : ℝ) := by
      have hex_x : ∃ x ∈ C₂, x ≠ v := by
        by_contra hno
        push Not at hno
        have hsub : G.neighborFinset v ⊆ {w, u} := by
          intro y hy
          rcases hnhd2 v hv2 y ((SimpleGraph.mem_neighborFinset G v y).mp hy) with h | h | ⟨_, h⟩
          · exact absurd (hno y h) ((SimpleGraph.mem_neighborFinset G v y).mp hy).ne.symm
          · simp [h]
          · simp [h]
        have hle : G.degree v ≤ 2 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hsub).trans Finset.card_le_two
        have := hdeg3 v; omega
      obtain ⟨x, hx2, hxv⟩ := hex_x
      have hsub : G.neighborFinset x ⊆ C₂.toFinset.erase x ∪ {w} := by
        intro y hy
        have hxy := (SimpleGraph.mem_neighborFinset G x y).mp hy
        rcases hnhd2 x hx2 y hxy with h | h | ⟨h, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hxy.ne.symm, Set.mem_toFinset.mpr h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr h)
        · exact absurd h hxv
      have hle : G.degree x ≤ Fintype.card C₂ := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hcard2 : C₂.toFinset.card = Fintype.card C₂ := Set.toFinset_card C₂
        have hpos : 1 ≤ C₂.toFinset.card := Finset.card_pos.mpr ⟨x, Set.mem_toFinset.mpr hx2⟩
        calc (G.neighborFinset x).card
            ≤ (C₂.toFinset.erase x ∪ {w}).card := Finset.card_le_card hsub
          _ ≤ (C₂.toFinset.erase x).card + 1 := Finset.card_union_le _ _
          _ = C₂.toFinset.card - 1 + 1 := by rw [Finset.card_erase_of_mem (Set.mem_toFinset.mpr hx2)]
          _ = Fintype.card C₂ := by omega
      have hler : (G.degree x : ℝ) ≤ Fintype.card C₂ := by exact_mod_cast hle
      linarith [hdeg x]
    have hC1_ge3 : 3 ≤ Fintype.card C₁ := by
      have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have : (2 : ℝ) < Fintype.card C₁ := by linarith
      have : 2 < Fintype.card C₁ := by exact_mod_cast this
      omega
    have hC2_ge3 : 3 ≤ Fintype.card C₂ := by
      have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
      have : (2 : ℝ) < Fintype.card C₂ := by linarith
      have : 2 < Fintype.card C₂ := by exact_mod_cast this
      omega
    -- w must have a neighbor w₁ ∈ C₁ \ {u} and a neighbor w₂ ∈ C₂ \ {v} (since G is 2-connected)
    have hex_w1 : ∃ w₁ ∈ C₁, w₁ ≠ u ∧ G.Adj w w₁ := by
      by_contra hno
      push Not at hno
      have hcard1 : 2 ≤ C₁.toFinset.card := by rw [Set.toFinset_card]; omega
      obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < C₁.toFinset.card)
      obtain ⟨x, hx1, hxu⟩ : ∃ x ∈ C₁, x ≠ u :=
        if h : x₁ = u then ⟨x₂, Set.mem_toFinset.mp hx₂, fun h2 => hx12 (h.trans h2.symm)⟩
        else ⟨x₁, Set.mem_toFinset.mp hx₁, h⟩
      have hvu : v ≠ u := huv.ne.symm
      have hnr_u : ¬ (G.induce ({u} : Set V)ᶜ).Reachable ⟨x, hxu⟩ ⟨v, hvu⟩ := by
        rintro ⟨p⟩
        have hstay : ∀ {a b : ↥({u} : Set V)ᶜ}, (G.induce ({u} : Set V)ᶜ).Walk a b →
            a.1 ∈ C₁ → b.1 ∈ C₁ := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a b c hab _ ih =>
            intro ha1
            apply ih
            rcases hnhd1 a.1 ha1 b.1 hab with h | h | ⟨h, _⟩
            · exact h
            · exact absurd (h ▸ hab.symm) (hno a.1 ha1 a.2)
            · exact absurd h a.2
        exact Set.disjoint_left.mp hdisj (hstay p hx1) hv2
      let f : Fin 2 → (G.induce ({u} : Set V)ᶜ).ConnectedComponent := ![
        (G.induce ({u} : Set V)ᶜ).connectedComponentMk ⟨x, hxu⟩,
        (G.induce ({u} : Set V)ᶜ).connectedComponentMk ⟨v, hvu⟩
      ]
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact hnr_u hij
        · exact hnr_u hij.symm
      have h2 : 2 ≤ numComponents G {u} := by
        have := Nat.card_le_card_of_injective f hfinj
        rwa [Nat.card_fin] at this
      have hle := hG.1.1 {u} (by omega)
      rw [one_mul, Set.ncard_singleton] at hle
      have : numComponents G {u} ≤ 1 := by exact_mod_cast hle
      omega
    have hex_w2 : ∃ w₂ ∈ C₂, w₂ ≠ v ∧ G.Adj w w₂ := by
      by_contra hno
      push Not at hno
      have hcard2 : 2 ≤ C₂.toFinset.card := by rw [Set.toFinset_card]; omega
      obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < C₂.toFinset.card)
      obtain ⟨x, hx2, hxv⟩ : ∃ x ∈ C₂, x ≠ v :=
        if h : x₁ = v then ⟨x₂, Set.mem_toFinset.mp hx₂, fun h2 => hx12 (h.trans h2.symm)⟩
        else ⟨x₁, Set.mem_toFinset.mp hx₁, h⟩
      have huv_ne : u ≠ v := huv.ne
      have hnr_v : ¬ (G.induce ({v} : Set V)ᶜ).Reachable ⟨x, hxv⟩ ⟨u, huv_ne⟩ := by
        rintro ⟨p⟩
        have hstay : ∀ {a b : ↥({v} : Set V)ᶜ}, (G.induce ({v} : Set V)ᶜ).Walk a b →
            a.1 ∈ C₂ → b.1 ∈ C₂ := by
          intro a b q
          induction q with
          | nil => exact id
          | @cons a b c hab _ ih =>
            intro ha2
            apply ih
            rcases hnhd2 a.1 ha2 b.1 hab with h | h | ⟨h, _⟩
            · exact h
            · exact absurd (h ▸ hab.symm) (hno a.1 ha2 a.2)
            · exact absurd h a.2
        exact Set.disjoint_right.mp hdisj (hstay p hx2) hu1
      let f : Fin 2 → (G.induce ({v} : Set V)ᶜ).ConnectedComponent := ![
        (G.induce ({v} : Set V)ᶜ).connectedComponentMk ⟨x, hxv⟩,
        (G.induce ({v} : Set V)ᶜ).connectedComponentMk ⟨u, huv_ne⟩
      ]
      have hfinj : Function.Injective f := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        · exact hnr_v hij
        · exact hnr_v hij.symm
      have h2 : 2 ≤ numComponents G {v} := by
        have := Nat.card_le_card_of_injective f hfinj
        rwa [Nat.card_fin] at this
      have hle := hG.1.1 {v} (by omega)
      rw [one_mul, Set.ncard_singleton] at hle
      have : numComponents G {v} ≤ 1 := by exact_mod_cast hle
      omega
    obtain ⟨w₁, hw1_mem, hw1_ne, hadj_w1⟩ := hex_w1
    obtain ⟨w₂, hw2_mem, hw2_ne, hadj_w2⟩ := hex_w2
    -- Ore's condition holds on G.induce C₁ and G.induce C₂!
    have hdeg_C1 : ∀ z : ↥C₁, G.degree z.1 - (if z.1 = u then 2 else 1) ≤ (G.induce C₁).degree z := by
      intro z
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      let mapped : Finset V := ((G.induce C₁).neighborFinset z).image Subtype.val
      have hcard_m : mapped.card = ((G.induce C₁).neighborFinset z).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hsub : G.neighborFinset z.1 ⊆ mapped ∪ (if z.1 = u then {w, v} else {w}) := by
        intro y hy
        have hzy := (SimpleGraph.mem_neighborFinset G z.1 y).mp hy
        rw [Finset.mem_union]
        rcases hnhd1 z.1 z.2 y hzy with h | h | ⟨h1, h2⟩
        · left
          refine Finset.mem_image.mpr ⟨⟨y, h⟩, ?_, rfl⟩
          exact (SimpleGraph.mem_neighborFinset (G.induce C₁) z ⟨y, h⟩).mpr hzy
        · right; split_ifs <;> simp [h]
        · right; rw [if_pos h1]; simp [h2]
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hcard_m] at hle
      split_ifs at hle ⊢
      · have h2 : ({w, v} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      · simp only [Finset.card_singleton] at hle; omega
    have hdeg_C2 : ∀ z : ↥C₂, G.degree z.1 - (if z.1 = v then 2 else 1) ≤ (G.induce C₂).degree z := by
      intro z
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      let mapped : Finset V := ((G.induce C₂).neighborFinset z).image Subtype.val
      have hcard_m : mapped.card = ((G.induce C₂).neighborFinset z).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hsub : G.neighborFinset z.1 ⊆ mapped ∪ (if z.1 = v then {w, u} else {w}) := by
        intro y hy
        have hzy := (SimpleGraph.mem_neighborFinset G z.1 y).mp hy
        rw [Finset.mem_union]
        rcases hnhd2 z.1 z.2 y hzy with h | h | ⟨h1, h2⟩
        · left
          refine Finset.mem_image.mpr ⟨⟨y, h⟩, ?_, rfl⟩
          exact (SimpleGraph.mem_neighborFinset (G.induce C₂) z ⟨y, h⟩).mpr hzy
        · right; split_ifs <;> simp [h]
        · right; rw [if_pos h1]; simp [h2]
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [hcard_m] at hle
      split_ifs at hle ⊢
      · have h2 : ({w, u} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      · simp only [Finset.card_singleton] at hle; omega
    have hsum_r : (Fintype.card C₁ : ℝ) + (Fintype.card C₂ : ℝ) = (n : ℝ) - 1 := by
      have : Fintype.card C₁ + Fintype.card C₂ + 1 = n := by omega
      have h' : (Fintype.card C₁ : ℝ) + (Fintype.card C₂ : ℝ) + 1 = n := by exact_mod_cast this
      linarith
    have hore1 : ∀ x y : ↥C₁, x ≠ y → ¬ (G.induce C₁).Adj x y →
        Fintype.card C₁ + 1 ≤ (G.induce C₁).degree x + (G.induce C₁).degree y := by
      intro x y hxy _
      have hx_d := hdeg_C1 x
      have hy_d := hdeg_C1 y
      have hnotboth : ¬ (x.1 = u ∧ y.1 = u) := fun ⟨h1, h2⟩ => hxy (Subtype.ext (h1.trans h2.symm))
      have hsum_deg : G.degree x.1 + G.degree y.1 - 3 ≤
          (G.induce C₁).degree x + (G.induce C₁).degree y := by
        have hdx3 := hdeg3 x.1
        have hdy3 := hdeg3 y.1
        split_ifs at hx_d hy_d with h1 h2
        · exact absurd ⟨h1, h2⟩ hnotboth
        · omega
        · omega
        · omega
      have hlt_r : (Fintype.card C₁ : ℝ) + 1 < ((G.induce C₁).degree x + (G.induce C₁).degree y : ℝ) := by
        have h1 : (G.degree x.1 : ℝ) + (G.degree y.1 : ℝ) - 3 ≤
            ((G.induce C₁).degree x + (G.induce C₁).degree y : ℝ) := by
          have hdx3 := hdeg3 x.1
          have hdy3 := hdeg3 y.1
          have hnat : G.degree x.1 + G.degree y.1 ≤
              (G.induce C₁).degree x + (G.induce C₁).degree y + 3 := by omega
          have hreal : (G.degree x.1 : ℝ) + (G.degree y.1 : ℝ) ≤
              ((G.induce C₁).degree x + (G.induce C₁).degree y : ℝ) + 3 := by exact_mod_cast hnat
          linarith
        linarith [hdeg x.1, hdeg y.1]
      have hlt_nat : Fintype.card C₁ + 1 < (G.induce C₁).degree x + (G.induce C₁).degree y := by
        exact_mod_cast hlt_r
      omega
    have hore2 : ∀ x y : ↥C₂, x ≠ y → ¬ (G.induce C₂).Adj x y →
        Fintype.card C₂ + 1 ≤ (G.induce C₂).degree x + (G.induce C₂).degree y := by
      intro x y hxy _
      have hx_d := hdeg_C2 x
      have hy_d := hdeg_C2 y
      have hnotboth : ¬ (x.1 = v ∧ y.1 = v) := fun ⟨h1, h2⟩ => hxy (Subtype.ext (h1.trans h2.symm))
      have hsum_deg : G.degree x.1 + G.degree y.1 - 3 ≤
          (G.induce C₂).degree x + (G.induce C₂).degree y := by
        have hdx3 := hdeg3 x.1
        have hdy3 := hdeg3 y.1
        split_ifs at hx_d hy_d with h1 h2
        · exact absurd ⟨h1, h2⟩ hnotboth
        · omega
        · omega
        · omega
      have hlt_r : (Fintype.card C₂ : ℝ) + 1 < ((G.induce C₂).degree x + (G.induce C₂).degree y : ℝ) := by
        have h1 : (G.degree x.1 : ℝ) + (G.degree y.1 : ℝ) - 3 ≤
            ((G.induce C₂).degree x + (G.induce C₂).degree y : ℝ) := by
          have hdx3 := hdeg3 x.1
          have hdy3 := hdeg3 y.1
          have hnat : G.degree x.1 + G.degree y.1 ≤
              (G.induce C₂).degree x + (G.induce C₂).degree y + 3 := by omega
          have hreal : (G.degree x.1 : ℝ) + (G.degree y.1 : ℝ) ≤
              ((G.induce C₂).degree x + (G.induce C₂).degree y : ℝ) + 3 := by exact_mod_cast hnat
          linarith
        linarith [hdeg x.1, hdeg y.1]
      have hlt_nat : Fintype.card C₂ + 1 < (G.induce C₂).degree x + (G.induce C₂).degree y := by
        exact_mod_cast hlt_r
      omega
    have hP1 := ore_hamilton_connected (G.induce C₁) hC1_ge3 hore1 ⟨u, hu1⟩ ⟨w₁, hw1_mem⟩
      (fun h => hw1_ne (congrArg Subtype.val h).symm)
    have hP2 := ore_hamilton_connected (G.induce C₂) hC2_ge3 hore2 ⟨w₂, hw2_mem⟩ ⟨v, hv2⟩
      (fun h => hw2_ne (congrArg Subtype.val h))
    have hHC := glue_ham_cycle hw1 hw2 hdisj hcov hu1 hw1_mem hw2_mem hv2 hP1 hP2
      hadj_w1.symm hadj_w2 huv.symm
    exact not_hasHamCycle_of_minTough hG hdeg3 hHC


private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    ∑ i ∈ s, g i * g i ≤ (∑ i ∈ s, g i) * (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hexp : (g a + ∑ x ∈ s, g x) * (g a + ∑ x ∈ s, g x) =
        g a * g a + (∑ x ∈ s, g x) * (∑ x ∈ s, g x) + 2 * (g a * ∑ x ∈ s, g x) := by ring
    omega

private lemma sum_mul_sub_one_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    ∑ i ∈ s, f i * (f i - 1) ≤ (∑ i ∈ s, f i - s.card + 1) * (∑ i ∈ s, f i - s.card) := by
  let g : ι → ℕ := fun i => f i - 1
  have hadd : ∑ i ∈ s, g i + s.card = ∑ i ∈ s, f i := by
    have h1 : s.card = ∑ _i ∈ s, 1 := by simp
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hf i hi; dsimp [g]; omega
  have hsq := sum_sq_le_sq_sum s g
  have hlhs : ∑ i ∈ s, f i * (f i - 1) = ∑ i ∈ s, g i * g i + ∑ i ∈ s, g i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hfi := hf i hi; dsimp [g]
    cases h : f i with
    | zero => omega
    | succ m => simp only [Nat.add_sub_cancel]; ring
  have hsub : ∑ i ∈ s, g i = ∑ i ∈ s, f i - s.card := by omega
  rw [hlhs, ← hsub]
  nlinarith

private lemma exists_edge_large_open_nhd {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsMinimallyTough G 1)
    (hdeg : ∀ v, (Fintype.card V : ℝ) / 3 + 1 < (G.degree v : ℝ)) :
    ∃ a b : V, G.Adj a b ∧
      2 * (Fintype.card V : ℝ) / 3 - 1 <
        (((G.neighborFinset a ∪ G.neighborFinset b) \ {a, b}).card : ℝ) := by
  classical
  let n := Fintype.card V
  have hn3 : 3 ≤ n := three_le_card_of_minTough hG
  have hdeg3 : ∀ x : V, 3 ≤ G.degree x := by
    intro x
    have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have : (2 : ℝ) < (G.degree x : ℝ) := by linarith [hdeg x]
    have : 2 < G.degree x := by exact_mod_cast this
    omega
  -- Pick any edge u₀ ~ v₀
  obtain ⟨u₀⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hu0_ne : (G.neighborFinset u₀).Nonempty :=
    Finset.card_pos.mp (by rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg3 u₀; omega)
  obtain ⟨v₀, hv0⟩ := hu0_ne
  have huv0 : G.Adj u₀ v₀ := (SimpleGraph.mem_neighborFinset G u₀ v₀).mp hv0
  obtain ⟨Bset, hBpos, hGB, hGeB, hu0, hv0, hnr0⟩ :=
    exists_tough_cutset_of_edge hG hdeg3 huv0
  have hk_gt : n < 3 * Bset.ncard :=
    cutset_gt_n_div_three hG hdeg huv0 hBpos hGB hGeB hu0 hv0 hnr0
  let B : Finset V := Bset.toFinset
  let A : Finset V := Bsetᶜ.toFinset
  let k := Bset.ncard
  have hBcard : B.card = k := (Set.ncard_eq_toFinset_card' Bset).symm
  have hAcard : A.card = n - k := by
    have hadd : Bset.ncard + Bsetᶜ.ncard = n := by
      rw [Set.ncard_add_ncard_compl Bset, Nat.card_eq_fintype_card]
    rw [← Set.ncard_eq_toFinset_card']; omega
  -- Since (G - e) - B has k + 1 nonempty components inside A, k + 1 ≤ |A| = n - k, so 2k + 1 ≤ n
  have h2k_lt : 2 * k + 1 ≤ n := by
    have hsurj : Function.Surjective ((G.deleteEdges {s(u₀, v₀)}).induce Bsetᶜ).connectedComponentMk := by
      intro c; induction c using ConnectedComponent.ind with | _ w => exact ⟨w, rfl⟩
    have hle : numComponents (G.deleteEdges {s(u₀, v₀)}) Bset ≤ Nat.card (↥Bsetᶜ) :=
      Nat.card_le_card_of_surjective _ hsurj
    have hcard_c : Nat.card (↥Bsetᶜ) = n - k := by
      have : Nat.card (↥Bsetᶜ) = Bsetᶜ.ncard := rfl
      rw [this, Set.ncard_eq_toFinset_card']; exact hAcard
    omega
  -- Components of G - B
  let H := G.induce Bsetᶜ
  have hHcard : Fintype.card H.ConnectedComponent = k := by
    rw [← Nat.card_eq_fintype_card]; exact hGB
  let compSet : H.ConnectedComponent → Finset V := fun c =>
    Finset.univ.filter (fun x => ∃ hx : x ∉ Bset, H.connectedComponentMk ⟨x, hx⟩ = c)
  have hcomp_ne : ∀ c : H.ConnectedComponent, 1 ≤ (compSet c).card := by
    intro c
    induction c using ConnectedComponent.ind with | _ w =>
    exact Finset.card_pos.mpr ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2, rfl⟩⟩
  have hdisj_comp : Set.PairwiseDisjoint (↑(Finset.univ : Finset H.ConnectedComponent)) compSet := by
    intro c₁ _ c₂ _ hne
    change Disjoint (compSet c₁) (compSet c₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp hx₁).2
    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp hx₂).2
    exact hne (h1.symm.trans h2)
  have hbiUnion : Finset.univ.biUnion compSet = A := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compSet, Finset.mem_filter,
      A, Set.mem_toFinset, Set.mem_compl_iff]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨H.connectedComponentMk ⟨x, hx⟩, hx, rfl⟩⟩
  have hsum_comp : ∑ c : H.ConnectedComponent, (compSet c).card = A.card := by
    rw [← Finset.card_biUnion hdisj_comp, hbiUnion]
  -- Small components (size ≤ 2) and their vertices A_small
  let Csmall : Finset H.ConnectedComponent := Finset.univ.filter (fun c => (compSet c).card ≤ 2)
  let Clarge : Finset H.ConnectedComponent := Finset.univ.filter (fun c => 3 ≤ (compSet c).card)
  let Asmall : Finset V := Csmall.biUnion compSet
  -- If there exists a ∈ Asmall and b ∈ B with a ~ b and |N(b) ∩ A| ≥ n/3 + 1, we win!
  by_cases hgood : ∃ b ∈ B, ∃ a ∈ Asmall, G.Adj a b ∧
      (n : ℝ) / 3 + 1 ≤ ((G.neighborFinset b ∩ A).card : ℝ)
  · obtain ⟨b, hbB, a, haSmall, hab, hb_deg⟩ := hgood
    refine ⟨a, b, hab, ?_⟩
    -- a lies in a component c of size ≤ 2, so a has at most 1 neighbor in A
    obtain ⟨c, hcSmall, ha_c⟩ := Finset.mem_biUnion.mp haSmall
    have hc_le2 : (compSet c).card ≤ 2 := (Finset.mem_filter.mp hcSmall).2
    have haA : a ∈ A := hbiUnion ▸ Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ c, ha_c⟩
    have ha_A_le : (G.neighborFinset a ∩ A).card ≤ 1 := by
      have hsub : G.neighborFinset a ∩ A ⊆ (compSet c).erase a := by
        intro y hy
        obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
        have hay := (SimpleGraph.mem_neighborFinset G a y).mp hyN
        have hyB : y ∉ Bset := Set.mem_toFinset.mp hyA
        obtain ⟨haB, hac⟩ := (Finset.mem_filter.mp ha_c).2
        refine Finset.mem_erase.mpr ⟨hay.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, ?_⟩⟩
        exact (ConnectedComponent.sound (Adj.reachable (G := H) (u := ⟨a, haB⟩) (v := ⟨y, hyB⟩) hay)).symm.trans hac
      calc (G.neighborFinset a ∩ A).card
          ≤ ((compSet c).erase a).card := Finset.card_le_card hsub
        _ = (compSet c).card - 1 := Finset.card_erase_of_mem ha_c
        _ ≤ 1 := by omega
    have ha_part : (G.neighborFinset a ∩ A).card + (G.neighborFinset a ∩ B).card = G.degree a := by
      rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left]
      · have hAB : A ∪ B = Finset.univ := by
          ext y; simp only [Finset.mem_union, A, B, Set.mem_toFinset, Set.mem_compl_iff,
            Finset.mem_univ, iff_true]; tauto
        rw [hAB, Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        have h1 : y ∉ Bset := Set.mem_toFinset.mp (Finset.mem_inter.mp hy1).2
        have h2 : y ∈ Bset := Set.mem_toFinset.mp (Finset.mem_inter.mp hy2).2
        exact h1 h2
    -- Open neighborhood contains (N(a) ∩ B).erase b and (N(b) ∩ A).erase a (disjoint!)
    let S1 := (G.neighborFinset a ∩ B).erase b
    let S2 := (G.neighborFinset b ∩ A).erase a
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      have h1 : y ∈ Bset := Set.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hy1)).2
      have h2 : y ∉ Bset := Set.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hy2)).2
      exact h2 h1
    have hsub_open : S1 ∪ S2 ⊆ (G.neighborFinset a ∪ G.neighborFinset b) \ {a, b} := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · obtain ⟨hyb, hy1'⟩ := Finset.mem_erase.mp hy1
        obtain ⟨hyaN, hyB⟩ := Finset.mem_inter.mp hy1'
        refine ⟨Or.inl hyaN, ?_⟩
        rintro (rfl | rfl)
        · exact ((SimpleGraph.mem_neighborFinset G y y).mp hyaN).ne rfl
        · exact hyb rfl
      · obtain ⟨hya, hy2'⟩ := Finset.mem_erase.mp hy2
        obtain ⟨hybN, hyA⟩ := Finset.mem_inter.mp hy2'
        refine ⟨Or.inr hybN, ?_⟩
        rintro (rfl | rfl)
        · exact hya rfl
        · exact ((SimpleGraph.mem_neighborFinset G y y).mp hybN).ne rfl
    have hcard_open : S1.card + S2.card ≤ ((G.neighborFinset a ∪ G.neighborFinset b) \ {a, b}).card := by
      rw [← Finset.card_union_of_disjoint hdisj12]
      exact Finset.card_le_card hsub_open
    have hb_in : b ∈ G.neighborFinset a ∩ B :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a b).mpr hab, hbB⟩
    have ha_in : a ∈ G.neighborFinset b ∩ A :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b a).mpr hab.symm, haA⟩
    have hS1_card : S1.card = (G.neighborFinset a ∩ B).card - 1 := Finset.card_erase_of_mem hb_in
    have hS2_card : S2.card = (G.neighborFinset b ∩ A).card - 1 := Finset.card_erase_of_mem ha_in
    have haB_pos : 1 ≤ (G.neighborFinset a ∩ B).card := Finset.card_pos.mpr ⟨b, hb_in⟩
    have hbA_pos : 1 ≤ (G.neighborFinset b ∩ A).card := Finset.card_pos.mpr ⟨a, ha_in⟩
    have ha_deg : (n : ℝ) / 3 + 1 < (G.degree a : ℝ) := hdeg a
    have hopen_r : ((S1.card : ℝ) + (S2.card : ℝ)) ≤
        (((G.neighborFinset a ∪ G.neighborFinset b) \ {a, b}).card : ℝ) := by
      exact_mod_cast hcard_open
    have hS1_r : (S1.card : ℝ) = ((G.neighborFinset a ∩ B).card : ℝ) - 1 := by
      have : S1.card + 1 = (G.neighborFinset a ∩ B).card := by omega
      have h' : (S1.card : ℝ) + 1 = ((G.neighborFinset a ∩ B).card : ℝ) := by exact_mod_cast this
      linarith
    have hS2_r : (S2.card : ℝ) = ((G.neighborFinset b ∩ A).card : ℝ) - 1 := by
      have : S2.card + 1 = (G.neighborFinset b ∩ A).card := by omega
      have h' : (S2.card : ℝ) + 1 = ((G.neighborFinset b ∩ A).card : ℝ) := by exact_mod_cast this
      linarith
    have ha_part_r : ((G.neighborFinset a ∩ A).card : ℝ) + ((G.neighborFinset a ∩ B).card : ℝ) =
        (G.degree a : ℝ) := by exact_mod_cast ha_part
    have ha_A_r : ((G.neighborFinset a ∩ A).card : ℝ) ≤ 1 := by exact_mod_cast ha_A_le
    change 2 * (n : ℝ) / 3 - 1 < (((G.neighborFinset a ∪ G.neighborFinset b) \ {a, b}).card : ℝ)
    linarith
  · -- Contradiction via double counting e(A, B)!
    push Not at hgood
    let eAB : ℕ := ∑ a ∈ A, (G.neighborFinset a ∩ B).card
    have heAB_eq : eAB = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
      have h1 : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
        intro a _
        rw [← Finset.card_filter]
        congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have h2 : ∀ b ∈ B, (G.neighborFinset b ∩ A).card = ∑ a ∈ A, if G.Adj a b then 1 else 0 := by
        intro b _
        rw [← Finset.card_filter]
        congr 1; ext a; simp [SimpleGraph.mem_neighborFinset, adj_comm, and_comm]
      calc eAB = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := Finset.sum_congr rfl h1
        _ = ∑ b ∈ B, ∑ a ∈ A, if G.Adj a b then 1 else 0 := Finset.sum_comm
        _ = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := (Finset.sum_congr rfl h2).symm
    let x : ℝ := (k : ℝ) - (n : ℝ) / 3
    have hx_def : x = (k : ℝ) - (n : ℝ) / 3 := rfl
    have hx_pos : 0 < x := by
      have : (n : ℝ) < 3 * (k : ℝ) := by exact_mod_cast hk_gt
      linarith
    have hx_lt : x < (n : ℝ) / 6 := by
      have : 2 * (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h2k_lt
      linarith
    -- I. Lower bound on eAB
    have hsum_deg : ∑ a ∈ A, G.degree a = eAB + ∑ a ∈ A, (G.neighborFinset a ∩ A).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left]
      · have hAB : B ∪ A = Finset.univ := by
          ext y; simp only [Finset.mem_union, A, B, Set.mem_toFinset, Set.mem_compl_iff,
            Finset.mem_univ, iff_true]; tauto
        rw [hAB, Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        exact (Set.mem_toFinset.mp (Finset.mem_inter.mp hy2).2)
          (Set.mem_toFinset.mp (Finset.mem_inter.mp hy1).2)
    have hAA_ub : ∑ a ∈ A, (G.neighborFinset a ∩ A).card ≤ (A.card - k + 1) * (A.card - k) := by
      have hbi : ∑ a ∈ A, (G.neighborFinset a ∩ A).card =
          ∑ c : H.ConnectedComponent, ∑ a ∈ compSet c, (G.neighborFinset a ∩ A).card := by
        rw [← hbiUnion, Finset.sum_biUnion hdisj_comp]
      rw [hbi]
      have hstep : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
          ∑ a ∈ compSet c, (G.neighborFinset a ∩ A).card ≤
            (compSet c).card * ((compSet c).card - 1) := by
        intro c _
        calc ∑ a ∈ compSet c, (G.neighborFinset a ∩ A).card
            ≤ ∑ _a ∈ compSet c, ((compSet c).card - 1) := by
              refine Finset.sum_le_sum fun a ha => ?_
              have hsub : G.neighborFinset a ∩ A ⊆ (compSet c).erase a := by
                intro y hy
                obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
                have hay := (SimpleGraph.mem_neighborFinset G a y).mp hyN
                have hyB : y ∉ Bset := Set.mem_toFinset.mp hyA
                obtain ⟨haB, hac⟩ := (Finset.mem_filter.mp ha).2
                refine Finset.mem_erase.mpr ⟨hay.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, ?_⟩⟩
                exact (ConnectedComponent.sound (Adj.reachable (G := H) (u := ⟨a, haB⟩) (v := ⟨y, hyB⟩) hay)).symm.trans hac
              exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem ha)
          _ = (compSet c).card * ((compSet c).card - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
      calc ∑ c : H.ConnectedComponent, ∑ a ∈ compSet c, (G.neighborFinset a ∩ A).card
          ≤ ∑ c : H.ConnectedComponent, (compSet c).card * ((compSet c).card - 1) :=
            Finset.sum_le_sum hstep
        _ ≤ (∑ c : H.ConnectedComponent, (compSet c).card -
              (Finset.univ : Finset H.ConnectedComponent).card + 1) *
            (∑ c : H.ConnectedComponent, (compSet c).card -
              (Finset.univ : Finset H.ConnectedComponent).card) :=
            sum_mul_sub_one_le Finset.univ (fun c => (compSet c).card) (fun c _ => hcomp_ne c)
        _ = (A.card - k + 1) * (A.card - k) := by
            rw [hsum_comp, Finset.card_univ, hHcard]
    have heAB_lb : (n : ℝ) ^ 2 / 9 + (n : ℝ) / 3 + (n : ℝ) * x + x - 4 * x ^ 2 < (eAB : ℝ) := by
      have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
      have hsum_deg_gt : (A.card : ℝ) * ((n : ℝ) / 3 + 1) < ∑ a ∈ A, (G.degree a : ℝ) := by
        have hconst : ∑ _a ∈ A, ((n : ℝ) / 3 + 1) = (A.card : ℝ) * ((n : ℝ) / 3 + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [← hconst]
        exact Finset.sum_lt_sum_of_nonempty hA_ne (fun a _ => hdeg a)
      have hsum_deg_r : ∑ a ∈ A, (G.degree a : ℝ) =
          (eAB : ℝ) + ((∑ a ∈ A, (G.neighborFinset a ∩ A).card : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hsum_deg, Nat.cast_add]
      have hAcard_r : (A.card : ℝ) = 2 * (n : ℝ) / 3 - x := by
        have : A.card + k = n := by omega
        have h' : (A.card : ℝ) + (k : ℝ) = (n : ℝ) := by exact_mod_cast this
        linarith
      have hAA_r : ((∑ a ∈ A, (G.neighborFinset a ∩ A).card : ℕ) : ℝ) ≤
          ((n : ℝ) / 3 - 2 * x + 1) * ((n : ℝ) / 3 - 2 * x) := by
        have hle_r : ((∑ a ∈ A, (G.neighborFinset a ∩ A).card : ℕ) : ℝ) ≤
            (((A.card - k + 1) * (A.card - k) : ℕ) : ℝ) := by exact_mod_cast hAA_ub
        have hsub_r : ((A.card - k : ℕ) : ℝ) = (n : ℝ) / 3 - 2 * x := by
          have : (A.card - k) + k = A.card := by omega
          have h' : ((A.card - k : ℕ) : ℝ) + (k : ℝ) = (A.card : ℝ) := by exact_mod_cast this
          linarith
        have hcast : (((A.card - k + 1) * (A.card - k) : ℕ) : ℝ) =
            (((A.card - k : ℕ) : ℝ) + 1) * ((A.card - k : ℕ) : ℝ) := by push_cast; ring
        rw [hcast, hsub_r] at hle_r
        exact hle_r
      nlinarith
    -- II. Upper bound on eAB
    -- First show Csmall.card ≥ n / 6 + 2x
    have hCsmall_lb : (n : ℝ) / 6 + 2 * x ≤ (Csmall.card : ℝ) := by
      have hpart : Csmall.card + Clarge.card = k := by
        have hdisj : Disjoint Csmall Clarge := by
          rw [Finset.disjoint_left]; intro c h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hu : Csmall ∪ Clarge = Finset.univ := by
          ext c; simp only [Finset.mem_union, Csmall, Clarge, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; omega
        rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, hHcard]
      have hsum_ge : Csmall.card + 3 * Clarge.card ≤ A.card := by
        have hdisj : Disjoint Csmall Clarge := by
          rw [Finset.disjoint_left]; intro c h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hu : Csmall ∪ Clarge = Finset.univ := by
          ext c; simp only [Finset.mem_union, Csmall, Clarge, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; omega
        rw [← hsum_comp, ← hu, Finset.sum_union hdisj]
        have h1 : Csmall.card ≤ ∑ c ∈ Csmall, (compSet c).card := by
          calc Csmall.card = ∑ _c ∈ Csmall, 1 := by simp
            _ ≤ ∑ c ∈ Csmall, (compSet c).card := Finset.sum_le_sum (fun c _ => hcomp_ne c)
        have h2 : 3 * Clarge.card ≤ ∑ c ∈ Clarge, (compSet c).card := by
          calc 3 * Clarge.card = ∑ _c ∈ Clarge, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ c ∈ Clarge, (compSet c).card :=
              Finset.sum_le_sum (fun c hc => (Finset.mem_filter.mp hc).2)
        omega
      have hpart_r : (Csmall.card : ℝ) + (Clarge.card : ℝ) = k := by exact_mod_cast hpart
      have hsum_r : (Csmall.card : ℝ) + 3 * (Clarge.card : ℝ) ≤ A.card := by exact_mod_cast hsum_ge
      have hA_r : (A.card : ℝ) = (n : ℝ) - k := by
        have : A.card + k = n := by omega
        have h' : (A.card : ℝ) + k = n := by exact_mod_cast this
        linarith
      linarith
    -- Asmall.card ≥ Csmall.card
    have hAsmall_lb : Csmall.card ≤ Asmall.card := by
      rw [Finset.card_biUnion (fun c₁ _ c₂ _ hne => hdisj_comp (Finset.mem_univ c₁) (Finset.mem_univ c₂) hne)]
      calc Csmall.card = ∑ _c ∈ Csmall, 1 := by simp
        _ ≤ ∑ c ∈ Csmall, (compSet c).card := Finset.sum_le_sum (fun c _ => hcomp_ne c)
    -- Asmall is nonempty, so pick a₀ ∈ Asmall
    have hAsmall_ne : Asmall.Nonempty := by
      apply Finset.card_pos.mp
      have : (0 : ℝ) < (Csmall.card : ℝ) := by
        have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      have : 0 < Csmall.card := by exact_mod_cast this
      omega
    -- Partition B into B₁ (neighbors of Asmall) and B₂ (rest of B)
    let B₁ : Finset V := B.filter (fun b => ∃ a ∈ Asmall, G.Adj a b)
    let B₂ : Finset V := B.filter (fun b => ¬ ∃ a ∈ Asmall, G.Adj a b)
    have hB_disj : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hB_union : B₁ ∪ B₂ = B := by
      ext b
      simp only [Finset.mem_union, B₁, B₂, Finset.mem_filter]
      constructor
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
      · intro hb
        by_cases h : ∃ a ∈ Asmall, G.Adj a b
        · exact Or.inl ⟨hb, h⟩
        · exact Or.inr ⟨hb, h⟩
    have hB_part : B₁.card + B₂.card = k := by
      rw [← Finset.card_union_of_disjoint hB_disj, hB_union, hBcard]
    -- |B₁| > n / 3 (via neighbors of a₀ in B)
    have hB1_gt : (n : ℝ) / 3 < (B₁.card : ℝ) := by
      obtain ⟨a₀, ha0⟩ := hAsmall_ne
      obtain ⟨c₀, hc0Small, ha0_c⟩ := Finset.mem_biUnion.mp ha0
      have hc0_le2 : (compSet c₀).card ≤ 2 := (Finset.mem_filter.mp hc0Small).2
      have hsub1 : G.neighborFinset a₀ ∩ B ⊆ B₁ := by
        intro b hb
        obtain ⟨hbN, hbB⟩ := Finset.mem_inter.mp hb
        exact Finset.mem_filter.mpr ⟨hbB, a₀, ha0, (SimpleGraph.mem_neighborFinset G a₀ b).mp hbN⟩
      have ha0_A_le : (G.neighborFinset a₀ ∩ A).card ≤ 1 := by
        have hsub : G.neighborFinset a₀ ∩ A ⊆ (compSet c₀).erase a₀ := by
          intro y hy
          obtain ⟨hyN, hyA⟩ := Finset.mem_inter.mp hy
          have hay := (SimpleGraph.mem_neighborFinset G a₀ y).mp hyN
          have hyB : y ∉ Bset := Set.mem_toFinset.mp hyA
          obtain ⟨haB, hac⟩ := (Finset.mem_filter.mp ha0_c).2
          refine Finset.mem_erase.mpr ⟨hay.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyB, ?_⟩⟩
          exact (ConnectedComponent.sound (Adj.reachable (G := H) (u := ⟨a₀, haB⟩) (v := ⟨y, hyB⟩) hay)).symm.trans hac
        calc (G.neighborFinset a₀ ∩ A).card
            ≤ ((compSet c₀).erase a₀).card := Finset.card_le_card hsub
          _ = (compSet c₀).card - 1 := Finset.card_erase_of_mem ha0_c
          _ ≤ 1 := by omega
      have ha0_part : (G.neighborFinset a₀ ∩ A).card + (G.neighborFinset a₀ ∩ B).card = G.degree a₀ := by
        rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left]
        · have hAB : A ∪ B = Finset.univ := by
            ext y; simp only [Finset.mem_union, A, B, Set.mem_toFinset, Set.mem_compl_iff,
              Finset.mem_univ, iff_true]; tauto
          rw [hAB, Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
        · rw [Finset.disjoint_left]
          intro y hy1 hy2
          exact (Set.mem_toFinset.mp (Finset.mem_inter.mp hy1).2)
            (Set.mem_toFinset.mp (Finset.mem_inter.mp hy2).2)
      have hle_B1 : (G.neighborFinset a₀ ∩ B).card ≤ B₁.card := Finset.card_le_card hsub1
      have h1 : G.degree a₀ ≤ B₁.card + 1 := by omega
      have h1r : (G.degree a₀ : ℝ) ≤ (B₁.card : ℝ) + 1 := by exact_mod_cast h1
      linarith [hdeg a₀]
    -- Every b ∈ B₁ has |N(b) ∩ A| < n / 3 + 1; every b ∈ B₂ has |N(b) ∩ A| ≤ n / 2 - 3x
    have hb1_ub : ∀ b ∈ B₁, ((G.neighborFinset b ∩ A).card : ℝ) ≤ (n : ℝ) / 3 + 1 := by
      intro b hb1
      obtain ⟨hbB, a, haSmall, hab⟩ := Finset.mem_filter.mp hb1
      exact le_of_lt (hgood b hbB a haSmall hab)
    have hb2_ub : ∀ b ∈ B₂, ((G.neighborFinset b ∩ A).card : ℝ) ≤ (n : ℝ) / 2 - 3 * x := by
      intro b hb2
      obtain ⟨_, hno⟩ := Finset.mem_filter.mp hb2
      have hsub : G.neighborFinset b ∩ A ⊆ A \ Asmall := by
        intro a ha
        obtain ⟨haN, haA⟩ := Finset.mem_inter.mp ha
        refine Finset.mem_sdiff.mpr ⟨haA, fun haSmall => hno ⟨a, haSmall, ?_⟩⟩
        exact ((SimpleGraph.mem_neighborFinset G b a).mp haN).symm
      have hAsmall_sub : Asmall ⊆ A := by
        rw [← hbiUnion]
        exact Finset.biUnion_subset_biUnion_of_subset_left compSet (Finset.subset_univ Csmall)
      have hle : (G.neighborFinset b ∩ A).card ≤ A.card - Asmall.card := by
        calc (G.neighborFinset b ∩ A).card
            ≤ (A \ Asmall).card := Finset.card_le_card hsub
          _ = A.card - Asmall.card := Finset.card_sdiff_of_subset hAsmall_sub
      have hAsmall_le : Asmall.card ≤ A.card := Finset.card_le_card hAsmall_sub
      have hler : ((G.neighborFinset b ∩ A).card : ℝ) ≤ (A.card : ℝ) - (Asmall.card : ℝ) := by
        have : (G.neighborFinset b ∩ A).card + Asmall.card ≤ A.card := by omega
        have h' : ((G.neighborFinset b ∩ A).card : ℝ) + (Asmall.card : ℝ) ≤ A.card := by
          exact_mod_cast this
        linarith
      have hAsmall_r : (Csmall.card : ℝ) ≤ (Asmall.card : ℝ) := by exact_mod_cast hAsmall_lb
      have hAcard_r : (A.card : ℝ) = 2 * (n : ℝ) / 3 - x := by
        have : A.card + k = n := by omega
        have h' : (A.card : ℝ) + k = n := by exact_mod_cast this
        linarith
      linarith
    -- Sum over B = B₁ ∪ B₂
    have heAB_sum : (eAB : ℝ) = ∑ b ∈ B₁, ((G.neighborFinset b ∩ A).card : ℝ) +
        ∑ b ∈ B₂, ((G.neighborFinset b ∩ A).card : ℝ) := by
      rw [heAB_eq, ← hB_union, Finset.sum_union hB_disj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    have hsum1 : ∑ b ∈ B₁, ((G.neighborFinset b ∩ A).card : ℝ) ≤
        (B₁.card : ℝ) * ((n : ℝ) / 3 + 1) := by
      calc ∑ b ∈ B₁, ((G.neighborFinset b ∩ A).card : ℝ)
          ≤ ∑ _b ∈ B₁, ((n : ℝ) / 3 + 1) := Finset.sum_le_sum hb1_ub
        _ = (B₁.card : ℝ) * ((n : ℝ) / 3 + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : ∑ b ∈ B₂, ((G.neighborFinset b ∩ A).card : ℝ) ≤
        (B₂.card : ℝ) * ((n : ℝ) / 2 - 3 * x) := by
      calc ∑ b ∈ B₂, ((G.neighborFinset b ∩ A).card : ℝ)
          ≤ ∑ _b ∈ B₂, ((n : ℝ) / 2 - 3 * x) := Finset.sum_le_sum hb2_ub
        _ = (B₂.card : ℝ) * ((n : ℝ) / 2 - 3 * x) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB_part_r : (B₁.card : ℝ) + (B₂.card : ℝ) = (n : ℝ) / 3 + x := by
      have : (B₁.card : ℝ) + (B₂.card : ℝ) = k := by exact_mod_cast hB_part
      linarith
    have hB2_nonneg : (0 : ℝ) ≤ (B₂.card : ℝ) := Nat.cast_nonneg _
    have hB2_lt : (B₂.card : ℝ) < x := by linarith
    -- Case split on whether n/2 - 3x ≤ n/3 + 1 or n/3 + 1 < n/2 - 3x
    by_cases hcmp : (n : ℝ) / 2 - 3 * x ≤ (n : ℝ) / 3 + 1
    · -- Then eAB ≤ k * (n/3 + 1), contradicting heAB_lb since 0 < x < n/6
      have heAB_ub : (eAB : ℝ) ≤ ((n : ℝ) / 3 + x) * ((n : ℝ) / 3 + 1) := by
        nlinarith only [heAB_sum, hsum1, hsum2, hB_part_r, hB2_nonneg, hcmp]
      nlinarith only [heAB_lb, heAB_ub, hx_pos, hx_lt]
    · -- Then (n/2 - 3x) - (n/3 + 1) > 0, so replacing B₂.card by x strictly increases bound
      have hcmp' : (n : ℝ) / 3 + 1 < (n : ℝ) / 2 - 3 * x := not_le.mp hcmp
      have heAB_ub : (eAB : ℝ) ≤ (n : ℝ) / 3 * ((n : ℝ) / 3 + 1) + x * ((n : ℝ) / 2 - 3 * x) := by
        nlinarith only [heAB_sum, hsum1, hsum2, hB_part_r, hB2_lt, hcmp']
      nlinarith only [heAB_lb, heAB_ub, hx_pos, hx_lt]

/--
Katona, Soltész and Varga [KSV18, Theorem 1.7] proved that every minimally $1$-tough graph on
$n$ vertices has a vertex of degree at most $\frac{n}{3} + 1$.
-/
public theorem katona_soltesz_varga_proof (V : Type) [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsMinimallyTough G 1) :
    ∃ v, (G.degree v : ℝ) ≤ (Fintype.card V : ℝ) / 3 + 1 := by
  classical
  by_contra h
  push Not at h
  let n := Fintype.card V
  have hn3 : 3 ≤ n := three_le_card_of_minTough hG
  have hdeg3 : ∀ x : V, 3 ≤ G.degree x := by
    intro x
    have hn3r : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have : (2 : ℝ) < (G.degree x : ℝ) := by linarith [h x]
    have : 2 < G.degree x := by exact_mod_cast this
    omega
  obtain ⟨a, b, hab, hopen⟩ := exists_edge_large_open_nhd hG h
  obtain ⟨S, hSpos, hGS, hGeS, ha, hb, hnr⟩ := exists_tough_cutset_of_edge hG hdeg3 hab
  have hk_gt : n < 3 * S.ncard := cutset_gt_n_div_three hG h hab hSpos hGS hGeS ha hb hnr
  let Ge := G.deleteEdges {s(a, b)}
  let H := Ge.induce Sᶜ
  let ca := H.connectedComponentMk ⟨a, ha⟩
  let cb := H.connectedComponentMk ⟨b, hb⟩
  have hcab : ca ≠ cb := fun heq => hnr (ConnectedComponent.exact heq)
  have hex_rep : ∀ c : H.ConnectedComponent, ∃ w : ↥Sᶜ, H.connectedComponentMk w = c := by
    intro c; induction c using ConnectedComponent.ind with | _ w => exact ⟨w, rfl⟩
  let repS : H.ConnectedComponent → ↥Sᶜ := fun c =>
    if c = ca then ⟨a, ha⟩ else if c = cb then ⟨b, hb⟩ else (hex_rep c).choose
  let rep : H.ConnectedComponent → V := fun c => (repS c).1
  have hrep_comp : ∀ c : H.ConnectedComponent, H.connectedComponentMk (repS c) = c := by
    intro c
    simp only [repS]
    split_ifs with h1 h2
    · exact h1.symm
    · exact h2.symm
    · exact (hex_rep c).choose_spec
  have hrep_inj : Function.Injective rep := by
    intro c₁ c₂ heq
    rw [← hrep_comp c₁, ← hrep_comp c₂]
    congr 1
    exact Subtype.ext heq
  let I : Finset V := Finset.univ.image rep
  have hI_card : I.card = S.ncard + 1 := by
    rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hGeS
  let Nopen : Finset V := (G.neighborFinset a ∪ G.neighborFinset b) \ {a, b}
  have hdisj : Disjoint I Nopen := by
    rw [Finset.disjoint_left]
    intro y hyI hyN
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hyI
    obtain ⟨hyAB, hy_not⟩ := Finset.mem_sdiff.mp hyN
    have hy_nea : rep c ≠ a := fun h => hy_not (by simp [h])
    have hy_neb : rep c ≠ b := fun h => hy_not (by simp [h])
    have hc_nea : c ≠ ca := fun h => hy_nea (by simp [rep, repS, h])
    have hc_neb : c ≠ cb := fun h => hy_neb (by simp [rep, repS, h, hcab.symm])
    have hyS : rep c ∉ S := (repS c).2
    have hyc : H.connectedComponentMk ⟨rep c, hyS⟩ = c := hrep_comp c
    rcases Finset.mem_union.mp hyAB with hyA | hyB
    · have hadj : G.Adj a (rep c) := (SimpleGraph.mem_neighborFinset G a (rep c)).mp hyA
      have hadjH : H.Adj ⟨a, ha⟩ ⟨rep c, hyS⟩ := ⟨hadj, fun hbad => by
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hbad
        rcases hbad.1 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hy_neb h2
        · exact hab.ne h1⟩
      exact hc_nea (hyc.symm.trans (ConnectedComponent.sound hadjH.reachable).symm)
    · have hadj : G.Adj b (rep c) := (SimpleGraph.mem_neighborFinset G b (rep c)).mp hyB
      have hadjH : H.Adj ⟨b, hb⟩ ⟨rep c, hyS⟩ := ⟨hadj, fun hbad => by
        rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hbad
        rcases hbad.1 with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hab.ne.symm h1
        · exact hy_nea h2⟩
      exact hc_neb (hyc.symm.trans (ConnectedComponent.sound hadjH.reachable).symm)
  have hle_n : I.card + Nopen.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hle_nr : (I.card : ℝ) + (Nopen.card : ℝ) ≤ n := by exact_mod_cast hle_n
  have hI_r : (I.card : ℝ) = (S.ncard : ℝ) + 1 := by exact_mod_cast hI_card
  have hk_r : (n : ℝ) < 3 * (S.ncard : ℝ) := by exact_mod_cast hk_gt
  have hopen' : 2 * (n : ℝ) / 3 - 1 < (Nopen.card : ℝ) := hopen
  linarith

end Mathoverflow210811
