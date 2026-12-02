module

public import KriesellToughness.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Disproof of the Generalized Kriesell Conjecture

We construct the 10-vertex, 4-regular $2$-blowup of $C_5$ on `ZMod 5 × Bool` (isomorphic to
the circulant graph $\operatorname{Circ}(10, \{1, 4\})$), prove it is minimally $(4/3)$-tough,
and observe that every vertex has degree $4 \neq 3 = \lceil 2 \cdot (4/3) \rceil$.
-/

open SimpleGraph

namespace Mathoverflow210811

public theorem generalized_kriesell_conjecture_false_proof :
    ¬ ∀ t : ℝ, 0 < t → ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsMinimallyTough G t → ∃ v, G.degree v = ⌈2 * t⌉₊ := by
  intro h
  classical
  -- Counterexample: the 2-blowup of C₅ on ZMod 5 × Bool (4-regular, minimally (4/3)-tough).
  let G : SimpleGraph (ZMod 5 × Bool) := {
    Adj := fun u v => u.1 - v.1 = 1 ∨ v.1 - u.1 = 1
    symm := ⟨fun _ _ huv => huv.symm⟩
    loopless := ⟨fun u hu => by simp at hu; exact absurd hu (by decide)⟩
  }
  have iso_inj : ∀ {W : Type} {H : SimpleGraph W} {x y : W},
      (∀ z, ¬ H.Adj x z) → H.Reachable x y → x = y := by
    intro W H x y hiso hr
    obtain ⟨p⟩ := hr
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (hiso _)
  have hAdj : ∀ (i j : ZMod 5), (i - j = 1 ∨ j - i = 1) ↔ (j = i + 1 ∨ j = i - 1) := by
    decide
  have hTough : IsTough G (4 / 3) := by
    intro S hS
    have h43 : 4 * numComponents G S ≤ 3 * S.ncard := by
      let H := G.induce Sᶜ
      let A : Finset (ZMod 5) := Finset.univ.filter (fun i => ∃ b : Bool, (i, b) ∉ S)
      have hS_lb : 2 * (5 - A.card) ≤ S.ncard := by
        have hsub : (Finset.univ \ A) ×ˢ (Finset.univ : Finset Bool) ⊆ S.toFinset := by
          intro p hp
          simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Set.mem_toFinset, A, Finset.mem_filter, not_exists, not_not] at hp ⊢
          exact hp.1 p.2
        have hc := Finset.card_le_card hsub
        rw [Finset.card_product, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          ZMod.card, Finset.card_univ, Fintype.card_bool, ← Set.ncard_eq_toFinset_card'] at hc
        omega
      have hC_ub : numComponents G S ≤ 10 - S.ncard := by
        have hsurj : Function.Surjective H.connectedComponentMk := by
          intro c
          induction c using ConnectedComponent.ind with | _ u => exact ⟨u, rfl⟩
        have h1 : numComponents G S ≤ Nat.card (↥Sᶜ) :=
          Nat.card_le_card_of_surjective _ hsurj
        have h2 : S.ncard + (Sᶜ).ncard = 10 := by
          rw [Set.ncard_add_ncard_compl S, Nat.card_eq_fintype_card, Fintype.card_prod,
            ZMod.card, Fintype.card_bool]
        have h3 : Nat.card (↥Sᶜ) = (Sᶜ).ncard := rfl
        omega
      have hmk_adj : ∀ u v : ↥Sᶜ, (u.1.1 - v.1.1 = 1 ∨ v.1.1 - u.1.1 = 1) →
          H.connectedComponentMk u = H.connectedComponentMk v :=
        fun u v huv => ConnectedComponent.sound (Adj.reachable huv)
      have hfilterA : Finset.univ.filter (fun i : ZMod 5 => decide (i ∈ A) = true) = A := by
        ext i; simp
      by_cases hA2 : A.card ≤ 2
      · omega
      · by_cases hA3 : A.card = 3
        · have hex : ∀ P : ZMod 5 → Bool, (Finset.univ.filter (fun i => P i = true)).card = 3 →
              ∃ a b c : ZMod 5, P a = true ∧ P b = true ∧ (a - b = 1 ∨ b - a = 1) ∧
                ∀ x, P x = true → x = a ∨ x = b ∨ x = c := by
            decide
          obtain ⟨a, b, c, ha, hb, hab, hcov⟩ := hex (fun i => decide (i ∈ A)) (by
            rw [hfilterA]; exact hA3)
          simp only [decide_eq_true_eq] at ha hb hcov
          obtain ⟨ba, hba⟩ := (Finset.mem_filter.mp ha).2
          obtain ⟨bb, hbb⟩ := (Finset.mem_filter.mp hb).2
          let wa : ↥Sᶜ := ⟨(a, ba), hba⟩
          let wb : ↥Sᶜ := ⟨(b, bb), hbb⟩
          let g : Option Bool → H.ConnectedComponent
            | none => H.connectedComponentMk wa
            | some d => if hd : (c, d) ∉ S then H.connectedComponentMk ⟨(c, d), hd⟩
                        else H.connectedComponentMk wa
          have hg : Function.Surjective g := by
            intro comp
            induction comp using ConnectedComponent.ind with | _ u =>
            have huA : u.1.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1.2, u.2⟩
            rcases hcov u.1.1 huA with hua | hub | huc
            · refine ⟨none, ?_⟩
              exact ((hmk_adj u wb (hua ▸ hab)).trans (hmk_adj wb wa hab.symm)).symm
            · refine ⟨none, ?_⟩
              exact (hmk_adj u wa (hub ▸ hab.symm)).symm
            · refine ⟨some u.1.2, ?_⟩
              have hcd : (c, u.1.2) ∉ S := by
                have heq : (c, u.1.2) = u.1 := Prod.ext huc.symm rfl
                rw [heq]; exact u.2
              simp only [g, dif_pos hcd]
              congr 1
              exact Subtype.ext (Prod.ext huc.symm rfl)
          have hle : numComponents G S ≤ 3 := by
            have hcard := Nat.card_le_card_of_surjective g hg
            have h3 : Nat.card (Option Bool) = 3 := by
              rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
            exact hcard.trans_eq h3
          omega
        · have hA4 : 4 ≤ A.card := by omega
          have hex : ∀ P : ZMod 5 → Bool, 4 ≤ (Finset.univ.filter (fun i => P i = true)).card →
              ∀ x y : ZMod 5, P x = true → P y = true →
                ∃ z : ZMod 5, P z = true ∧ (x - z = 1 ∨ z - x = 1) ∧
                  (z = y ∨ (z - y = 1 ∨ y - z = 1) ∨
                    ∃ w : ZMod 5, P w = true ∧ (z - w = 1 ∨ w - z = 1) ∧
                      (w - y = 1 ∨ y - w = 1)) := by
            decide
          have hsub : Subsingleton H.ConnectedComponent := by
            refine ⟨fun comp₁ comp₂ => ?_⟩
            induction comp₁ using ConnectedComponent.ind with | _ u =>
            induction comp₂ using ConnectedComponent.ind with | _ v =>
            have huA : u.1.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1.2, u.2⟩
            have hvA : v.1.1 ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.1.2, v.2⟩
            obtain ⟨z, hz, huz, hzy⟩ := hex (fun i => decide (i ∈ A)) (by
              rw [hfilterA]; exact hA4) u.1.1 v.1.1 (by simpa using huA) (by simpa using hvA)
            simp only [decide_eq_true_eq] at hz
            obtain ⟨bz, hbz⟩ := (Finset.mem_filter.mp hz).2
            let wz : ↥Sᶜ := ⟨(z, bz), hbz⟩
            rcases hzy with rfl | hzy | ⟨w, hw, hzw, hwy⟩
            · exact hmk_adj u v huz
            · exact (hmk_adj u wz huz).trans (hmk_adj wz v hzy)
            · simp only [decide_eq_true_eq] at hw
              obtain ⟨bw, hbw⟩ := (Finset.mem_filter.mp hw).2
              let ww : ↥Sᶜ := ⟨(w, bw), hbw⟩
              exact ((hmk_adj u wz huz).trans (hmk_adj wz ww hzw)).trans (hmk_adj ww v hwy)
          have hle : numComponents G S ≤ 1 := natCard_le_one_of_subsingleton
          omega
    have hreal : (4 : ℝ) * (numComponents G S : ℝ) ≤ 3 * (S.ncard : ℝ) := by exact_mod_cast h43
    linarith
  have hNotToughGt : ∀ t' > (4 : ℝ) / 3, ¬ IsTough G t' := by
    intro t' ht' hGt'
    let S : Set (ZMod 5 × Bool) := {v | v.1 = 0 ∨ v.1 = 2}
    have hcardS : S.ncard = 4 := by
      rw [Set.ncard_eq_toFinset_card']
      have : S.toFinset = Finset.univ.filter (fun v : ZMod 5 × Bool => v.1 = 0 ∨ v.1 = 2) := by
        ext v; simp [S]
      rw [this]; decide
    have hv0 : ((1 : ZMod 5), false) ∉ S := by simp [S]; decide
    have hv1 : ((1 : ZMod 5), true) ∉ S := by simp [S]; decide
    have hv2 : ((3 : ZMod 5), false) ∉ S := by simp [S]; decide
    have hiso : ∀ b : Bool, ∀ z : ↥Sᶜ, ¬ (G.induce Sᶜ).Adj ⟨(1, b), by
        cases b <;> assumption⟩ z := by
      intro b z hadj
      rcases (hAdj 1 z.1.1).mp hadj with h1 | h1
      · exact z.2 (Or.inr (by rw [h1]; decide))
      · exact z.2 (Or.inl (by rw [h1]; decide))
    let f : Fin 3 → (G.induce Sᶜ).ConnectedComponent := ![
      (G.induce Sᶜ).connectedComponentMk ⟨(1, false), hv0⟩,
      (G.induce Sᶜ).connectedComponentMk ⟨(1, true), hv1⟩,
      (G.induce Sᶜ).connectedComponentMk ⟨(3, false), hv2⟩
    ]
    have hfinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
      · exact Bool.false_ne_true (congrArg (fun x : ↥Sᶜ => x.1.2) (iso_inj (hiso false) hij))
      · have h13 : (1 : ZMod 5) = 3 := congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso false) hij)
        exact absurd h13 (by decide)
      · exact Bool.false_ne_true (congrArg (fun x : ↥Sᶜ => x.1.2) (iso_inj (hiso true) hij)).symm
      · have h13 : (1 : ZMod 5) = 3 := congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso true) hij)
        exact absurd h13 (by decide)
      · have h13 : (1 : ZMod 5) = 3 := congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso false) hij.symm)
        exact absurd h13 (by decide)
      · have h13 : (1 : ZMod 5) = 3 := congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso true) hij.symm)
        exact absurd h13 (by decide)
    have h3 : 3 ≤ numComponents G S := by
      have hcard := Nat.card_le_card_of_injective f hfinj
      rwa [Nat.card_fin] at hcard
    have hle := hGt' S (by omega)
    rw [hcardS] at hle
    push_cast at hle
    have h3r : (3 : ℝ) ≤ numComponents G S := by exact_mod_cast h3
    nlinarith
  have hDel : ∀ u v : ZMod 5 × Bool, v.1 - u.1 = 1 →
      ¬ IsTough (G.deleteEdges {s(u, v)}) (4 / 3) := by
    intro u v huv ht
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    have hj : j = i + 1 := by
      have : j - i = 1 := huv
      calc j = (j - i) + i := by ring
        _ = 1 + i := by rw [this]
        _ = i + 1 := by ring
    subst hj
    let S : Set (ZMod 5 × Bool) := {w | w.1 = i + 2 ∨ w.1 = i + 4 ∨ w = (i, !a)}
    have hcardS : S.ncard = 5 := by
      rw [Set.ncard_eq_toFinset_card']
      have : S.toFinset = Finset.univ.filter
          (fun w : ZMod 5 × Bool => w.1 = i + 2 ∨ w.1 = i + 4 ∨ w = (i, !a)) := by
        ext w; simp [S]
      rw [this]
      have : ∀ i : ZMod 5, ∀ a : Bool, (Finset.univ.filter
          (fun w : ZMod 5 × Bool => w.1 = i + 2 ∨ w.1 = i + 4 ∨ w = (i, !a))).card = 5 := by
        decide
      exact this i a
    have hne : ∀ k : ZMod 5, k ≠ k + 2 ∧ k ≠ k + 4 ∧ k + 1 ≠ k + 2 ∧ k + 1 ≠ k + 4 ∧
        k + 3 ≠ k + 2 ∧ k + 3 ≠ k + 4 ∧ k + 3 ≠ k ∧ k + 1 ≠ k ∧ k + 3 ≠ k + 1 := by
      decide
    obtain ⟨h02, h04, h12, h14, h32, h34, h30, h10, h31⟩ := hne i
    have hw0 : (i + 3, false) ∉ S := by
      simp [S, h32, h34, h30]
    have hw1 : (i + 3, true) ∉ S := by
      simp [S, h32, h34, h30]
    have hw2 : (i + 1, b) ∉ S := by
      simp [S, h12, h14, h10]
    have hw3 : (i, a) ∉ S := by
      simp [S, h02, h04]
    let Ge := G.deleteEdges {s((i, a), (i + 1, b))}
    have hiso3 : ∀ d : Bool, ∀ z : ↥Sᶜ, ¬ (Ge.induce Sᶜ).Adj ⟨(i + 3, d), by
        cases d <;> assumption⟩ z := by
      intro d z hadj
      have h1 : z.1.1 = (i + 3) + 1 ∨ z.1.1 = (i + 3) - 1 := (hAdj (i + 3) z.1.1).mp hadj.1
      have h2 : z.1.1 = i + 4 ∨ z.1.1 = i + 2 := by
        rcases h1 with h1 | h1
        · left; rw [h1]; ring
        · right; rw [h1]; ring
      exact z.2 (by simp [S]; tauto)
    have hiso2 : ∀ z : ↥Sᶜ, ¬ (Ge.induce Sᶜ).Adj ⟨(i + 1, b), hw2⟩ z := by
      intro z hadj
      have h1 : z.1.1 = (i + 1) + 1 ∨ z.1.1 = (i + 1) - 1 := (hAdj (i + 1) z.1.1).mp hadj.1
      rcases h1 with h1 | h1
      · exact z.2 (Or.inl (by rw [h1]; ring))
      · have hzi : z.1.1 = i := by rw [h1]; ring
        by_cases hza : z.1.2 = a
        · have hzu : z.1 = (i, a) := Prod.ext hzi hza
          apply hadj.2
          simp only [Function.Embedding.coe_subtype, SimpleGraph.fromEdgeSet_adj,
            Set.mem_singleton_iff, hzu, Sym2.eq_swap]
          exact ⟨trivial, fun h => h10 (congrArg Prod.fst h)⟩
        · have hzna : z.1.2 = !a := by
            cases ha : a <;> cases hz2 : z.1.2 <;> rw [ha, hz2] at hza <;> first | rfl | exact absurd rfl hza
          exact z.2 (Or.inr (Or.inr (Prod.ext hzi hzna)))
    let f : Fin 4 → (Ge.induce Sᶜ).ConnectedComponent := ![
      (Ge.induce Sᶜ).connectedComponentMk ⟨(i + 3, false), hw0⟩,
      (Ge.induce Sᶜ).connectedComponentMk ⟨(i + 3, true), hw1⟩,
      (Ge.induce Sᶜ).connectedComponentMk ⟨(i + 1, b), hw2⟩,
      (Ge.induce Sᶜ).connectedComponentMk ⟨(i, a), hw3⟩
    ]
    have hfinj : Function.Injective f := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp [f] at hpq ⊢
      · exact Bool.false_ne_true (congrArg (fun x : ↥Sᶜ => x.1.2) (iso_inj (hiso3 false) hpq))
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso3 false) hpq)) h31
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso3 false) hpq)) h30
      · exact Bool.false_ne_true (congrArg (fun x : ↥Sᶜ => x.1.2) (iso_inj (hiso3 true) hpq)).symm
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso3 true) hpq)) h31
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso3 true) hpq)) h30
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj hiso2 hpq)) h31.symm
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj hiso2 hpq)) h31.symm
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj hiso2 hpq)) h10
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso3 false) hpq.symm)) h30
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj (hiso3 true) hpq.symm)) h30
      · exact absurd (congrArg (fun x : ↥Sᶜ => x.1.1) (iso_inj hiso2 hpq.symm)) h10
    have h4 : 4 ≤ numComponents Ge S := by
      have hcard := Nat.card_le_card_of_injective f hfinj
      rwa [Nat.card_fin] at hcard
    have hle : (4 : ℝ) / 3 * (numComponents Ge S : ℝ) ≤ (S.ncard : ℝ) := ht S (by
      change 1 < numComponents Ge S; omega)
    rw [hcardS] at hle
    push_cast at hle
    have h4r : (4 : ℝ) ≤ numComponents Ge S := by exact_mod_cast h4
    linarith
  have hMin : IsMinimallyTough G (4 / 3) := by
    refine ⟨⟨hTough, hNotToughGt⟩, fun e he => ?_⟩
    induction e using Sym2.ind with | _ u v =>
    rcases he with huv | hvu
    · rw [Sym2.eq_swap]; exact hDel v u huv
    · exact hDel u v hvu
  obtain ⟨v, hv⟩ := h (4 / 3) (by norm_num) (ZMod 5 × Bool) G hMin
  have hceil : ⌈2 * ((4 : ℝ) / 3)⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  have hdeg : G.degree v = 4 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnf : G.neighborFinset v =
        Finset.univ.filter (fun w : ZMod 5 × Bool => v.1 - w.1 = 1 ∨ w.1 - v.1 = 1) := by
      ext w; simp [G]
    rw [hnf]
    have : ∀ v : ZMod 5 × Bool,
        (Finset.univ.filter (fun w : ZMod 5 × Bool => v.1 - w.1 = 1 ∨ w.1 - v.1 = 1)).card = 4 := by
      decide
    exact this v
  omega

end Mathoverflow210811
