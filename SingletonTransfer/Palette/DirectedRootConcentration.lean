module

public import SingletonTransfer.Palette.DirectedClosureParameters
public import SingletonTransfer.Weighted.RootPartitionConcentration
public import SingletonTransfer.Weighted.CoordinateClosureMass

/-! Root concentration for actual ordered products, with an order cutoff independent of the factor count. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling

universe u

theorem directed_heavy_threshold_lower :
    (1/1048576 : ℝ) ≤ (1/64 : ℝ)*((1/2 : ℝ)/6)^(3/2 : ℝ) := by
  have hp := Real.rpow_le_rpow_of_exponent_ge
    (by norm_num : (0 : ℝ) < (1/2 : ℝ)/6) (by norm_num : (1/2 : ℝ)/6 ≤ 1)
    (by norm_num : (3/2 : ℝ) ≤ 2)
  norm_num only [Real.rpow_two] at hp
  norm_num at hp ⊢
  linarith only [hp]

theorem exists_directed_root_concentration_order (q : ℕ) {r ξ η : ℝ}
    (hr : 0 < r) (hrsmall : r < 1/8388608) (hξ : 0 < ξ)
    (hcap : (q : ℝ)*(r+ξ) < 1)
    (hcover : 2*η+(q : ℝ)*ξ < 1/4) (hsmall : 4*ξ < 3*r/50) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (X : Type u) [Fintype X] [DecidableEq X] (t : ℕ) [Nonempty (Fin t)],
      N ≤ Fintype.card X → ∀ (P : Fin t → Palette 3 X) (χ : (Fin t → X) → Option (Fin q)),
      (∀ i, (P i).Rainbow) →
      (∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card X)) →
      (∀ l, (pi P).Independent (RootPartition.fiber χ l)) →
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ) ≤ η →
      ∃ (j : Fin t) (L : Finset (Fin q)),
        ((Lᶜ).card : ℝ)*r < 104*η+2*(q : ℝ)*ξ ∧
        (∀ l ∈ L, 9*r/10 < mass (uniformWeight X)
          (RootPartition.largeSection χ (uniformWeight X) j l)) ∧
        ∀ l l', l ≠ l' → Disjoint (RootPartition.largeSection χ (uniformWeight X) j l)
          (RootPartition.largeSection χ (uniformWeight X) j l') := by
  obtain ⟨N,hN,hC⟩ := exists_directed_closure_order
    (by norm_num : (0 : ℝ) < 1/2) hr (by norm_num : (0 : ℝ) < 1/1048576) hξ
    (by linarith only [hrsmall] : 3*r ≤ 1/4)
    (by linarith only [hrsmall] : r ≤ (1/2)/18432)
    (by linarith only [hrsmall] : r < (1/1048576)/8) directed_heavy_threshold_lower
  refine ⟨N,hN,?_⟩
  intro X instFin instDec t instNonempty hn P χ hR hP hχ hW
  let instX : Nonempty X := Fintype.card_pos_iff.mp (hN.trans_le hn)
  have hμ : IsProbabilityWeight (uniformWeight X) := isProbabilityWeight_uniformWeight
  have hc (l : Fin q) (hl : r/2 ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l)) :
      ∃ (i : Fin t) (D : Finset X), mass (uniformWeight X) D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : Fin t => uniformWeight X)
          (indicator (RootPartition.fiber χ l)) i a ≤ ξ := by
    obtain ⟨i,a,b,_,_,_,hD,hout⟩ := hC X t hn P (RootPartition.fiber χ l) hR hP (hχ l)
      (by linarith only [hl])
    exact ⟨i,((P i).directedNeighbors a b)ᶜ,hD,hout⟩
  have hs (l : Fin q) :
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l) ≤ r+ξ := by
    by_cases hl : r/2 ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l)
    · obtain ⟨i,D,hD,hout⟩ := hc l hl
      exact (mass_le_coordinate_closure (fun _ => hμ) _ i D hξ.le hout).trans
        (by linarith only [hD])
    · have hh := lt_of_not_ge hl
      linarith only [hh,hr,hξ]
  have hrb : r ≤ r+ξ := le_add_of_nonneg_right hξ.le
  have hroot : (q : ℝ)*r < 1 :=
    (mul_le_mul_of_nonneg_left hrb (Nat.cast_nonneg q)).trans_lt hcap
  have hcover' : 2*mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ)+
      (Fintype.card (Fin q) : ℝ)*ξ < 1/4 := by
    rw [Fintype.card_fin]
    linarith only [hW,hcover]
  obtain ⟨j,L,hbudget,hlarge,hdisj⟩ := RootPartition.exists_concentrated_root_coordinate χ hμ
    hr hrb hξ.le (by simpa only [Fintype.card_fin] using hcap)
    (by simpa only [Fintype.card_fin] using hroot) hs hc hcover' hsmall
  refine ⟨j,L,?_,hlarge,hdisj⟩
  rw [Fintype.card_fin] at hbudget
  linarith only [hbudget,hW]

end SingletonTransfer.Palette
