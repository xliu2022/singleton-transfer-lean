module

public import SingletonTransfer.Constructions.MixedTreeEmbedding
public import SingletonTransfer.Constructions.MixedTreeRootBound
public import SingletonTransfer.Density.HypergraphSupersaturation
public import SingletonTransfer.Density.GoodTupleCoordinates
public import SingletonTransfer.Density.OneFreeLargeSubsets
public import SingletonTransfer.Transforms.PsiOneStepMargins

/-!
# Every density above the one-step rational value forces an actual mixed tree

Unconditional supersaturation supplies root copies. Actual rectangle counts
and the finite linear hitter give injective roots. One-free-coordinate
restriction then supplies disjoint children and all their genuine spokes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

open KGraph TestSystem TestDensity

universe u

variable {s n f L : ℕ} {ι : Type u} [Fintype ι]

theorem exists_forcing_above_psi_one (R : Finset (Fin s → Fin n))
    (F : ι → KGraph (s + 1) (Fin f)) (e : Fin L × Fin f ≃ Fin n)
    (hs : 2 ≤ s) (hR : LinearBoxHitter.IsHitter f R)
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem (s + 1))
    (hS : (S.biUnion id).card = s) {d : ℝ}
    (hd : psi 1 (density F S) < d) (hd1 : d < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
      ∀ m : ℕ, N ≤ m → ∀ G : KGraph (s + 1) (Fin m), G.TestDense S d η →
        ∃ σ : ComponentIndex s L R → ι,
          Nonempty (Embedding (graph R F e σ) G) := by
  have hαle := density_le_one hF S
  have hα : density F S < 1 := by
    by_contra h
    have heq : density F S = 1 := le_antisymm hαle (le_of_not_gt h)
    rw [heq, psi_one] at hd
    linarith
  obtain ⟨c, a, w₀, hw₀, hwc, hcd, _, hαa, ha1, hmargin⟩ :=
    exists_psi_one_step_margins hα hd hd1
  have hc1 : c < 1 := hcd.trans hd1
  have hw1 : w₀ < 1 := hwc.trans hc1
  have had : a < d := by
    have hh := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hw1)
    nlinarith
  obtain ⟨free, hfree, hcover⟩ := exists_freeCoordinate_of_card_union S
    (by omega : 0 < s + 1) (by simpa using hS)
  obtain ⟨η₀, hη₀, δ, hδ, N₀, hN₀, hcopies⟩ :=
    exists_supersaturation F (by omega) hF S hαa ha1.le
  obtain ⟨η₁, hη₁, N₁, _, hsubsets⟩ :=
    exists_large_subset_forcing F hF S free hfree hcover hαa ha1.le hw₀ hmargin.le
  let p := (d - c) / (1 - c)
  have hp : 0 < p := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hc1)
  have hp1 : p ≤ 1 := (div_le_iff₀ (sub_pos.mpr hc1)).mpr (by linarith)
  obtain ⟨ζ, hζ, N₂, hN₂, hroots⟩ :=
    exists_root_configuration_bound R F e (by omega) hR hp hp1 hδ
  let η := min η₀ (min η₁ (ζ * (1 - c)))
  have hη : 0 < η := lt_min hη₀ (lt_min hη₁ (mul_pos hζ (sub_pos.mpr hc1)))
  have hη₀le : η ≤ η₀ := min_le_left _ _
  have hη₁le : η ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hηζ : η ≤ ζ * (1 - c) := (min_le_right _ _).trans (min_le_right _ _)
  let M := s * n + R.card * f
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((M : ℝ) / (c - w₀) + 1)
  let N := max N₀ (max N₁ (max N₂ N₃))
  have hNpos : 0 < N := hN₀.trans_le (le_max_left _ _)
  refine ⟨η, hη, N, hNpos, ?_⟩
  intro m hm G hG
  have hm₀ : N₀ ≤ m := (le_max_left _ _).trans hm
  have hm₁ : N₁ ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hm₂ : N₂ ≤ m := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hm₃ : N₃ ≤ m := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  have hmpos : 0 < m := hN₂.trans_le hm₂
  have hspace : (M : ℝ) < (c - w₀) * m := by
    have hmn : (N₃ : ℝ) ≤ m := Nat.cast_le.mpr hm₃
    have hr : (M : ℝ) / (c - w₀) < m := by linarith
    have hh := (div_lt_iff₀ (sub_pos.mpr hwc)).mp hr
    simpa only [mul_comm] using hh
  obtain ⟨i, hi⟩ := hcopies m hm₀ G (hG.mono had.le hη₀le)
  let P := G.goodTuples free c
  have hrect : ∀ Z : Fin s → Finset (Fin m),
      p * (Fintype.piFinset Z).card - ζ * (m : ℝ) ^ s ≤
        (P ∩ Fintype.piFinset Z).card := by
    have hh := (hG.mono_error hηζ).goodTuples_rectangle hc1
      (by simpa only [Fintype.card_fin] using hmpos) free hfree hcover
    have heq : ζ * (1 - c) / (1 - c) = ζ :=
      mul_div_cancel_right₀ ζ (ne_of_gt (sub_pos.mpr hc1))
    simpa only [Fintype.card_fin, heq, p, P] using hh
  have hcopy : ∀ b : RootIndex s L, δ * (m : ℝ) ^ f ≤
      ((embeddingFunctions (F ((fun _ : RootIndex s L => i) b)) G).card : ℝ) := by
    intro b
    simpa only [Fintype.card_fin] using hi.le
  obtain ⟨x, hx, hroot, hgood⟩ := hroots m hm₂ G (fun _ => i) P hrect hcopy
  apply exists_embedding_of_roots R F G e (fun _ => i) x hx hroot
  intro y D hD
  let used := rootImage x ∪ D
  let Z := rootNeighborhood R G x y \ used
  have hrootcard : (rootImage x).card ≤ s * n := by
    have hh := (Finset.card_image_le (s := Finset.univ) (f := x)).trans_eq Finset.card_univ
    simpa only [rootImage, Fintype.card_prod, Fintype.card_fin] using hh
  have hused : used.card ≤ M := by
    have hh := Finset.card_union_le (rootImage x) D
    dsimp [used, M]
    omega
  have hneigh : c * m ≤ ((rootNeighborhood R G x y).card : ℝ) := by
    simpa only [rootNeighborhood, Fintype.card_fin] using goodTuples_neighbors (hgood y)
  have hZ : w₀ * m ≤ (Z.card : ℝ) := by
    have hdel : ((rootNeighborhood R G x y).card : ℝ) ≤ Z.card + used.card := by
      exact_mod_cast (Finset.card_le_card_sdiff_add_card
        (s := rootNeighborhood R G x y) (t := used))
    have hused' : (used.card : ℝ) ≤ M := Nat.cast_le.mpr hused
    nlinarith
  obtain ⟨j, ⟨g⟩⟩ := hsubsets m hm₁ G (hG.mono_error hη₁le) Z hZ
  let g' := (G.induceEmbedding Z).comp g
  refine ⟨⟨j, g'⟩, ?_, ?_, ?_⟩
  · intro v
    have hv := (Finset.mem_sdiff.mp (g v).property).2
    exact fun h => hv (Finset.mem_union_left _ h)
  · intro v
    exact (Finset.mem_sdiff.mp (g v).property).1
  · intro v
    have hv := (Finset.mem_sdiff.mp (g v).property).2
    exact fun h => hv (Finset.mem_union_right _ h)

end SingletonTransfer.MixedTree
