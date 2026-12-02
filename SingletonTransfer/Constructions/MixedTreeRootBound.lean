module

public import SingletonTransfer.Constructions.MixedTreeRootEmbedding

/-! # Uniform numerical thresholds for genuine mixed-tree root configurations -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

open KGraph

universe u

variable {s n f L : ℕ} {ι : Type u}

theorem exists_root_configuration_bound (R : Finset (Fin s → Fin n))
    (F : ι → KGraph (s + 1) (Fin f)) (e : Fin L × Fin f ≃ Fin n)
    (hs : 0 < s) (hR : LinearBoxHitter.IsHitter f R)
    {p δ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ m : ℕ, N ≤ m → ∀ G : KGraph (s + 1) (Fin m),
        ∀ ω : RootIndex s L → ι, ∀ P : Finset (Fin s → Fin m),
          (∀ Z : Fin s → Finset (Fin m), p * (Fintype.piFinset Z).card -
            ζ * (m : ℝ) ^ s ≤ (P ∩ Fintype.piFinset Z).card) →
          (∀ b, δ * (m : ℝ) ^ f ≤
            ((embeddingFunctions (F (ω b)) G).card : ℝ)) →
          ∃ x : Fin s × Fin n → Fin m, Function.Injective x ∧
            (∀ b, rootPredicate F G e ω b x) ∧
            ∀ y : R, (fun i => x (i, y.val i)) ∈ P := by
  let β := p ^ R.card * δ ^ (s * L)
  have hβ : 0 < β := mul_pos (pow_pos hp _) (pow_pos hδ _)
  let ζ := β / (4 * ((R.card : ℝ) + 1))
  have hζ : 0 < ζ := div_pos hβ (by positivity)
  have hζbound : (R.card : ℝ) * ζ ≤ β / 4 := by
    have heq : ((R.card : ℝ) + 1) * ζ = β / 4 := by
      dsimp [ζ]
      field_simp
    have hh := mul_le_mul_of_nonneg_right
      (show (R.card : ℝ) ≤ (R.card : ℝ) + 1 by linarith) hζ.le
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * ((s * n).choose 2 : ℝ) / β + 1)
  have hNpos : 0 < N := by
    have hnonneg : 0 ≤ 4 * ((s * n).choose 2 : ℝ) / β := by positivity
    exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨ζ, hζ, N, hNpos, ?_⟩
  intro m hm G ω P hrect hcopies
  have hmpos : 0 < m := hNpos.trans_le hm
  have hm' : (N : ℝ) ≤ m := Nat.cast_le.mpr hm
  have hratio : 4 * ((s * n).choose 2 : ℝ) / β < m := by linarith
  have hsmall : ((s * n).choose 2 : ℝ) / m < β / 4 := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hmpos)).mpr
    have hh := (div_lt_iff₀ hβ).mp hratio
    nlinarith
  exact exists_root_configuration R F G e ω hs hmpos hR P hp.le hp1 hζ.le hδ.le
    hrect hcopies (by change 0 < β - _ - _; linarith)

end SingletonTransfer.MixedTree
