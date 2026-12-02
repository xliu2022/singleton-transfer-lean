module

public import SingletonTransfer.Regularity.TotalColourApproximation

/-! The source error for actual equitable pair splitting is the displayed
rational expression; only the terminal host-order threshold is existential. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.RandomSplit

open FacePartition
universe u v
attribute [local instance] Classical.propDecidable

def colourSourceTolerance (c M : ℕ) (γ : ℝ) : ℝ :=
  γ^2/(2*((c : ℝ)*((M : ℝ)+2)+1))

theorem colourSourceTolerance_pos (c M : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    0 < colourSourceTolerance c M γ := by
  unfold colourSourceTolerance
  positivity

theorem colourSourceTolerance_budget (c M : ℕ) (γ : ℝ) :
    (c : ℝ)*(((M : ℝ)+1)*colourSourceTolerance c M γ+colourSourceTolerance c M γ)+
      colourSourceTolerance c M γ ≤ γ^2 := by
  let B : ℝ := (c : ℝ)*((M : ℝ)+2)+1
  have hB : 0 < B := by dsimp only [B]; positivity
  have heq : colourSourceTolerance c M γ*(2*B) = γ^2 :=
    div_mul_cancel₀ _ (by positivity : 2*B ≠ 0)
  have hid : (c : ℝ)*(((M : ℝ)+1)*colourSourceTolerance c M γ+colourSourceTolerance c M γ)+
      colourSourceTolerance c M γ = B*colourSourceTolerance c M γ := by
    dsimp only [B]
    ring
  rw [hid]
  nlinarith only [heq, sq_nonneg γ]

theorem explicit_total_colour_approximation_before_index_tests
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∀ (k q t : ℕ), 1 ≤ k →
      ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (e : Face k I) (f : LocalVertices V e.val → Fin c),
              (∀ i, RegularOn (labelCell f i) Finset.univ (FaceTest q e)
                (relativeDensity (labelCell f i) Finset.univ) (colourSourceTolerance c M γ)) →
              ∃ (L : LocalVertices V e.val → Fin M) (decode : Fin M → Fin c),
                (∀ j, (labelCell L j).card = equitableTarget (n ^ k) M j) ∧
                (∀ j, RegularOn (labelCell L j) Finset.univ
                  (FaceTest q e) (M : ℝ)⁻¹ γ) ∧
                (∀ j, (labelCell L j).Nonempty) ∧
                ((changedLabels f (decode ∘ L)).card : ℝ) ≤
                  (2 * c / M : ℝ) * (n : ℝ) ^ k := by
  let δ := colourSourceTolerance c M γ
  have hδ : 0 < δ := colourSourceTolerance_pos c M hγ
  have hbudget : (c : ℝ)*(((M : ℝ)+1)*δ+δ)+δ ≤ γ^2 :=
    colourSourceTolerance_budget c M γ
  intro k q t hk
  obtain ⟨N, hN, hNspec⟩ := exists_cardinal_uniform_colour_approximation_face_budget.{u,v}
    k c M q t hk hc hM hδ (show (0 : ℝ) < 1 from zero_lt_one)
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV hsize e f hsource
  let Ω : Finset (LocalVertices V e.val) := Finset.univ
  have hcard : Ω.card = n ^ k := by
    rw [Finset.card_univ, LocalVertices.card_eq_pow hsize, e.property]
  have hlarge : (1 : ℝ) * (n : ℝ) ^ k ≤ Ω.card := by
    rw [hcard, Nat.cast_pow, one_mul]
  have hsource' (i : Fin c) :
      RegularOn (cell Ω (fun x => f x.val) i) Ω (FaceTest q e)
        (relativeDensity (cell Ω (fun x => f x.val) i) Ω) δ := by
    have hcell : cell Ω (fun x => f x.val) i = labelCell f i := by
      rw [cell_restrictLabel_eq_filter]
      ext x
      simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, mem_labelCell]
    simpa only [hcell, Ω] using hsource i
  obtain ⟨χ, decode, hχsize, hχreg, hχne, hχedit⟩ :=
    hNspec I hI n hn V (fun i => (hsize i).le) e Ω hlarge
      (fun x => f x.val) δ γ hδ.le hγ hbudget hsource'
  let L : LocalVertices V e.val → Fin M := fun x => χ ⟨x, Finset.mem_univ x⟩
  have hcell (j : Fin M) : cell Ω χ j = labelCell L j :=
    cell_univ_eq_labelCell χ j
  refine ⟨L, decode, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [hcell, hcard] using hχsize j
  · intro j
    simpa only [hcell, Ω] using hχreg j
  · intro j
    simpa only [hcell] using hχne j
  · rw [card_changedLabels_univ, hcard, Nat.cast_pow] at hχedit
    exact hχedit

end SingletonTransfer.Regularity.RandomSplit
