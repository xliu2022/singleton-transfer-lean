module

public import SingletonTransfer.Palette.DegreeGuardSampleSize
public import SingletonTransfer.Palette.DegreeGuardWeights
public import SingletonTransfer.Palette.CountsUniformProjection

/-!
# Bounded uniformly weighted degree guards

Prescribed obstruction colors embed into a positive rational guard.
Individual copies of its natural counts then give a uniformly weighted
rainbow palette of bounded order. The bound is an explicit integer
function and every output has genuine maps to and from the required
original relations.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

def degreeGuardOrderBound (N T : ℕ) : ℕ :=
  T * degreeGuardSampleSize N T * (N + degreeGuardSampleSize N T)

def degreeGuardPalette (P : Palette 3 V) (B : Finset V) {m : ℕ} (σ : Fin m → V) :
    Palette 3 (B ⊕ Fin m) := P.clone (Sum.elim Subtype.val σ)

def degreeGuardInclusion (P : Palette 3 V) (B : Finset V) {m : ℕ} (σ : Fin m → V) :
    Hom (P.induce B) (degreeGuardPalette P B σ) where
  toFun := Sum.inl
  map_tuple := by
    intro t ht
    apply mem_clone.mpr
    simpa only [Function.comp_def, Sum.elim_inl] using mem_induce.mp ht

def degreeGuardProjection (P : Palette 3 V) (B : Finset V) {m : ℕ} (σ : Fin m → V) :
    Hom (degreeGuardPalette P B σ) P := cloneProjection P _

theorem exists_degreeGuardSample (P : Palette 3 V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) {d : ℝ} (hd : P.CoordinateDegreeAtLeast w d)
    (N T : ℕ) (hT : 1 ≤ T) (B : Finset V) (hB : ∀ c ∈ B, 0 < w c) (hBN : B.card ≤ N) :
    ∃ σ : Fin (degreeGuardSampleSize N T) → V,
      ∀ (s : Fin 3) (x : B ⊕ Fin (degreeGuardSampleSize N T)),
        d - 3 / T < conditionalDegree (degreeGuardPalette P B σ)
          (degreeGuardWeight B (degreeGuardSampleSize N T) T) s x := by
  obtain ⟨hm, _, hcollision, hfailure⟩ := degreeGuardSampleSize_bounds N hT
  have hfailureB : 3 * ((B.card : ℝ) + degreeGuardSampleSize N T) *
      Real.exp (-(degreeGuardSampleSize N T : ℝ) * (1 / (T : ℝ)) ^ 2 / 8) < 1 := by
    have hc : (B.card : ℝ) ≤ N := Nat.cast_le.mpr hBN
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc]) (Real.exp_pos _).le).trans_lt hfailure
  obtain ⟨σ, _, hσ⟩ := exists_empirical_degree_guard P hw hm hd
    (by positivity : 0 ≤ 1 / (T : ℝ)) hcollision B hB hfailureB
  refine ⟨σ, ?_⟩
  intro s x
  have hlower := conditionalDegree_degreeGuardWeight_lower (degreeGuardPalette P B σ)
    (by omega : 0 < degreeGuardSampleSize N T) hT s x
  have he : conditionalDegree (degreeGuardPalette P B σ)
      (degreeGuardBaseWeight B (degreeGuardSampleSize N T)) s x =
      conditionalDegree P (empiricalWeight σ) s (Sum.elim Subtype.val σ x) := by
    rw [degreeGuardPalette, conditionalDegree_clone, pushWeight_degreeGuardBaseWeight]
  rw [he] at hlower
  have hs := hσ s x
  norm_num only [div_eq_mul_inv, one_mul] at hlower hs ⊢
  linarith only [hlower, hs]

theorem countsProjection_surjective {X : Type u} [Fintype X]
    (n : X → ℕ) (hn : ∀ x, 0 < n x) : Function.Surjective (countsProjection n) := by
  intro x
  let a : Σ x, Fin (n x) := ⟨x, ⟨0, hn x⟩⟩
  refine ⟨Fintype.equivFin _ a, ?_⟩
  simp only [countsProjection, Function.comp_apply, Equiv.symm_apply_apply, a]

/-- The denominator bound is also an actual uniform-clone order bound.
The prescribed palette maps into the output, so every obstruction it
already carries is retained. -/
theorem exists_uniform_degree_guard (P : Palette 3 V) (hP : P.Rainbow)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ} (hd : P.CoordinateDegreeAtLeast w d)
    (N T : ℕ) (hT : 1 ≤ T) (B : Finset V) (hB : ∀ c ∈ B, 0 < w c) (hBN : B.card ≤ N) :
    ∃ G : FinitePalette 3, 0 < G.order ∧ G.order ≤ degreeGuardOrderBound N T ∧
      G.palette.Rainbow ∧ Nonempty (Hom (P.induce B) G.palette) ∧ Nonempty (Hom G.palette P) ∧
      ∀ (s : Fin 3) (x : Fin G.order),
        d - 3 / T < conditionalDegree G.palette (uniformFinWeight G.order) s x := by
  classical
  let m := degreeGuardSampleSize N T
  have hm : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) (degreeGuardSampleSize_bounds N hT).1
  obtain ⟨σ, hσ⟩ := exists_degreeGuardSample P hw hd N T hT B hB hBN
  let Q := degreeGuardPalette P B σ
  let n := degreeGuardCounts B m T
  have hn : ∀ x, 0 < n x := degreeGuardCounts_pos hm
  let f := countsProjection n
  have hf : Function.Surjective f := countsProjection_surjective n hn
  let order := Fintype.card (Σ x, Fin (n x))
  let G : FinitePalette 3 := ⟨order, Q.clone f⟩
  have horder : order = degreeGuardDenominator B m T := by
    simp only [order, Fintype.card_sigma, Fintype.card_fin]
    exact sum_degreeGuardCounts hT
  have hprob : pushWeight f (uniformFinWeight order) = degreeGuardWeight B m T := by
    have he := pushWeight_countsProjection_uniform n
    rw [show (∑ x, n x) = degreeGuardDenominator B m T from sum_degreeGuardCounts hT] at he
    exact he
  refine ⟨G, ?_, ?_, (hP.clone _).clone f,
    ⟨(cloneSection Q hf).comp (degreeGuardInclusion P B σ)⟩,
    ⟨(degreeGuardProjection P B σ).comp (cloneProjection Q f)⟩, ?_⟩
  · change 0 < order
    rw [horder]
    exact degreeGuardDenominator_pos hm hT
  · change order ≤ degreeGuardOrderBound N T
    rw [horder]
    unfold degreeGuardDenominator degreeGuardOrderBound
    exact Nat.mul_le_mul_left _ (by simpa only [Fintype.card_coe, m] using Nat.add_le_add_right hBN m)
  · intro s x
    change d - 3 / T < conditionalDegree (Q.clone f) (uniformFinWeight order) s x
    rw [conditionalDegree_clone, hprob]
    exact hσ s (f x)

end SingletonTransfer.Palette
