module

public import SingletonTransfer.Weighted.LawMixture

/-!
# Fresh and reused finite observations

Each edge reads distinct coordinate positions, but different edges may reuse
a position. Giving every edge fresh independent observations can only
decrease the reused success probability after the stated power loss. The
proof compares actual finite expectations and applies finite Jensen.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w z
attribute [local instance] Classical.propDecidable

variable {J : Type u} {E : Type v} {A : Type w} {k : ℕ}
  [Fintype J] [DecidableEq J] [Fintype E] [Fintype A]

def reusedObservationCount (s : E → (Fin k ↪ J))
    (R : E → (Fin k → A) → ℝ) (ν : J → A → ℝ) : ℝ :=
  mean (piWeight ν) (fun x => ∏ e, R e (fun i => x (s e i)))

def freshObservationCount (s : E → (Fin k ↪ J))
    (R : E → (Fin k → A) → ℝ) (ν : J → A → ℝ) : ℝ :=
  ∏ e, mean (piWeight (fun i => ν (s e i))) (R e)

omit [Fintype J] [DecidableEq J] in
theorem freshObservationCount_eq_mean (s : E → (Fin k ↪ J))
    (R : E → (Fin k → A) → ℝ) (ν : J → A → ℝ) :
    freshObservationCount s R ν =
      mean (piWeight (fun e => piWeight (fun i => ν (s e i))))
        (fun x => ∏ e, R e (x e)) := by
  classical
  exact (mean_pi_product (fun e => piWeight (fun i => ν (s e i))) R).symm

theorem reusedObservationCount_nonneg (s : E → (Fin k ↪ J))
    {R : E → (Fin k → A) → ℝ} {ν : J → A → ℝ}
    (hν : ∀ j, Palette.IsProbabilityWeight (ν j)) (hR : ∀ e x, 0 ≤ R e x) :
    0 ≤ reusedObservationCount s R ν :=
  mean_nonneg (isProbabilityWeight_pi hν).1
    (fun _ => Finset.prod_nonneg (fun e _ => hR e _))

theorem reusedObservationCount_le_edge (s : E → (Fin k ↪ J))
    {R : E → (Fin k → A) → ℝ} {ν : J → A → ℝ}
    (hν : ∀ j, Palette.IsProbabilityWeight (ν j))
    (hR : ∀ e x, R e x ∈ Set.Icc (0 : ℝ) 1) (e : E) :
    reusedObservationCount s R ν ≤
      mean (piWeight (fun i => ν (s e i))) (R e) := by
  classical
  have hpoint (x : J → A) :
      (∏ f, R f (fun i => x (s f i))) ≤ R e (fun i => x (s e i)) := by
    have h := Finset.prod_le_prod_of_subset_of_le_one₀
      (show {e} ⊆ (Finset.univ : Finset E) from Finset.subset_univ _)
      (fun f _ => (hR f (fun i => x (s f i))).1)
      (fun f _ _ => (hR f (fun i => x (s f i))).2)
    simpa only [Finset.prod_singleton] using h
  exact (mean_mono (isProbabilityWeight_pi hν).1 hpoint).trans_eq
    (mean_restrict_injective ν hν (s e) (s e).injective (R e))

theorem reusedObservationCount_pow_le_fresh (s : E → (Fin k ↪ J))
    {R : E → (Fin k → A) → ℝ} {ν : J → A → ℝ}
    (hν : ∀ j, Palette.IsProbabilityWeight (ν j))
    (hR : ∀ e x, R e x ∈ Set.Icc (0 : ℝ) 1) :
    (reusedObservationCount s R ν) ^ Fintype.card E ≤ freshObservationCount s R ν := by
  have h0 := reusedObservationCount_nonneg s hν (fun e x => (hR e x).1)
  simpa only [Finset.prod_const, Finset.card_univ, freshObservationCount] using
    (Finset.prod_le_prod₀ (s := (Finset.univ : Finset E))
      (fun _ _ => h0) (fun e _ => reusedObservationCount_le_edge s hν hR e))

variable {X : Type z} [Fintype X]

/-- The seed survives conditional reuse with one power per actual edge. -/
theorem mean_reusedObservationCount_pow_le_mean_fresh (s : E → (Fin k ↪ J))
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {ν : X → J → A → ℝ} (hν : ∀ x j, Palette.IsProbabilityWeight (ν x j))
    {R : E → (Fin k → A) → ℝ}
    (hR : ∀ e x, R e x ∈ Set.Icc (0 : ℝ) 1) :
    (mean μ (fun x => reusedObservationCount s R (ν x))) ^ Fintype.card E ≤
      mean μ (fun x => freshObservationCount s R (ν x)) :=
  (pow_mean_le_mean_pow hμ _
    (fun x => reusedObservationCount_nonneg s (hν x) (fun e a => (hR e a).1)) _).trans
    (mean_mono hμ.1 (fun x => reusedObservationCount_pow_le_fresh s (hν x) hR))

theorem pow_seed_le_mean_fresh (s : E → (Fin k ↪ J))
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    {ν : X → J → A → ℝ} (hν : ∀ x j, Palette.IsProbabilityWeight (ν x j))
    {R : E → (Fin k → A) → ℝ}
    (hR : ∀ e x, R e x ∈ Set.Icc (0 : ℝ) 1)
    {b : ℝ} (hb : 0 ≤ b)
    (hseed : b ≤ mean μ (fun x => reusedObservationCount s R (ν x))) :
    b ^ Fintype.card E ≤ mean μ (fun x => freshObservationCount s R (ν x)) :=
  (pow_le_pow_left₀ hb hseed _).trans
    (mean_reusedObservationCount_pow_le_mean_fresh s hμ hν hR)

end SingletonTransfer.WeightedKernel
