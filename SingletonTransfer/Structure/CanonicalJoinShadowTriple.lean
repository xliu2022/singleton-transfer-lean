module

public import SingletonTransfer.Structure.CanonicalJoinShadowRelabel

/-! # The closing manuscript assertion for shadows of canonical triple joins -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter
open scoped Topology

universe u v w
variable {q : ℕ} (Data : ℕ → Type u) (Roots : ℕ → Fin q → Type v)
  [∀ j, Fintype (Data j)] [∀ j, DecidableEq (Data j)]
  [∀ j i, Fintype (Roots j i)] [∀ j i, DecidableEq (Roots j i)]

/-- For arbitrary data triple systems, the actual binomial-normalized shadow
density of their canonical joins tends to `1-q*w^2`. No assumption about
data density, data convergence, or forbidden graphs is needed. -/
theorem tendsto_shadowDensity_canonicalJoin_triple
    (B : (j : ℕ) → KGraph 3 (Data j)) (hq : 3 ≤ q)
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (Data j) (Roots j))) atTop atTop)
    {w : ℝ} (hw : 0 < w)
    (hroot : ∀ i, Tendsto (fun j => (Fintype.card (Roots j i) : ℝ) /
      Fintype.card (JoinVertex (Data j) (Roots j))) atTop (𝓝 w)) :
    Tendsto (fun j => (canonicalJoin (B j) (Roots j)).shadowDensity)
      atTop (𝓝 (1 - (q : ℝ) * w ^ 2)) := by
  simpa only [Fintype.card_fin] using tendsto_shadowDensity_canonicalJoin (m := 1)
    Data Roots B (by decide) (by simpa only [Fintype.card_fin] using hq) hN hw hroot

/-- The statement also holds for any concrete vertex labeling of the finite
joins, in particular their realizations on `Fin N`. -/
theorem tendsto_shadowDensity_canonicalJoin_triple_relabel
    (B : (j : ℕ) → KGraph 3 (Data j)) (hq : 3 ≤ q)
    (hN : Tendsto (fun j => Fintype.card (JoinVertex (Data j) (Roots j))) atTop atTop)
    {w : ℝ} (hw : 0 < w)
    (hroot : ∀ i, Tendsto (fun j => (Fintype.card (Roots j i) : ℝ) /
      Fintype.card (JoinVertex (Data j) (Roots j))) atTop (𝓝 w))
    (V : ℕ → Type w) [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (e : ∀ j, JoinVertex (Data j) (Roots j) ≃ V j) :
    Tendsto (fun j => ((canonicalJoin (B j) (Roots j)).relabel (e j)).shadowDensity)
      atTop (𝓝 (1 - (q : ℝ) * w ^ 2)) := by
  simpa only [shadowDensity_relabel] using
    tendsto_shadowDensity_canonicalJoin_triple Data Roots B hq hN hw hroot

end SingletonTransfer.KGraph
