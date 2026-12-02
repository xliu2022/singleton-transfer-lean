module

public import SingletonTransfer.Regularity.HostCofacePartitionEnergy
public import SingletonTransfer.Regularity.ParentCollisionMass

/-!
# Actual parent collisions in the fixed original-host measure

The collision graph consists of genuine unordered child-crossing sets.
Its image under the joint embedding has mass at most choose(k,2)*n/N,
where n bounds an old parent class and N is the fixed original host order.
For m equal old classes embedded in that host, the bound is choose(k,2)/m.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- The actual embedded edges keep their number and original-host weight. -/
theorem mass_hostEdgeWeight_graph_image {X : Type v} [DecidableEq X]
    {k : ℕ} (ι : X ↪ A) (G : KGraph k X) :
    mass (hostEdgeWeight k) (G.edges.image (Finset.image ι)) =
      (k.factorial : ℝ) * G.edges.card / (Fintype.card A : ℝ) ^ k := by
  unfold mass
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective ι.injective h)]
  have hw (E : Finset X) (hE : E ∈ G.edges) :
      hostEdgeWeight k (E.image ι) =
        (k.factorial : ℝ) / (Fintype.card A : ℝ) ^ k := by
    simp only [hostEdgeWeight, Finset.card_image_of_injective E ι.injective,
      G.uniform E hE, ite_true]
  calc
    _ = ∑ _E ∈ G.edges, (k.factorial : ℝ) / (Fintype.card A : ℝ) ^ k :=
      Finset.sum_congr rfl (fun E hE => hw E hE)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

private theorem retained_collision_ratio_le {R N a n : ℝ}
    (hR : 0 ≤ R) (hN : 0 < N) (hRN : R ≤ N) (ha : 0 ≤ a) (hn : 0 ≤ n)
    (k : ℕ) :
    a * (n / R) * R ^ (k + 1) / N ^ (k + 1) ≤ a * n / N := by
  by_cases hR0 : R = 0
  · simpa only [hR0, div_zero, mul_zero, zero_mul, zero_div] using
      (div_nonneg (mul_nonneg ha hn) hN.le)
  have hcancel : a * (n / R) * R ^ (k + 1) = a * n * R ^ k := by
    rw [pow_succ]
    field_simp
  rw [hcancel, pow_succ N]
  calc
    _ ≤ a * n * N ^ k / (N ^ k * N) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRN k) (mul_nonneg ha hn))
        (mul_nonneg (pow_nonneg hN.le k) hN.le)
    _ = a * n / N := by field_simp

variable {I : Type v} {J : Type w} [Fintype I] [Fintype J]
  {V : I → Type z} {W : J → Type t}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

/-- Genuine child-parent collisions, measured after their actual joint
embedding into the original host, have no child-count factor. -/
theorem mass_host_parentCollisionGraph_image_le
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι))
    (host : Sigma W ↪ A) (k : ℕ) (hk : 0 < k)
    (hN : 0 < Fintype.card A) {n : ℝ} (hn : 0 ≤ n)
    (hsize : ∀ i, (Fintype.card (V i) : ℝ) ≤ n) :
    mass (hostEdgeWeight k)
        ((parentCollisionGraph (W := W) τ k).edges.image (Finset.image host)) ≤
      (k.choose 2 : ℝ) * n / (Fintype.card A : ℝ) := by
  classical
  rw [mass_hostEdgeWeight_graph_image, card_parentCollisionGraph]
  have hcount := parentCollisionAssignmentMass_le_of_vertexEmbedding τ ι hι k hn hsize
  have hRN : (Fintype.card (Sigma W) : ℝ) ≤ Fintype.card A :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective host host.injective)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  exact (div_le_div_of_nonneg_right hcount (pow_nonneg (Nat.cast_nonneg _) _)).trans
    (retained_collision_ratio_le (Nat.cast_nonneg _) (Nat.cast_pos.mpr hN) hRN
      (Nat.cast_nonneg _) hn l)

/-- Equal old classes give a collision budget depending only on their
actual number, even when the fixed host also contains discarded vertices. -/
theorem mass_host_parentCollisionGraph_image_le_of_equal_old_classes
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι))
    (oldHost : Sigma V ↪ A) (host : Sigma W ↪ A)
    (k n : ℕ) (hk : 0 < k) (hn : 0 < n) (hI : 0 < Fintype.card I)
    (hsize : ∀ i, Fintype.card (V i) = n) :
    mass (hostEdgeWeight k)
        ((parentCollisionGraph (W := W) τ k).edges.image (Finset.image host)) ≤
      (k.choose 2 : ℝ) / Fintype.card I := by
  have htotal : Fintype.card (Sigma V) = Fintype.card I * n := by
    simp only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_id]
  have hle : Fintype.card I * n ≤ Fintype.card A := by
    rw [← htotal]
    exact Fintype.card_le_of_injective oldHost oldHost.injective
  have hN : 0 < Fintype.card A := (Nat.mul_pos hI hn).trans_le hle
  have hbase := mass_host_parentCollisionGraph_image_le τ ι hι host k hk hN
    (Nat.cast_nonneg n) (fun i => by rw [hsize i])
  have hm : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr hI
  have hle' : (Fintype.card I : ℝ) * n ≤ Fintype.card A := by exact_mod_cast hle
  have hratio : (n : ℝ) / Fintype.card A ≤ 1 / Fintype.card I := by
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hN) hm).mpr
    simpa only [mul_one, mul_comm] using hle'
  calc
    _ ≤ (k.choose 2 : ℝ) * n / Fintype.card A := hbase
    _ = (k.choose 2 : ℝ) * ((n : ℝ) / Fintype.card A) := by ring
    _ ≤ (k.choose 2 : ℝ) * (1 / Fintype.card I) :=
      mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
    _ = _ := by ring

end SingletonTransfer.Regularity.VertexRefinement
