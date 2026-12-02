module

public import SingletonTransfer.Density.Test
public import SingletonTransfer.Palette.CoordinateDegreeCloning
public import SingletonTransfer.Weighted.EmpiricalSampling

/-! The actual singleton-coordinate test follows from the minimum
conditional degree, with its exact finite normalization. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer

open scoped BigOperators

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

namespace TestSystem

def singletonCoordinate (s : Fin (k + 1)) : TestSystem (k + 1) := {{s}}

def singletonVertexDomain {s : Fin (k + 1)}
    (Q : Relations (singletonCoordinate s) V) : Finset V :=
  Finset.univ.filter fun v =>
    (fun _ : ({s} : Finset (Fin (k + 1))) => v) ∈ Q ⟨{s}, by simp [singletonCoordinate]⟩

theorem mem_domain_singletonCoordinate {s : Fin (k + 1)}
    (Q : Relations (singletonCoordinate s) V) (x : Fin (k + 1) → V) :
    x ∈ domain (singletonCoordinate s) Q ↔ x s ∈ singletonVertexDomain Q := by
  simp only [singletonVertexDomain, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_domain]
  constructor
  · intro h
    have he : (fun i : ({s} : Finset (Fin (k + 1))) => x i.val) = fun _ => x s := by
      funext i
      rw [Finset.mem_singleton.mp i.property]
    simpa only [he] using h ⟨{s}, by simp [singletonCoordinate]⟩
  · intro h U
    have hU : U.val = {s} := by simpa only [singletonCoordinate, Finset.mem_singleton] using U.property
    obtain ⟨U, hUmem⟩ := U
    dsimp at hU
    subst U
    have he : (fun i : ({s} : Finset (Fin (k + 1))) => x i.val) = fun _ => x s := by
      funext i
      rw [Finset.mem_singleton.mp i.property]
    simpa only [he] using h

theorem domain_singletonCoordinate {s : Fin (k + 1)}
    (Q : Relations (singletonCoordinate s) V) :
    domain (singletonCoordinate s) Q =
      ((singletonVertexDomain Q) ×ˢ (Finset.univ : Finset (Fin k → V))).image
        (Fin.insertNthEquiv (fun _ : Fin (k + 1) => V) s) := by
  ext x
  rw [mem_domain_singletonCoordinate]
  constructor
  · intro hx
    apply Finset.mem_image.mpr
    refine ⟨(Fin.insertNthEquiv (fun _ : Fin (k + 1) => V) s).symm x, ?_,
      (Fin.insertNthEquiv (fun _ : Fin (k + 1) => V) s).apply_symm_apply x⟩
    exact Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩
  · rintro hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    change Fin.insertNth (α := fun _ => V) s p.1 p.2 s ∈ singletonVertexDomain Q
    simpa only [Fin.insertNth_apply_same] using (Finset.mem_product.mp hp).1

theorem card_domain_singletonCoordinate {s : Fin (k + 1)}
    (Q : Relations (singletonCoordinate s) V) :
    (domain (singletonCoordinate s) Q).card =
      (singletonVertexDomain Q).card * Fintype.card V ^ k := by
  rw [domain_singletonCoordinate, Finset.card_image_of_injective _
    (Fin.insertNthEquiv (fun _ : Fin (k + 1) => V) s).injective, Finset.card_product]
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

end TestSystem

namespace KGraph

open Palette TestSystem

theorem edgeCount_singletonCoordinate (G : KGraph (k + 1) V) (s : Fin (k + 1))
    (Q : Relations (singletonCoordinate s) V) :
    edgeCount G (singletonCoordinate s) Q =
      ∑ v ∈ singletonVertexDomain Q,
        (Finset.univ.filter fun y : Fin k → V => Fin.insertNth s v y ∈ G.toPalette.tuples).card := by
  unfold edgeCount
  rw [domain_singletonCoordinate, Finset.filter_image,
    Finset.card_image_of_injective _ (Fin.insertNthEquiv (fun _ : Fin (k + 1) => V) s).injective,
    Finset.card_filter, Finset.sum_product]
  simp only [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro y _
  change (if Fin.insertNth s v y ∈ G.toPalette.tuples then 1 else 0) = _
  split_ifs <;> rfl

/-- No asymptotic error is needed for a genuine normalized minimum degree. -/
theorem testDense_singleton_of_coordinateDegree (G : KGraph (k + 1) V)
    (hn : 0 < Fintype.card V) (s : Fin (k + 1)) {d : ℝ}
    (hd : G.toPalette.CoordinateDegreeAtLeast
      (fun _ : V => 1 / (Fintype.card V : ℝ)) d) :
    G.TestDense (singletonCoordinate s) d 0 := by
  intro Q
  have hdeg (v : V) : d * (Fintype.card V : ℝ) ^ k ≤
      (Finset.univ.filter fun y : Fin k → V => Fin.insertNth s v y ∈ G.toPalette.tuples).card := by
    have h := hd s v (one_div_pos.mpr (Nat.cast_pos.mpr hn))
    rw [conditionalDegree_eq_section] at h
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow] at h
    rw [← Finset.sum_filter] at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div] at h
    exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) _)).mp h
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ singletonVertexDomain Q) => hdeg v)
  rw [card_domain_singletonCoordinate, edgeCount_singletonCoordinate]
  simp only [zero_mul, sub_zero, Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_left_comm] using hsum

end KGraph
end SingletonTransfer
