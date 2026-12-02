module

public import SingletonTransfer.Constructions.MixedTreeRootCounts
public import SingletonTransfer.Constructions.RectangleReindex

/-! # Actual injective roots satisfying every prescribed transversal constraint -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.MixedTree

open KGraph FiniteConstraints

attribute [local instance] Classical.propDecidable

universe u

variable {s n f L m : ℕ} {ι : Type u}

theorem exists_root_configuration (R : Finset (Fin s → Fin n))
    (F : ι → KGraph (s + 1) (Fin f)) (G : KGraph (s + 1) (Fin m))
    (e : Fin L × Fin f ≃ Fin n) (ω : RootIndex s L → ι)
    (hs : 0 < s) (hm : 0 < m) (hR : LinearBoxHitter.IsHitter f R)
    (P : Finset (Fin s → Fin m)) {p ζ δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hζ : 0 ≤ ζ) (hδ : 0 ≤ δ)
    (hrect : ∀ Z : Fin s → Finset (Fin m),
      p * (Fintype.piFinset Z).card - ζ * (m : ℝ) ^ s ≤
        (P ∩ Fintype.piFinset Z).card)
    (hcopies : ∀ b, δ * (m : ℝ) ^ f ≤
      ((embeddingFunctions (F (ω b)) G).card : ℝ))
    (hpositive : 0 < p ^ R.card * δ ^ (s * L) - (R.card : ℝ) * ζ -
      ((s * n).choose 2 : ℝ) / m) :
    ∃ x : Fin s × Fin n → Fin m, Function.Injective x ∧
      (∀ b, rootPredicate F G e ω b x) ∧
      ∀ y : R, (fun i => x (i, y.val i)) ∈ P := by
  let A : R → Finset (Fin s × Fin n) := fun y => transversalSupport y.val
  let Q : ∀ y : R, Finset (A y → Fin m) :=
    fun y => reindexRelation (transversalEquiv y.val) P
  have hQ (y : R) : RectangleLower (A y) (Q y) p ζ :=
    rectangleLower_reindex (transversalEquiv y.val) P
      (by simpa only [Fintype.card_fin] using hrect)
  have hbase := root_solutions_lower F G e ω hδ
    (by simpa only [Fintype.card_fin] using hcopies)
  simp only [Fintype.card_fin] at hbase
  have hcount := count_injective_linear_constraints_lower hm
    (rootBlock e) (rootPredicate F G e ω) (rootPredicate_supported F G e ω)
    A Q (fun y => transversalSupport_nonempty hs y.val)
    (fun y z hyz => transversal_linear R hR y z hyz)
    (fun b y => rootBlock_inter_transversal_le_one e b y.val)
    hp0 hp1 hζ hQ Finset.univ
    (by simpa only [Fintype.card_prod, Fintype.card_fin] using hbase)
  simp only [Finset.card_univ, Fintype.card_coe, Fintype.card_prod,
    Fintype.card_fin] at hcount
  have hcardpos : 0 <
      ((constrainedSolutions (rootPredicate F G e ω) A Q Finset.univ).filter
        Function.Injective).card := by
    exact_mod_cast lt_of_lt_of_le
      (mul_pos hpositive (pow_pos (Nat.cast_pos.mpr hm) (s * n))) hcount
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hcardpos
  obtain ⟨hx, hinj⟩ := Finset.mem_filter.mp hx
  have hsol : (∀ b, rootPredicate F G e ω b x) ∧
      ∀ y ∈ (Finset.univ : Finset R), (fun i : A y => x i.val) ∈ Q y := by
    simpa only [constrainedSolutions, solutions, Finset.mem_filter,
      Finset.mem_univ, true_and] using hx
  refine ⟨x, hinj, hsol.1, ?_⟩
  intro y
  have hy := hsol.2 y (Finset.mem_univ _)
  exact (mem_reindexRelation (transversalEquiv y.val) P _).mp hy

end SingletonTransfer.MixedTree
