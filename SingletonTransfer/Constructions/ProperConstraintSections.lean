module

public import SingletonTransfer.Constructions.LinearConstraintCounts
public import SingletonTransfer.Hypergraph.TestSystem

/-! Proper overlaps of arbitrary constraints become actual full-face
coordinate tests after the outside variables have been fixed. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteConstraints

universe u v w
variable {k : ℕ} {J : Type u} {V : Type v} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] [Nonempty V]

attribute [local instance] Classical.propDecidable

omit [Fintype J] in
/-- Every preceding constraint omits a position of the current edge.
Combining all constraints omitting the same position gives one full-face test. -/
theorem exists_fullFace_section {B : Type w} (A : Finset J)
    (e : Fin k ≃ A) (D : B → Finset J) (P : B → (J → V) → Prop)
    (hP : ∀ b, SupportedOn (D b) (P b)) (hproper : ∀ b, ¬ A ⊆ D b)
    (y : Outside A → V) :
    ∃ Q : TestSystem.Relations (TestSystem.layer k (k - 1)) V,
      ∀ x : Fin k → V,
        (∀ b, P b (assemble A (fun a => x (e.symm a)) y)) ↔
          x ∈ TestSystem.domain (TestSystem.layer k (k - 1)) Q := by
  classical
  have hmissing (b : B) : ∃ i : Fin k, (e i).val ∉ D b := by
    obtain ⟨j, hj, hjD⟩ := Finset.not_subset.mp (hproper b)
    exact ⟨e.symm ⟨j, hj⟩, by simpa only [e.apply_symm_apply] using hjD⟩
  choose c hc using hmissing
  let v₀ : V := Classical.choice inferInstance
  let focus (W : Finset (Fin k)) (z : W → V) : A → V :=
    fun a => if hi : e.symm a ∈ W then z ⟨e.symm a, hi⟩ else v₀
  let Q : TestSystem.Relations (TestSystem.layer k (k - 1)) V :=
    fun W => Finset.univ.filter fun z => ∀ b,
      W.val = Finset.univ.erase (c b) → P b (assemble A (focus W.val z) y)
  have hfocus (b : B) (W : Finset (Fin k)) (hW : W = Finset.univ.erase (c b))
      (x : Fin k → V) :
      P b (assemble A (fun a => x (e.symm a)) y) ↔
        P b (assemble A (focus W (fun i => x i.val)) y) := by
    apply hP b
    intro j hj
    by_cases hjA : j ∈ A
    · have hi : e.symm ⟨j, hjA⟩ ≠ c b := by
        intro he
        apply hc b
        simpa only [← he, e.apply_symm_apply] using hj
      have hiW : e.symm ⟨j, hjA⟩ ∈ W := by
        rw [hW]
        exact Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
      simp only [assemble, hjA, dite_true, focus, hiW]
    · simp only [assemble, hjA, dite_false]
  refine ⟨Q, ?_⟩
  intro x
  constructor
  · intro hx
    apply TestSystem.mem_domain.mpr
    intro W
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro b hW
    exact (hfocus b W.val hW x).mp (hx b)
  · intro hx b
    let W : TestSystem.layer k (k - 1) :=
      ⟨Finset.univ.erase (c b), by
        simp only [TestSystem.mem_layer, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]⟩
    have h := (Finset.mem_filter.mp (TestSystem.mem_domain.mp hx W)).2 b rfl
    exact (hfocus b W.val rfl x).mpr h

end SingletonTransfer.FiniteConstraints
