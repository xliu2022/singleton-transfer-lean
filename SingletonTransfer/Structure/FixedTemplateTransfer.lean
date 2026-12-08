module

public import SingletonTransfer.Structure.ProfileKernelRepresentation
public import SingletonTransfer.Structure.TemplateStabilityRepresentation

/-!
# Unconditional fixed-template stability transfer

The actual inverse representation theorem discharges the single extra
premise in the compactness assembly. Prescribed finite template lists,
and their minimum possible sizes including infinity, now transfer with
exactly the manuscript hypotheses.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory

universe u v
variable {k q t : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Any actual prescribed stable data-template list lifts to a stable
target-template list. -/
theorem StableRelativeTo.join
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    {T : Fin t → FiniteWeightedTemplate k} (hT : StableRelativeTo F T) :
    StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
      (fun i => (T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one) :=
  hT.join_of_profileRepresentation (limitProfiles_subset_kernelProfiles (by omega))
    F hF hk q hq M

/-- The same prescribed finite list is stable exactly when its joined
list is stable for the actual single forbidden graph. -/
theorem stableRelativeTo_join_iff
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density F))
    (T : Fin t → FiniteWeightedTemplate k) :
    StableRelativeTo F T ↔
      StableRelativeTo (fun _ : Unit => forbiddenGraph F hF hk q hq)
        (fun i => (T i).join q M.dataMass M.rootMass M.data_pos M.root_pos M.sum_one) :=
  stableRelativeTo_join_iff_of_profileRepresentation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF hk q hq M T

/-- The minimum number of fixed weighted templates is exactly preserved,
including the case when no finite list suffices. -/
theorem fixedTemplateStabilityNumber_forbiddenGraph_eq
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (q : ℕ) (hq : forbiddenThreshold k C ≤ q) :
    fixedTemplateStabilityNumber (fun _ : Unit => forbiddenGraph F hF hk q hq) =
      fixedTemplateStabilityNumber F :=
  fixedTemplateStabilityNumber_forbiddenGraph_eq_of_profileRepresentation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF hk q hq

end SingletonTransfer.Structure
