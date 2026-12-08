module

public import SingletonTransfer.Structure.FiniteTestNormalization
public import SingletonTransfer.Structure.HypergraphonJoinExtremal
public import SingletonTransfer.Structure.RecoveredDataDensity

/-!
# Joining all finite-limit profiles

Continuity and actual finite atomic kernels show that the join sends every
finite-limit profile to another finite-limit profile. No inverse measurable
representation theorem is needed for this direction.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon Palette MeasureTheory Set Filter
open scoped Topology
attribute [local instance] Classical.propDecidable

variable {k q n : ℕ}

theorem joinProfile_finite_mem_limitProfiles (hk : 0 < k)
    (G : KGraph k (Fin n)) (hn : 0 < n)
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    joinProfile q b w hb hw hmass (finiteHomProfile G hn) ∈ limitProfiles k := by
  let T := finiteGraphTemplate G hn
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  rw [← finiteGraphTemplate_profile G hn]
  change joinProfile q b w hb hw hmass (T.kernel.homProfile T.measure) ∈ limitProfiles k
  rw [← T.kernel.homProfile_kernelJoin T.measure b w hb hw hmass]
  exact (T.kernel.kernelJoin q).homProfile_mem_limitProfiles hk _

/-- The join is a genuine endomorphism of the full finite-limit space. -/
theorem joinProfile_preserves_limitProfiles (hk : 0 < k)
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1)
    {p : HomProfile k} (hp : p ∈ limitProfiles k) :
    joinProfile q b w hb hw hmass p ∈ limitProfiles k := by
  apply closure_minimal (t := (joinProfile q b w hb hw hmass) ⁻¹' limitProfiles k)
    ?_ (isClosed_closure.preimage (continuous_joinProfile q b w hb hw hmass)) hp
  rintro p ⟨n, hn, G, rfl⟩
  exact joinProfile_finite_mem_limitProfiles hk G hn b w hb hw hmass

theorem joinProfile_finite_edgeCoordinate
    (G : KGraph k (Fin n)) (hn : 0 < n)
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (joinProfile q b w hb hw hmass (finiteHomProfile G hn) (edgeTest k) : ℝ) =
      rootPolynomial q k b (fun _ => w) - b ^ k +
        b ^ k * (finiteHomProfile G hn (edgeTest k) : ℝ) := by
  let T := finiteGraphTemplate G hn
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  rw [← finiteGraphTemplate_profile G hn]
  change (joinProfile q b w hb hw hmass (T.kernel.homProfile T.measure) (edgeTest k) : ℝ) = _
  rw [← T.kernel.homProfile_kernelJoin T.measure b w hb hw hmass]
  change (T.kernel.kernelJoin q).homDensity (kernelJoinMeasure T.measure q b w) (edgeGraph k) =
    rootPolynomial q k b (fun _ => w) - b ^ k + b ^ k * T.kernel.homDensity T.measure (edgeGraph k)
  rw [homDensity_edgeGraph, homDensity_edgeGraph,
    T.kernel.kernelJoin_edgeDensity T.measure b w hb hw hmass]

/-- The exact density formula holds for every finite-limit profile. -/
theorem joinProfile_edgeCoordinate
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1)
    {p : HomProfile k} (hp : p ∈ limitProfiles k) :
    (joinProfile q b w hb hw hmass p (edgeTest k) : ℝ) =
      rootPolynomial q k b (fun _ => w) - b ^ k + b ^ k * (p (edgeTest k) : ℝ) := by
  have hclosed : IsClosed {x : HomProfile k |
      (joinProfile q b w hb hw hmass x (edgeTest k) : ℝ) =
        rootPolynomial q k b (fun _ => w) - b ^ k + b ^ k * (x (edgeTest k) : ℝ)} :=
    isClosed_eq ((continuous_profile_coordinate (edgeTest k)).comp
      (continuous_joinProfile q b w hb hw hmass))
      (continuous_const.add ((continuous_profile_coordinate (edgeTest k)).const_mul _))
  apply closure_minimal ?_ hclosed hp
  rintro x ⟨n, hn, G, rfl⟩
  exact joinProfile_finite_edgeCoordinate G hn b w hb hw hmass

/-- The manuscript's exact density-deficit identity holds on all finite
limits, including profiles whose measurable representation is not supplied. -/
theorem joinProfile_density_deficit {a : ℝ} (M : OptimalJoinMasses q k a)
    (hq : 0 < q) {p : HomProfile k} (hp : p ∈ limitProfiles k) :
    phi q k a -
      (joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one p
        (edgeTest k) : ℝ) = M.dataMass ^ k * (a - (p (edgeTest k) : ℝ)) := by
  rw [joinProfile_edgeCoordinate _ _ _ _ _ hp, M.phi_eq_rootPolynomial hq]
  ring

end SingletonTransfer.Structure
