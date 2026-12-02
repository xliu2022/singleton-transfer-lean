module

public import SingletonTransfer.Regularity.RankThreeSourceSuccess
public import SingletonTransfer.Regularity.HostEdgeWeight

/-!
# Successful triple-source repair on the original host

The actual repaired source extends to the original host while preserving
all sets outside the embedded crossing assignments. An average face-edit
budget pays the full original-host edit mass without an index-count loss.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open PartiteComplex FacePartition

universe u v w z

attribute [local instance] Classical.propDecidable

namespace VertexRefinement

/-- A true average face-edit budget becomes the same total original-host
mass budget. The images of all crossing assignments have mass at most one,
so the estimate also covers empty domains without extra positivity inputs. -/
theorem sum_hostEdgeWeight_liftFaceSource_le_of_total_budget
    {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
    {Host : Type w} [Fintype Host] [DecidableEq Host] {C : Type z}
    {k n : ℕ} (ι : Sigma V ↪ Host) (H : Finset Host → C)
    (g : ∀ e : Face k I, LocalVertices V e.val → C)
    (hsize : ∀ i, Fintype.card (V i) = n) {ν : ℝ} (hν : 0 ≤ ν)
    (hedit : (∑ e, ((changedLabels
      (hostFaceSource (fun E => H (E.image ι)) e) (g e)).card : ℝ)) ≤
        ν * Fintype.card (Face k I) * (n : ℝ) ^ k) :
    (∑ E ∈ changedLabels H (liftFaceSource H ι g), hostEdgeWeight k E) ≤ ν := by
  have hlocal (e : Face k I) : Fintype.card (LocalVertices V e.val) = n ^ k := by
    rw [LocalVertices.card_eq_pow hsize, e.property]
  have hcard :
      (Finset.univ : Finset (Σ e : Face k I, LocalVertices V e.val)).card =
        Fintype.card (Face k I) * n ^ k := by
    simp only [Finset.card_univ, Fintype.card_sigma, hlocal,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  have hmass :
      (∑ E ∈ (Finset.univ : Finset (Σ e : Face k I, LocalVertices V e.val)).image
        (embeddedAssignmentEdge ι), hostEdgeWeight k E) ≤ 1 := by
    apply le_trans ?_ (sum_hostEdgeWeight_le_one (A := Host) k)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun E _ _ => hostEdgeWeight_nonneg k E)
  rw [sum_hostEdgeWeight_image_assignments, hcard, Nat.cast_mul, Nat.cast_pow] at hmass
  have hvolume : ((k.factorial : ℝ) / (Fintype.card Host : ℝ) ^ k) *
      (Fintype.card (Face k I) * (n : ℝ) ^ k) ≤ 1 := by
    convert hmass using 1
    ring
  have hedit' :
      (colourEditCount (hostFaceSource (fun E => H (E.image ι))) g : ℝ) ≤
        ν * Fintype.card (Face k I) * (n : ℝ) ^ k := by
    simpa only [colourEditCount, Nat.cast_sum] using hedit
  rw [sum_hostEdgeWeight_changed_liftFaceSource]
  calc
    _ = ((k.factorial : ℝ) / (Fintype.card Host : ℝ) ^ k) *
        colourEditCount (hostFaceSource (fun E => H (E.image ι))) g := by ring
    _ ≤ ((k.factorial : ℝ) / (Fintype.card Host : ℝ) ^ k) *
        (ν * Fintype.card (Face k I) * (n : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left hedit' (by positivity)
    _ = ν * (((k.factorial : ℝ) / (Fintype.card Host : ℝ) ^ k) *
        (Fintype.card (Face k I) * (n : ℝ) ^ k)) := by ring
    _ ≤ ν * 1 := mul_le_mul_of_nonneg_left hvolume hν
    _ = ν := mul_one ν

end VertexRefinement

namespace ComplexPartition

open VertexRefinement WeightedKernel Reduced.Sampling

/-- A successful actual face-source repair supplies one actual full-host
source, preserving the original outside the crossing image and regular on
every nonempty boundary of the same pair hierarchy, with true edit mass
at most the prescribed budget. -/
theorem RankThreeSourceSuccess.exists_host_source
    {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] {Host : Type w} [Fintype Host] [DecidableEq Host]
    {a : ℕ → ℕ} {c q n : ℕ} {γ ν : ℝ}
    (P : Labeling V 2 a) (H : Finset Host → Fin c) (ι : Sigma V ↪ Host)
    (hsize : ∀ i, Fintype.card (V i) = n) (hν : 0 ≤ ν)
    (hs : RankThreeSourceSuccess P (hostFaceSource (fun E => H (E.image ι))) q γ ν n) :
    ∃ H' : Finset Host → Fin c,
      (∀ E, (¬ ∃ x : Σ e : Face 3 I, LocalVertices V e.val,
        embeddedAssignmentEdge ι x = E) → H' E = H E) ∧
      (∀ (e : Face 3 I) p, (relation P p e.val).Nonempty → ∀ j,
        RegularOn ((relation P p e.val).filter
          (fun x => H' ((LocalVertices.toEdge x).image ι) = j))
          (relation P p e.val) (FaceTest q e)
          (relativeDensity ((relation P p e.val).filter
            (fun x => H' ((LocalVertices.toEdge x).image ι) = j))
            (relation P p e.val)) γ) ∧
      (∑ E ∈ changedLabels H H', hostEdgeWeight 3 E) ≤ ν := by
  obtain ⟨g, hregular, hedit⟩ := hs
  refine ⟨liftFaceSource H ι g, ?_, ?_,
    sum_hostEdgeWeight_liftFaceSource_le_of_total_budget ι H g hsize hν hedit⟩
  · exact fun E hE => liftFaceSource_eq_of_no_assignment H ι g E hE
  · intro e p hp j
    simpa only [liftFaceSource_apply] using hregular e p hp j

end ComplexPartition

end SingletonTransfer.Regularity
