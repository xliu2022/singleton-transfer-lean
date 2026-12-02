module

public import SingletonTransfer.Regularity.HostCofacePartitionEnergy

/-!
# Actual deletion-face profiles and their error sets

On an actual k-set, the profile records the labels of its k deletion faces
in vertex order. All sets of other ranks receive the same absent label.
Consequently a profile changes exactly when an actual deletion face changes.
This is an equality of real error sets with the lower-error coface closure,
not an assumed pointwise decoding or energy condition.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

variable {V : Type u} [LinearOrder V] {A : Type v} {B : Type w} {k : ℕ}

/-- The actual ordered tuple of labels on all deletion faces of a k-set.
Sets of a different rank have one common absent label. -/
def hostFaceProfile (k : ℕ) (L : Finset V → A) (E : Finset V) : Option (Fin k → A) :=
  if hE : E.card = k then some (fun i => L (KGraph.faceTuple E hE i).val) else none

theorem hostFaceProfile_of_card (L : Finset V → A) (E : Finset V) (hE : E.card = k) :
    hostFaceProfile k L E = some (fun i => L (KGraph.faceTuple E hE i).val) := by
  simp only [hostFaceProfile, dite_eq_left hE]

theorem hostFaceProfile_of_card_ne (L : Finset V → A) (E : Finset V) (hE : E.card ≠ k) :
    hostFaceProfile k L E = none := by
  simp only [hostFaceProfile, dite_eq_right hE]

/-- Apply the actual lower-face decoder to every coordinate. -/
def hostFaceProfileDecode (decode : B → A) : Option (Fin k → B) → Option (Fin k → A) :=
  Option.map (fun p => decode ∘ p)

/-- Coordinatewise decoding is the profile of the actually decoded source. -/
theorem hostFaceProfile_decode (decode : B → A) (L : Finset V → B) :
    hostFaceProfileDecode (k := k) decode ∘ hostFaceProfile k L =
      hostFaceProfile k (decode ∘ L) := by
  funext E
  by_cases hE : E.card = k
  · simp only [Function.comp_apply, hostFaceProfile_of_card _ _ hE,
      hostFaceProfileDecode, Option.map_some, Function.comp_def]
  · simp only [Function.comp_apply, hostFaceProfile_of_card_ne _ _ hE,
      hostFaceProfileDecode, Option.map_none]

variable [Fintype V]

omit [LinearOrder V] in
/-- Membership in the actual rank-restricted source error graph. -/
theorem mem_sourceEditGraph (r : ℕ) (L L' : Finset V → A) (E : Finset V) :
    E ∈ (sourceEditGraph r L L').edges ↔ E.card = r ∧ L E ≠ L' E := by
  simp only [sourceEditGraph, Finset.mem_filter, Finset.mem_powersetCard,
    Finset.subset_univ, true_and]

/-- Every actual profile error has an erroneous lower face, and every
erroneous lower face changes the profile of each containing k-set. -/
theorem changedLabels_hostFaceProfile_eq_cofaceClosure (L L' : Finset V → A)
    (hk : 0 < k) :
    changedLabels (hostFaceProfile k L) (hostFaceProfile k L') =
      (cofaceClosure (sourceEditGraph (k - 1) L L') hk).edges := by
  ext E
  rw [mem_changedLabels, mem_cofaceClosure]
  by_cases hE : E.card = k
  · rw [hostFaceProfile_of_card _ _ hE, hostFaceProfile_of_card _ _ hE]
    simp only [hE, true_and]
    constructor
    · intro hne
      have hex : ∃ i : Fin k,
          L (KGraph.faceTuple E hE i).val ≠ L' (KGraph.faceTuple E hE i).val := by
        by_contra hn
        apply hne
        apply congrArg some
        funext i
        by_contra hi
        exact hn ⟨i, hi⟩
      obtain ⟨i, hi⟩ := hex
      refine ⟨(KGraph.faceTuple E hE i).val, ?_, KGraph.faceTuple_subset E hE i⟩
      exact (mem_sourceEditGraph _ _ _ _).mpr ⟨(KGraph.faceTuple E hE i).property, hi⟩
    · rintro ⟨F, hF, hFE⟩ heq
      have herr := (mem_sourceEditGraph _ _ _ _).mp hF
      obtain ⟨i, hi⟩ := KGraph.faceTuple_surjective E hE hk ⟨F, herr.1⟩ hFE
      have hvalue := congrFun (Option.some.inj heq) i
      rw [hi] at hvalue
      exact herr.2 hvalue
  · simp only [hostFaceProfile_of_card_ne _ _ hE, ne_self_iff_false, hE, false_and]

/-- Actual decoded profile errors are exactly the cofaces of actual
lower-face decoding errors, including different old and new alphabets. -/
theorem changedLabels_decode_hostFaceProfile_eq_cofaceClosure
    (L : Finset V → A) (L' : Finset V → B) (decode : B → A) (hk : 0 < k) :
    changedLabels (hostFaceProfile k L)
        (hostFaceProfileDecode decode ∘ hostFaceProfile k L') =
      (cofaceClosure (sourceEditGraph (k - 1) L (decode ∘ L')) hk).edges := by
  rw [hostFaceProfile_decode]
  exact changedLabels_hostFaceProfile_eq_cofaceClosure L (decode ∘ L') hk

variable {C : Type z} [Fintype A] [Fintype B] [Fintype C]

/-- The unchanged actual triple source loses at most six times its colour
count times the normalized actual pair-decoding error. All profile error
containment is proved from the concrete deletion-face construction. -/
theorem partitionColourEnergy_host_triple_faceProfile_le
    (L : Finset V → A) (L' : Finset V → B) (decode : B → A) (H : Finset V → C)
    (hN : 0 < Fintype.card V) :
    partitionColourEnergy (hostEdgeWeight 3) (hostFaceProfile 3 L) H ≤
      partitionColourEnergy (hostEdgeWeight 3) (hostFaceProfile 3 L') H +
        (6 * Fintype.card C) *
          (2 * ((changedLabels L (decode ∘ L')).card : ℝ) / (Fintype.card V : ℝ) ^ 2) := by
  have herrors : changedLabels (hostFaceProfile 3 L)
      (hostFaceProfileDecode decode ∘ hostFaceProfile 3 L') ⊆
      (cofaceClosure (sourceEditGraph 2 L (decode ∘ L')) (by decide : 0 < 3)).edges ∪ ∅ := by
    rw [changedLabels_decode_hostFaceProfile_eq_cofaceClosure L L' decode (by decide : 0 < 3),
      Finset.union_empty]
  have h := partitionColourEnergy_host_triple_le_of_pair_errors
    (hostFaceProfile 3 L) (hostFaceProfile 3 L') (hostFaceProfileDecode decode)
    H L (decode ∘ L') ∅ hN herrors
  simpa only [mass, Finset.sum_empty, mul_zero, add_zero] using h

end SingletonTransfer.Regularity.VertexRefinement
