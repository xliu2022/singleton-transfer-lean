module

public import SingletonTransfer.Regularity.HierarchyFaceProfiles
public import SingletonTransfer.Regularity.FixedBoundaryEmbeddingRelations
public import SingletonTransfer.Palette.FaceRealization

/-!
# The actual regular face palette of a hierarchy and an original graph

Every allowed local profile is a nonempty original polyad. Its source
relation consists of original host edges, is regular at its actual
density, and meets the specified positive density threshold.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {r : ℕ} {a : ℕ → ℕ}

def hierarchyFacePalette (P : Labeling V (r + 1) a)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ) :
    FacePalette (r + 2) I (faceAlphabet (I := I) r a) where
  allowed e := Finset.univ.filter fun p =>
    let Ω := faceProfileCell P e p
    Ω.Nonempty ∧
      RegularOn (Ω ∩ hostRelation G e.val) Ω (FaceTest Q e)
        (relativeDensity (Ω ∩ hostRelation G e.val) Ω) ε ∧
      dmin ≤ relativeDensity (Ω ∩ hostRelation G e.val) Ω

@[simp] theorem mem_hierarchyFacePalette (P : Labeling V (r + 1) a)
    (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ)
    (e : Face (r + 2) I)
    (p : FacePalette.LocalProfile (faceAlphabet (I := I) r a) e) :
    p ∈ (hierarchyFacePalette P G Q ε dmin).allowed e ↔
      (faceProfileCell P e p).Nonempty ∧
      RegularOn (faceProfileCell P e p ∩ hostRelation G e.val)
        (faceProfileCell P e p) (FaceTest Q e)
        (relativeDensity (faceProfileCell P e p ∩ hostRelation G e.val)
          (faceProfileCell P e p)) ε ∧
      dmin ≤ relativeDensity (faceProfileCell P e p ∩ hostRelation G e.val)
        (faceProfileCell P e p) := by
  simp only [hierarchyFacePalette, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_hierarchyFacePalette_restrict (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (G : KGraph (r + 2) (Sigma V)) (Q : ℕ) (ε dmin : ℝ)
    (e : Face (r + 2) I)
    (p : FacePalette.Profile (faceAlphabet (I := I) r a)) :
    FacePalette.restrict _ p e ∈ (hierarchyFacePalette P G Q ε dmin).allowed e ↔
      (relation P (ofFaceProfile ha1 p) e.val).Nonempty ∧
      RegularOn (relation P (ofFaceProfile ha1 p) e.val ∩ hostRelation G e.val)
        (relation P (ofFaceProfile ha1 p) e.val) (FaceTest Q e)
        (relativeDensity
          (relation P (ofFaceProfile ha1 p) e.val ∩ hostRelation G e.val)
          (relation P (ofFaceProfile ha1 p) e.val)) ε ∧
      dmin ≤ relativeDensity
        (relation P (ofFaceProfile ha1 p) e.val ∩ hostRelation G e.val)
        (relation P (ofFaceProfile ha1 p) e.val) := by
  rw [mem_hierarchyFacePalette, faceProfileCell_restrict P ha1]

theorem hierarchyFacePalette_mono_tolerance (P : Labeling V (r + 1) a)
    (G : KGraph (r + 2) (Sigma V)) {Q Q' : ℕ} {ε ε' dmin : ℝ}
    (hQpos : 0 < Q) (hQ : Q ≤ Q') (hε : ε ≤ ε') (e : Face (r + 2) I) :
    (hierarchyFacePalette P G Q' ε dmin).allowed e ⊆
      (hierarchyFacePalette P G Q ε' dmin).allowed e := by
  intro p hp
  obtain ⟨hnonempty, hreg, hdensity⟩ := (mem_hierarchyFacePalette _ _ _ _ _ _ _).mp hp
  refine (mem_hierarchyFacePalette _ _ _ _ _ _ _).mpr
    ⟨hnonempty, ?_, hdensity⟩
  exact (hreg.mono_tests (fun _ h => h.mono_count hQpos hQ)).mono_error hε

end SingletonTransfer.Regularity.ComplexPartition
