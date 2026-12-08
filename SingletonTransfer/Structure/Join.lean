module

public import SingletonTransfer.Structure.EditDistance
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-!
# Finite canonical joins and their exact edit counts

The data vertices and the vertices of every root class are explicit.  A join
keeps precisely the data edges and adds every `k`-set meeting a root class and
using at most one vertex from each root class.  Root classes may have unequal
sizes or be empty.  For a fixed collection of roots, the labelled difference
of two joins is exactly the lifted difference of their data graphs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped symmDiff

universe u v w z

variable {k : ℕ} {D : Type u} {E : Type v} {I : Type w} {R : I → Type z}

/-- Data vertices are on the left; root vertices carry their class index. -/
abbrev JoinVertex (D : Type u) (R : I → Type z) := D ⊕ (Σ i, R i)

def joinRootLabel : JoinVertex D R → Option I
  | Sum.inl _ => none
  | Sum.inr x => some x.1

@[simp] theorem joinRootLabel_data (x : D) :
    joinRootLabel (R := R) (Sum.inl x) = none := rfl

@[simp] theorem joinRootLabel_root (i : I) (x : R i) :
    joinRootLabel (D := D) (Sum.inr ⟨i, x⟩) = some i := rfl

/-- An edge meets a root and does not repeat any root class. -/
def RootAdmissible {V : Type u} (label : V → Option I) (s : Finset V) : Prop :=
  (∃ x ∈ s, label x ≠ none) ∧
    ∀ x ∈ s, ∀ y ∈ s, label x = label y → label x ≠ none → x = y

theorem rootAdmissible_image {V : Type u} {W : Type v}
    [DecidableEq V] [DecidableEq W]
    (label : V → Option I) (label' : W → Option I)
    (f : V → W) (hf : Function.Injective f) (hlabel : ∀ x, label' (f x) = label x)
    (s : Finset V) :
    RootAdmissible label' (s.image f) ↔ RootAdmissible label s := by
  constructor
  · rintro ⟨⟨x, hx, hroot⟩, hdistinct⟩
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨⟨v, hv, by simpa only [hlabel] using hroot⟩, ?_⟩
    intro x hx y hy he hroot
    apply hf
    apply hdistinct (f x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      (f y) (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    · simpa only [hlabel] using he
    · simpa only [hlabel] using hroot
  · rintro ⟨⟨x, hx, hroot⟩, hdistinct⟩
    refine ⟨⟨f x, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      by simpa only [hlabel] using hroot⟩, ?_⟩
    intro x hx y hy he hroot
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    congr 1
    exact hdistinct a ha b hb (by simpa only [hlabel] using he)
      (by simpa only [hlabel] using hroot)

def joinDataEquiv (e : D ≃ E) : JoinVertex D R ≃ JoinVertex E R :=
  Equiv.sumCongr e (Equiv.refl _)

@[simp] theorem joinDataEquiv_data (e : D ≃ E) (x : D) :
    joinDataEquiv (R := R) e (Sum.inl x) = Sum.inl (e x) := rfl

@[simp] theorem joinDataEquiv_root (e : D ≃ E) (x : Σ i, R i) :
    joinDataEquiv (R := R) e (Sum.inr x) = Sum.inr x := rfl

@[simp] theorem joinRootLabel_joinDataEquiv (e : D ≃ E) (x : JoinVertex D R) :
    joinRootLabel (joinDataEquiv (R := R) e x) = joinRootLabel x := by
  cases x <;> rfl

section Finite

variable [Fintype D] [Fintype E] [Fintype I] [∀ i, Fintype (R i)]
  [DecidableEq D] [DecidableEq E] [DecidableEq I] [∀ i, DecidableEq (R i)]

def joinCrossEdges (k : ℕ) (D : Type u) [Fintype D] [DecidableEq D]
    (R : I → Type z) [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    Finset (Finset (JoinVertex D R)) := by
  classical
  exact (Finset.univ.powersetCard k).filter (RootAdmissible joinRootLabel)

omit [DecidableEq I] in
theorem mem_joinCrossEdges (s : Finset (JoinVertex D R)) :
    s ∈ joinCrossEdges k D R ↔ s.card = k ∧ RootAdmissible joinRootLabel s := by
  classical
  simp [joinCrossEdges]

theorem dataEdge_not_mem_joinCrossEdges (s : Finset D) :
    s.image (Sum.inl : D → JoinVertex D R) ∉ joinCrossEdges k D R := by
  intro h
  obtain ⟨x, hx, hroot⟩ := ((mem_joinCrossEdges _).mp h).2.1
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
  exact hroot rfl

/-- The finite join on the given data graph and the given root classes. -/
def canonicalJoin (B : KGraph k D) (R : I → Type z)
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] : KGraph k (JoinVertex D R) where
  edges := B.edges.image (fun s => s.image Sum.inl) ∪ joinCrossEdges k D R
  uniform := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hs
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      exact B.uniform _ he
    · exact ((mem_joinCrossEdges s).mp hs).1

@[simp] theorem mem_canonicalJoin_dataEdge (B : KGraph k D) (s : Finset D) :
    s.image (Sum.inl : D → JoinVertex D R) ∈ (canonicalJoin B R).edges ↔ s ∈ B.edges := by
  change _ ∈ _ ∪ _ ↔ _
  rw [Finset.mem_union]
  have h : s.image (Sum.inl : D → JoinVertex D R) ∉ joinCrossEdges k D R :=
    dataEdge_not_mem_joinCrossEdges s
  simp only [h, or_false]
  constructor
  · rintro hs
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
    exact (Finset.image_injective Sum.inl_injective he) ▸ ht
  · intro hs
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

theorem joinCrossEdges_subset_canonicalJoin (B : KGraph k D) :
    joinCrossEdges k D R ⊆ (canonicalJoin B R).edges := Finset.subset_union_right

def canonicalJoin_dataEmbedding (B : KGraph k D) : Embedding B (canonicalJoin B R) where
  toFun := Sum.inl
  injective := Sum.inl_injective
  map_edge := fun s hs => (mem_canonicalJoin_dataEdge B s).mpr hs

/-- Exactly the same number of labelled edits occurs before and after joining. -/
theorem edgeDisagreement_canonicalJoin (B C : KGraph k D) :
    edgeDisagreement (canonicalJoin B R) (canonicalJoin C R) = edgeDisagreement B C := by
  symm
  apply Finset.card_bij (fun s _ => s.image (Sum.inl : D → JoinVertex D R))
  · intro s hs
    simpa only [Finset.mem_symmDiff, mem_canonicalJoin_dataEdge] using hs
  · intro s _ t _ hst
    exact Finset.image_injective Sum.inl_injective hst
  · intro t ht
    have hex : ∃ s : Finset D, s.image (Sum.inl : D → JoinVertex D R) = t := by
      rcases Finset.mem_symmDiff.mp ht with ⟨hB, hC⟩ | ⟨hC, hB⟩
      · rcases Finset.mem_union.mp hB with hdata | hroot
        · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hdata
          exact ⟨s, hs⟩
        · exact (hC (joinCrossEdges_subset_canonicalJoin C hroot)).elim
      · rcases Finset.mem_union.mp hC with hdata | hroot
        · obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hdata
          exact ⟨s, hs⟩
        · exact (hB (joinCrossEdges_subset_canonicalJoin B hroot)).elim
    obtain ⟨s, rfl⟩ := hex
    refine ⟨s, ?_, rfl⟩
    simpa only [Finset.mem_symmDiff, mem_canonicalJoin_dataEdge] using ht

theorem joinCrossEdges_image_dataEquiv (e : D ≃ E) :
    (joinCrossEdges k D R).image (fun s => s.image (joinDataEquiv e)) =
      joinCrossEdges k E R := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    rw [mem_joinCrossEdges] at ht ⊢
    constructor
    · simpa only [Finset.card_image_of_injective _ (joinDataEquiv e).injective] using ht.1
    · exact (rootAdmissible_image _ _ _ (joinDataEquiv e).injective
        (joinRootLabel_joinDataEquiv e) t).mpr ht.2
  · intro hs
    let t := s.image (joinDataEquiv (R := R) e).symm
    have hts : t.image (joinDataEquiv e) = s := by
      simp [t, Finset.image_image]
    refine Finset.mem_image.mpr ⟨t, ?_, hts⟩
    rw [mem_joinCrossEdges] at hs ⊢
    constructor
    · simpa only [t, Finset.card_image_of_injective _ (joinDataEquiv e).symm.injective]
        using hs.1
    · apply (rootAdmissible_image _ _ _ (joinDataEquiv e).injective
        (joinRootLabel_joinDataEquiv e) t).mp
      rw [hts]
      exact hs.2

/-- A data relabelling extends to the join by fixing every root vertex. -/
theorem canonicalJoin_relabel_data (B : KGraph k D) (e : D ≃ E) :
    canonicalJoin (B.relabel e) R = (canonicalJoin B R).relabel (joinDataEquiv e) := by
  apply KGraph.ext
  change (B.edges.image (fun s => s.image e)).image (fun s => s.image Sum.inl) ∪
      joinCrossEdges k E R =
    (B.edges.image (fun s => s.image Sum.inl) ∪ joinCrossEdges k D R).image
      (fun s => s.image (joinDataEquiv e))
  rw [Finset.image_union, joinCrossEdges_image_dataEquiv]
  congr 1
  simp only [Finset.image_image]
  congr 1
  funext s
  simp only [Finset.image_image, Function.comp_def, joinDataEquiv_data]

/-- Fixing the roots and optimally matching the data is an allowed matching
of the whole join.  Thus no more unordered edits are needed. -/
theorem editCount_canonicalJoin_le (B C : KGraph k D) :
    editCount (canonicalJoin B R) (canonicalJoin C R) ≤ editCount B C := by
  obtain ⟨e, he⟩ := exists_optimal_editCount B C
  calc
    _ ≤ edgeDisagreement (canonicalJoin B R)
        ((canonicalJoin C R).relabel (joinDataEquiv e)) := editCount_le _ _ _
    _ = edgeDisagreement (canonicalJoin B R) (canonicalJoin (C.relabel e) R) := by
      rw [canonicalJoin_relabel_data]
    _ = edgeDisagreement B (C.relabel e) := edgeDisagreement_canonicalJoin _ _
    _ = editCount B C := he

/-- The exact finite upper bound, with no asymptotic or rounding error. -/
theorem editDistance_canonicalJoin_le (B C : KGraph k D) [Nonempty D] :
    editDistance (canonicalJoin B R) (canonicalJoin C R) ≤
      ((Fintype.card D : ℝ) / Fintype.card (JoinVertex D R)) ^ k * editDistance B C := by
  have hD : (Fintype.card D : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hN : (Fintype.card (JoinVertex D R) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hscale : editScale k (JoinVertex D R) =
      ((Fintype.card D : ℝ) / Fintype.card (JoinVertex D R)) ^ k * editScale k D := by
    unfold editScale
    rw [div_pow]
    field_simp
  have h : (editCount (canonicalJoin B R) (canonicalJoin C R) : ℝ) ≤ editCount B C := by
    exact_mod_cast editCount_canonicalJoin_le B C
  calc
    _ ≤ editScale k (JoinVertex D R) * editCount B C :=
      mul_le_mul_of_nonneg_left h editScale_nonneg
    _ = _ := by rw [hscale, editDistance]; ring

end Finite
end SingletonTransfer.KGraph
