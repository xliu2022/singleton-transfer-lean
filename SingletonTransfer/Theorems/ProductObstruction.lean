module

public import SingletonTransfer.Palette.GuardedCatalogue
public import SingletonTransfer.Theorems.CatalogueCapacity
public import SingletonTransfer.Theorems.DenseObstruction
public import SingletonTransfer.Theorems.ProductSelector
public import SingletonTransfer.Theorems.WeightedPreparation
public import SingletonTransfer.Hypergraph.Uniform

/-!
# The finite product obstruction

The catalogue is obtained by finite searches with the manuscript's bound
`N + q²` and rational threshold. Every palette above the corresponding
root-class capacity receives a guard factor, while the selector prevents
the product from mapping to any member of the root-deletion class.
The symmetric version is an actual simple uniform hypergraph.
-/

@[expose] public section

namespace SingletonTransfer.Palette.GuardedCatalogue

universe u v w
variable {k h q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

omit [Fintype ι] [∀ i, DecidableEq (C i)] in
/-- Every target above the class capacity receives one of the actual finite
guard extensions. Cloning and induced optimal support provide pair coverage. -/
theorem exists_factor_hom_of_capacity_lt
    (A : ∀ i, Palette k (C i)) (ordinary : Bool)
    (hAedge : ∀ i, (A i).tuples.Nonempty)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {V : Type w} [Fintype V] (Q : Palette k V)
    (hsym : ordinary = true → Q.Symmetric)
    (hdense : capacity A q ordinary < lagrangian Q) :
    ∃ i : Index A q h (q ^ 2) (MomentBounds.rationalThreshold k q) ordinary,
      Nonempty (Hom (extension A q h (q ^ 2)
        (MomentBounds.rationalThreshold k q) ordinary i) Q) := by
  classical
  obtain ⟨L, _hL, s, hs, w, _hw, _hpos, hR, hpair, _hopt, hgt, _hle,
      ⟨g⟩, _hstat⟩ :=
    exists_pairCovered_rainbow_approx Q (capacity_nonneg A q ordinary hAedge) hdense
  let Q' := (Q.rainbowBlowup L).induce s
  let : Nonempty s := hs.to_subtype
  have hsym' : ordinary = true → Q'.Symmetric :=
    fun ho => (hsym ho).rainbowBlowup.induce s
  have hout : ¬ RootClass A q Q' := by
    intro hroot
    exact not_lt_of_ge (lagrangian_le_capacity hroot hR hsym') hgt
  have hm : 0 < q ^ 2 := pow_pos (SelectorParameters.q_pos hk hq) _
  have hgap : (MomentBounds.rationalThreshold k q : ℝ) <
      lagrangian Q' - (k.choose 2 : ℝ) / ((q ^ 2 : ℕ) : ℝ) := by
    rw [MomentBounds.rationalThreshold_cast]
    exact threshold_lt_sub_sample_loss_of_capacity_lt A ordinary hAedge hk hq hgt
  obtain ⟨B, f, hf⟩ := exists_dense_obstruction_catalogue A Q' hR hsize hout
    ordinary hsym' hm hgap
  obtain ⟨i, ⟨F⟩⟩ := exists_extension_hom B f hf hpair hsym'
  exact ⟨i, ⟨g.comp F⟩⟩

/-- Projection to a receiving factor gives a homomorphism from the product. -/
theorem product_hom_of_capacity_lt
    (A : ∀ i, Palette k (C i)) (ordinary : Bool)
    (hAedge : ∀ i, (A i).tuples.Nonempty)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {V : Type w} [Fintype V] (Q : Palette k V)
    (hsym : ordinary = true → Q.Symmetric)
    (hdense : capacity A q ordinary < lagrangian Q) :
    Nonempty (Hom (product A q h (q ^ 2)
      (MomentBounds.rationalThreshold k q) ordinary) Q) := by
  classical
  obtain ⟨i, ⟨f⟩⟩ :=
    exists_factor_hom_of_capacity_lt A ordinary hAedge hk hq hsize Q hsym hdense
  exact ⟨f.comp (evalHom _ i)⟩

omit [Fintype ι] [∀ i, DecidableEq (C i)] in
/-- The finite guard index is nonempty: its capacity is below one, and the
complete one-color palette has value one. The receiving-factor theorem
supplies the required rainbow approximation and an actual index. -/
theorem index_nonempty_of_parameters [Nonempty ι]
    (A : ∀ i, Palette k (C i)) (ordinary : Bool)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    Nonempty (Index A q h (q ^ 2) (MomentBounds.rationalThreshold k q) ordinary) := by
  classical
  let i : ι := Classical.choice inferInstance
  have hlt := capacity_lt_one A q ordinary (SelectorParameters.q_pos hk hq)
    (by omega) hAedge i (hA i)
  have hsym : (complete k Unit).Symmetric := by
    intro σ t ht
    exact Finset.mem_univ _
  obtain ⟨j, _⟩ := exists_factor_hom_of_capacity_lt A ordinary hAedge hk hq hsize
    (complete k Unit) (fun _ => hsym) (by simpa using hlt)
  exact ⟨j⟩

/-- The source factors lie outside the root class. The full product selector
therefore rules out every homomorphism from their guard product to that class. -/
theorem product_not_hom_to_rootClass [Nonempty ι]
    (A : ∀ i, Palette k (C i)) (ordinary : Bool)
    (hA : ∀ i, (A i).Rainbow) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q)
    {V : Type w} [Fintype V] [DecidableEq V] {T : Palette k V}
    (hT : RootClass A q T) :
    ¬ Nonempty (Hom (product A q h (q ^ 2)
      (MomentBounds.rationalThreshold k q) ordinary) T) := by
  classical
  rintro ⟨f⟩
  have hm : 0 < q ^ 2 := pow_pos (SelectorParameters.q_pos hk hq) _
  obtain ⟨i, hi⟩ := exists_rootClass_factor_of_product_hom
    (source A q h (q ^ 2) (MomentBounds.rationalThreshold k q) ordinary)
    (extension A q h (q ^ 2) (MomentBounds.rationalThreshold k q) ordinary)
    (inclusion A q h (q ^ 2) (MomentBounds.rationalThreshold k q) ordinary)
    f hk hh hq (fun i => source_rainbow i)
    (fun i => by simpa only [MomentBounds.rationalThreshold_cast] using source_density i hm)
    (fun i => extension_coversPairs i) hA hsize hT
  exact source_not_rootClass i hi

/-- At the manuscript parameters the actual product is rainbow. -/
theorem product_rainbow_of_parameters [Nonempty ι]
    (A : ∀ i, Palette k (C i)) (ordinary : Bool)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hk : 3 ≤ k) (hq : SelectorParameters.Q k h ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    (product A q h (q ^ 2) (MomentBounds.rationalThreshold k q) ordinary).Rainbow := by
  classical
  obtain ⟨i⟩ := index_nonempty_of_parameters A ordinary hAedge hA hk hq hsize
  exact rainbow_pi_of_factor _ i (extension_rainbow i)

/-- General palettes: the literal finite product has both obstruction
properties, using the original root-class capacity. -/
theorem general_product_properties [Nonempty ι]
    (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q) :
    let P := product A q h (q ^ 2) (MomentBounds.rationalThreshold k q) false
    P.Rainbow ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (T : Palette k V),
        RootClass A q T → ¬ Nonempty (Hom P T)) ∧
      (∀ {V : Type w} [Fintype V] (Q : Palette k V),
        rootClassCapacity A q < lagrangian Q → Nonempty (Hom P Q)) := by
  refine ⟨product_rainbow_of_parameters A false hAedge hA hk hq hsize, ?_, ?_⟩
  · intro V _ _ T hT
    exact product_not_hom_to_rootClass A false hA hsize hk hh hq hT
  · intro V _ Q hQ
    exact product_hom_of_capacity_lt A false hAedge hk hq hsize Q
      (by intro h; cases h) (by simpa using hQ)

/-- Ordinary palettes: the same finite construction is symmetric rainbow,
excludes the full root class, and maps to every symmetric dense target. -/
theorem ordinary_product_properties [Nonempty ι]
    (A : ∀ i, Palette k (C i))
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h)
    (hk : 3 ≤ k) (hh : k ≤ h) (hq : SelectorParameters.Q k h ≤ q) :
    let P := product A q h (q ^ 2) (MomentBounds.rationalThreshold k q) true
    P.Rainbow ∧ P.Symmetric ∧
      (∀ {V : Type w} [Fintype V] [DecidableEq V] (T : Palette k V),
        RootClass A q T → ¬ Nonempty (Hom P T)) ∧
      (∀ {V : Type w} [Fintype V] (Q : Palette k V),
        Q.Symmetric → ordinaryRootClassCapacity A q < lagrangian Q →
          Nonempty (Hom P Q)) := by
  refine ⟨product_rainbow_of_parameters A true hAedge hA hk hq hsize,
    product_symmetric rfl, ?_, ?_⟩
  · intro V _ _ T hT
    exact product_not_hom_to_rootClass A true hA hsize hk hh hq hT
  · intro V _ Q hS hQ
    exact product_hom_of_capacity_lt A true hAedge hk hq hsize Q
      (fun _ => hS) (by simpa using hQ)

end SingletonTransfer.Palette.GuardedCatalogue
