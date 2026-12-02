module

public import SingletonTransfer.Regularity.SelectedRankCompletion
public import SingletonTransfer.Regularity.HierarchyBalanceIteration

/-!
# Preserving a downward-closed family of hierarchy faces

Agreement of actual labels on a downward-closed family preserves every
relation and lower boundary there. Restricted regularity therefore survives
completion on all other faces. The new-rank interface uses the same actual
boundaries as the constructive splitting theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {r s : ℕ} {a : ℕ → ℕ}

/-- Pointwise agreement of the actual label functions on selected faces. -/
def Labeling.AgreesOnFaces (P Q : Labeling V s a) (K : Finset (Finset I)) : Prop :=
  ∀ X : ↥(completeFaces (I := I) s), X.val ∈ K → ∀ x, P.label X x = Q.label X x

/-- Discarding upper labels retains agreement on every selected lower face. -/
theorem Labeling.AgreesOnFaces.truncate {P Q : Labeling V s a}
    {K : Finset (Finset I)} (h : P.AgreesOnFaces Q K) (hrs : r ≤ s) :
    (P.truncate hrs).AgreesOnFaces (Q.truncate hrs) K := by
  intro X hX x
  exact h (rankFaceIncl hrs X) hX x

/-- Agreement of the old labels and the new labels covers the whole next rank. -/
theorem Labeling.agreesOnFaces_of_truncate_topLabel
    (P Q : Labeling V (r + 1) a) (K : Finset (Finset I))
    (hlower : (P.truncate (Nat.le_succ r)).AgreesOnFaces
      (Q.truncate (Nat.le_succ r)) K)
    (htop : ∀ e : Face (r + 1) I, e.val ∈ K → ∀ x, P.topLabel e x = Q.topLabel e x) :
    P.AgreesOnFaces Q K := by
  intro X hX x
  by_cases hlow : X.val.card ≤ r
  · let Y : ↥(completeFaces (I := I) r) := ⟨X.val,
      (mem_completeFaces r X.val).mpr
        ⟨((mem_completeFaces (r + 1) X.val).mp X.property).1, hlow⟩⟩
    exact hlower Y hX x
  · have hcard : X.val.card = r + 1 := by
      have := ((mem_completeFaces (r + 1) X.val).mp X.property).2
      omega
    have ht := htop ⟨X.val, hcard⟩ hX x
    exact Fin.cast_injective (congrArg a hcard) ht

variable [∀ i, Fintype (V i)]

/-- No label added outside a downward-closed family can affect its relations. -/
theorem Labeling.AgreesOnFaces.relation_eq {P Q : Labeling V s a}
    {K : Finset (Finset I)} (h : P.AgreesOnFaces Q K)
    (hdown : ∀ X ∈ K, ∀ Y, Y ⊆ X → Y ∈ K)
    (p : Profile I s a) (X : Finset I) (hX : X ∈ K) :
    relation P p X = relation Q p X := by
  ext x
  rw [mem_relation, mem_relation]
  constructor <;> intro hx Y hYX
  · rw [← h Y (hdown X hX Y.val hYX)]
    exact hx Y hYX
  · rw [h Y (hdown X hX Y.val hYX)]
    exact hx Y hYX

/-- In particular the actual boundaries of the preserved faces are unchanged. -/
theorem Labeling.AgreesOnFaces.lowerDomain_eq {P Q : Labeling V s a}
    {K : Finset (Finset I)} (h : P.AgreesOnFaces Q K)
    (hdown : ∀ X ∈ K, ∀ Y, Y ⊆ X → Y ∈ K)
    (p : Profile I s a) (X : Finset I) (hX : X ∈ K) :
    lowerDomain (relation P p) X = lowerDomain (relation Q p) X := by
  ext x
  rw [mem_lowerDomain_relation_iff, mem_lowerDomain_relation_iff]
  constructor <;> intro hx Y hYX hcard
  · rw [← h Y (hdown X hX Y.val hYX)]
    exact hx Y hYX hcard
  · rw [h Y (hdown X hX Y.val hYX)]
    exact hx Y hYX hcard

/-- With a unique unary label, every rank-one profile has the whole volume. -/
theorem balancedProfiles_rankOne (P : Labeling V 1 a) (ha1 : a 1 = 1) :
    BalancedProfiles P 0 := by
  have hcard : Fintype.card (Profile I 1 a) = 1 := by
    rw [card_profile_from_two I 1 a ha1]
    simp
  let : Subsingleton (Profile I 1 a) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  intro p
  have hcell : fiber P p = Finset.univ := by
    ext x
    simp only [mem_fiber, Finset.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  simp only [hcell, Finset.card_univ, hcard, Nat.cast_one, div_one,
    sub_self, abs_zero, zero_mul, le_refl]

variable [LinearOrder I]

/-- Reciprocal-density regularity on only the specified actual faces. -/
def RegularCellsOn (P : Labeling V s a) (K : Finset (Finset I))
    (q : Finset I → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ p : Profile I s a, ∀ X : Finset I, X ∈ K → 2 ≤ X.card → X.card ≤ s →
    (lowerDomain (relation P p) X).Nonempty →
    RegularOn (relation P p X) (lowerDomain (relation P p) X)
      (FacePartition.FaceTest (q X) (⟨X, rfl⟩ : Face X.card I))
      ((a X.card : ℝ)⁻¹) (δ X.card)

/-- Full hierarchy regularity supplies regularity on any family of faces. -/
theorem RegularCells.onFaces {P : Labeling V s a} {q : Finset I → ℕ}
    {δ : ℕ → ℝ} (h : RegularCells P q δ) (K : Finset (Finset I)) :
    RegularCellsOn P K q δ := by
  intro p X _ hX hXs hΩ
  exact (regularCells_iff_faceTest P q δ).mp h p X hX hXs hΩ

/-- Selected-face regularity passes to a prefix when discarded alphabets
are nonempty. This is independent of any labels outside the selected family. -/
theorem RegularCellsOn.truncate {P : Labeling V s a} {K : Finset (Finset I)}
    {q : Finset I → ℕ} {δ : ℕ → ℝ} (hP : RegularCellsOn P K q δ) (hrs : r ≤ s)
    (ha : ∀ j ∈ Finset.Ioc r s, 0 < a j) :
    RegularCellsOn (P.truncate hrs) K q δ := by
  intro p X hXK hX hXr hΩ
  obtain ⟨p', rfl⟩ := truncateProfile_surjective hrs ha p
  rw [lowerDomain_truncate P p' hrs X (by omega)] at hΩ
  rw [relation_truncate P p' hrs X hXr, lowerDomain_truncate P p' hrs X (by omega)]
  exact hP p' X hXK hX (hXr.trans hrs) hΩ

/-- All top-label fibres on a selected face are regular on the actual
truncated-profile boundary, including colours not realized elsewhere. -/
theorem RegularCellsOn.topLabel {P : Labeling V (r + 1) a}
    {K : Finset (Finset I)} {q : Finset I → ℕ} {δ : ℕ → ℝ}
    (hP : RegularCellsOn P K q δ) (hr : 1 ≤ r) (ha : 0 < a (r + 1))
    (e : Face (r + 1) I) (he : e.val ∈ K) (p : Profile I r a)
    (j : Fin (a (r + 1)))
    (hΩ : (relation (P.truncate (Nat.le_succ r)) p e.val).Nonempty) :
    RegularOn ((relation (P.truncate (Nat.le_succ r)) p e.val).filter
      (fun x => P.topLabel e x = j))
      (relation (P.truncate (Nat.le_succ r)) p e.val)
      (FacePartition.FaceTest (q e.val) e) ((a (r + 1) : ℝ)⁻¹) (δ (r + 1)) := by
  obtain ⟨p', rfl⟩ := truncateProfile_surjective (Nat.le_succ r)
    (by intro t ht; have ht' := Finset.mem_Ioc.mp ht; have : t = r + 1 := by omega
        simpa only [this] using ha) p
  have hb : lowerDomain (relation P p') e.val =
      relation (P.truncate (Nat.le_succ r)) (truncateProfile p' (Nat.le_succ r)) e.val := by
    rw [← lowerDomain_truncate P p' (Nat.le_succ r) e.val e.property.le,
      lowerDomain_eq_relation_of_rank_lt _ _ _ (by rw [e.property]; omega)]
  let c : Fin (a (topFace e).val.card) := Fin.cast (congrArg a e.property.symm) j
  have hΩ' : (lowerDomain (relation P (Function.update p' (topFace e) c)) e.val).Nonempty := by
    rw [lowerDomain_update, hb]
    exact hΩ
  have h := hP (Function.update p' (topFace e) c) e.val he
    (by rw [e.property]; omega) e.property.le hΩ'
  rw [relation_update_eq_filter, lowerDomain_update, hb] at h
  have hf : ((relation (P.truncate (Nat.le_succ r))
      (truncateProfile p' (Nat.le_succ r)) e.val).filter
      (fun x => P.label (topFace e) x = c)) =
      ((relation (P.truncate (Nat.le_succ r))
        (truncateProfile p' (Nat.le_succ r)) e.val).filter
        (fun x => P.topLabel e x = j)) := by
    ext x
    simp only [Finset.mem_filter]
    apply and_congr_right
    intro _
    rw [Fin.ext_iff, Fin.ext_iff]
    rfl
  rw [hf] at h
  intro B hB hBΩ hlarge
  have hB' := (faceTest_mk_iff_of_card_eq e.val e.property B).mpr hB
  have hlarge' : δ e.val.card *
      ((relation (P.truncate (Nat.le_succ r))
        (truncateProfile p' (Nat.le_succ r)) e.val).card : ℝ) ≤ B.card := by
    simpa only [e.property] using hlarge
  simpa only [e.property] using h B hB' hBΩ hlarge'

end SingletonTransfer.Regularity.ComplexPartition
