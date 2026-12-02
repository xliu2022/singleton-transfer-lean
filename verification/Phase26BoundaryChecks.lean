module

public import SingletonTransfer.Regularity.DecodedBoundaryEdits

/-!
Zero decoding errors do not permit volume-free passage from an old boundary
to a fine boundary. In this actual three-class example each class has four
vertices. The old boundary has 64 assignments, the fine boundary has two,
and the host contains one of those two. The host is regular on the old
boundary with error 1/4 even for all tests. It is not regular on the fine
boundary at its own actual density 1/2 and the same error; a legitimate
one-face-test witnesses failure. Thus recentering the density does not
remove the missing fine-volume condition.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase26BoundaryChecks

open ComplexPartition PartiteComplex

attribute [local instance] Classical.propDecidable
local instance : DecidableEq (Fin 3) := Classical.decEq _
local instance : DecidableEq (Fin 4) := Classical.decEq _

private abbrev Classes := fun _ : Fin 3 => Fin 4
private def top : Finset (Fin 3) := Finset.univ
private abbrev Assignment := LocalVertices Classes top
private abbrev oldAlphabet (_ : ℕ) := 1
private def newAlphabet (j : ℕ) := if j = 2 then 2 else 1

private def old : Labeling Classes 2 oldAlphabet where
  label _ _ := 0

private def zeroProfile : Profile (Fin 3) 2 newAlphabet :=
  fun Y => ⟨0, by dsimp [newAlphabet]; split <;> norm_num⟩

private def localDecoder (Y : ↥(completeFaces (I := Fin 3) 2))
    (_ : Profile Y.val 2 newAlphabet) : Fin (oldAlphabet Y.val.card) := 0

/-- A new pair is zero-coloured exactly when both vertices lie in their
prescribed coordinate sets. Unary labels remain unique. -/
private def binaryHierarchy (A : Fin 3 → Finset (Fin 4)) :
    Labeling Classes 2 newAlphabet where
  label Y x := if h : Y.val.card = 2 then
    ⟨if ∀ i, x i ∈ A i.val then 0 else 1, by
      dsimp [newAlphabet]
      rw [ite_eq_left h]
      split <;> norm_num⟩
    else ⟨0, by simp [newAlphabet, h]⟩

private theorem binary_label_zero_of_allowed (A : Fin 3 → Finset (Fin 4))
    (Y : ↥(completeFaces (I := Fin 3) 2)) (x : LocalVertices Classes Y.val)
    (hx : ∀ i, x i ∈ A i.val) :
    (binaryHierarchy A).label Y x = zeroProfile Y := by
  apply Fin.ext
  by_cases hY : Y.val.card = 2
  · simp [binaryHierarchy, hY, zeroProfile]
    intro i hi
    exact hx ⟨i, hi⟩
  · simp [binaryHierarchy, hY, zeroProfile]

private theorem allowed_of_binary_label_zero (A : Fin 3 → Finset (Fin 4))
    (Y : ↥(completeFaces (I := Fin 3) 2)) (hY : Y.val.card = 2)
    (x : LocalVertices Classes Y.val)
    (hx : (binaryHierarchy A).label Y x = zeroProfile Y) :
    ∀ i, x i ∈ A i.val := by
  by_contra hnot
  have hv := congrArg Fin.val hx
  simp only [binaryHierarchy, hY, ↓reduceDIte, hnot, ↓reduceIte, zeroProfile] at hv
  norm_num at hv

/-- The actual lower boundary is exactly the prescribed coordinate box. -/
private theorem mem_binary_boundary_iff (A : Fin 3 → Finset (Fin 4)) (x : Assignment) :
    x ∈ lowerDomain (relation (binaryHierarchy A) zeroProfile) top ↔
      ∀ i, x i ∈ A i.val := by
  constructor
  · intro hx i
    obtain ⟨j, hj⟩ := exists_ne i.val
    let Y : ↥(completeFaces (I := Fin 3) 2) := ⟨{i.val, j}, by
      rw [mem_completeFaces]
      have hcard : ({i.val, j} : Finset (Fin 3)).card = 2 := by simp [Ne.symm hj]
      omega⟩
    have hY : Y.val.card = 2 := by simp [Y, Ne.symm hj]
    have hsub : Y.val ⊆ top := by intro k _; simp [top]
    have hlabel := (mem_lowerDomain_relation_iff _ _ _ x).mp hx Y hsub (by
      simp only [hY, top, Finset.card_univ, Fintype.card_fin]
      omega)
    have hall := allowed_of_binary_label_zero A Y hY (LocalVertices.restrict hsub x) hlabel
    have hi : i.val ∈ Y.val := by simp [Y]
    exact hall ⟨i.val, hi⟩
  · intro hx
    apply (mem_lowerDomain_relation_iff _ _ _ x).mpr
    intro Y hY _
    apply binary_label_zero_of_allowed
    intro i
    exact hx ⟨i.val, hY i.property⟩

private def allowed (i : Fin 3) : Finset (Fin 4) :=
  if i = 2 then {0, 1} else {0}

private def fine := binaryHierarchy allowed
private def fineBoundary := lowerDomain (relation fine zeroProfile) top
private def oldProfile := decodeProfile localDecoder zeroProfile
private def oldBoundary := lowerDomain (relation old oldProfile) top
private def zeroAssignment : Assignment := fun _ => 0
private def oneAssignment : Assignment := fun i => if i.val = 2 then 1 else 0
private def host : Finset Assignment := {zeroAssignment}

private theorem zero_ne_one : zeroAssignment ≠ oneAssignment := by
  intro h
  have hv := congrArg Fin.val (congrFun h (⟨2, by simp [top]⟩ : top))
  norm_num [zeroAssignment, oneAssignment] at hv

private theorem fineBoundary_eq : fineBoundary = {zeroAssignment, oneAssignment} := by
  ext x
  rw [Finset.mem_insert, Finset.mem_singleton]
  change x ∈ lowerDomain (relation (binaryHierarchy allowed) zeroProfile) top ↔ _
  rw [mem_binary_boundary_iff]
  constructor
  · intro hx
    let i2 : top := ⟨2, by simp [top]⟩
    have hx2 : x i2 = 0 ∨ x i2 = 1 := by simpa [allowed, i2] using hx i2
    rcases hx2 with hzero | hone
    · left
      funext i
      change x i = 0
      by_cases hi : i.val = 2
      · have he : i = i2 := Subtype.ext hi
        rw [he]
        exact hzero
      · simpa [allowed, hi] using hx i
    · right
      funext i
      change x i = if i.val = 2 then 1 else 0
      by_cases hi : i.val = 2
      · have he : i = i2 := Subtype.ext hi
        simp only [hi, ↓reduceIte]
        rw [he]
        exact hone
      · simpa [allowed, hi] using hx i
  · rintro (rfl | rfl) i
    · by_cases hi : i.val = 2 <;> simp [zeroAssignment, allowed, hi]
    · by_cases hi : i.val = 2 <;> simp [oneAssignment, allowed, hi]

private theorem oldBoundary_eq : oldBoundary = Finset.univ := by
  ext x
  simp only [Finset.mem_univ, iff_true]
  apply (mem_lowerDomain_relation_iff _ _ _ x).mpr
  intro Y _ _
  exact Subsingleton.elim _ _

private theorem oldBoundary_card : oldBoundary.card = 64 := by
  rw [oldBoundary_eq, Finset.card_univ]
  let e : Assignment ≃ (Fin 3 → Fin 4) :=
    { toFun := fun x i => x ⟨i, by simp [top]⟩
      invFun := fun x i => x i.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (by simp)

private theorem fineBoundary_card : fineBoundary.card = 2 := by
  rw [fineBoundary_eq]
  simp [zero_ne_one]

private theorem zeroHierarchy_boundary_eq_host :
    lowerDomain (relation (binaryHierarchy (fun _ => {0})) zeroProfile) top = host := by
  ext x
  rw [mem_binary_boundary_iff]
  change (∀ i, x i ∈ ({0} : Finset (Fin 4))) ↔ x ∈ ({zeroAssignment} : Finset Assignment)
  simp only [Finset.mem_singleton]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem host_is_faceTest :
    FacePartition.FaceTest 1 (⟨top, rfl⟩ : Face top.card (Fin 3)) host := by
  rw [← zeroHierarchy_boundary_eq_host]
  exact lowerDomain_isFaceTest _ _ _ (by simp [top]) (by norm_num)

private theorem host_sub_fine : host ⊆ fineBoundary := by
  rw [fineBoundary_eq]
  intro x hx
  have hx' : x = zeroAssignment := Finset.mem_singleton.mp hx
  simp [hx']

/-- Even arbitrary tests, not just face tests, satisfy the old regularity. -/
private theorem old_regular_all_tests :
    RegularOn host oldBoundary (fun _ => True) (1 / 64) (1 / 4) := by
  intro B _ _ hlarge
  have hB : (16 : ℝ) ≤ B.card := by
    norm_num [oldBoundary_card] at hlarge
    exact_mod_cast hlarge
  have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by norm_num) hB
  have hcount : ((host ∩ B).card : ℝ) ≤ 1 := by
    have hc := Finset.card_le_card (Finset.inter_subset_left : host ∩ B ⊆ host)
    simpa [host] using (show ((host ∩ B).card : ℝ) ≤ host.card from by exact_mod_cast hc)
  have hdensity : relativeDensity host B ≤ 1 / 16 := by
    apply (div_le_iff₀ hBpos).mpr
    exact hcount.trans (by nlinarith)
  have hnonneg := relativeDensity_nonneg host B
  apply abs_le.mpr
  constructor <;> linarith

private theorem fine_density : relativeDensity host fineBoundary = 1 / 2 := by
  rw [relativeDensity, Finset.inter_eq_left.mpr host_sub_fine, fineBoundary_card]
  norm_num [host]

/-- The legal one-point test fails regularity even after recentering at
the fine boundary's own actual density. -/
private theorem fine_not_regular_at_own_density :
    ¬ RegularOn host fineBoundary
      (FacePartition.FaceTest 1 (⟨top, rfl⟩ : Face top.card (Fin 3)))
      (relativeDensity host fineBoundary) (1 / 4) := by
  intro h
  have hbad := h host host_is_faceTest host_sub_fine (by
    rw [fineBoundary_card]
    norm_num [host])
  rw [fine_density] at hbad
  norm_num [relativeDensity, host] at hbad

/-- This checks an actual hierarchy, actual legal face tests, and both actual
densities. Zero decoder errors do not supply any fine/coarse volume comparison
or preserve regularity at the fine density without additional hypotheses. -/
example :
    (∀ Y, (changedLabels (old.label Y)
      (fun x => localDecoder Y (ofAssignment (fine.restrict Y.val) x))).card = 0) ∧
    oldBoundary.card = 64 ∧ fineBoundary.card = 2 ∧
    relativeDensity host oldBoundary = 1 / 64 ∧
    relativeDensity host fineBoundary = 1 / 2 ∧
    RegularOn host oldBoundary
      (FacePartition.FaceTest 1 (⟨top, rfl⟩ : Face top.card (Fin 3)))
      (relativeDensity host oldBoundary) (1 / 4) ∧
    ¬ RegularOn host fineBoundary
      (FacePartition.FaceTest 1 (⟨top, rfl⟩ : Face top.card (Fin 3)))
      (relativeDensity host fineBoundary) (1 / 4) := by
  have holdDensity : relativeDensity host oldBoundary = 1 / 64 := by
    have hsub : host ⊆ oldBoundary := by rw [oldBoundary_eq]; exact Finset.subset_univ _
    rw [relativeDensity, Finset.inter_eq_left.mpr hsub, oldBoundary_card]
    norm_num [host]
  refine ⟨?_, oldBoundary_card, fineBoundary_card, holdDensity, fine_density, ?_,
    fine_not_regular_at_own_density⟩
  · intro Y
    simp [changedLabels, old, localDecoder]
  · rw [holdDensity]
    exact old_regular_all_tests.mono_tests (fun _ _ => trivial)

end SingletonTransfer.Regularity.Phase26BoundaryChecks
