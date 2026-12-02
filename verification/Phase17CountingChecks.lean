module

public import SingletonTransfer.Regularity.EquitableProfileCounts
public import SingletonTransfer.Regularity.FiberFaceTests

/-!
End-to-end kernel checks for conditional-boundary counting and actual
balanced profile volumes. The first model has a genuine pair layer with
positive error. The second has unary density one half, pair density one,
and exact discrepancies supplied only on realized lower boundaries.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase17CountingChecks

attribute [local instance] Classical.propDecidable
local instance : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)

def fullLabels : Labeling (fun _ : Fin 2 => Fin 2) 2 (fun _ => 1) where
  label _ _ := 0

def fullProfile : Profile (Fin 2) 2 (fun _ => 1) := fun _ => 0

theorem full_relation (p : Profile (Fin 2) 2 (fun _ => 1)) (X : Finset (Fin 2)) :
    relation fullLabels p X = Finset.univ := by
  ext x
  simp only [mem_relation, Finset.mem_univ, iff_true]
  intro Y hYX
  exact Subsingleton.elim _ _

theorem full_lower (p : Profile (Fin 2) 2 (fun _ => 1)) (X : Finset (Fin 2)) :
    lowerDomain (relation fullLabels p) X = Finset.univ := by
  ext x
  simp only [mem_lowerDomain, Finset.mem_univ, iff_true]
  intro Y hYX _ _
  rw [full_relation]
  exact Finset.mem_univ _

/-- The positive threshold forces a nonempty test, whose actual density is one. -/
theorem full_regularCells : RegularCells fullLabels (fun _ => 1) (fun _ => 1 / 4) := by
  intro p X _ _ _
  rw [full_relation, full_lower]
  intro B _ _ hlarge
  have hN : (0 : ℝ) < Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 2) X) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0 : ℝ) < B.card := by
    simp only [Finset.card_univ] at hlarge
    linarith
  norm_num [relativeDensity, ne_of_gt hB]

theorem full_profile_card : Fintype.card (Profile (Fin 2) 2 (fun _ => 1)) = 1 := by
  rw [card_profile_from_two (Fin 2) 2 (fun _ => 1) rfl]
  simp

theorem full_budget :
    (∑ j ∈ Finset.Icc 2 2, ((Fintype.card (Fin 2)).choose j : ℝ) * (1 / 4)) ≤
      (1 / 2 : ℝ) / Fintype.card (Profile (Fin 2) 2 (fun _ => 1)) := by
  rw [full_profile_card]
  norm_num

-- 1. Actual pair-layer regularity gives the advertised balanced-volume bounds.
example : (2 : ℝ) ≤ (fiber fullLabels fullProfile).card ∧
    ((fiber fullLabels fullProfile).card : ℝ) ≤ 6 := by
  have h := card_fiber_relative_bounds_of_regularCells
    fullLabels (fun _ => 1) (fun _ => 1 / 4) rfl
    (by intro j hj; norm_num) (by intro X hX hXs; norm_num)
    (by intro j hj; norm_num) full_regularCells (by norm_num : (1 / 2 : ℝ) < 1)
    full_budget fullProfile
  rw [full_profile_card] at h
  norm_num at h
  exact_mod_cast h

-- 2. The same regularity theorem proves that the actual profile map is onto.
example : Function.Surjective (ofAssignment fullLabels) := by
  exact ofAssignment_surjective_of_regularCells
    fullLabels (fun _ => 1) (fun _ => 1 / 4) rfl
    (by intro j hj; norm_num) (by intro X hX hXs; norm_num)
    (by intro j hj; norm_num) full_regularCells (by norm_num : (1 / 2 : ℝ) < 1)
    full_budget

def sparseRelation (X : Finset (Fin 2)) :
    Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X) := {fun _ => 0}

def sparseDensity (X : Finset (Fin 2)) : ℝ := if X.card = 1 then 1 / 2 else 1

theorem unary_test_empty_or_univ {X : Finset (Fin 2)} (hX : X.card = 1)
    (B : Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X))
    (hB : FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card (Fin 2)) B) :
    B = ∅ ∨ B = Finset.univ := by
  obtain ⟨S, hS⟩ := (FacePartition.faceTest_one_iff_cliqueDomain
    (by omega) (⟨X, rfl⟩ : Face X.card (Fin 2)) B).mp hB
  by_cases hb : B.Nonempty
  · right
    apply Finset.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨x₀, hx₀⟩ := hb
    rw [← hS] at hx₀ ⊢
    apply (LocalVertices.mem_cliqueDomain S X x).mpr
    intro Z hZ
    have he : LocalVertices.restrict hZ x = LocalVertices.restrict hZ x₀ := by
      funext i
      have hz : Z.val = ∅ := Finset.card_eq_zero.mp (by rw [Z.property, hX])
      exact False.elim ((Finset.nonempty_iff_ne_empty.mp ⟨i.val, i.property⟩) hz)
    rw [he]
    exact (LocalVertices.mem_cliqueDomain S X x₀).mp hx₀ Z hZ
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hb)

theorem sparse_zero_mem_lower (X : Finset (Fin 2)) :
    (fun _ => (0 : Fin 2)) ∈ lowerDomain sparseRelation X := by
  apply (mem_lowerDomain sparseRelation X _).mpr
  intro Y hYX _ _
  simp only [sparseRelation, Finset.mem_singleton]
  rfl

theorem sparse_pair_lower (X : Finset (Fin 2)) (hX : X.card = 2) :
    lowerDomain sparseRelation X = sparseRelation X := by
  ext x
  constructor
  · intro hx
    apply Finset.mem_singleton.mpr
    funext i
    have hsub : ({i.val} : Finset (Fin 2)) ⊆ X := by
      intro j hj
      exact (Finset.mem_singleton.mp hj) ▸ i.property
    have hi := (mem_lowerDomain sparseRelation X x).mp hx {i.val} hsub
      (by simp) (by simp [hX])
    exact congrFun (Finset.mem_singleton.mp hi) ⟨i.val, by simp⟩
  · intro hx
    have he := Finset.mem_singleton.mp hx
    subst x
    exact sparse_zero_mem_lower X

/-- Only a realized lower domain is promised local discrepancy. -/
theorem sparse_conditional (X : Finset (Fin 2)) (hX : X ∈ completeFaces 2)
    (_hΩ : (lowerDomain sparseRelation X).Nonempty) :
    DiscrepancyOn (sparseRelation X) (lowerDomain sparseRelation X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card (Fin 2))) (sparseDensity X) 0 := by
  have hsize := (mem_completeFaces 2 X).mp hX
  intro B hB hBΩ
  by_cases hcard : X.card = 1
  · rcases unary_test_empty_or_univ hcard B hB with rfl | rfl
    · simp [discrepancy]
    · have hc : Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 2) X) = 2 := by
        simp [LocalVertices, hcard]
      simp only [discrepancy, Finset.inter_univ, sparseRelation, Finset.card_singleton,
        Finset.card_univ, hc, sparseDensity, hcard, ite_true]
      norm_num
  · have htwo : X.card = 2 := by omega
    have hsub : B ⊆ sparseRelation X := by rwa [sparse_pair_lower X htwo] at hBΩ
    have hi : sparseRelation X ∩ B = B := Finset.inter_eq_right.mpr hsub
    simp only [discrepancy, hi, sparseDensity, hcard, ite_false,
      one_mul, sub_self, abs_zero, zero_mul]
    exact le_rfl

theorem sparse_densities (X : Finset (Fin 2)) (_hX : X ∈ completeFaces 2) :
    sparseDensity X ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : X.card = 1 <;> norm_num [sparseDensity, h]

theorem sparse_product : (∏ X ∈ completeFaces (I := Fin 2) 2, sparseDensity X) =
    (1 / 4 : ℝ) := by
  change (∏ X ∈ completeFaces (I := Fin 2) 2,
    (fun j : ℕ => if j = 1 then (1 / 2 : ℝ) else 1) X.card) = 1 / 4
  rw [prod_completeFaces_by_card (I := Fin 2) 2
    (fun j : ℕ => if j = 1 then (1 / 2 : ℝ) else 1)]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc]
  norm_num

-- 3. Conditional discrepancies bootstrap all boundaries and give actual count one.
example : (∀ X ∈ completeFaces (I := Fin 2) 2, (lowerDomain sparseRelation X).Nonempty) ∧
    (LocalVertices.globalDomain sparseRelation (completeFaces 2)).card = 1 := by
  have hgap : (∑ _X ∈ completeFaces (I := Fin 2) 2, (0 : ℝ)) <
      ∏ X ∈ completeFaces (I := Fin 2) 2, sparseDensity X := by
    rw [sparse_product]
    norm_num
  refine ⟨lowerDomains_nonempty_of_conditional_discrepancy sparseRelation (completeFaces 2)
    sparseDensity (fun _ => 0) (completeFaces_positive 2) (completeFaces_downClosed 2)
    sparse_densities (by intro X hX; exact le_rfl) sparse_conditional hgap, ?_⟩
  have h := card_globalDomain_approx_product_of_conditional_discrepancy sparseRelation
    (completeFaces 2) sparseDensity (fun _ => 0) (completeFaces_positive 2)
    (completeFaces_downClosed 2) sparse_densities (by intro X hX; exact le_rfl)
    sparse_conditional hgap
  rw [sparse_product] at h
  norm_num only [Finset.sum_const_zero, zero_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat] at h
  have he : ((LocalVertices.globalDomain sparseRelation (completeFaces 2)).card : ℝ) = 1 := by
    have hh := abs_le.mp h
    linarith
  exact_mod_cast he

def emptyPairAlphabet (j : ℕ) : ℕ := if j = 1 then 1 else 0

-- 4. An empty pair alphabet has no profile and cannot label nonempty actual clusters.
example : Fintype.card (Profile (Fin 2) 2 emptyPairAlphabet) = 0 ∧
    ¬ Nonempty (Labeling (fun _ : Fin 2 => Fin 2) 2 emptyPairAlphabet) := by
  constructor
  · rw [card_profile_from_two (Fin 2) 2 emptyPairAlphabet (by simp [emptyPairAlphabet])]
    norm_num [emptyPairAlphabet]
  · rintro ⟨P⟩
    let X : ↥(completeFaces (I := Fin 2) 2) := ⟨Finset.univ, by simp⟩
    have h := (P.label X (fun _ => 0)).isLt
    norm_num [emptyPairAlphabet, X] at h

end Phase17CountingChecks
