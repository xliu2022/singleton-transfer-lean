module

public import SingletonTransfer.Density.Test
public import Mathlib.Data.Finset.Max

/-! Exact removal of nonmaximal and empty-coordinate tests. -/

@[expose] public section

namespace SingletonTransfer

namespace TestSystem

variable {k : ℕ}

def maximal (S : TestSystem k) : TestSystem k :=
  S.filter fun U => ∀ W ∈ S, U ⊆ W → W = U

theorem maximal_subset (S : TestSystem k) : maximal S ⊆ S := Finset.filter_subset _ _

theorem exists_maximal_superset (S : TestSystem k) {U : Finset (Fin k)} (hU : U ∈ S) :
    ∃ W ∈ maximal S, U ⊆ W := by
  obtain ⟨W,hW,hmax⟩ := (S.filter fun W => U ⊆ W).exists_max_image Finset.card
    ⟨U,Finset.mem_filter.mpr ⟨hU,Finset.Subset.refl _⟩⟩
  obtain ⟨hWS,hUW⟩ := Finset.mem_filter.mp hW
  refine ⟨W,Finset.mem_filter.mpr ⟨hWS,?_⟩,hUW⟩
  intro Z hZ hWZ
  exact (Finset.eq_of_subset_of_card_le hWZ
    (hmax Z (Finset.mem_filter.mpr ⟨hZ,hUW.trans hWZ⟩))).symm

end TestSystem

namespace KGraph

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem testDense_iff_maximal (G : KGraph k V) (S : TestSystem k) (d η : ℝ) :
    G.TestDense S d η ↔ G.TestDense S.maximal d η :=
  testDense_iff_of_same_support G (fun _ hU => S.exists_maximal_superset hU)
    (fun U hU => ⟨U,S.maximal_subset hU,Finset.Subset.refl _⟩) d η

theorem testDense_iff_erase_nonmaximal (G : KGraph k V) (S : TestSystem k)
    {U W : Finset (Fin k)} (hW : W ∈ S) (hUW : U ⊂ W) (d η : ℝ) :
    G.TestDense S d η ↔ G.TestDense (S.erase U) d η := by
  apply testDense_iff_of_same_support G
  · intro A hA
    by_cases hAU : A = U
    · subst A
      refine ⟨W,Finset.mem_erase.mpr ⟨?_,hW⟩,hUW.subset⟩
      exact fun h => hUW.ne h.symm
    · exact ⟨A,Finset.mem_erase.mpr ⟨hAU,hA⟩,Finset.Subset.refl _⟩
  · intro A hA
    exact ⟨A,(Finset.mem_erase.mp hA).2,Finset.Subset.refl _⟩

theorem testDense_iff_erase_empty (G : KGraph k V) (S : TestSystem k)
    (d η : ℝ) (hη : 0 ≤ η) :
    G.TestDense S d η ↔ G.TestDense (S.erase ∅) d η := by
  classical
  constructor
  · exact fun h => h.of_subset (Finset.erase_subset _ _)
  · intro h Q
    let Q' : TestSystem.Relations (S.erase ∅) V :=
      fun U => Q ⟨U.val,(Finset.mem_erase.mp U.property).2⟩
    by_cases hempty : ∀ U : S, U.val = ∅ → ∀ x : U.val → V, x ∈ Q U
    · have hdom : TestSystem.domain S Q = TestSystem.domain (S.erase ∅) Q' := by
        ext x
        simp only [TestSystem.mem_domain]
        constructor
        · intro hx U
          exact hx ⟨U.val,(Finset.mem_erase.mp U.property).2⟩
        · intro hx U
          by_cases hU : U.val = ∅
          · exact hempty U hU _
          · exact hx ⟨U.val,Finset.mem_erase.mpr ⟨hU,U.property⟩⟩
      have hh := h Q'
      simpa only [TestSystem.edgeCount,← hdom] using hh
    · push Not at hempty
      obtain ⟨U,hU,y,hy⟩ := hempty
      have hdom : TestSystem.domain S Q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        apply hy
        have he : (fun i : U.val => x i.val) = y := by
          funext i
          exact (Finset.notMem_empty i.val (hU ▸ i.property)).elim
        exact he ▸ (TestSystem.mem_domain.mp hx U)
      simp only [TestSystem.edgeCount,hdom,Finset.card_empty,Nat.cast_zero,mul_zero,
        Finset.filter_empty,zero_sub]
      exact neg_nonpos.mpr (mul_nonneg hη (pow_nonneg (Nat.cast_nonneg _) _))

end KGraph

namespace TestDensity

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

theorem density_eq_of_testDense_iff (F : ∀ i, KGraph k (C i)) (S T : TestSystem k)
    (hST : ∀ n (G : KGraph k (Fin n)) d η, 0 < η →
      (G.TestDense S d η ↔ G.TestDense T d η)) : density F S = density F T := by
  have hreal (d : ℝ) : realizable F S d ↔ realizable F T d := by
    constructor
    · intro h η hη N
      obtain ⟨n,hn,G,hfree,hG⟩ := h η hη N
      exact ⟨n,hn,G,hfree,(hST n G d η hη).mp hG⟩
    · intro h η hη N
      obtain ⟨n,hn,G,hfree,hG⟩ := h η hη N
      exact ⟨n,hn,G,hfree,(hST n G d η hη).mpr hG⟩
  unfold density
  congr 1
  ext d
  exact and_congr_right fun _ => and_congr_right fun _ => hreal d

theorem density_eq_maximal (F : ∀ i, KGraph k (C i)) (S : TestSystem k) :
    density F S = density F S.maximal :=
  density_eq_of_testDense_iff F S S.maximal (fun _ G d η _ => G.testDense_iff_maximal S d η)

theorem density_eq_erase_nonmaximal (F : ∀ i, KGraph k (C i)) (S : TestSystem k)
    {U W : Finset (Fin k)} (hW : W ∈ S) (hUW : U ⊂ W) :
    density F S = density F (S.erase U) :=
  density_eq_of_testDense_iff F S (S.erase U)
    (fun _ G d η _ => G.testDense_iff_erase_nonmaximal S hW hUW d η)

theorem density_eq_erase_empty (F : ∀ i, KGraph k (C i)) (S : TestSystem k) :
    density F S = density F (S.erase ∅) :=
  density_eq_of_testDense_iff F S (S.erase ∅)
    (fun _ G d η hη => G.testDense_iff_erase_empty S d η hη.le)

end TestDensity
end SingletonTransfer
