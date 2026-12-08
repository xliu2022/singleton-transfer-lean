module

public import SingletonTransfer.Structure.MultiColorabilityFamily

/-! # Actual density of the finite family for equal-density templates -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.MultiColorability

open KGraph Palette

attribute [local instance] Classical.propDecidable

universe u v
variable {ι : Type u} {m : ℕ}
variable {V : Type v} [Fintype V] [DecidableEq V]

theorem card_le_of_pairCovered (T : ι → KGraph 3 (Fin m))
    (G : KGraph 3 V) (hG : HomFreeFamily (family T) G)
    (hcover : PairCoveredOn G.toPalette Finset.univ) : Fintype.card V ≤ m := by
  by_contra hn
  have hsize : m + 1 ≤ (Finset.univ : Finset V).card := by
    simp only [Finset.card_univ]
    omega
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨U, hSU, hU, hpair⟩ :=
    BoundedColorability.exists_small_pair_extension G hcover S
  have hsmall : Fintype.card U ≤ bound m := by
    simp only [Fintype.card_coe, hS] at hU ⊢
    unfold bound BoundedColorability.bound
    omega
  have hfree : HomFreeFamily (family T) (G.induce U) :=
    fun i => (hG i).precomp (G.induceEmbedding U).toHom
  obtain ⟨i, ⟨f⟩⟩ := exists_hom_of_small T (G.induce U) hsmall hfree
  have h := BoundedColorability.card_le_template_of_covered_set (T i) G S U hSU hpair f
  omega

theorem exists_optimal_support_hom [Nonempty V]
    (T : ι → KGraph 3 (Fin m)) (G : KGraph 3 V)
    (hG : HomFreeFamily (family T) G) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ m ∧
      lagrangian (G.induce S).toPalette = lagrangian G.toPalette ∧
      PairCoveredOn (G.induce S).toPalette Finset.univ ∧
      (∃ i, Nonempty (KGraph.Hom (G.induce S) (T i))) ∧
      ∃ w : S → ℝ, IsProbabilityWeight w ∧ (∀ x, 0 < w x) ∧
        weightedValue (G.induce S).toPalette w = lagrangian (G.induce S).toPalette := by
  obtain ⟨S, hS, w, hw, hpos, hlag, hopt, hcover⟩ :=
    exists_pairCovered_induced_optimum G.toPalette G.toPalette_rainbow
  have he : (G.induce S).toPalette = G.toPalette.induce S := by
    rw [KGraph.induce, KGraph.toPalette_clone]
    rfl
  rw [← he] at hlag hopt hcover
  have hfree : HomFreeFamily (family T) (G.induce S) :=
    fun i => (hG i).precomp (G.induceEmbedding S).toHom
  have hc := card_le_of_pairCovered T (G.induce S) hfree hcover
  have hsmall : Fintype.card S ≤ bound m := hc.trans (by
    unfold bound BoundedColorability.bound
    omega)
  exact ⟨S, hS, by simpa only [Fintype.card_coe] using hc, hlag, hcover,
    exists_hom_of_small T (G.induce S) hsmall hfree, w, hw, hpos, hopt⟩

theorem lagrangian_le_common (T : ι → KGraph 3 (Fin m)) (α : ℝ)
    (hα : 0 ≤ α) (hT : ∀ i, lagrangian (T i).toPalette = α)
    (G : KGraph 3 V) (hG : HomFreeFamily (family T) G) :
    lagrangian G.toPalette ≤ α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty V := hV
    rw [lagrangian_of_isEmpty]
    exact hα
  · have : Nonempty V := hV
    obtain ⟨S, _, _, heq, _, ⟨i, ⟨f⟩⟩, _⟩ := exists_optimal_support_hom T G hG
    rw [← heq, ← hT i]
    exact f.toPalette.lagrangian_le

theorem density_family [Nonempty ι] (T : ι → KGraph 3 (Fin m))
    (hm : 0 < m) (α : ℝ) (hT : ∀ i, lagrangian (T i).toPalette = α) :
    OrdinaryDensity.density (family T) = α := by
  let i₀ : ι := Classical.arbitrary ι
  have hα : 0 ≤ α := (hT i₀) ▸ lagrangian_nonneg (T i₀).toPalette
  apply le_antisymm
  · rw [density_eq_sSup_homFreeLagrangians (family T) (family_edges_nonempty T hm)]
    apply csSup_le
      (show (homFreeLagrangians (family T)).Nonempty from
        ⟨lagrangian (T i₀).toPalette, m, T i₀, template_homFree T i₀, rfl⟩)
    rintro a ⟨n, G, hG, rfl⟩
    exact lagrangian_le_common T α hα hT G hG
  · rw [← hT i₀]
    exact OrdinaryDensity.lagrangian_le_density_of_homFree
      (family_edges_nonempty T hm) (T i₀) (template_homFree T i₀)

end SingletonTransfer.Structure.MultiColorability
