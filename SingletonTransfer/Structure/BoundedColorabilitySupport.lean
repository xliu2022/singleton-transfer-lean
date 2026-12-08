module

public import SingletonTransfer.Structure.BoundedColorabilityFamily

/-!
# Small pair-covered optimal supports are template-colorable

Choose one completion for each unordered pair in a selected set.  The union
has at most `s + choose s 2` vertices and retains every selected pair in an
edge.  A template coloring of this genuinely small graph must be injective
on the selected vertices.  This bounds the order of the pair-covered optimum
constructed by the finite mass-merging theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.BoundedColorability

open KGraph Palette
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem exists_pair_completion (G : KGraph 3 V)
    (hcover : PairCoveredOn G.toPalette Finset.univ)
    (p : Finset V) (hp : p.card = 2) : ∃ z : V, insert z p ∈ G.edges := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hp
  obtain ⟨t, ht, _, ⟨i, hi⟩, ⟨j, hj⟩⟩ :=
    hcover x (Finset.mem_univ _) y (Finset.mem_univ _) hxy
  let e := tupleEdge t
  have he : e ∈ G.edges := mem_toPalette.mp ht
  have hpair : ({x, y} : Finset V) ⊆ e := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨mem_tupleEdge.mpr ⟨i, hi⟩, mem_tupleEdge.mpr ⟨j, hj⟩⟩
  have hcard : (e \ {x, y}).card = 1 := by
    have h := Finset.card_sdiff_add_card_eq_card hpair
    rw [Finset.card_pair hxy, G.uniform _ he] at h
    omega
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard
  have heq : e = insert z {x, y} := by
    calc
      e = (e \ {x, y}) ∪ {x, y} := (Finset.sdiff_union_of_subset hpair).symm
      _ = insert z {x, y} := by rw [hz]; ext v; simp; tauto
  exact ⟨z, heq ▸ he⟩

/-- A concrete small induced vertex set retains an edge through each selected pair. -/
theorem exists_small_pair_extension (G : KGraph 3 V)
    (hcover : PairCoveredOn G.toPalette Finset.univ) (S : Finset V) :
    ∃ U : Finset V, S ⊆ U ∧ U.card ≤ S.card + S.card.choose 2 ∧
      ∀ p ∈ S.powersetCard 2, ∃ e ∈ G.edges, p ⊆ e ∧ e ⊆ U := by
  let P := S.powersetCard 2
  choose c hc using fun p : P =>
    exists_pair_completion G hcover p.val (Finset.mem_powersetCard.mp p.property).2
  let U := S ∪ Finset.univ.image c
  refine ⟨U, Finset.subset_union_left, ?_, ?_⟩
  · calc
      U.card ≤ S.card + (Finset.univ.image c).card := Finset.card_union_le _ _
      _ ≤ S.card + (Finset.univ : Finset P).card :=
        Nat.add_le_add_left (Finset.card_image_le) _
      _ = S.card + S.card.choose 2 := by simp [P]
  · intro p hp
    let q : P := ⟨p, hp⟩
    refine ⟨insert (c q) p, hc q, Finset.subset_insert _ _, ?_⟩
    apply Finset.insert_subset_iff.mpr
    constructor
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)
    · exact (Finset.mem_powersetCard.mp hp).1.trans Finset.subset_union_left

omit [Fintype V] in
theorem card_le_template_of_covered_set {m : ℕ} (T : KGraph 3 (Fin m))
    (G : KGraph 3 V) (S U : Finset V) (hSU : S ⊆ U)
    (hcover : ∀ p ∈ S.powersetCard 2, ∃ e ∈ G.edges, p ⊆ e ∧ e ⊆ U)
    (f : KGraph.Hom (G.induce U) T) : S.card ≤ m := by
  let g : S → Fin m := fun x => f ⟨x.val, hSU x.property⟩
  have hginj : Function.Injective g := by
    intro x y hxy
    by_contra hne
    have hv : x.val ≠ y.val := fun h => hne (Subtype.ext h)
    have hp : ({x.val, y.val} : Finset V) ∈ S.powersetCard 2 :=
      Finset.mem_powersetCard.mpr
        ⟨by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff];
            exact ⟨x.property, y.property⟩,
          Finset.card_pair hv⟩
    obtain ⟨e, he, hpe, heU⟩ := hcover _ hp
    let e' : Finset U := e.subtype (· ∈ U)
    have himage : e'.image Subtype.val = e := by
      ext v
      simp only [Finset.mem_image, e', Finset.mem_subtype]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hv
        exact ⟨⟨v, heU hv⟩, hv, rfl⟩
    have he' : e' ∈ (G.induce U).edges := by
      rw [mem_edges_induce, himage]
      exact he
    have hx : (⟨x.val, hSU x.property⟩ : U) ∈ e' :=
      Finset.mem_subtype.mpr (hpe (by simp))
    have hy : (⟨y.val, hSU y.property⟩ : U) ∈ e' :=
      Finset.mem_subtype.mpr (hpe (by simp))
    have heq := f.injective_on_edge he' hx hy hxy
    exact hv (congrArg (fun z : U => (z : V)) heq)
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_le_of_injective g hginj

/-- A hom-free pair-covered graph cannot have more colors than the template. -/
theorem card_le_template_of_pairCovered {m : ℕ} (T : KGraph 3 (Fin m))
    (G : KGraph 3 V) (hG : HomFreeFamily (family T) G)
    (hcover : PairCoveredOn G.toPalette Finset.univ) : Fintype.card V ≤ m := by
  by_contra hn
  have hsize : m + 1 ≤ (Finset.univ : Finset V).card := by
    simp only [Finset.card_univ]
    omega
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq hsize
  obtain ⟨U, hSU, hU, hpair⟩ := exists_small_pair_extension G hcover S
  have hsmall : Fintype.card U ≤ bound m := by
    simpa only [Fintype.card_coe, hS, bound] using hU
  have hfree : HomFreeFamily (family T) (G.induce U) :=
    fun i => (hG i).precomp (G.induceEmbedding U).toHom
  obtain ⟨f⟩ := nonempty_hom_of_small T (G.induce U) hsmall hfree
  have h := card_le_template_of_covered_set T G S U hSU hpair f
  omega

/-- The actual minimum-support optimum is small and has a template coloring. -/
theorem exists_optimal_support_hom [Nonempty V] {m : ℕ}
    (T : KGraph 3 (Fin m)) (G : KGraph 3 V)
    (hG : HomFreeFamily (family T) G) :
    ∃ S : Finset V, S.Nonempty ∧ S.card ≤ m ∧
      lagrangian (G.induce S).toPalette = lagrangian G.toPalette ∧
      PairCoveredOn (G.induce S).toPalette Finset.univ ∧
      Nonempty (KGraph.Hom (G.induce S) T) ∧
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
  have hc := card_le_template_of_pairCovered T (G.induce S) hfree hcover
  have hsmall : Fintype.card S ≤ bound m := hc.trans (by unfold bound; omega)
  exact ⟨S, hS, by simpa only [Fintype.card_coe] using hc, hlag, hcover,
    nonempty_hom_of_small T (G.induce S) hsmall hfree, w, hw, hpos, hopt⟩

/-- The finite support argument bounds every actual hom-free Lagrangian. -/
theorem lagrangian_le_template {m : ℕ} (T : KGraph 3 (Fin m))
    (G : KGraph 3 V) (hG : HomFreeFamily (family T) G) :
    lagrangian G.toPalette ≤ lagrangian T.toPalette := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have : IsEmpty V := hV
    rw [lagrangian_of_isEmpty]
    exact lagrangian_nonneg _
  · have : Nonempty V := hV
    obtain ⟨S, _, _, heq, _, ⟨f⟩, _⟩ := exists_optimal_support_hom T G hG
    rw [← heq]
    exact f.toPalette.lagrangian_le

end SingletonTransfer.Structure.BoundedColorability
