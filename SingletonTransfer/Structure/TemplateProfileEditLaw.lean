module

public import SingletonTransfer.Structure.TemplateEdit
public import SingletonTransfer.Structure.SamplingKernelRestriction
public import SingletonTransfer.Weighted.AlignedSampling

/-!
# The genuine finite sample law of a weighted template

Independent class labels are sampled with their actual template weights.
The induced finite graph is `realize label`. Its complete probability law
is determined by the template's homomorphism profile.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open KGraph Palette WeightedKernel
open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {k n : ℕ}

/-- The actual law of the finite graph induced by independent class labels. -/
def sampleLaw (T : FiniteWeightedTemplate k) (n : ℕ) : KGraph k (Fin n) → ℝ :=
  pushWeight T.realize (piWeight (fun _ : Fin n => T.weight))

theorem sampleLaw_probability (T : FiniteWeightedTemplate k) (n : ℕ) :
    IsProbabilityWeight (T.sampleLaw n) :=
  (isProbabilityWeight_pi (fun _ : Fin n => T.probability)).pushWeight T.realize

theorem edges_subset_realize_iff (T : FiniteWeightedTemplate k)
    (A : KGraph k (Fin n)) (label : Fin n → Fin T.classCount) :
    A.edges ⊆ (T.realize label).edges ↔
      label ∈ homFunctions A.toPalette T.palette := by
  constructor
  · intro h
    apply mem_homFunctions.mpr
    intro t ht
    have hm : t ∈ (T.realize label).toPalette.tuples :=
      KGraph.mem_toPalette.mpr (h (KGraph.mem_toPalette.mp ht))
    rw [T.realize_toPalette] at hm
    exact Palette.mem_clone.mp (mem_rainbowPart.mp hm).1
  · intro h e he
    let ee : Hypergraphon.EdgeSet k (Fin n) := ⟨e, A.uniform e he⟩
    apply (T.mem_realize_iff label e).mpr
    refine ⟨Hypergraphon.edgeEmbedding ee, ?_,
      (Hypergraphon.edgeEmbedding ee).injective, Hypergraphon.tupleEdge_edgeEmbedding ee⟩
    apply mem_homFunctions.mp h
    apply KGraph.mem_toPalette.mpr
    rw [Hypergraphon.tupleEdge_edgeEmbedding]
    exact he

/-- The upward event of containing a prescribed graph has exactly its
weighted homomorphism density. No asymptotic approximation occurs here. -/
theorem sampleLaw_upward_mass (T : FiniteWeightedTemplate k) (A : KGraph k (Fin n)) :
    mass (T.sampleLaw n) (Finset.univ.filter (fun G => A.edges ⊆ G.edges)) =
      (T.profile ⟨n, A⟩ : ℝ) := by
  rw [← mean_indicator, sampleLaw, mean_pushWeight]
  change mean (piWeight (fun _ : Fin n => T.weight))
    (fun label => indicator (Finset.univ.filter (fun G => A.edges ⊆ G.edges))
      (T.realize label)) = Palette.homDensity A.toPalette T.palette T.weight
  rw [homDensity_eq_mean]
  unfold mean
  apply Finset.sum_congr (by ext label; simp)
  intro label _
  simp only [indicator, Finset.mem_filter, Finset.mem_univ, true_and,
    T.edges_subset_realize_iff, mem_homFunctions]

/-- On the finite set of graphs, all upward masses determine every point
mass. The proof removes strict supergraphs in descending edge count. -/
theorem law_eq_of_upward_mass_eq (p p' : KGraph k (Fin n) → ℝ)
    (h : ∀ A : KGraph k (Fin n), mass p (Finset.univ.filter (fun G => A.edges ⊆ G.edges)) =
      mass p' (Finset.univ.filter (fun G => A.edges ⊆ G.edges))) : p = p' := by
  let M := Fintype.card (Finset (Fin n))
  have hall : ∀ m : ℕ, ∀ A : KGraph k (Fin n), M - A.edges.card = m → p A = p' A := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro A hA
      let S := Finset.univ.filter (fun G : KGraph k (Fin n) => A.edges ⊆ G.edges)
      have hstrict : ∀ G ∈ S, G ≠ A → p G = p' G := by
        intro G hG hne
        have hsub : A.edges ⊆ G.edges := (Finset.mem_filter.mp hG).2
        have hnot : A.edges ≠ G.edges := fun he => hne (KGraph.ext he).symm
        have hlt : A.edges.card < G.edges.card :=
          Finset.card_lt_card ((Finset.ssubset_iff_subset_ne).mpr ⟨hsub, hnot⟩)
        have hcard : G.edges.card ≤ M := Finset.card_le_univ G.edges
        exact ih (M-G.edges.card) (by omega) G rfl
      have hs : (∑ G ∈ S, (p G - p' G)) = 0 := by
        rw [Finset.sum_sub_distrib]
        change mass p S - mass p' S = 0
        exact sub_eq_zero.mpr (h A)
      have he : (∑ G ∈ S, (p G - p' G)) = p A - p' A := by
        apply Finset.sum_eq_single A
        · intro G hG hne
          exact sub_eq_zero.mpr (hstrict G hG hne)
        · intro hnot
          exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ A, Finset.Subset.refl _⟩)).elim
      exact sub_eq_zero.mp (he.symm.trans hs)
  funext A
  exact hall (M-A.edges.card) A rfl

/-- Equal homomorphism profiles give the same genuine sampled finite graph
law at every order. -/
theorem sampleLaw_eq_of_profile_eq (P Q : FiniteWeightedTemplate k)
    (hprofile : P.profile = Q.profile) (n : ℕ) : P.sampleLaw n = Q.sampleLaw n := by
  apply law_eq_of_upward_mass_eq
  intro A
  rw [P.sampleLaw_upward_mass, Q.sampleLaw_upward_mass]
  exact congrArg Subtype.val (congrFun hprofile ⟨n, A⟩)

end SingletonTransfer.Structure.FiniteWeightedTemplate
