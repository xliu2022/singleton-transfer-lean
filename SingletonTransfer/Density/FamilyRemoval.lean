module

public import SingletonTransfer.Density.Removal
public import SingletonTransfer.Regularity.LowerErrorBudget
public import SingletonTransfer.Hypergraph.SourceCopyTransport

/-!
# Finite-family closure of actual hypergraph removal

Apply each proved single-pattern removal theorem to the original host, then
intersect the resulting actual subgraphs.  Each deletion is charged once in
the union bound; all isolated pattern vertices remain in the copy counts.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v

variable {k : ℕ} {ι : Type u} [Fintype ι] {h : ι → ℕ}

def FamilyRemoval {C : ι → Type v} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (F : ∀ i, KGraph k (C i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      (∀ i, ((embeddingFunctions (F i) G).card : ℝ) ≤
        δ * (n : ℝ) ^ Fintype.card (C i)) →
      ∃ G₀ : KGraph k (Fin n), G₀.edges ⊆ G.edges ∧ FreeFamily F G₀ ∧
        ((G.edges \ G₀.edges).card : ℝ) ≤ ε * (n : ℝ) ^ k

theorem familyRemoval_of_removal (F : ∀ i, KGraph k (Fin (h i)))
    (hF : ∀ i, Removal (F i)) : FamilyRemoval F := by
  intro ε hε
  let ε₀ := ε / ((Fintype.card ι : ℝ) + 1)
  have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
  choose δ hδ N hN using fun i => hF i ε₀ hε₀
  refine ⟨Regularity.finiteLowerBound δ, Regularity.finiteLowerBound_pos δ hδ,
    ∑ i, N i, ?_⟩
  intro n hn G hcopies
  simp only [Fintype.card_fin] at hcopies
  have hbound (i : ι) : ∃ Gᵢ : KGraph k (Fin n), Gᵢ.edges ⊆ G.edges ∧
      ¬ Nonempty (Embedding (F i) Gᵢ) ∧
        ((G.edges \ Gᵢ.edges).card : ℝ) ≤ ε₀ * (n : ℝ) ^ k := by
    have hni : N i ≤ n :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hn
    exact hN i n hni G ((hcopies i).trans
      (mul_le_mul_of_nonneg_right (Regularity.finiteLowerBound_le δ i)
        (pow_nonneg (Nat.cast_nonneg _) _)))
  choose Gᵢ hsub hfree hcost using hbound
  let G₀ : KGraph k (Fin n) := {
    edges := G.edges.filter fun e => ∀ i, e ∈ (Gᵢ i).edges
    uniform := fun e he => G.uniform e (Finset.mem_filter.mp he).1
  }
  refine ⟨G₀, Finset.filter_subset _ _, ?_, ?_⟩
  · intro i hi
    obtain ⟨f⟩ := hi
    let e : Embedding G₀ (Gᵢ i) := {
      toFun := id
      injective := Function.injective_id
      map_edge := by
        intro e he
        simpa only [Finset.image_id] using (Finset.mem_filter.mp he).2 i
    }
    exact hfree i ⟨e.comp f⟩
  · have hdel : G.edges \ G₀.edges ⊆ Finset.univ.biUnion (fun i => G.edges \ (Gᵢ i).edges) := by
      intro e he
      obtain ⟨heg, he₀⟩ := Finset.mem_sdiff.mp he
      have hnall : ¬ ∀ i, e ∈ (Gᵢ i).edges := by
        intro hall
        exact he₀ (Finset.mem_filter.mpr ⟨heg, hall⟩)
      push Not at hnall
      obtain ⟨i, hi⟩ := hnall
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨heg, hi⟩⟩
    have hcard : (G.edges \ G₀.edges).card ≤ ∑ i, (G.edges \ (Gᵢ i).edges).card :=
      (Finset.card_le_card hdel).trans (Finset.card_biUnion_le)
    have hcardR : ((G.edges \ G₀.edges).card : ℝ) ≤
        ∑ i, ((G.edges \ (Gᵢ i).edges).card : ℝ) := by exact_mod_cast hcard
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hcost i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hεcost : (Fintype.card ι : ℝ) * ε₀ ≤ ε := by
      have heq : ε₀ * ((Fintype.card ι : ℝ) + 1) = ε := by
        exact div_mul_cancel₀ _ (by positivity)
      nlinarith
    have htotal := mul_le_mul_of_nonneg_right hεcost (pow_nonneg (Nat.cast_nonneg n) k)
    nlinarith

/-- Canonical source relabelling transfers removal to families on arbitrary
finite vertex types without changing any labelled copy count. -/
theorem familyRemoval_of_canonical_removal {C : ι → Type v}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, Removal ((F i).relabel (Fintype.equivFin (C i)))) : FamilyRemoval F := by
  let F' := fun i => (F i).relabel (Fintype.equivFin (C i))
  have hrem : FamilyRemoval F' := familyRemoval_of_removal F' hF
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := hrem ε hε
  refine ⟨δ, hδ, N, ?_⟩
  intro n hn G hcopies
  have hcopies' : ∀ i, ((embeddingFunctions (F' i) G).card : ℝ) ≤
      δ * (n : ℝ) ^ Fintype.card (Fin (Fintype.card (C i))) := by
    intro i
    simpa only [F', embeddingFunctions_relabel_source, Fintype.card_fin] using hcopies i
  obtain ⟨G₀, hsub, hfree, hcost⟩ := hN n hn G hcopies'
  refine ⟨G₀, hsub, ?_, hcost⟩
  intro i
  exact (free_relabel_source (F i) (Fintype.equivFin (C i)) G₀).mp (hfree i)

end SingletonTransfer.KGraph
