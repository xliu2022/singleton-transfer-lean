module

public import SingletonTransfer.Regularity.HostEdgeWeight
public import SingletonTransfer.Density.FaceInfluence

/-!
# Actual host mass affected by lower-face edits

A changed (k-1)-set can affect at most N actual k-sets. Counting unordered
sets first and then applying the exact factorial weights gives a factor k.
In particular, pair edits contaminate at most three times their normalized
mass in triples, independently of all partition alphabets and cell volumes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {A : Type u} [Fintype A] [DecidableEq A] {k : ℕ}

/-- The actual k-sets containing at least one changed lower face. -/
def cofaceClosure (D : KGraph (k - 1) A) (hk : 0 < k) : KGraph k A where
  edges := D.edges.attach.biUnion fun F =>
    (KGraph.cofaceGraph (⟨F.val, D.uniform F.val F.property⟩ : Face (k - 1) A) hk).edges
  uniform := by
    intro E hE
    obtain ⟨F, _, hF⟩ := Finset.mem_biUnion.mp hE
    exact (KGraph.cofaceGraph (⟨F.val, D.uniform F.val F.property⟩ : Face (k - 1) A)
      hk).uniform E hF

/-- Membership is the actual lower-face containment event. -/
theorem mem_cofaceClosure (D : KGraph (k - 1) A) (hk : 0 < k) (E : Finset A) :
    E ∈ (cofaceClosure D hk).edges ↔ E.card = k ∧ ∃ F ∈ D.edges, F ⊆ E := by
  constructor
  · intro hE
    obtain ⟨F, _, hF⟩ := Finset.mem_biUnion.mp hE
    have hm := (KGraph.mem_cofaceGraph _ hk E).mp hF
    exact ⟨hm.1, F.val, F.property, hm.2⟩
  · rintro ⟨hcard, F, hF, hFE⟩
    exact Finset.mem_biUnion.mpr ⟨⟨F, hF⟩, Finset.mem_attach _ _,
      (KGraph.mem_cofaceGraph _ hk E).mpr ⟨hcard, hFE⟩⟩

/-- A genuine lower-face union is charged only by its number of faces. -/
theorem card_cofaceClosure_le (D : KGraph (k - 1) A) (hk : 0 < k) :
    (cofaceClosure D hk).edges.card ≤ D.edges.card * Fintype.card A := by
  calc
    _ ≤ ∑ F ∈ D.edges.attach,
        (KGraph.cofaceGraph (⟨F.val, D.uniform F.val F.property⟩ : Face (k - 1) A) hk).edges.card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _F ∈ D.edges.attach, Fintype.card A :=
      Finset.sum_le_sum (fun F _ => KGraph.card_cofaceGraph_le _ hk)
    _ = _ := by simp only [Finset.sum_const, Finset.card_attach, smul_eq_mul]

/-- The factorial-normalized upper error is at most k times the lower error. -/
theorem normalized_cofaceClosure_le (D : KGraph (k - 1) A) (hk : 0 < k)
    (hN : 0 < Fintype.card A) :
    (k.factorial : ℝ) * (cofaceClosure D hk).edges.card / (Fintype.card A : ℝ) ^ k ≤
      (k : ℝ) * ((k - 1).factorial * (D.edges.card : ℝ) /
        (Fintype.card A : ℝ) ^ (k - 1)) := by
  have hcount : ((cofaceClosure D hk).edges.card : ℝ) ≤
      (D.edges.card : ℝ) * Fintype.card A := by
    exact_mod_cast card_cofaceClosure_le D hk
  have hN0 : (Fintype.card A : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hN)
  calc
    _ ≤ (k.factorial : ℝ) * ((D.edges.card : ℝ) * Fintype.card A) /
        (Fintype.card A : ℝ) ^ k := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
      field_simp

variable {C : Type v}

/-- Actual source disagreements restricted to the indicated uniform rank. -/
def sourceEditGraph (r : ℕ) (f g : Finset A → C) : KGraph r A where
  edges := ((Finset.univ : Finset A).powersetCard r).filter fun E => f E ≠ g E
  uniform := fun _E hE => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hE).1).2

omit [DecidableEq A] in
/-- Rank restriction cannot create extra source edits. -/
theorem card_sourceEditGraph_le (r : ℕ) (f g : Finset A → C) :
    (sourceEditGraph r f g).edges.card ≤ (changedLabels f g).card := by
  apply Finset.card_le_card
  intro E hE
  exact (mem_changedLabels f g E).mpr (Finset.mem_filter.mp hE).2

/-- Pair-to-triple profile contamination, and its general codimension-one
version, are controlled by the actual full-host source edit count. -/
theorem normalized_coface_source_edits_le (f g : Finset A → C) (hk : 0 < k)
    (hN : 0 < Fintype.card A) :
    (k.factorial : ℝ) * (cofaceClosure (sourceEditGraph (k - 1) f g) hk).edges.card /
        (Fintype.card A : ℝ) ^ k ≤
      (k : ℝ) * ((k - 1).factorial * ((changedLabels f g).card : ℝ) /
        (Fintype.card A : ℝ) ^ (k - 1)) := by
  refine (normalized_cofaceClosure_le _ hk hN).trans ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_sourceEditGraph_le _ f g))
    (Nat.cast_nonneg _)

end SingletonTransfer.Regularity.VertexRefinement
