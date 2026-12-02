module

public import SingletonTransfer.Density.FullFaceCounting
public import SingletonTransfer.Constructions.LinearConstraintInjectivity
public import SingletonTransfer.Theorems.DenseCopies

/-! Positive density for all codimension-one coordinate tests forces
every fixed simple uniform hypergraph, with isolated vertices retained.
Hence each nonempty forbidden family has density zero for these tests,
and for any test system containing the full coordinate set. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
open TestSystem FiniteConstraints

universe u
variable {k : ℕ} {J : Type u} [Fintype J] [DecidableEq J]

attribute [local instance] Classical.propDecidable

theorem fullFace_embedding_count_lower (F : KGraph k J) {n : ℕ}
    (G : KGraph k (Fin n)) (hn : 0 < n) {d η : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hη : 0 ≤ η)
    (hG : G.TestDense (layer k (k - 1)) d η) :
    (d ^ F.edges.card - (F.edges.card : ℝ) * η -
      ((Fintype.card J).choose 2 : ℝ) / n) * (n : ℝ) ^ Fintype.card J ≤
        (embeddingFunctions F G).card := by
  let : NeZero n := ⟨hn.ne'⟩
  have hraw := fullFace_count_lower F G hd0 hd1 hη hG F.edges (Finset.Subset.refl _)
  simp only [Fintype.card_fin] at hraw
  have hinj := count_injective_filter_lower hn (edgeSolutions G F.edges)
  have heq : (edgeSolutions G F.edges).filter Function.Injective = embeddingFunctions F G := by
    ext f
    simp only [edgeSolutions, solutions, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_embeddingFunctions]
    exact and_comm
  rw [heq] at hinj
  nlinarith only [hraw, hinj]

/-- The error tolerance and host cutoff are chosen before the host.
This statement counts and embeds the original full vertex set of `F`. -/
theorem exists_fullFace_forcing (F : KGraph k J) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
        G.TestDense (layer k (k - 1)) d η → Nonempty (Embedding F G) := by
  let η : ℝ := d ^ F.edges.card / (2 * ((F.edges.card : ℝ) + 1))
  have hpow : 0 < d ^ F.edges.card := pow_pos hd _
  have hden : 0 < 2 * ((F.edges.card : ℝ) + 1) := by positivity
  have hη : 0 < η := div_pos hpow hden
  have hbudget : (2 * ((F.edges.card : ℝ) + 1)) * η = d ^ F.edges.card :=
    mul_div_cancel₀ _ hden.ne'
  obtain ⟨M, hM⟩ := exists_nat_gt (((Fintype.card J).choose 2 : ℝ) / η)
  refine ⟨η, hη, max M 1, by omega, ?_⟩
  intro n hn G hG
  have hnpos : 0 < n := by omega
  have hmn : (M : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left _ _).trans hn)
  have hcollision : ((Fintype.card J).choose 2 : ℝ) / n < η := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
    have hlt := (div_lt_iff₀ hη).mp (hM.trans_le hmn)
    simpa only [mul_comm] using hlt
  have hcoef : 0 < d ^ F.edges.card - (F.edges.card : ℝ) * η -
      ((Fintype.card J).choose 2 : ℝ) / n := by
    nlinarith only [hpow, hbudget, hcollision]
  have hcount := fullFace_embedding_count_lower F G hnpos hd.le hd1 hη.le hG
  have hpos : (0 : ℝ) < (embeddingFunctions F G).card :=
    (mul_pos hcoef (pow_pos (Nat.cast_pos.mpr hnpos) _)).trans_le hcount
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  exact ⟨embeddingOfMem hf⟩

end SingletonTransfer.KGraph

namespace SingletonTransfer.TestDensity

open TestSystem KGraph

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- Every nonempty family of finite graphs with an edge has zero density
for the complete codimension-one test layer. -/
theorem density_fullFace_eq_zero [Nonempty ι] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    density F (layer k (k - 1)) = 0 := by
  apply le_antisymm ?_ (density_nonneg hF _)
  apply density_le hF
  intro d hd
  by_contra hnot
  have hdpos : 0 < d := lt_of_not_ge hnot
  let i : ι := Classical.choice inferInstance
  obtain ⟨η, hη, N, _, hforce⟩ := exists_fullFace_forcing (F i) hdpos hd.2.1
  obtain ⟨n, hn, G, hfree, hG⟩ := hd.2.2 η hη N
  exact hfree i (hforce n hn G hG)

/-- Testing the full coordinate set is at least as strong as testing
every codimension-one face. -/
theorem density_eq_zero_of_full_mem [Nonempty ι] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {S : TestSystem k}
    (hS : Finset.univ ∈ S) : density F S = 0 := by
  apply le_antisymm ?_ (density_nonneg hF S)
  calc
    density F S ≤ density F (layer k (k - 1)) := density_le_of_support hF
      (fun U _ => ⟨Finset.univ, hS, Finset.subset_univ U⟩)
    _ = 0 := density_fullFace_eq_zero F hF

end SingletonTransfer.TestDensity
