module

public import SingletonTransfer.Density.OrdinaryLower
public import SingletonTransfer.Theorems.DenseCopies
public import SingletonTransfer.Weighted.DenseBox

/-!
# The ordinary density and homomorphism-free capacity interface

A density surplus supplies a small dense graph with many injective copies.
The dense-box theorem turns those copies into a blowup. A forbidden
homomorphism into the small graph then lifts to a forbidden embedding in
the original host, with all source vertices retained.
-/

@[expose] public section

namespace SingletonTransfer.OrdinaryDensity

open KGraph Palette WeightedKernel

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

private theorem exists_nat_loss_bound (c b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ b ≤ N ∧
      ∀ n : ℕ, N ≤ n → (c : ℝ) / (n : ℝ) < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℝ) / ε + (b : ℝ) + 1)
  have hc : 0 ≤ (c : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hNp : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < N by linarith only [hN, hc, hb])
  have hbN : b ≤ N := by
    exact_mod_cast (show (b : ℝ) ≤ N by linarith only [hN, hc])
  refine ⟨N, hNp, hbN, ?_⟩
  intro n hn
  have hnR : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hratio : (c : ℝ) / ε < n := by linarith only [hN, hnR, hb]
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (hNp.trans_le hn))).mpr
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp hratio

/-- A homomorphism forcing threshold for dense finite graphs becomes an
embedding forcing threshold in every sufficiently large ordinary host. -/
theorem eventually_embeds_of_hom_forcing [∀ i, Fintype (C i)]
    (F : ∀ i, KGraph k (C i)) {h : ℕ} (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {a d : ℝ} (ha : 0 ≤ a) (had : a < d)
    (hforce : ∀ m : ℕ, 0 < m → ∀ J : KGraph k (Fin m),
      a < J.uniformValue → ∃ i, Nonempty (Hom (F i) J)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
      d ≤ G.edgeDensity → ∃ i, Nonempty (Embedding (F i) G) := by
  classical
  let ε : ℝ := (d - a) / 8
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨m, hm, hkm, hmloss⟩ := exists_nat_loss_bound (k.choose 2) k hε
  let δ : ℝ := ε / (Fintype.card (KGraph k (Fin m)) : ℝ)
  have hδ : 0 < δ := div_pos hε (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨Nb, _hNb, hbox⟩ := exists_dense_box m (h + 1) hδ
  obtain ⟨N0, hN0, hkN0, hNloss⟩ :=
    exists_nat_loss_bound (max (k.choose 2) (m.choose 2)) k hε
  refine ⟨max Nb N0, ?_⟩
  intro n hn G hG
  have hNn : N0 ≤ n := (le_max_right _ _).trans hn
  have hnp : 0 < n := hN0.trans_le hNn
  have hkn : k ≤ n := hkN0.trans hNn
  have hkloss : (k.choose 2 : ℝ) / (n : ℝ) < ε :=
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _))
      (Nat.cast_nonneg _)).trans_lt (hNloss n hNn)
  have hcollision : (m.choose 2 : ℝ) / (n : ℝ) ≤ ε :=
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _))
      (Nat.cast_nonneg _)).trans_lt (hNloss n hNn)).le
  have hcomparison := G.edgeDensity_sub_choose_div_le_uniformValue
    (by simpa using hnp) (by simpa using hkn)
  simp only [Fintype.card_fin] at hcomparison
  have hml : (k.choose 2 : ℝ) / (m : ℝ) < ε := hmloss m le_rfl
  have hgap : a + 2 * ε < G.uniformValue - (k.choose 2 : ℝ) / (m : ℝ) := by
    dsimp [ε] at *
    linarith
  obtain ⟨J, hJdense, hJcopies⟩ :=
    G.exists_dense_many_embeddings hε ha hm hnp hgap hcollision
  obtain ⟨f, hf⟩ := hbox n ((le_max_left _ _).trans hn)
    (embeddingFunctions J G) hJcopies.le
  obtain ⟨i, ⟨g⟩⟩ := hforce m hm J hJdense
  refine ⟨i, g.nonempty_embedding_of_transversals G (Nat.succ_pos h)
    ((hsize i).trans (Nat.le_succ h)) f f.injective ?_⟩
  intro a e he
  exact (mem_embeddingFunctions.mp (hf a)).2 e he

/-- The ordinary density is bounded by the capacity of symmetric rainbow
graphs avoiding every forbidden homomorphism. -/
theorem density_le_ordinaryDeficientCapacity [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    density F ≤ ordinaryDeficientCapacity (fun i => (F i).toPalette) := by
  classical
  let A := fun i => (F i).toPalette
  let a := ordinaryDeficientCapacity A
  have ha : 0 ≤ a := ordinaryDeficientCapacity_nonneg A
    (fun i => toPalette_tuples_nonempty (hF i))
  apply density_le hF
  intro d hd
  by_contra hda
  have had : a < d := lt_of_not_ge hda
  have hforce : ∀ m : ℕ, 0 < m → ∀ J : KGraph k (Fin m),
      a < J.uniformValue → ∃ i, Nonempty (Hom (F i) J) := by
    intro m hm J hJ
    by_contra hhom
    have hfree : HomFreeFamily F J := fun i hi => hhom ⟨i, hi⟩
    have hD : Deficient A J.toPalette := (homFreeFamily_iff_deficient F J).mp hfree
    have hcap : lagrangian J.toPalette ≤ a :=
      lagrangian_le_ordinaryDeficientCapacity hD J.toPalette_rainbow J.toPalette_symmetric
    exact (not_le_of_gt hJ) ((J.uniformValue_le_lagrangian (by simpa using hm)).trans hcap)
  obtain ⟨N, hN⟩ := eventually_embeds_of_hom_forcing F hsize ha had hforce
  obtain ⟨n, hn, G, hfree, hG⟩ := hd.2.2 N
  obtain ⟨i, hi⟩ := hN n hn G hG
  exact hfree i hi

/-- The ordinary Turán density equals homomorphism-free Lagrangian
capacity for every family with uniformly bounded finite forbidden orders. -/
theorem density_eq_ordinaryDeficientCapacity_of_bounded [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    density F = ordinaryDeficientCapacity (fun i => (F i).toPalette) :=
  le_antisymm (density_le_ordinaryDeficientCapacity F hF hsize)
    (ordinaryDeficientCapacity_le_density F hF)

/-- In particular the interface applies to every finite forbidden family. -/
theorem density_eq_ordinaryDeficientCapacity [Fintype ι] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) :
    density F = ordinaryDeficientCapacity (fun i => (F i).toPalette) := by
  classical
  apply density_eq_ordinaryDeficientCapacity_of_bounded F hF
    (h := Finset.univ.sup (fun i => Fintype.card (C i)))
  intro i
  exact Finset.le_sup (f := fun i => Fintype.card (C i)) (Finset.mem_univ i)

end SingletonTransfer.OrdinaryDensity
