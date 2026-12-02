module

public import SingletonTransfer.Constructions.DirectEmbedding
public import SingletonTransfer.Transforms.Psi
public import SingletonTransfer.Density.Codegree
public import Mathlib.Tactic.Positivity

/-!
# The upper bound for the direct construction

The finite lemma below isolates exactly the estimates in the greedy upper-bound
proof of Theorem 4.25. Its forcing hypotheses concern actual induced subgraphs;
they are subsequently supplied by the codegree-density threshold theorem.
-/

@[expose] public section

namespace SingletonTransfer.Direct

open ThreeGraph

universe u v w
variable {V : Type u} {W : Type v} {U : Type w}
  [DecidableEq V] [DecidableEq W] [DecidableEq U]
  [Fintype V] [Fintype W] [Fintype U]

/-- Finite quantitative form of the direct upper-bound embedding. -/
theorem embeds_of_codegree_forcing (F : ThreeGraph V) (C : ThreeGraph W)
    (G : ThreeGraph U) (r NF NC : ℕ) (b d : ℝ)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hG : G.HasMinCodegree (d * (Fintype.card U : ℝ)))
    (forceF : ∀ S : Finset U, NF ≤ S.card →
      (G.induce S).HasMinCodegree (b * (S.card : ℝ)) →
      Nonempty (Embedding F (G.induce S)))
    (forceC : ∀ S : Finset U, NC ≤ S.card →
      (G.induce S).HasMinCodegree (b * (S.card : ℝ)) →
      Nonempty (Embedding C (G.induce S)))
    (hroot_size : NF + (r * Fintype.card V +
      Fintype.card (CrossPair V r) * Fintype.card W) ≤ Fintype.card U)
    (hroot_degree : ((r * Fintype.card V +
      Fintype.card (CrossPair V r) * Fintype.card W : ℕ) : ℝ) ≤
      (d - b) * (Fintype.card U : ℝ))
    (hchild_size : (NC : ℝ) + ((r * Fintype.card V +
      Fintype.card (CrossPair V r) * Fintype.card W : ℕ) : ℝ) ≤
      d * (Fintype.card U : ℝ))
    (hchild_degree : (1 - b) * ((r * Fintype.card V +
      Fintype.card (CrossPair V r) * Fintype.card W : ℕ) : ℝ) ≤
      ((1 - b) * d - (1 - d)) * (Fintype.card U : ℝ)) :
    Nonempty (Embedding (gadget F C r) G) := by
  let K := r * Fintype.card V + Fintype.card (CrossPair V r) * Fintype.card W
  have hK : r * Fintype.card V ≤ K := Nat.le_add_right _ _
  apply embeds_of_extensions F C G r
  · intro S hS
    let Z : Finset U := Finset.univ \ S
    have hScard : S.card ≤ Fintype.card U := Finset.card_le_univ _
    have hZcard : Z.card = Fintype.card U - S.card := by
      dsimp [Z]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
    have hZreal : (Z.card : ℝ) = (Fintype.card U : ℝ) - S.card := by
      rw [hZcard, Nat.cast_sub hScard]
    have hSreal : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hS.trans hK
    have hsize : NF ≤ Z.card := by dsimp [K] at hK; omega
    have hminimum : (G.induce Z).HasMinCodegree (b * (Z.card : ℝ)) := by
      apply (hG.induce Z).mono
      rw [hZreal]
      have hbS : 0 ≤ b * (S.card : ℝ) := mul_nonneg hb0 (Nat.cast_nonneg _)
      change (K : ℝ) ≤ _ at hroot_degree
      nlinarith
    obtain ⟨f⟩ := forceF Z hsize hminimum
    refine ⟨(G.induceEmbedding Z).comp f, ?_⟩
    intro x hx
    exact (Finset.mem_sdiff.mp (f x).property).2 hx
  · intro x y hxy S hS
    let Z : Finset U := G.neighbors x y \ S
    have hcount : G.codegree x y ≤ Z.card + S.card := by
      have h := Finset.card_sdiff_add_card_inter (G.neighbors x y) S
      have hle : ((G.neighbors x y) ∩ S).card ≤ S.card :=
        Finset.card_le_card (Finset.inter_subset_right)
      change (G.neighbors x y).card ≤ _
      dsimp [Z]
      omega
    have hcountR : (G.codegree x y : ℝ) ≤ (Z.card : ℝ) + S.card := by
      exact_mod_cast hcount
    have hSreal : (S.card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hS
    have hZlower : d * (Fintype.card U : ℝ) - K ≤ (Z.card : ℝ) := by
      have hd := hG x y hxy
      linarith
    have hsize : NC ≤ Z.card := by
      have hsizeR : (NC : ℝ) ≤ (Z.card : ℝ) := by
        change (NC : ℝ) + (K : ℝ) ≤ _ at hchild_size
        linarith
      exact_mod_cast hsizeR
    have hminimum : (G.induce Z).HasMinCodegree (b * (Z.card : ℝ)) := by
      apply (hG.induce Z).mono
      have hscaled := mul_le_mul_of_nonneg_left hZlower (sub_nonneg.mpr hb1)
      change (1 - b) * (K : ℝ) ≤ _ at hchild_degree
      nlinarith
    obtain ⟨f⟩ := forceC Z hsize hminimum
    refine ⟨(G.induceEmbedding Z).comp f, ?_⟩
    intro z
    have hz := Finset.mem_sdiff.mp (f z).property
    exact ⟨(G.mem_neighbors x y _).mp hz.1, hz.2⟩

/-- The bounded amount of previously used vertices can be absorbed by a strict surplus. -/
theorem sufficiently_large_for_gadget (NF NC K : ℕ) {b d : ℝ}
    (hd : 0 < d) (hdb : b < d) (hgap : 0 < (1 - b) * d - (1 - d)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      NF + K ≤ n ∧
      (K : ℝ) ≤ (d - b) * n ∧
      (NC : ℝ) + K ≤ d * n ∧
      (1 - b) * K ≤ ((1 - b) * d - (1 - d)) * n := by
  obtain ⟨L, hL⟩ := exists_nat_gt
    (max ((K : ℝ) / (d - b))
      (max (((NC : ℝ) + K) / d)
        (((1 - b) * K) / ((1 - b) * d - (1 - d)))))
  refine ⟨max (NF + K) L, fun n hn => ?_⟩
  have hN : NF + K ≤ n := (le_max_left _ _).trans hn
  have hLn : (L : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right _ _).trans hn
  have h1 : (K : ℝ) / (d - b) ≤ (n : ℝ) :=
    (le_max_left _ _).trans (hL.le.trans hLn)
  have h2 : ((NC : ℝ) + K) / d ≤ (n : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hL.le.trans hLn)
  have h3 : ((1 - b) * K) / ((1 - b) * d - (1 - d)) ≤ (n : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (hL.le.trans hLn)
  refine ⟨hN, ?_, ?_, ?_⟩
  · simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hdb)).mp h1
  · simpa only [mul_comm] using (div_le_iff₀ hd).mp h2
  · simpa only [mul_comm] using (div_le_iff₀ hgap).mp h3

/-- Above the one-step rational threshold, the exact gadget is forced. -/
theorem eventually_embeds_gadget (F : ThreeGraph V) (C : ThreeGraph W)
    (_hF : F.edges.Nonempty) (hC : C.edges.Nonempty)
    (hFC : CodegreeDensity.density F ≤ CodegreeDensity.density C)
    (r : ℕ) {d : ℝ} (hd1 : d < 1)
    (hd : psi 1 (CodegreeDensity.density C) < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : ThreeGraph (Fin n),
      G.HasMinCodegree (d * n) → Nonempty (Embedding (gadget F C r) G) := by
  have hb0 := CodegreeDensity.density_nonneg hC
  have hb1 := CodegreeDensity.density_le_one hC
  have hd0 : 0 < d := lt_of_le_of_lt (psi_nonneg 1 hb0 hb1) hd
  have hβd : CodegreeDensity.density C < d := (le_psi 1 hb1).trans_lt hd
  have hβthreshold := (psi_one_lt_iff hb1 hd0).mp hd
  obtain ⟨b, hβb, hb⟩ := exists_between (lt_min hβd hβthreshold)
  have hbd : b < d := (lt_min_iff.mp hb).1
  have hbth : b < 2 - 1 / d := (lt_min_iff.mp hb).2
  have hbp : 0 ≤ b := hb0.trans hβb.le
  have hbupper : b ≤ 1 := (hbd.trans hd1).le
  have hgap : 0 < (1 - b) * d - (1 - d) := by
    have h1 : 1 / d < 2 - b := by linarith
    have h2 := (div_lt_iff₀ hd0).mp h1
    nlinarith
  obtain ⟨NF, hNF⟩ := CodegreeDensity.eventually_embeds_finite
    (F := F) hbp hbupper (hFC.trans_lt hβb)
  obtain ⟨NC, hNC⟩ := CodegreeDensity.eventually_embeds_finite
    (F := C) hbp hbupper hβb
  obtain ⟨N, hN⟩ := sufficiently_large_for_gadget NF NC
    (r * Fintype.card V + Fintype.card (CrossPair V r) * Fintype.card W)
    hd0 hbd hgap
  refine ⟨N, fun n hn G hG => ?_⟩
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hN n hn
  apply embeds_of_codegree_forcing F C G r NF NC b d hbp hbupper
  · simpa using hG
  · intro S hS hmin
    apply hNF ↥S (G.induce S)
    · simpa using hS
    · simpa using hmin
  · intro S hS hmin
    apply hNC ↥S (G.induce S)
    · simpa using hS
    · simpa using hmin
  · simpa using hn1
  · simpa using hn2
  · simpa using hn3
  · simpa using hn4

/-- The one-step upper bound for the asymptotic codegree threshold. -/
theorem density_gadget_le (F : ThreeGraph V) (C : ThreeGraph W)
    (hF : F.edges.Nonempty) (hC : C.edges.Nonempty)
    (hFC : CodegreeDensity.density F ≤ CodegreeDensity.density C)
    (r : ℕ) (hr : 0 < r) :
    CodegreeDensity.density (gadget F C r) ≤ psi 1 (CodegreeDensity.density C) := by
  have hG : (gadget F C r).edges.Nonempty := by
    obtain ⟨e, he⟩ := hF
    exact ⟨e.image (rootEmbedding F C r ⟨0, hr⟩),
      (rootEmbedding F C r ⟨0, hr⟩).map_mem_edges he⟩
  by_contra hn
  have hlt : psi 1 (CodegreeDensity.density C) < CodegreeDensity.density (gadget F C r) :=
    lt_of_not_ge hn
  obtain ⟨d, hd, hdG⟩ := exists_between hlt
  have hd1 : d < 1 := hdG.trans_le (CodegreeDensity.density_le_one hG)
  have hup := CodegreeDensity.density_le_of_eventually_embeds hG
    (eventually_embeds_gadget F C hF hC hFC r hd1 hd)
  exact (not_le_of_gt hdG) hup

end SingletonTransfer.Direct
