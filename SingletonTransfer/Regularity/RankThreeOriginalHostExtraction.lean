module

public import SingletonTransfer.Regularity.OriginalHostTripleDensity
public import SingletonTransfer.Regularity.RankThreeReducedDensity
public import SingletonTransfer.Regularity.PairHostGeometry

/-!
# Final original-host counts and reduced extraction

The original edge-colour source is identified pointwise. Its density
estimate follows from the original host coordinate tests with the explicit
absolute-error conversion. The actual source-success theorem then supplies
a dense restriction of the same regular reduced graph whose forbidden
copies have already been excluded by actual strong embedding.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition PartiteComplex LocalVertices FacePartition

universe u v w z t

attribute [local instance] Classical.propDecidable

/-- Equal initial blocks retain at least half the vertices once one
positive block fits. This is exact integer division, including remainders. -/
theorem original_order_le_twice_equal_blocks (n m : ℕ) (hm : 0 < m)
    (hblocks : 0 < n / m) : n ≤ 2 * (m * (n / m)) := by
  have hmod : n % m < m := Nat.mod_lt n hm
  have hdecomp := Nat.mod_add_div n m
  have hmorder : m ≤ m * (n / m) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1 ≤ n / m from hblocks)
  omega

namespace PairHostGeometry

variable {Host : Type u} [Fintype Host] [DecidableEq Host]

omit [DecidableEq Host] in
/-- Half retention and the actual final index bound control every final
cluster size relative to the original ambient order. -/
theorem original_order_le_four_final_order (S : PairHostGeometry.{v, u} Host)
    {n U : ℕ} (hhalf : (n : ℝ) ≤ 2 * Fintype.card Host)
    (hdiscard : S.DiscardBudget (1 / 2)) (hbound : S.complexity ≤ U) :
    (n : ℝ) ≤ 4 * (U : ℝ) * S.order := by
  have hretained := S.retained_card_ge hdiscard
  rw [S.total_card, Nat.cast_mul] at hretained
  have hindex : (Fintype.card S.Index : ℝ) ≤ U := by
    exact_mod_cast S.index_card_le_complexity.trans hbound
  have hmul := mul_le_mul_of_nonneg_right hindex (Nat.cast_nonneg S.order)
  nlinarith only [hhalf, hretained, hmul]

end PairHostGeometry

namespace ComplexPartition

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] [DecidableEq (Sigma V)]
  {Host : Type w} [Fintype Host] [DecidableEq Host]
  {ι : Type z} {C : ι → Type t} [∀ i, DecidableEq (C i)]
  {a : ℕ → ℕ} {q n m : ℕ}

omit [DecidableEq (Sigma V)] [∀ i, DecidableEq (C i)] in
/-- Actual original-source geometry gives a dense forbidden-free reduced
restriction. Every density test and every retained edge refers to the
original host through its displayed injective vertex map. -/
theorem exists_rankThree_reduced_of_original_source
    (F : ∀ i, KGraph 3 (C i)) (G : KGraph 3 Host) (embed : Sigma V ↪ Host)
    (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin 2)
    (hf : ∀ e, f e = fun x => OriginalHost.edgeColour G ((toEdge x).image embed))
    {d error γ ν ε θ σ β τ κ : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer 3) d error)
    (hs : RankThreeSourceSuccess P f q γ ν n)
    (hb : BalancedProfiles P σ) (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) (hτ : 0 ≤ τ) (hdτ : τ ≤ d)
    (hm : 3 ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose 3 : ℝ) * (ν / θ) < β)
    (herror : error * (Fintype.card Host : ℝ) ^ 3 ≤ κ * (n : ℝ) ^ 3)
    (hfree : ReducedGraph.FreeFamily F
      ((P.pairFacePartition ha2 (hb.topLabel_surjective hσ)).regularReduced
        (fun _ => Finset.univ) (fun X => hostRelation (G.clone embed) X.val)
        (fun X _ => FaceTest q X) ε τ)) :
    ∃ R : ReducedGraph 3 (Fin m),
      R.UniformDense ((d - τ - κ - β) / (1 + σ)) ∧ ReducedGraph.FreeFamily F R := by
  have hlabel (e : Face 3 I) : labelCell (f e) 1 = hostRelation (G.clone embed) e.val := by
    ext x
    simp only [mem_labelCell, hf, OriginalHost.edgeColour_eq_one,
      mem_hostRelation, KGraph.mem_clone, card_toEdge, e.property, true_and]
  have hcounts (e : Face 3 I) :
      d * (n : ℝ) ^ 3 - κ * (n : ℝ) ^ 3 ≤ (labelCell (f e) 1).card := by
    have hcount := originalHost_triple_count_of_equal_classes G hG embed hsize e
    have hcount' : d * (n : ℝ) ^ 3 - error * (Fintype.card Host : ℝ) ^ 3 ≤
        (labelCell (f e) 1).card := by
      convert hcount using 1
      congr 2
      ext x
      simp only [mem_labelCell, hf, OriginalHost.edgeColour_eq_one,
        Finset.mem_filter, Finset.mem_univ, true_and]
    exact (sub_le_sub_left herror _).trans hcount'
  obtain ⟨χ, hχ⟩ := hs.exists_original_regularReduced_restriction
    P ha1 ha2 f 1 hb hσ0 hσ hn hsize hγε hε hθ hbudget hτ hdτ hm hmI hclean hcounts
  have hH : (fun e : Face 3 I => labelCell (f e) 1) =
      (fun e : Face 3 I => hostRelation (G.clone embed) e.val) := funext hlabel
  rw [hH] at hχ
  exact ⟨_, hχ, hfree.restrict χ⟩

end ComplexPartition
end SingletonTransfer.Regularity
