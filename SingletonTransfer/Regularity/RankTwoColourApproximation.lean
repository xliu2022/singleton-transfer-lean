module

public import SingletonTransfer.Regularity.TotalColourApproximation
public import SingletonTransfer.Regularity.UnaryBoundaryRelations
public import SingletonTransfer.Regularity.ApproxEquitableCells

/-!
# An actual regular equitable pair hierarchy from regular source colours

The unary layer is constructed using its unique label. All pair boundaries
are therefore full assignment spaces. Independently constructed pair
labels and decoders assemble into the same hierarchy whose regularity,
exact equitable sizes, profile balance, and actual decoding errors are
proved here.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- The pair hierarchy is constructed without a supplied unary prefix.
The source tolerance precedes the test count and numerical index bound;
the size cutoff also precedes the actual index type. -/
theorem exists_rankTwo_colour_approximation_before_index_tests
    (c : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q t : ℕ, 0 < q →
      ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ f : ∀ e : Face 2 I, LocalVertices V e.val → Fin c,
              (∀ e j, RegularOn (labelCell (f e) j) Finset.univ
                (FacePartition.FaceTest q e)
                (relativeDensity (labelCell (f e) j) Finset.univ) δ) →
              ∃ (Q : Labeling V 2 a)
                (decode : ∀ _e : Face 2 I, Fin (a 2) → Fin c),
                Q.truncate (by omega : 1 ≤ 2) = Labeling.rankOne V ha1 ∧
                RegularCells Q (fun _ => q) (fun _ => γ) ∧
                EquitableCells Q ∧ ApproxEquitableCells Q (fun _ => γ) ∧
                BalancedProfiles Q
                  (((Fintype.card I).choose 2 : ℝ) * γ *
                    (a 2 : ℝ) ^ (Fintype.card I).choose 2) ∧
                (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                (∀ e, ((changedLabels (f e) (decode e ∘ Q.topLabel e)).card : ℝ) ≤
                  (2 * c / a 2 : ℝ) * (n : ℝ) ^ 2) := by
  obtain ⟨δ, hδ, hsplit⟩ :=
    RandomSplit.exists_total_colour_approximation_before_index_tests.{u, v}
      c (a 2) hc ha2 hγ
  refine ⟨δ, hδ, ?_⟩
  intro q t hq
  obtain ⟨N, hN, hNspec⟩ := hsplit 2 q t (by omega)
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV hsize f hsource
  let : DecidableEq I := Classical.decEq I
  have hlocal (e : Face 2 I) :=
    hNspec I hI n hn V hsize e (f e) (hsource e)
  choose L decode hLsize hLreg hLne hLedit using hlocal
  let P : Labeling V 1 a := Labeling.rankOne V ha1
  let Q : Labeling V 2 a := P.extend L
  have hcell (p : Profile I 1 a) (e : Face 2 I) (j : Fin (a 2)) :
      (relation P p e.val).filter (fun x => L e x = j) = labelCell (L e) j := by
    rw [relation_rankOne_eq_univ P ha1]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_labelCell]
  have htop (e : Face 2 I) : Q.topLabel e = L e := by
    funext x
    exact Labeling.topLabel_extend P L e x
  have hreg : RegularCells Q (fun _ => q) (fun _ => γ) := by
    apply RegularCells.extend P L (fun _ => q) (fun _ => γ)
      (RegularCells.of_rank_le_one P _ _ le_rfl)
    intro p e j _
    rw [hcell, relation_rankOne_eq_univ P ha1]
    exact hLreg e j
  have heq : EquitableCells Q := by
    apply EquitableCells.extend P L (EquitableCells.of_rank_le_one P le_rfl)
    intro p e j
    have hcard : (Finset.univ : Finset (LocalVertices V e.val)).card = n ^ 2 := by
      rw [Finset.card_univ, LocalVertices.card_eq_pow hsize, e.property]
    rw [hcell, relation_rankOne_eq_univ P ha1, hcard]
    exact hLsize e j
  have happ : ApproxEquitableCells Q (fun _ => γ) :=
    hreg.approxEquitableCells
      (by intro j hj; have : j = 2 := by have := Finset.mem_Icc.mp hj; omega
          simpa only [this] using ha2)
      (fun _ _ _ => hq) (fun _ _ => hγ.le)
  have hbalance : BalancedProfiles Q
      (((Fintype.card I).choose 2 : ℝ) * γ *
        (a 2 : ℝ) ^ (Fintype.card I).choose 2) := by
    apply balancedProfiles_succ_of_regularCells Q (fun _ => q) (fun _ => γ)
      (r := 1) le_rfl ha2 (fun _ _ => hq) hγ.le hreg
      (σ := 0)
    · exact balancedProfiles_rankOne _ ha1
    · rw [zero_add, card_profile_rankTwo I a ha1, Nat.cast_pow]
  refine ⟨Q, decode, P.truncate_extend L, hreg, heq, happ, hbalance, ?_, ?_⟩
  · intro e j
    rw [htop]
    exact hLne e j
  · intro e
    rw [htop]
    exact hLedit e

end SingletonTransfer.Regularity.ComplexPartition
