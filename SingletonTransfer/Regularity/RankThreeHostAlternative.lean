module

public import SingletonTransfer.Regularity.RankThreeSourceEnergyAlternative
public import SingletonTransfer.Regularity.RankThreeColourApproximation
public import SingletonTransfer.Regularity.RankExtensionRecovery

/-!
# A genuine rank-three extension or a quantified raw energy increment

The original triple source is arbitrary. The successful branch constructs
both its compatible recolouring and the actual new rank, retaining exactly
the supplied pair hierarchy. The other branch exhibits an actual bounded
refinement and an average energy increment on the unchanged original source.
No regular source, small raw gap, or completed rank-three hierarchy is an
input hypothesis.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition

universe u v

attribute [local instance] Classical.propDecidable

private theorem edit_triangle {X C : Type*} [Fintype X] [DecidableEq X]
    (f g h : X → C) :
    ((changedLabels f h).card : ℝ) ≤ (changedLabels f g).card + (changedLabels g h).card := by
  have hsub : changedLabels f h ⊆ changedLabels f g ∪ changedLabels g h := by
    intro x hx
    by_cases hfg : f x = g x
    · exact Finset.mem_union_right _ ((mem_changedLabels g h x).mpr
        (by simpa only [hfg] using (mem_changedLabels f h x).mp hx))
    · exact Finset.mem_union_left _ ((mem_changedLabels f g x).mpr hfg)
  exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Source tolerance precedes the lower alphabet, tests and index bound.
The actual bounded alternative either extends the same pair hierarchy to
a regular approximately equitable balanced rank-three hierarchy, with a
decoder for the original source, or returns a strict average raw energy
gain. Only the new rank enters the explicit balance budget. -/
theorem exists_rankThree_extension_or_average_energy_increment
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ δsrc : ℝ, 0 < δsrc ∧
      ∀ (a : ℕ → ℕ) (δ : ℕ → ℝ),
        a 1 = 1 → 0 < a 2 → a 3 = M → 0 ≤ δ 2 → δ 3 = γ →
        ∀ σ : ℝ, σ < 1 →
          ∃ δraw : ℝ, 0 < δraw ∧ ∀ q t : ℕ, 0 < q →
            ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧
              ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
              ∀ n : ℕ, N ≤ n →
                ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)],
                  (∀ i, Fintype.card (V i) = n) →
                  ∀ σ' : ℝ,
                    σ + ((Fintype.card I).choose 3 : ℝ) * δ 3 *
                      Fintype.card (Profile I 3 a) ≤ σ' →
                    ∀ P : Labeling V 2 a,
                      RegularCells P (fun _ => q) δ → BalancedProfiles P σ →
                      ∀ f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c,
                        ∃ A : FacePartition 3 I V,
                          A.Refines (P.asFacePartition (k := 3)) ∧ A.CapturesHierarchy P ∧
                          (∀ X, A.size X ≤ T) ∧
                          (∀ j e, A.badMass e (labelCell (f e) j) q δraw < δraw) ∧
                          ((ν / ((c : ℝ) + 1)) ^ 2 * Fintype.card (Face 3 I) <
                              A.familyEnergy (fun j e => labelCell (f e) j) -
                                hierarchyColourEnergy P f ∨
                            ∃ (R : Labeling V 3 a)
                              (decode : ∀ e : Face 3 I, Profile e.val 2 a → Fin (a 3) → Fin c)
                              (g : ∀ e : Face 3 I, LocalVertices V e.val → Fin c),
                              (∀ e p, (relation P p e.val).Nonempty → ∀ j,
                                RegularOn ((relation P p e.val).filter (fun x => g e x = j))
                                  (relation P p e.val) (FaceTest q e)
                                  (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
                                    (relation P p e.val)) δsrc) ∧
                              R.truncate (by decide : 2 ≤ 3) = P ∧
                              RegularCells R (fun _ => q) δ ∧ ApproxEquitableCells R δ ∧
                              BalancedProfiles R σ' ∧ (EquitableCells P → EquitableCells R) ∧
                              (∀ e p j, ((relation P p e.val).filter
                                (fun x => R.topLabel e x = j)).card =
                                  equitableTarget (relation P p e.val).card (a 3) j) ∧
                              (∀ e p, (((relation P p e.val).filter
                                (fun x => g e x ≠ decode e (restrictProfile p e.val)
                                  (R.topLabel e x))).card : ℝ) ≤
                                    (2 * c / a 3 : ℝ) * (relation P p e.val).card) ∧
                              ((∑ e, ((changedLabels (f e) (g e)).card : ℝ)) ≤
                                ν * Fintype.card (Face 3 I) * (n : ℝ) ^ 3) ∧
                              (∑ e, ((changedLabels (f e) (fun x =>
                                decode e (ofAssignment (P.restrict e.val) x)
                                  (R.topLabel e x))).card : ℝ)) ≤
                                    (ν + 2 * c / a 3) *
                                      Fintype.card (Face 3 I) * (n : ℝ) ^ 3) := by
  obtain ⟨δsrc, hδsrc, hbefore⟩ :=
    exists_rankThree_colour_approximation_before_index_tests.{u, v} c M hc hM hγ
  refine ⟨δsrc, hδsrc, ?_⟩
  intro a δ ha1 ha2 ha3 hδ2 hδ3 σ hσ
  obtain ⟨δraw, hδraw, hraw⟩ :=
    exists_rankThree_source_or_average_energy_increment.{u, v}
      c a hc ha1 ha2 hσ hδsrc hν
  refine ⟨δraw, hδraw, ?_⟩
  intro q t hq
  obtain ⟨T, hT, Nraw, hNraw, hsource⟩ := hraw q t hq
  obtain ⟨Nsplit, _hNsplit, hsplit⟩ := hbefore a δ ha1 ha2 ha3 hδ2 hδ3 q t hq σ hσ
  refine ⟨T, hT, max Nraw Nsplit, hNraw.trans_le (Nat.le_max_left _ _), ?_⟩
  intro I instI instOrder hI n hn V instV instNonempty hsize σ' hbudget P hreg hbalance f
  obtain ⟨A, hAP, hcapture, hsizeA, hweak, hchoice⟩ :=
    hsource I hI n ((Nat.le_max_left _ _).trans hn) V hsize P hbalance f
  refine ⟨A, hAP, hcapture, hsizeA, hweak, ?_⟩
  rcases hchoice with hgain | ⟨g, hgreg, hedit⟩
  · exact Or.inl hgain
  · right
    obtain ⟨R, decode, htrunc, hRreg, hReq, hRbalance, hRsize, hlocal, hglobal⟩ :=
      hsplit I hI n ((Nat.le_max_right _ _).trans hn) V hsize σ' hbudget P hreg hbalance g hgreg
    have hRexact : EquitableCells P → EquitableCells R := by
      intro hPexact
      apply EquitableCells.of_truncate_and_top_sizes (r := 2) R
      · simpa only [htrunc] using hPexact
      · intro p e j
        simpa only [htrunc] using hRsize e p j
    refine ⟨R, decode, g, hgreg, htrunc, hRreg, hReq, hRbalance, hRexact,
      hRsize, hlocal, hedit, ?_⟩
    have hsecond (e : Face 3 I) :
        ((changedLabels (g e) (fun x => decode e (ofAssignment (P.restrict e.val) x)
          (R.topLabel e x))).card : ℝ) ≤ (2 * c / a 3 : ℝ) * (n : ℝ) ^ 3 := by
      have hcard : Fintype.card (LocalVertices V e.val) = n ^ 3 := by
        simpa only [e.property] using LocalVertices.card_eq_pow hsize e.val
      simpa only [hcard, Nat.cast_pow] using hglobal e
    calc
      _ ≤ ∑ e : Face 3 I, (((changedLabels (f e) (g e)).card : ℝ) +
          (changedLabels (g e) (fun x => decode e (ofAssignment (P.restrict e.val) x)
            (R.topLabel e x))).card) :=
        Finset.sum_le_sum (fun e _ => edit_triangle (f e) (g e) _)
      _ = (∑ e, ((changedLabels (f e) (g e)).card : ℝ)) +
          ∑ e, ((changedLabels (g e) (fun x => decode e (ofAssignment (P.restrict e.val) x)
            (R.topLabel e x))).card : ℝ) := Finset.sum_add_distrib
      _ ≤ ν * Fintype.card (Face 3 I) * (n : ℝ) ^ 3 +
          ∑ _e : Face 3 I, (2 * c / a 3 : ℝ) * (n : ℝ) ^ 3 :=
        add_le_add hedit (Finset.sum_le_sum (fun e _ => hsecond e))
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end SingletonTransfer.Regularity.ComplexPartition
