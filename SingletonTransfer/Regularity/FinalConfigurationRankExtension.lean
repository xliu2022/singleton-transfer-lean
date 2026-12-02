module

public import SingletonTransfer.Regularity.FinalConfigurationHostApproximation
public import SingletonTransfer.Regularity.AbsorbedColourRegularity
public import SingletonTransfer.Regularity.DecodedRankExtension

/-!
# One host approximation for every permitted final rank continuation

A finite set of final configurations is prescribed as a function of the
coarse face-size vector. Each configuration specifies the entire target
alphabet, all requested rank errors, the test count, and the balance
budget. One actual host approximation and one absorbed hierarchy support
all those continuations simultaneously. A final configuration can therefore
be selected after the common host approximation has been constructed.

The source tolerance for each configuration is fixed pointwise before
host regularization. Finite minima supply the common source schedule;
finite maxima supply the class-order threshold after the host size bound.
Neither the requested errors nor the parameter schedules need be monotone.

The continuation still needs a regular balanced lower prefix, together
with an actual sufficiently accurate decoder for the absorbed hierarchy.
The theorem neither constructs that prefix nor bounds possible final
configurations of an unconstructed multirank hierarchy.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe v w

attribute [local instance] Classical.propDecidable

local instance finalConfigurationRankFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- The same actual coarse/fine pair, absorbed hierarchy, and recoloured
source support every permitted final configuration and every compatible
regular balanced prefix at that configuration. The final rank is exactly
equitable on each prefix boundary, and its total decoding loss includes
the initial host recolouring. -/
theorem exists_joint_final_configuration_rank_extension_bound
    (r c m : ℕ) (a : ℕ → ℕ) (hr : 1 ≤ r) (hc : 0 < c)
    {ν : ℝ} (hν : 0 < ν)
    (Z : Type w) (allowed : (Face r (Fin m) → ℕ) → Finset Z)
    (b : (Face r (Fin m) → ℕ) → Z → ℕ → ℕ)
    (δ : (Face r (Fin m) → ℕ) → Z → ℕ → ℝ)
    (q : (Face r (Fin m) → ℕ) → Z → ℕ)
    (σ σ' : (Face r (Fin m) → ℕ) → Z → ℝ)
    (hσ : ∀ s z, σ s z < 1) (hb1 : ∀ s z, b s z 1 = 1)
    (hb : ∀ s z j, j ∈ Finset.Icc 2 (r + 1) → 0 < b s z j)
    (hq : ∀ s z, 0 < q s z)
    (hδ : ∀ s z j, j ∈ Finset.Icc 2 r → 0 ≤ δ s z j)
    (hnew : ∀ s z, 0 < δ s z (r + 1))
    (hbalanceBudget : ∀ s z,
      σ s z + (m.choose (r + 1) : ℝ) * δ s z (r + 1) *
        Fintype.card (Profile (Fin m) (r + 1) (b s z)) ≤ σ' s z) :
    ∃ τ : (Face r (Fin m) → ℕ) → Z → ℝ,
      ∃ ω : (Face r (Fin m) → ℕ) → ℝ,
      (∀ s z, 0 < τ s z) ∧ (∀ s, 0 < ω s) ∧
      ∃ T : ℕ, 0 < T ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V r a)
            (f : ∀ e : Face (r + 1) (Fin m), LocalVertices V e.val → Fin c),
            ∃ (A B : FacePartition (r + 1) (Fin m) V)
              (C : Labeling V r (absorbedAlphabet a (r + 1) T))
              (g : ∀ e : Face (r + 1) (Fin m), LocalVertices V e.val → Fin c),
              A.CapturesHierarchy P₀ ∧ B.CapturesHierarchy P₀ ∧ B.Refines A ∧
              (∀ X, A.size X ≤ T) ∧ (∀ X, B.size X ≤ T) ∧ C.Refines P₀ ∧
              (∀ X : ↥(completeFaces (I := Fin m) r), X.val.card < r →
                ∀ x, (C.label X x).val = (P₀.label X x).val) ∧
              (∀ e x, fiber (C.restrict e.val) (ofAssignment (C.restrict e.val) x) =
                A.cell e (A.profile e x)) ∧
              (∀ j e, B.badMass e (labelCell (f e) j)
                (max 1 ((allowed A.size).sup (q A.size))) (ω A.size) < ω A.size) ∧
              B.familyEnergy (fun j e => labelCell (f e) j) -
                A.familyEnergy (fun j e => labelCell (f e) j) ≤
                  (ν / (2 * ((c : ℝ) + 1))) ^ 2 ∧
              (∀ z, z ∈ allowed A.size → ∀ e p j,
                RegularOn ((relation C p e.val).filter (fun x => g e x = j))
                  (relation C p e.val) (FacePartition.FaceTest (q A.size z) e)
                  (relativeDensity ((relation C p e.val).filter (fun x => g e x = j))
                    (relation C p e.val)) (τ A.size z)) ∧
              (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ (r + 1)) ∧
              (∀ z, z ∈ allowed A.size →
                ∀ (Q : Labeling V r (b A.size z))
                  (D : ∀ Y : ↥(completeFaces (I := Fin m) r),
                    Profile Y.val r (b A.size z) →
                      Fin (absorbedAlphabet a (r + 1) T Y.val.card)),
                  RegularCells Q (fun _ => q A.size z) (δ A.size z) →
                  BalancedProfiles Q (σ A.size z) →
                  (∀ Y, ((changedLabels (C.label Y)
                    (fun x => D Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
                      τ A.size z * Fintype.card (LocalVertices V Y.val)) →
                  ∃ (R : Labeling V (r + 1) (b A.size z))
                    (decode : ∀ e : Face (r + 1) (Fin m),
                      Profile e.val r (b A.size z) → Fin (b A.size z (r + 1)) → Fin c),
                    R.truncate (Nat.le_succ r) = Q ∧
                    RegularCells R (fun _ => q A.size z) (δ A.size z) ∧
                    ApproxEquitableCells R (δ A.size z) ∧
                    BalancedProfiles R (σ' A.size z) ∧
                    (∀ e p j, ((relation Q p e.val).filter
                      (fun x => R.topLabel e x = j)).card =
                        equitableTarget (relation Q p e.val).card (b A.size z (r + 1)) j) ∧
                    (∀ e p, (((relation Q p e.val).filter
                      (fun x => g e x ≠ decode e (restrictProfile p e.val)
                        (R.topLabel e x))).card : ℝ) ≤
                          (2 * c / b A.size z (r + 1) : ℝ) * (relation Q p e.val).card) ∧
                    (∀ e, ((changedLabels (g e) (fun x =>
                      decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                        (2 * c / b A.size z (r + 1) : ℝ) *
                          Fintype.card (LocalVertices V e.val)) ∧
                    (∀ e, ((changedLabels (f e) (fun x =>
                      decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                        (ν + 2 * c / b A.size z (r + 1) : ℝ) * (n : ℝ) ^ (r + 1))) := by
  have hbase (s : Face r (Fin m) → ℕ) (z : Z) :=
    exists_uniform_decoded_rank_extension_bound.{0, v}
      r c (q s z) (Fin m) (b s z) (δ s z) (hσ s z) hr hc (hb1 s z) (hb s z) (hq s z)
      (hδ s z) (hnew s z) (by simpa only [Fintype.card_fin] using hbalanceBudget s z)
  choose τ hτ threshold _hthreshold hstep using hbase
  obtain ⟨ω, hω, T, hT, N₀, hN₀, hhost⟩ :=
    exists_host_colour_regular_approximation_for_final_configurations.{v, w}
      c (r + 1) m a hc (by omega) hν Z allowed τ (fun s z _ => hτ s z)
      (fun s _ z => q s z) (fun s _ z _ => hq s z)
  let threshold₀ (s : Face r (Fin m) → ℕ) : ℕ := (allowed s).sup (threshold s)
  let N := max N₀ (testScheduleBound threshold₀ T)
  refine ⟨τ, ω, hτ, hω, T, hT, N, hN₀.trans_le (Nat.le_max_left _ _), ?_⟩
  intro n hn V instV hsize P₀ f
  let : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp (by
    rw [hsize i]
    exact hN₀.trans_le ((Nat.le_max_left _ _).trans hn))
  obtain ⟨A, B, g, hA₀, hB₀, hBA, hA, hB, hweak, hgap, hregular, hfg⟩ :=
    hhost n ((Nat.le_max_left _ _).trans hn) V hsize P₀ f
  let C : Labeling V r (absorbedAlphabet a (r + 1) T) := P₀.absorbFacePartition A hA
  have hsource : ∀ z, z ∈ allowed A.size →
      ∀ (e : Face (r + 1) (Fin m))
        (p : Profile (Fin m) r (absorbedAlphabet a (r + 1) T)) (j : Fin c),
      RegularOn ((relation C p e.val).filter (fun x => g e x = j))
        (relation C p e.val) (FacePartition.FaceTest (q A.size z) e)
        (relativeDensity ((relation C p e.val).filter (fun x => g e x = j))
          (relation C p e.val)) (τ A.size z) := by
    intro z hz e p j
    convert regularOn_colour_absorbed_relation (k := r + 1) P₀ A hA hA₀ (by omega) g
      (q A.size z) (hτ A.size z).le (hregular z hz) e p j using 1
    · ext x
      simp only [C, Finset.mem_filter]
    · congr 1
      ext x
      simp only [C, Finset.mem_filter]
  refine ⟨A, B, C, g, hA₀, hB₀, hBA, hA, hB,
    absorbFacePartition_refines (k := r + 1) P₀ A hA hA₀, ?_, ?_, hweak, hgap,
    hsource, hfg, ?_⟩
  · intro X hX x
    change ((P₀.absorbFacePartition A hA).label X x).val = (P₀.label X x).val
    rw [label_absorbFacePartition_lower (k := r + 1) P₀ A hA X hX x]
    rfl
  · exact fun e x => fiber_absorbFacePartition_eq_cell (k := r + 1) P₀ A hA hA₀ (by omega) e x
  · intro z hz Q D hQregular hQbalance hdecode
    have horder : threshold A.size z ≤ n :=
      (Finset.le_sup (f := threshold A.size) hz).trans
        ((testSchedule_le threshold₀ A.size hA).trans ((Nat.le_max_right _ _).trans hn))
    obtain ⟨R, decode, htrunc, hRregular, hRequitable, hRbalance, hRsize,
        hlocal, hglobal⟩ :=
      hstep A.size z n horder V hsize (absorbedAlphabet a (r + 1) T)
        C Q D hQregular hQbalance hdecode g (by
          intro e p j
          convert hsource z hz e p j using 1
          · ext x
            simp only [Finset.mem_filter]
          · congr 1
            ext x
            simp only [Finset.mem_filter])
    refine ⟨R, decode, htrunc, hRregular, hRequitable, hRbalance, ?_,
      ?_, hglobal, ?_⟩
    · intro e p j
      convert hRsize e p j using 1
      congr 1
      ext x
      simp only [Finset.mem_filter]
    · intro e p
      convert hlocal e p using 1
      apply congrArg (fun E : Finset (LocalVertices V e.val) => (E.card : ℝ))
      ext x
      simp only [Finset.mem_filter]
    · intro e
      have hcard : (Fintype.card (LocalVertices V e.val) : ℝ) = (n : ℝ) ^ (r + 1) := by
        rw [LocalVertices.card_eq_pow hsize, e.property, Nat.cast_pow]
      have hfg' : ((changedLabels (f e) (g e)).card : ℝ) ≤
          ν * Fintype.card (LocalVertices V e.val) := by
        simpa only [hcard] using hfg e
      have hfinal := decoded_label_comp_error_bound_same_base
        (fun _ : LocalVertices V e.val => ()) (f e) (g e)
        (fun x => decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))
        (fun _ x => x) (fun _ x => x) Finset.univ
        (by simpa only [Finset.inter_univ, Finset.card_univ] using hfg')
        (by simpa only [Finset.inter_univ, Finset.card_univ] using hglobal e)
      simpa only [Finset.inter_univ, Finset.card_univ, hcard] using hfinal

end SingletonTransfer.Regularity.ComplexPartition
