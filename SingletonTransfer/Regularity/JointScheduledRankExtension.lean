module

public import SingletonTransfer.Regularity.JointHostColourApproximation
public import SingletonTransfer.Regularity.AbsorbedColourRegularity
public import SingletonTransfer.Regularity.DecodedRankExtension

/-!
# Joint host approximation with an output-dependent next-rank continuation

The next prefix alphabet, all rank errors, its balance bounds, and its test
count may be arbitrary prescribed functions of the actual coarse face-size
vector. Their source and decoding tolerances are chosen pointwise before
host regularization. A finite-box maximum then chooses one class-order
threshold after the uniform coarse/fine bound, with no monotonicity premise.

From arbitrary initial labels and source colours the theorem constructs the
same coarse/fine partitions, absorbed hierarchy, and regular colour family.
That source then extends every regular balanced prefix with the scheduled
alphabet and the stated actual decoding error. Source regularity, energy
closeness, polyad volumes, and the coarse/fine partitions are not inputs.

The balanced decoded prefix is still a premise of the continuation. This is
not a construction of that prefix or a full multirank regularity theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe v

attribute [local instance] Classical.propDecidable

local instance scheduledRankFinDecidableEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- Host regularization and actual next-rank approximation share one source
family and one absorbed hierarchy. All downstream numerical parameters may
be scheduled by the actual coarse size, before its bound is constructed.
Only a compatible regular balanced prefix remains to be supplied later. -/
theorem exists_joint_scheduled_rank_extension_bound
    (r c m : ℕ) (a : ℕ → ℕ) (hr : 1 ≤ r) (hc : 0 < c)
    {ν : ℝ} (hν : 0 < ν)
    (b : (Face r (Fin m) → ℕ) → ℕ → ℕ)
    (δ : (Face r (Fin m) → ℕ) → ℕ → ℝ)
    (q : (Face r (Fin m) → ℕ) → ℕ)
    (σ σ' : (Face r (Fin m) → ℕ) → ℝ)
    (hσ : ∀ s, σ s < 1) (hb1 : ∀ s, b s 1 = 1)
    (hb : ∀ s j, j ∈ Finset.Icc 2 (r + 1) → 0 < b s j)
    (hq : ∀ s, 0 < q s)
    (hδ : ∀ s j, j ∈ Finset.Icc 2 r → 0 ≤ δ s j)
    (hnew : ∀ s, 0 < δ s (r + 1))
    (hbalanceBudget : ∀ s, σ s + (m.choose (r + 1) : ℝ) * δ s (r + 1) *
      Fintype.card (Profile (Fin m) (r + 1) (b s)) ≤ σ' s) :
    ∃ τ ω : (Face r (Fin m) → ℕ) → ℝ,
      (∀ s, 0 < τ s) ∧ (∀ s, 0 < ω s) ∧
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
              (∀ j e, B.badMass e (labelCell (f e) j) (q A.size) (ω A.size) < ω A.size) ∧
              B.familyEnergy (fun j e => labelCell (f e) j) -
                A.familyEnergy (fun j e => labelCell (f e) j) ≤
                  (ν / (2 * ((c : ℝ) + 1))) ^ 2 ∧
              (∀ e p j,
                RegularOn ((relation C p e.val).filter (fun x => g e x = j))
                  (relation C p e.val) (FacePartition.FaceTest (q A.size) e)
                  (relativeDensity ((relation C p e.val).filter (fun x => g e x = j))
                    (relation C p e.val)) (τ A.size)) ∧
              (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ (r + 1)) ∧
              (∀ (Q : Labeling V r (b A.size))
                (D : ∀ Y : ↥(completeFaces (I := Fin m) r),
                  Profile Y.val r (b A.size) →
                    Fin (absorbedAlphabet a (r + 1) T Y.val.card)),
                RegularCells Q (fun _ => q A.size) (δ A.size) →
                BalancedProfiles Q (σ A.size) →
                (∀ Y, ((changedLabels (C.label Y)
                  (fun x => D Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
                    τ A.size * Fintype.card (LocalVertices V Y.val)) →
                ∃ (R : Labeling V (r + 1) (b A.size))
                  (decode : ∀ e : Face (r + 1) (Fin m),
                    Profile e.val r (b A.size) → Fin (b A.size (r + 1)) → Fin c),
                  R.truncate (Nat.le_succ r) = Q ∧
                  RegularCells R (fun _ => q A.size) (δ A.size) ∧
                  ApproxEquitableCells R (δ A.size) ∧ BalancedProfiles R (σ' A.size) ∧
                  (∀ e p j, ((relation Q p e.val).filter
                    (fun x => R.topLabel e x = j)).card =
                      equitableTarget (relation Q p e.val).card (b A.size (r + 1)) j) ∧
                  (∀ e p, (((relation Q p e.val).filter
                    (fun x => g e x ≠ decode e (restrictProfile p e.val)
                      (R.topLabel e x))).card : ℝ) ≤
                        (2 * c / b A.size (r + 1) : ℝ) * (relation Q p e.val).card) ∧
                  (∀ e, ((changedLabels (g e) (fun x =>
                    decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                      (2 * c / b A.size (r + 1) : ℝ) *
                        Fintype.card (LocalVertices V e.val)) ∧
                  (∀ e, ((changedLabels (f e) (fun x =>
                    decode e (ofAssignment (Q.restrict e.val) x) (R.topLabel e x))).card : ℝ) ≤
                      (ν + 2 * c / b A.size (r + 1) : ℝ) * (n : ℝ) ^ (r + 1))) := by
  have hbase (s : Face r (Fin m) → ℕ) :=
    exists_uniform_decoded_rank_extension_bound.{0, v}
      r c (q s) (Fin m) (b s) (δ s) (hσ s) hr hc (hb1 s) (hb s) (hq s)
      (hδ s) (hnew s) (by simpa only [Fintype.card_fin] using hbalanceBudget s)
  choose τ hτ threshold _hthreshold hstep using hbase
  obtain ⟨ω, hω, T, hT, N₀, hN₀, hhost⟩ :=
    exists_host_colour_regular_approximation_bound.{v} c (r + 1) m a hc (by omega)
      hν τ hτ (fun s _ => q s) (fun s _ => hq s)
  let N := max N₀ (testScheduleBound threshold T)
  refine ⟨τ, ω, hτ, hω, T, hT, N, hN₀.trans_le (Nat.le_max_left _ _), ?_⟩
  intro n hn V instV hsize P₀ f
  let : ∀ i, Nonempty (V i) := fun i => Fintype.card_pos_iff.mp (by
    rw [hsize i]
    exact hN₀.trans_le ((Nat.le_max_left _ _).trans hn))
  obtain ⟨A, B, g, hA₀, hB₀, hBA, hA, hB, hweak, hgap, hregular, hfg⟩ :=
    hhost n ((Nat.le_max_left _ _).trans hn) V hsize P₀ f
  let C : Labeling V r (absorbedAlphabet a (r + 1) T) := P₀.absorbFacePartition A hA
  have hsource : ∀ (e : Face (r + 1) (Fin m))
      (p : Profile (Fin m) r (absorbedAlphabet a (r + 1) T)) (j : Fin c),
      RegularOn ((relation C p e.val).filter (fun x => g e x = j))
        (relation C p e.val) (FacePartition.FaceTest (q A.size) e)
        (relativeDensity ((relation C p e.val).filter (fun x => g e x = j))
          (relation C p e.val)) (τ A.size) := by
    intro e p j
    convert regularOn_colour_absorbed_relation (k := r + 1) P₀ A hA hA₀ (by omega) g
      (q A.size) (hτ A.size).le hregular e p j using 1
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
  · intro Q D hQregular hQbalance hdecode
    have horder : threshold A.size ≤ n :=
      (testSchedule_le threshold A.size hA).trans ((Nat.le_max_right _ _).trans hn)
    obtain ⟨R, decode, htrunc, hRregular, hRequitable, hRbalance, hRsize,
        hlocal, hglobal⟩ :=
      hstep A.size n horder V hsize (absorbedAlphabet a (r + 1) T)
        C Q D hQregular hQbalance hdecode g (by
          intro e p j
          convert hsource e p j using 1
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
