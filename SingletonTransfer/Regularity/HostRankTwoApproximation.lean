module

public import SingletonTransfer.Regularity.RankTwoHostSourceConstruction
public import SingletonTransfer.Regularity.ScheduledRankTwoApproximation
public import SingletonTransfer.Regularity.MonochromaticUnaryCapture
public import SingletonTransfer.Regularity.ParentSourceEditCounts

/-!
# An actual host-compatible regular equitable pair hierarchy

Starting from arbitrary old unary labels and arbitrary pair colours, the
host construction produces monochromatic child classes and a regular
source on those same classes. The actual pair splitter then constructs one
hierarchy and decoder. The final regularity, equitability, profile balance,
initial capture, retained vertex identities, and both actual edit counts
refer to that single construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition

universe u v

attribute [local instance] Classical.propDecidable

local instance hostRankTwoIndexDecEq (I : Type u) : DecidableEq I := Classical.decEq I

local instance hostRankTwoFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

local instance hostRankTwoSigmaDecEq {A : Type*} {B : A → Type*} :
    DecidableEq (Sigma B) := Classical.decEq _

/-- Fix an actual linear order on a finite index type by a finite equivalence. -/
@[instance_reducible] def finiteIndexLinearOrder (I : Type u) [Fintype I] : LinearOrder I :=
  LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective

/-- A fixed pair alphabet supports arbitrary later error and test
schedules at the actual final child count. Every output object is built
from the original host; no regular source or balanced prefix is supplied.
The two explicit edit terms charge the old host change and the final pair
decoder separately, so inherited errors receive no child-count multiplier. -/
theorem exists_host_rankTwo_approximation_bound
    (m c M : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hM : 0 < M)
    {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (η σ : ℕ → ℝ) (q : ℕ → ℕ)
    (hη : ∀ t, 0 < η t) (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (hq : ∀ t, 0 < q t) :
    ∃ U : ℕ, 0 < U ∧ ∀ D : ℕ, 0 < D →
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V 1 a)
            (f : ∀ e : Face 2 (Fin m), LocalVertices V e.val → Fin c),
            ∃ (b : ℕ → ℕ) (h : ℕ) (C : Labeling V 1 b)
              (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h),
              letI : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
              ∃ (Q : Labeling (VertexClass P) 2 (rankTwoAlphabet M))
                (decode : ∀ _e : Face 2 (Index P), Fin M → Fin c)
                (g : ∀ e : Face 2 (Fin m), LocalVertices V e.val → Fin c),
                C.Refines P₀ ∧ 0 < h ∧ D ∣ h ∧
                Fintype.card (Index P) ≤ U ∧ Function.Surjective (parent P) ∧
                Function.Injective (VertexRefinement.vertexMap
                  (parent P) (coordinateEmbedding P)) ∧
                Fintype.card (Sigma (VertexClass P)) +
                  (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                  ρ * Fintype.card (Sigma V) ∧
                (∀ d : Profile (Index P) 1 a,
                  (Q.truncate (by omega : 1 ≤ 2)).Refines
                    (P₀.parentPullback (parent P) (coordinateEmbedding P) d)) ∧
                RegularCells Q (fun _ => q (Fintype.card (Index P)))
                  (fun _ => η (Fintype.card (Index P))) ∧
                EquitableCells Q ∧
                ApproxEquitableCells Q (fun _ => η (Fintype.card (Index P))) ∧
                BalancedProfiles Q (σ (Fintype.card (Index P))) ∧
                (∀ p : Profile (Index P) 2 (rankTwoAlphabet M), (fiber Q p).Nonempty) ∧
                (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ 2) ∧
                (∀ e, ((changedLabels
                    (parentColourPullback (parent P) (coordinateEmbedding P) g ⟨0, hc⟩ e)
                    (decode e ∘ Q.topLabel e)).card : ℝ) ≤
                  (2 * c / M : ℝ) * (h : ℝ) ^ 2) ∧
                (colourEditCount
                    (parentColourPullback (parent P) (coordinateEmbedding P) f ⟨0, hc⟩)
                    (fun e => decode e ∘ Q.topLabel e) : ℝ) ≤
                  (Fintype.card (Face 2 (Fin m)) : ℝ) * (ν * (n : ℝ) ^ 2) +
                  (Fintype.card (Face 2 (Index P)) : ℝ) *
                    ((2 * c / M : ℝ) * (h : ℝ) ^ 2) := by
  obtain ⟨ε, hε, horders⟩ := exists_rankTwo_source_schedule_before_tests.{0, v}
    c M hc hM η σ hη (fun t => (hσ t).1)
  obtain ⟨order, _horder, hsplit⟩ := horders q hq
  obtain ⟨K, _Tc, _hK, _hTc, _T, U, _hT, hU, hhost⟩ :=
    exists_rankTwo_host_source_construction.{v} m c a hc hρ hν ε q hε hq
  refine ⟨U, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNspec⟩ := hhost D hD order
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ f
  obtain ⟨A, _B, g, C, P, _hA₀, _hB₀, _hBA, _hA, _hB, hC, _hfib,
      _hgap, hfg, _hcounts, _hcount, hcountU, hsurj, hchild, hpos, hdiv,
      horder, _hnchild, hinj, _hcolours, _hparent, hvolume, hdiscard, hsource⟩ :=
    hNspec n hn V hsize P₀ f
  let : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
  let h : ℕ := initialBlockSize n (K A.size) D
  let g' := parentColourPullback (parent P) (coordinateEmbedding P) g (⟨0, hc⟩ : Fin c)
  let instHostRankTwoChildDecEq : ∀ j : Index P, DecidableEq (VertexClass P j) :=
    fun _ => Classical.decEq _
  have hsource' (e : Face 2 (Index P)) (j : Fin c) :
      RegularOn (labelCell (g' e) j) Finset.univ
        (FaceTest (q (Fintype.card (Index P))) e)
        (relativeDensity (labelCell (g' e) j) Finset.univ)
        (ε (Fintype.card (Index P))) := by
    convert hsource ⟨0, hc⟩ e j using 1
    unfold relativeDensity
    congr 1
    apply congrArg (fun E : Finset (LocalVertices (VertexClass P) e.val) => (E.card : ℝ))
    ext x
    simp only [Finset.mem_inter, mem_labelCell, g']
  obtain ⟨Q, decode, _htrunc, hreg, heq, happ, hbalance, hne, hdecode⟩ :=
    hsplit (Index P) h horder (VertexClass P) hchild g' hsource'
  let : ∀ j, Nonempty (VertexClass P j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [hchild j]; exact hpos)
  have hfull (p : Profile (Index P) 2 (rankTwoAlphabet M)) : (fiber Q p).Nonempty :=
    hbalance.fiber_nonempty (hσ _).2 p
  have hcapture (d : Profile (Index P) 1 a) :
      (Q.truncate (by omega : 1 ≤ 2)).Refines
        (P₀.parentPullback (parent P) (coordinateEmbedding P) d) :=
    ParentBlocks.refines_initial_unary_of_refines P₀ C hC P (Q.truncate (by omega)) d
  have hold : (colourEditCount f g : ℝ) ≤
      (Fintype.card (Face 2 (Fin m)) : ℝ) * (ν * (n : ℝ) ^ 2) := by
    unfold colourEditCount
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _e : Face 2 (Fin m), ν * (n : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun e _ => hfg e)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlocal : (colourEditCount g' (fun e => decode e ∘ Q.topLabel e) : ℝ) ≤
      (Fintype.card (Face 2 (Index P)) : ℝ) *
        ((2 * c / M : ℝ) * (h : ℝ) ^ 2) := by
    unfold colourEditCount
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _e : Face 2 (Index P), (2 * c / M : ℝ) * (h : ℝ) ^ 2 :=
        Finset.sum_le_sum (fun e _ => hdecode e)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have htransport : (colourEditCount
      (parentColourPullback (parent P) (coordinateEmbedding P) f ⟨0, hc⟩) g' : ℝ) ≤
        colourEditCount f g := by
    exact_mod_cast colourEditCount_parentColourPullback_le (parent P)
      (coordinateEmbedding P) hinj f g (⟨0, hc⟩ : Fin c)
  have htotal : (colourEditCount
      (parentColourPullback (parent P) (coordinateEmbedding P) f ⟨0, hc⟩)
      (fun e => decode e ∘ Q.topLabel e) : ℝ) ≤
        (Fintype.card (Face 2 (Fin m)) : ℝ) * (ν * (n : ℝ) ^ 2) +
        (Fintype.card (Face 2 (Index P)) : ℝ) *
          ((2 * c / M : ℝ) * (h : ℝ) ^ 2) := by
    have htri : (colourEditCount
        (parentColourPullback (parent P) (coordinateEmbedding P) f ⟨0, hc⟩)
        (fun e => decode e ∘ Q.topLabel e) : ℝ) ≤
      colourEditCount (parentColourPullback (parent P) (coordinateEmbedding P) f ⟨0, hc⟩) g' +
        (colourEditCount g' (fun e => decode e ∘ Q.topLabel e) : ℝ) := by
      exact_mod_cast colourEditCount_triangle
        (parentColourPullback (parent P) (coordinateEmbedding P) f ⟨0, hc⟩)
        g' (fun e => decode e ∘ Q.topLabel e)
    exact htri.trans (add_le_add (htransport.trans hold) hlocal)
  exact ⟨_, h, C, P, Q, decode, g, hC, hpos, hdiv, hcountU, hsurj, hinj,
    hvolume, hdiscard, hcapture, hreg, heq, happ, hbalance, hfull, hne, hfg,
    hdecode, htotal⟩

end SingletonTransfer.Regularity.ComplexPartition
