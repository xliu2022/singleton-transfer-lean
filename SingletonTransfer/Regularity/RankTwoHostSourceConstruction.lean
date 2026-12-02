module

public import SingletonTransfer.Regularity.JointHostColourApproximation
public import SingletonTransfer.Regularity.AbsorbedColourRegularity
public import SingletonTransfer.Regularity.PairParentBlockSource
public import SingletonTransfer.Regularity.UniformParentBlocks
public import SingletonTransfer.Regularity.LowerErrorBudget

/-!
# An actual regular graph source after monochromatic vertex refinement

The coarse unary size vector determines its own block-count scale before
the host regularity bound is chosen. Finite envelopes over the possible
child counts then schedule the required old source error and face tests.
After host regularization, actual monochromatic blocks inherit a total
regular source, including the pairs whose parents coincide. A later order
request is met at the actual child count without any monotonicity premise.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition

universe v

attribute [local instance] Classical.propDecidable

local instance rankTwoHostSourceFinDecEq (n : ℕ) : DecidableEq (Fin n) :=
  Classical.decEq _

local instance rankTwoHostSourceSigmaDecEq {A : Type*} {B : A → Type*} :
    DecidableEq (Sigma B) := Classical.decEq _

/-- A positive alphabet large enough to absorb the actual coarse unary
partition. It depends on that partition's size vector, not its later bound. -/
def rankTwoHostAlphabetBound {m : ℕ} (s : Face 1 (Fin m) → ℕ) : ℕ :=
  max 1 (Finset.univ.sup s)

/-- Arbitrary initial unary labels and pair colours admit actual bounded
monochromatic child classes with a regular total source. Both requested
tests and errors are evaluated at the actual number of child classes.
The vertex-order request and divisibility constant come after the uniform
host and child-count bounds. -/
theorem exists_rankTwo_host_source_construction
    (m c : ℕ) (a : ℕ → ℕ) (hc : 0 < c)
    {ρ ν : ℝ} (hρ : 0 < ρ) (hν : 0 < ν)
    (ε : ℕ → ℝ) (q : ℕ → ℕ) (hε : ∀ t, 0 < ε t) (hq : ∀ t, 0 < q t) :
    ∃ K Tc : (Face 1 (Fin m) → ℕ) → ℕ,
      (∀ s, 0 < K s) ∧ (∀ s, 0 < Tc s) ∧
      ∃ T U : ℕ, 0 < T ∧ 0 < U ∧
        ∀ D : ℕ, 0 < D → ∀ order : ℕ → ℕ,
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (P₀ : Labeling V 1 a)
                (f : ∀ e : Face 2 (Fin m), LocalVertices V e.val → Fin c),
                ∃ (A B : FacePartition 2 (Fin m) V)
                  (g : ∀ e : Face 2 (Fin m), LocalVertices V e.val → Fin c)
                  (C : Labeling V 1 (absorbedAlphabet a 2 (rankTwoHostAlphabetBound A.size)))
                  (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i)
                    (initialBlockSize n (K A.size) D)),
                  A.CapturesHierarchy P₀ ∧ B.CapturesHierarchy P₀ ∧ B.Refines A ∧
                  (∀ X, A.size X ≤ T) ∧ (∀ X, B.size X ≤ T) ∧ C.Refines P₀ ∧
                  (∀ e x, fiber (C.restrict e.val) (ofAssignment (C.restrict e.val) x) =
                    A.cell e (A.profile e x)) ∧
                  B.familyEnergy (fun j e => labelCell (f e) j) -
                    A.familyEnergy (fun j e => labelCell (f e) j) ≤
                      (ν / (2 * ((c : ℝ) + 1))) ^ 2 ∧
                  (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ 2) ∧
                  (∀ i, 1 ≤ (P i).count ∧ (P i).count ≤ 2 * K A.size) ∧
                  Fintype.card (Index P) ≤ Tc A.size ∧ Fintype.card (Index P) ≤ U ∧
                  Function.Surjective (parent P) ∧
                  (∀ j, Fintype.card (VertexClass P j) = initialBlockSize n (K A.size) D) ∧
                  0 < initialBlockSize n (K A.size) D ∧
                  D ∣ initialBlockSize n (K A.size) D ∧
                  order (Fintype.card (Index P)) ≤ initialBlockSize n (K A.size) D ∧
                  n ≤ 2 * K A.size * initialBlockSize n (K A.size) D ∧
                  Function.Injective (VertexRefinement.vertexMap
                    (parent P) (coordinateEmbedding P)) ∧
                  (∀ j x, C.unaryColour (parent P j) (coordinateEmbedding P j x) =
                    (P j.1).colour j.2) ∧
                  (∀ i, (VertexRefinement.parentVertices
                    (W := VertexClass P) (parent P) i).card + (P i).exceptional.card = n) ∧
                  Fintype.card (Sigma (VertexClass P)) +
                    (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                  ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                    ρ * Fintype.card (Sigma V) ∧
                  (∀ [LinearOrder (Index P)], ∀ (c₀ : Fin c)
                    (e : Face 2 (Index P)) (j : Fin c),
                    RegularOn
                      (labelCell (parentColourPullback (parent P) (coordinateEmbedding P)
                        g c₀ e) j) Finset.univ
                      (FaceTest (q (Fintype.card (Index P))) e)
                      (relativeDensity
                        (labelCell (parentColourPullback (parent P) (coordinateEmbedding P)
                          g c₀ e) j) Finset.univ)
                      (ε (Fintype.card (Index P)))) := by
  have hbase (s : Face 1 (Fin m) → ℕ) :=
    ParentBlocks.exists_uniform_parent_blocks.{0, v, 0}
      m (rankTwoHostAlphabetBound s) hρ
  choose K Tc hK hTc hblocksBase using hbase
  let εmin (s : Face 1 (Fin m) → ℕ) : ℝ :=
    finiteLowerBound (fun t : Fin (Tc s + 1) => ε t.val)
  have hεmin (s : Face 1 (Fin m) → ℕ) : 0 < εmin s :=
    finiteLowerBound_pos _ (fun t => hε t.val)
  let qmax (s : Face 1 (Fin m) → ℕ) : ℕ :=
    max 1 ((Finset.range (Tc s + 1)).sup q)
  have hqmax (s : Face 1 (Fin m) → ℕ) : 1 ≤ qmax s := Nat.le_max_left _ _
  let γ (s : Face 1 (Fin m) → ℕ) : ℝ := pairParentSourceTolerance (K s) (εmin s)
  have hγ (s : Face 1 (Fin m) → ℕ) : 0 < γ s :=
    pairParentSourceTolerance_pos (hK s) (hεmin s)
  obtain ⟨ω, _hω, T, hT, N₀, hN₀, hhost⟩ :=
    exists_host_colour_regular_approximation_bound.{v} c 2 m a hc (by decide)
      hν γ hγ (fun s _ => qmax s) (fun s _ => hqmax s)
  let U := max 1 (testScheduleBound Tc T)
  refine ⟨K, Tc, hK, hTc, T, U, hT,
    Nat.zero_lt_one.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D hD order
  choose blockThreshold hblockThreshold hblocks using
    fun s => hblocksBase s D hD order
  let threshold (s : Face 1 (Fin m) → ℕ) := max (blockThreshold s) (K s * D)
  let N := max N₀ (testScheduleBound threshold T)
  refine ⟨N, hN₀.trans_le (Nat.le_max_left _ _), ?_⟩
  intro n hn V instV hsize P₀ f
  have hn₀ : N₀ ≤ n := (Nat.le_max_left _ _).trans hn
  let instRankTwoHostNonempty : ∀ i, Nonempty (V i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [hsize i]; exact hN₀.trans_le hn₀)
  obtain ⟨A, B, g, hA₀, hB₀, hBA, hA, hB, _hweak, hgap, hregular, hfg⟩ :=
    hhost n hn₀ V hsize P₀ f
  have hAh (X : Face 1 (Fin m)) : A.size X ≤ rankTwoHostAlphabetBound A.size :=
    (Finset.le_sup (f := A.size) (Finset.mem_univ X)).trans (Nat.le_max_right _ _)
  let C : Labeling V 1 (absorbedAlphabet a 2 (rankTwoHostAlphabetBound A.size)) :=
    P₀.absorbFacePartition A hAh
  have hsource : ∀ (e : Face 2 (Fin m))
      (p : Profile (Fin m) 1 (absorbedAlphabet a 2 (rankTwoHostAlphabetBound A.size)))
      (j : Fin c),
      RegularOn ((relation C p e.val).filter (fun x => g e x = j))
        (relation C p e.val) (FaceTest (qmax A.size) e)
        (relativeDensity ((relation C p e.val).filter (fun x => g e x = j))
          (relation C p e.val)) (γ A.size) := by
    intro e p j
    convert regularOn_colour_absorbed_relation (k := 2) P₀ A hAh hA₀ (by decide) g
      (qmax A.size) (hγ A.size).le hregular e p j using 1
    · ext x
      simp only [C, Finset.mem_filter]
    · congr 1
      ext x
      simp only [C, Finset.mem_filter]
  have hthreshold : threshold A.size ≤ n :=
    (testSchedule_le threshold A.size hA).trans ((Nat.le_max_right _ _).trans hn)
  have hblockN : blockThreshold A.size ≤ n := (Nat.le_max_left _ _).trans hthreshold
  have hKD : K A.size * D ≤ n := (Nat.le_max_right _ _).trans hthreshold
  have hpalette : Fintype.card
      (Fin (absorbedAlphabet a 2 (rankTwoHostAlphabetBound A.size) 1)) ≤
        rankTwoHostAlphabetBound A.size := by
    simp only [Fintype.card_fin, absorbedAlphabet, Nat.reduceSub, ite_true, le_refl]
  obtain ⟨P, hcounts, hcount, hsurj, hchild, hpos, hdiv, horder, hinj,
      hcolours, hparent, hvolume, hdiscard⟩ :=
    hblocks A.size n hblockN (Fin m) (by simp only [Fintype.card_fin, le_refl])
      V hsize (Fin (absorbedAlphabet a 2 (rankTwoHostAlphabetBound A.size) 1))
      hpalette C.unaryColour
  have hcountU : Fintype.card (Index P) ≤ U :=
    hcount.trans ((testSchedule_le Tc A.size hA).trans (Nat.le_max_right _ _))
  have hnchild := le_two_mul_initialBlockSize (hK A.size) hD hKD
  refine ⟨A, B, g, C, P, hA₀, hB₀, hBA, hA, hB,
    absorbFacePartition_refines (k := 2) P₀ A hAh hA₀,
    (fun e x => fiber_absorbFacePartition_eq_cell (k := 2) P₀ A hAh hA₀ (by decide) e x),
    hgap, hfg, hcounts, hcount, hcountU, hsurj, hchild, hpos, hdiv, horder,
    hnchild, hinj, hcolours, hparent, hvolume, hdiscard, ?_⟩
  intro instOrder c₀ e j
  let p₀ : Profile (Fin m) 1 (absorbedAlphabet a 2 (rankTwoHostAlphabetBound A.size)) :=
    ofAssignment C (fun i => Classical.choice (instRankTwoHostNonempty i))
  have hpair := ParentBlocks.regularOn_parentColourPullback_pair_blocks
    (I := Fin m) (V := V)
    (a := absorbedAlphabet a 2 (rankTwoHostAlphabetBound A.size))
    (h := initialBlockSize n (K A.size) D) (c := c) (q := qmax A.size)
    (n := n) (K := K A.size)
    (δ := γ A.size) (ε := εmin A.size) C P p₀ g c₀ hsize
    (hK A.size) hnchild (hqmax A.size) (by
      intro e p j
      convert hsource e p j using 1
      · ext x
        simp only [Finset.mem_filter]
      · congr 1
        ext x
        simp only [Finset.mem_filter]) (hγ A.size).le
    (hεmin A.size) le_rfl e j
  have hqbound : q (Fintype.card (Index P)) ≤ qmax A.size :=
    (Finset.le_sup (f := q)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hcount))).trans (Nat.le_max_right _ _)
  have hεbound : εmin A.size ≤ ε (Fintype.card (Index P)) :=
    finiteLowerBound_le (fun t : Fin (Tc A.size + 1) => ε t.val)
      ⟨Fintype.card (Index P), Nat.lt_succ_of_le hcount⟩
  have htest := regularOn_faceTest_of_le
    (k := 2) (I := Index P) (V := VertexClass P) (e := e)
    (E := labelCell (parentColourPullback (parent P) (coordinateEmbedding P) g c₀ e) j)
    (Ω := Finset.univ)
    (d := relativeDensity
      (labelCell (parentColourPullback (parent P) (coordinateEmbedding P) g c₀ e) j)
      Finset.univ) (δ := εmin A.size) (r := qmax A.size)
    (q := q (Fintype.card (Index P))) (by
      convert hpair using 1) (hq _) hqbound
  let instRankTwoChildVertexDecEq : ∀ j : Index P, DecidableEq (VertexClass P j) :=
    fun _ => Classical.decEq _
  have ht := htest.mono_error hεbound
  convert ht using 1

end SingletonTransfer.Regularity.ComplexPartition
