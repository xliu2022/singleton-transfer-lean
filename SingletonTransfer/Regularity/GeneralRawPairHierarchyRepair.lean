module

public import SingletonTransfer.Regularity.RawPairHierarchyRepair
public import SingletonTransfer.Regularity.OrdinalHostCoordinates

/-!
# Actual raw pair repair over any finite parent index type

All numerical choices precede the actual parent index type, vertex classes,
initial unary hierarchy and raw partition. Only the host input is presented
on Fin m. The raw partition stays on its original indices, while the same
constructed child hierarchy, decoder and actual embeddings are returned on
the original host. Reindexing preserves the whole-host source edit count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement

universe u v

attribute [local instance] Classical.propDecidable

local instance generalRawPairRepairIndexDecEq (I : Type*) : DecidableEq I :=
  Classical.decEq I
local instance generalRawPairRepairFinDecEq (n : ℕ) : DecidableEq (Fin n) :=
  Classical.decEq _
local instance generalRawPairRepairSigmaDecEq {I : Type*} {V : I → Type*} :
    DecidableEq (Sigma V) := Classical.decEq _

/-- A genuine next pair hierarchy for an arbitrary finite parent type of
prescribed order. The original raw labels are approximated on the actual
original host, with exact initial unary capture and one common child geometry. -/
theorem exists_general_raw_pair_hierarchy_repair_before_errors
    (m T M₀ D₀ : ℕ) (a : ℕ → ℕ) (hm : 0 < m) (hT : 0 < T) (hD₀ : 0 < D₀)
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D₀ ∣ M ∧
      ∀ (η σ : ℕ → ℝ) (q : ℕ → ℕ),
        (∀ t, 0 < η t) → (∀ t, 0 < σ t ∧ σ t < 1) → (∀ t, 0 < q t) →
        ∃ U : ℕ, 0 < U ∧ ∀ D : ℕ, 0 < D →
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (I : Type u) [Fintype I] [LinearOrder I] (hI : Fintype.card I = m)
              (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (P₀ : Labeling V 1 a) (A : FacePartition 3 I V)
                (hA : ∀ X, A.size X ≤ T),
                let e := ordinalIndexEquiv hI
                let V₀ : Fin m → Type v := fun i => V (e i)
                ∃ (b : ℕ → ℕ) (h : ℕ) (C : Labeling V₀ 1 b)
                  (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h),
                  letI : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
                  let τ : Index P → I := fun j => e (parent P j)
                  ∃ (Q : Labeling (VertexClass P) 2 (rankTwoAlphabet M))
                    (decode : ∀ _e : Face 2 (Index P), Fin M → Fin T)
                    (L' : Finset (Sigma V) → Fin T)
                    (unary : Index P → Fin (a 1)),
                    C.Refines (P₀.unaryReindex e) ∧ 0 < h ∧ D ∣ h ∧
                    (∀ j, Fintype.card (VertexClass P j) = h) ∧
                    Fintype.card (Index P) ≤ U ∧ Function.Surjective τ ∧
                    Function.Injective (vertexMap τ (coordinateEmbedding P)) ∧
                    Fintype.card (Sigma (VertexClass P)) +
                      (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                    ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                      ρ * Fintype.card (Sigma V) ∧
                    0 < Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ j x, P₀.unaryColour (τ j) (coordinateEmbedding P j x) = unary j) ∧
                    (∀ d : Profile (Index P) 1 a,
                      (Q.truncate (by omega : 1 ≤ 2)).Refines
                        (P₀.parentPullback τ (coordinateEmbedding P) d)) ∧
                    RegularCells Q (fun _ => q (Fintype.card (Index P)))
                      (fun _ => η (Fintype.card (Index P))) ∧
                    EquitableCells Q ∧
                    ApproxEquitableCells Q (fun _ => η (Fintype.card (Index P))) ∧
                    BalancedProfiles Q (σ (Fintype.card (Index P))) ∧
                    (∀ p : Profile (Index P) 2 (rankTwoAlphabet M), (fiber Q p).Nonempty) ∧
                    (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                    2 * (colourEditCount
                        (hostFaceSource (fun E => A.rawPairHostSource hA hT (E.image
                          (vertexMap τ (coordinateEmbedding P)))))
                        (fun e => decode e ∘ Q.topLabel e) : ℝ) /
                      (Fintype.card (Sigma (VertexClass P)) : ℝ) ^ 2 ≤
                        ν + (n : ℝ) / Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ e x, L' ((LocalVertices.toEdge x).image
                      (vertexMap τ (coordinateEmbedding P))) =
                        decode e (Q.topLabel e x)) ∧
                    (∀ E, (¬ ∃ (e : Face 2 (Index P))
                      (x : LocalVertices (VertexClass P) e.val),
                      (LocalVertices.toEdge x).image
                        (vertexMap τ (coordinateEmbedding P)) = E) →
                        L' E = A.rawPairHostSource hA hT E) ∧
                    2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
                      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (m : ℝ) := by
  obtain ⟨M, hM, hM₀, hdivM, hconstruct⟩ :=
    exists_host_rankTwo_full_domain_before_errors.{v}
      m T M₀ D₀ a hm hT hD₀ hρ hν
  refine ⟨M, hM, hM₀, hdivM, ?_⟩
  intro η σ q hη hσ hq
  obtain ⟨U, hU, hUconstruct⟩ := hconstruct η σ q hη hσ hq
  refine ⟨U, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNconstruct⟩ := hUconstruct D hD
  refine ⟨N, hN, ?_⟩
  intro n hn I instI instOrder hI V instV hsize P₀ A hA
  let e : Fin m ≃ I := ordinalIndexEquiv hI
  let V₀ : Fin m → Type v := fun i => V (e i)
  let ζ : Sigma V₀ ≃ Sigma V := Equiv.sigmaCongrLeft e
  let L := A.rawPairHostSource hA hT
  let H : Finset (Sigma V₀) → Fin T := fun E => L (E.image ζ)
  obtain ⟨b, h, C, P, Q, decode, H', hC, hh, hdiv, hcount, hsurj, hinj,
      hvolume, hdiscard, hretpos, _hcapture, hreg, heq, happ, hbalance,
      hfull, hne, herror, hdecode, houtside, htotal⟩ :=
    hNconstruct n hn V₀ (fun i => hsize (e i)) (P₀.unaryReindex e) H
  let : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
  let τ : Index P → I := fun j => e (parent P j)
  let L' := transportHostSource ζ.toEmbedding L H'
  have hmap : vertexMap τ (coordinateEmbedding P) =
      ζ ∘ vertexMap (parent P) (coordinateEmbedding P) := rfl
  have himage (E : Finset (Sigma (VertexClass P))) :
      (E.image (vertexMap (parent P) (coordinateEmbedding P))).image ζ =
        E.image (vertexMap τ (coordinateEmbedding P)) := by
    rw [Finset.image_image, ← hmap]
  have hcard : Fintype.card (Sigma V₀) = Fintype.card (Sigma V) :=
    Fintype.card_congr ζ
  obtain ⟨unary, hunary₀⟩ := exists_unary_class_colours_of_refines
    (P₀.unaryReindex e) C hC P
  have hunary : ∀ j x,
      P₀.unaryColour (τ j) (coordinateEmbedding P j x) = unary j := by
    intro j x
    exact (P₀.unaryColour_unaryReindex e (parent P j)
      (coordinateEmbedding P j x)).symm.trans (hunary₀ j x)
  refine ⟨b, h, C, P, Q, decode, L', unary, hC, hh, hdiv,
    ParentBlocks.card_vertexClass P, hcount, ?_, ?_, ?_, ?_, hretpos, hunary,
    ?_, hreg, heq, happ, hbalance, hfull, hne, ?_, ?_, ?_, ?_⟩
  · exact e.surjective.comp hsurj
  · rw [hmap]
    exact ζ.injective.comp hinj
  · exact hvolume.trans hcard
  · simpa only [hcard] using hdiscard
  · intro d
    exact P₀.refines_parentPullback_of_unary_constancy τ (coordinateEmbedding P)
      unary hunary (Q.truncate (by omega : 1 ≤ 2)) d
  · simpa only [H, himage] using herror
  · intro d x
    change transportHostSource ζ.toEmbedding L H'
      ((LocalVertices.toEdge x).image (vertexMap τ (coordinateEmbedding P))) = _
    rw [← himage (LocalVertices.toEdge x)]
    exact (transportHostSource_apply ζ.toEmbedding L H' _).trans (hdecode d x)
  · intro E hE
    let E₀ := E.image ζ.symm
    have hE₀ : E₀.image ζ = E := by
      dsimp only [E₀]
      simp only [Finset.image_image, Function.comp_def, Equiv.apply_symm_apply]
      exact Finset.image_id
    have hno : ¬ ∃ (d : Face 2 (Index P))
        (x : LocalVertices (VertexClass P) d.val),
        (LocalVertices.toEdge x).image
          (vertexMap (parent P) (coordinateEmbedding P)) = E₀ := by
      rintro ⟨d, x, hx⟩
      apply hE
      refine ⟨d, x, ?_⟩
      rw [← himage (LocalVertices.toEdge x), hx, hE₀]
    change transportHostSource ζ.toEmbedding L H' E = L E
    calc
      _ = transportHostSource ζ.toEmbedding L H' (E₀.image ζ) :=
        congrArg _ hE₀.symm
      _ = H' E₀ := transportHostSource_apply ζ.toEmbedding L H' E₀
      _ = H E₀ := houtside E₀ hno
      _ = L E := congrArg L hE₀
  · change 2 * ((changedLabels L (transportHostSource ζ.toEmbedding L H')).card : ℝ) /
      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ _
    rw [card_changedLabels_transportHostSource_equiv, ← hcard]
    exact htotal

end SingletonTransfer.Regularity.ComplexPartition
