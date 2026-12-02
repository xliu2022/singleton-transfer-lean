module

public import SingletonTransfer.Regularity.OriginalHostCherryUnion
public import SingletonTransfer.Reduced.Restriction

/-!
# Original-host cherry tests control exceptional completion pairs

The actual hierarchy and source select common cluster indices with small
irregular mass. Original cherry tests on fixed input labels then bound
the fraction of low-degree completion pairs in every selected constituent.
The original forbidden-family exclusion is retained unchanged.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition Reduced.Sampling

universe u v w z t
variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {Host : Type w} [Fintype Host] [DecidableEq Host]
  {ι : Type z} {C : ι → Type t} {a : ℕ → ℕ} {q n m : ℕ}

attribute [local instance] Classical.propDecidable

theorem exists_rankThree_cherryReduced_of_original_source
    (F : ∀ i, KGraph 3 (C i)) (G : KGraph 3 Host) (embed : Sigma V ↪ Host)
    (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin 2)
    (hf : ∀ e, f e = fun x => OriginalHost.edgeColour G ((toEdge x).image embed))
    {d error γ ν ε θ σ β τ κ ζ : ℝ}
    (hG : G.TestDense CherryDensity.tests d error) (herror0 : 0 ≤ error)
    (hs : RankThreeSourceSuccess P f q γ ν n)
    (hb : BalancedProfiles P σ) (hσ0 : 0 ≤ σ) (hσ : σ < 1)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) (hτ : 0 ≤ τ) (hdτ : τ ≤ d)
    (hm : 3 ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose 3 : ℝ) * (ν / θ) < β)
    (herror : error * (Fintype.card Host : ℝ) ^ 3 * (a 2 : ℝ) ^ 2 ≤ κ * (n : ℝ) ^ 3)
    (hζ : 0 < ζ)
    (hfree : ReducedGraph.FreeFamily F
      ((P.pairFacePartition ha2 (hb.topLabel_surjective hσ)).regularReduced
        (fun _ => Finset.univ) (fun X => hostRelation (G.clone embed) X.val)
        (fun X _ => FaceTest q X) ε τ)) :
    ∃ B : Face 3 (Fin m) → Palette 3 (Fin (a 2)),
      (∀ e i, ((Finset.univ.filter fun z : Fin 2 → Fin (a 2) =>
        Palette.uniformCompletionDegree (B e) i z <
          (d - τ) * (1 - σ) / (1 + σ) - ζ).card : ℝ) ≤
            ((κ + β) / ζ) * (a 2 : ℝ) ^ 2) ∧
      ReducedGraph.FreeFamily F (ReducedGraph.ofConstituents B ha2) := by
  let FP := P.pairFacePartition ha2 (hb.topLabel_surjective hσ)
  let R₀ := FP.regularReduced (fun _ => Finset.univ)
    (fun X => labelCell (f X) 1) (fun X _ => FaceTest q X) ε τ
  let A : Face 3 I → Palette 3 (Fin (a 2)) := fun e => ⟨R₀.tuples e⟩
  have hlabel (e : Face 3 I) : labelCell (f e) 1 = hostRelation (G.clone embed) e.val := by
    ext x
    simp only [mem_labelCell, hf, OriginalHost.edgeColour_eq_one,
      mem_hostRelation, KGraph.mem_clone, card_toEdge, e.property, true_and]
  have hlabels : (fun e : Face 3 I => labelCell (f e) 1) =
      (fun e : Face 3 I => hostRelation (G.clone embed) e.val) := funext hlabel
  have hAfree : ReducedGraph.FreeFamily F (ReducedGraph.ofConstituents A ha2) := by
    change ReducedGraph.FreeFamily F R₀
    dsimp only [R₀]
    rw [hlabels]
    exact hfree
  have hcounts (e : Face 3 I) (i : Fin 3) (B : Finset (Fin 2 → Fin (a 2))) :
      let profiles := Finset.univ.filter fun p : Fin 3 → Fin (a 2) => Palette.completionInputs i p ∈ B
      d * ((FP.selectProfiles e Finset.univ profiles).card : ℝ) - κ * (n : ℝ) ^ 3 ≤
        (FP.selectProfiles e (labelCell (f e) 1) profiles).card :=
    originalHost_cherryLabel_union_count G hG herror0 embed P ha2
      (hb.topLabel_surjective hσ) e i B f hf herror
  obtain ⟨S, hS, hgood⟩ := hs.exists_original_mass_subset P f hn hγε hε hθ
    hbudget hm hmI hclean
  let idx : Fin m ↪o I := S.orderEmbOfFin hS
  let B : Face 3 (Fin m) → Palette 3 (Fin (a 2)) :=
    fun e => A (Face.map idx.toEmbedding e)
  have hBfree : ReducedGraph.FreeFamily F (ReducedGraph.ofConstituents B ha2) :=
    hAfree.restrictConstituents A ha2 idx
  refine ⟨B, ?_, hBfree⟩
  intro e i
  have hsubset : (Face.map idx.toEmbedding e).val ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact S.orderEmbOfFin_mem hS y
  exact hb.pairFacePartition_low_completion_card P ha1 ha2
    (hb.topLabel_surjective hσ) f 1 hσ0 hn hsize hτ hdτ hζ
    (Face.map idx.toEmbedding e) i (hcounts _ i) (hgood _ hsubset).le

end SingletonTransfer.Regularity.ComplexPartition
