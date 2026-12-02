module

public import SingletonTransfer.Regularity.HostHierarchyConstruction
public import SingletonTransfer.Regularity.RankHostSourceStabilization
public import SingletonTransfer.Regularity.RankHostGeometryRepairEnergy

/-!
# The actual source step supplied by the lower-rank constructor

The bounded raw face source is passed to the actual lower-rank
construction. Its returned hierarchy, whole-profile decoder, parent
embeddings and true original-host edit mass produce the real next
geometry. Thus the finite stopping premise is discharged by the rank
induction, with no extra source-repair or geometry oracle.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement WeightedKernel FacePartition LocalVertices

universe u v z

attribute [local instance] Classical.propDecidable

/-- The actual lower-rank construction gives every bounded step required
by the arbitrary-rank source iteration. -/
theorem sourceStepBounds_of_hostHierarchyConstruction
    {r c : ℕ} (ih : HostHierarchyConstruction.{u} r) (hc : 0 < c)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ a t, 0 < q a t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ) (hδ : ∀ a t j, 0 < δ a t j)
    (γ : (ℕ → ℕ) → ℕ → ℝ) (hγ : ∀ a t, 0 < γ a t)
    {ν ξ ε : ℝ} (hν : 0 < ν) (hξ : 0 < ξ) (hε : 0 < ε) :
    SourceStepBounds.{u, v, z} r c q δ γ ν ξ ε := by
  classical
  intro z
  let m := max 1 (z 0)
  let a := configurationAlphabet r z
  have hm : 0 < m := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  obtain ⟨T, hT, N₀, hN₀, halternative⟩ := exists_source_alternative_bound.{u, v}
    r c (q a m) m a hc (hq a m) (configurationAlphabet_one z)
      (fun j _ => configurationAlphabet_pos z j) (by norm_num : (1 / 2 : ℝ) < 1)
      (hγ a m) hν
  obtain ⟨U, hU, hlower⟩ := ih T m m (fun _ => 1) hT hm ξ ε hξ hε
    q hq δ hδ (fun _ _ => 1 / 2) (fun _ _ => by norm_num)
  let B := max U (max (z 1 + m.choose (r + 2) * T ^ (r + 2)) U)
  refine ⟨B, hU.trans_le (Nat.le_max_left _ _), ?_⟩
  intro D hD
  obtain ⟨N₁, hN₁, hconstruct⟩ := hlower (fun _ _ => 1) D hD
  refine ⟨max N₀ N₁, hN₀.trans_le (Nat.le_max_left _ _), ?_⟩
  intro Host instHost instHostDecEq S H hconfig hn hbalance hcollision hdiscard hbudget
  let instSourceStepIndexDecEq : DecidableEq S.Index := Classical.decEq S.Index
  have hcard : Fintype.card S.Index = m := by
    dsimp only [m]
    rw [← congrFun hconfig 0, S.max_one_configuration_zero]
  have halphabet : S.alphabet = a := by
    dsimp only [a]
    rw [← hconfig, configurationAlphabet_configuration]
  have houtside : Fintype.card S.Outside = z 1 := congrFun hconfig 1
  obtain ⟨A, hcapture, hA, hchoice⟩ := halternative Host S hcard.le halphabet
    ((Nat.le_max_left _ _).trans hn) hbalance hcollision hdiscard H
  rcases hchoice with ⟨hgap, _hrawgain⟩ | hsuccess
  · obtain ⟨R, τ, ι, hmap, hinj, hcount, hcomplex, hgood, _hroot,
      hlocaldiscard, hdiv, _hterminal, hsource⟩ :=
      hconstruct S.order ((Nat.le_max_right _ _).trans hn) S.Index hcard S.Vertex
        S.class_card (Labeling.rankOne S.Vertex rfl) (A.rawFaceHostSource hA hT)
    obtain ⟨decode, L', hdecode, _hout, hedit⟩ := hsource
    let Q := S.repair A R.alphabet R.order R.alphabet_pos R.alphabet_normalized
      R.order_pos R.index_pos R.class_card τ ι hinj R.hierarchy
    let κ := vertexEmbedding τ ι hinj
    have hκ : κ = R.embedding := by
      apply Function.Embedding.ext
      exact congrFun hmap
    have hlocal : ((embeddingDiscard κ).card : ℝ) ≤
        ε * Fintype.card (Sigma S.Vertex) := by
      rw [hκ]
      exact hlocaldiscard
    have hvolume : Fintype.card (Sigma R.Vertex) + (embeddingDiscard κ).card =
        Fintype.card (Sigma S.Vertex) := by
      have h := card_embeddingDiscard_add_retained κ
      omega
    have hnew := hdecode
    rw [← hmap] at hnew
    have hQcomplex : Q.complexity ≤ B := by
      apply (S.complexity_repair_le A R.alphabet R.order R.alphabet_pos
        R.alphabet_normalized R.order_pos R.index_pos R.class_card τ ι hinj R.hierarchy
        hA (R.index_card_le_complexity.trans hcomplex)
        (fun j _ => (R.alphabet_le_complexity j).trans hcomplex)).trans
      dsimp only [B]
      rw [hcard, houtside]
    refine Or.inr ⟨Q, hdiv, ?_, hQcomplex, hgood, ?_, ?_, ?_⟩
    · change Fintype.card S.Index ≤ Fintype.card R.Index
      exact hcard.le.trans ((Nat.le_max_left _ _).trans hcount)
    · refine ⟨A, hcapture, ?_, ⟨κ, rfl, hlocal⟩, ?_⟩
      · exact S.fixedHostState_step_repair (c := c) (T := T) A R.alphabet R.order R.alphabet_pos
          R.alphabet_normalized R.order_pos R.index_pos R.class_card τ ι hinj R.hierarchy
          hcapture hA hT decode L' hnew hedit H
      · exact S.strict_gain_repair (c := c) (T := T) (ν := ν) (ξ := ξ) A R.alphabet R.order R.alphabet_pos
          R.alphabet_normalized R.order_pos R.index_pos R.class_card τ ι hinj R.hierarchy
          hA hT hcollision decode L' hnew hedit H hdiscard hgap hbudget
    · intro C f hf
      exact S.capturesRoot_repair A R.alphabet R.order R.alphabet_pos
        R.alphabet_normalized R.order_pos R.index_pos R.class_card τ ι hinj R.hierarchy f hf
    · intro ρ hρ
      exact S.discardBudget_repair A R.alphabet R.order R.alphabet_pos
        R.alphabet_normalized R.order_pos R.index_pos R.class_card τ ι hinj R.hierarchy
        hε.le hρ hvolume hlocal
  · apply Or.inl
    simpa only [halphabet, hcard] using hsuccess

end SingletonTransfer.Regularity.RankHostGeometry
