module

public import SingletonTransfer.Regularity.HostHierarchyConstructionBound
public import SingletonTransfer.Regularity.RationalHostSourceAlternative
public import SingletonTransfer.Regularity.EffectiveSourceStabilization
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

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement WeightedKernel FacePartition LocalVertices

universe u v z

attribute [local instance] Classical.propDecidable

def rationalSourceRawBound (r c : ℕ) (q : (ℕ → ℕ) → ℕ → ℕ)
    (γ : (ℕ → ℕ) → ℕ → ℚ) (z : Fin (r+2) → ℕ) : ℕ :=
  let m := max 1 (z 0)
  let a := configurationAlphabet r z
  rationalRankSourceBound (r+2) c (q a m) m a (1/2) (γ a m)

def rationalSourceStepBound (r c : ℕ) (q : (ℕ → ℕ) → ℕ → ℕ)
    (γ : (ℕ → ℕ) → ℕ → ℚ) (lower : (Fin (r+2) → ℕ) → ℕ)
    (z : Fin (r+2) → ℕ) : ℕ :=
  max (lower z) (max (z 1+(max 1 (z 0)).choose (r+2)*(rationalSourceRawBound r c q γ z)^(r+2)) (lower z))

/-- The actual lower-rank construction gives every bounded step required
by the arbitrary-rank source iteration. -/
theorem sourceStepBoundsWith_of_rational_host_bounds
    {r c : ℕ} (hc : 0 < c)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ a t, 0 < q a t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ)
    (γ : (ℕ → ℕ) → ℕ → ℚ) (hγ : ∀ a t, 0 < γ a t)
    {ν ξ ε : ℚ} (hν : 0 < ν) (hε : 0 < ε)
    (lower : (Fin (r+2) → ℕ) → ℕ)
    (hlower : ∀ z, 0 < lower z ∧ HostHierarchyConstructionBound.{u}
      r (rationalSourceRawBound r c q γ z) (max 1 (z 0)) (max 1 (z 0))
      (fun _ => 1) ξ ε q (fun a t j => (δ a t j : ℝ)) (fun _ _ => 1/2) (lower z)) :
    SourceStepBoundsWith.{u,v,z} r c q (fun a t j => (δ a t j : ℝ))
      (fun a t => (γ a t : ℝ)) ν ξ ε (rationalSourceStepBound r c q γ lower) := by
  classical
  intro z
  let m := max 1 (z 0)
  let a := configurationAlphabet r z
  have hm : 0 < m := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  let T := rationalSourceRawBound r c q γ z
  obtain ⟨hT,N₀,hN₀,halternative⟩ := rational_source_alternative_bound.{u,v}
    r c (q a m) m a hc (hq a m) (configurationAlphabet_one z)
      (fun j _ => configurationAlphabet_pos z j) (by norm_num : (1/2 : ℚ) < 1)
      (hγ a m) hν
  obtain ⟨hU,hlower⟩ := hlower z
  let U := lower z
  let B := rationalSourceStepBound r c q γ lower z
  have hεR : (0 : ℝ) < ε := Rat.cast_pos.mpr hε
  refine ⟨hU.trans_le (Nat.le_max_left _ _), ?_⟩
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
    ((Nat.le_max_left _ _).trans hn)
      (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hbalance)
      hcollision hdiscard H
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
      dsimp only [B,rationalSourceStepBound]
      rw [hcard, houtside]
      exact le_rfl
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
        hεR.le hρ hvolume hlocal
  · apply Or.inl
    simpa only [halphabet, hcard] using hsuccess

end SingletonTransfer.Regularity.RankHostGeometry
