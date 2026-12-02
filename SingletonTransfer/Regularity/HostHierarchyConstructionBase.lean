module

public import SingletonTransfer.Regularity.HostHierarchyConstruction
public import SingletonTransfer.Regularity.HostRankTwoFullDomain
public import SingletonTransfer.Regularity.EqualHostSubdivision
public import SingletonTransfer.Regularity.ParentEmbeddingFactorization

/-!
# The actual rank-two base of the full host-hierarchy induction

Numerical equal subdivision supplies an arbitrary requested class floor
and removes the reciprocal old-class source error. The already constructed
rank-two hierarchy then gives an actual whole-profile decoder on the
original host. Complexity precedes every terminal-order request and
divisor, and all original-parent embeddings and vertex losses are genuine.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel ParentBlocks RankHostGeometry

universe u v

attribute [local instance] Classical.propDecidable

private theorem rankTwo_mass_edits_le_normalized
    {X : Type u} [Fintype X] {C : Type v} (H H' : Finset X → C) :
    mass (hostEdgeWeight 2) (changedLabels H H') ≤
      2 * ((changedLabels H H').card : ℝ) / (Fintype.card X : ℝ) ^ 2 := by
  unfold mass
  calc
    _ ≤ ∑ _E ∈ changedLabels H H', (2 : ℝ) / (Fintype.card X : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro E _
      unfold hostEdgeWeight
      split
      · norm_num
      · positivity
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- The rank-two host constructor satisfies the full induction contract,
for every positive initial class count and every final class-count floor. -/
theorem hostHierarchyConstruction_one : HostHierarchyConstruction.{u} 1 := by
  classical
  intro c m t₀ a hc hm ν ρ hν hρ q hq δ hδ σ hσ
  obtain ⟨B, hB⟩ := exists_nat_gt ((2 : ℝ) / ν)
  let s := max 1 (max t₀ B)
  have hs : 0 < s := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  have hBs : B ≤ s := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
  have ht₀s : t₀ ≤ s := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hsms : s ≤ m * s := by nlinarith
  have hms : 0 < m * s := Nat.mul_pos hm hs
  have hfloor : max m t₀ ≤ m * s := max_le (by nlinarith) (ht₀s.trans hsms)
  have hreciprocal : (1 : ℝ) / (m * s : ℕ) ≤ ν / 2 := by
    have hlarge : (2 : ℝ) < (m * s : ℕ) * ν :=
      (div_lt_iff₀ hν).mp (hB.trans_le (Nat.cast_le.mpr (hBs.trans hsms)))
    apply (div_le_iff₀ (Nat.cast_pos.mpr hms)).mpr
    nlinarith only [hlarge]
  let ρ₀ : ℝ := min (ρ / 2) (1 / 4)
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) (by norm_num)
  have hρ₀one : ρ₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hρ₀total : ρ₀ + ρ₀ ≤ ρ := by
    have hle : ρ₀ ≤ ρ / 2 := min_le_left _ _
    linarith only [hle]
  obtain ⟨M, hM, _hMmin, _hMdiv, hconstruct⟩ :=
    exists_host_rankTwo_full_domain_before_errors.{u}
      (m * s) c 1 1 a hms hc (by decide) ⟨hρ₀, hρ₀one⟩ (show 0 < ν / 2 by positivity)
  obtain ⟨U, hU, hdivisor⟩ := hconstruct
    (fun t => δ (rankTwoAlphabet M) t 2) (σ (rankTwoAlphabet M)) (q (rankTwoAlphabet M))
    (fun t => hδ _ t 2) (hσ _) (hq _)
  let Ufinal := max U (max 1 M)
  refine ⟨Ufinal, hU.trans_le (Nat.le_max_left _ _), ?_⟩
  intro K d hd
  let Kmax := (Finset.range (U + 1)).sup (fun t => K (rankTwoAlphabet M) t)
  let D := d * max 1 Kmax
  have hD : 0 < D := Nat.mul_pos hd (Nat.zero_lt_one.trans_le (Nat.le_max_left _ _))
  obtain ⟨L, _hL, hinner⟩ := hdivisor D hD
  obtain ⟨N, hN, hthreshold⟩ := exists_equalSubdivision_threshold s L hs hρ₀
  refine ⟨N, hN, ?_⟩
  intro n hn I instOldIndex instOldOrder hcard V instOldVertex hsize P₀ H
  let instOldIndexDecEq : DecidableEq I := Classical.decEq I
  let e : Fin m ≃ I := ordinalIndexEquiv hcard
  let Vord : Fin m → Type u := fun j => V (e j)
  let W := EqualSubdivisionVertex.{u} m s n
  let instSubHostDecEq : DecidableEq (Sigma W) := Classical.decEq (Sigma W)
  let splitEmb : Sigma W ↪ Sigma Vord :=
    equalSubdivisionEmbedding (K := s) (fun j => hsize (e j))
  let ordEmb : Sigma Vord ≃ Sigma V := Equiv.sigmaCongrLeft e
  let emb : Sigma W ↪ Sigma V := splitEmb.trans ordEmb.toEmbedding
  let Psub : Labeling W 1 a := Labeling.ofUnaryColour
    (fun j x => P₀.unaryColour (emb ⟨j, x⟩).1 (emb ⟨j, x⟩).2)
  let Hsub : Finset (Sigma W) → Fin c := fun E => H (E.image emb)
  obtain ⟨b, h, C, P, Q, decode, H', hC, hh, hdiv, hcount, hsurj, hinj,
      hvolume, hdiscard, hretpos, _hcapture, hreg, heq, happ, hbalance,
      hfull, hne, _herror, hdecode, houtside, htotal⟩ :=
    hinner (n / s) (hthreshold n hn).1 W
      (fun j => card_equalSubdivisionVertex m s n j) Psub Hsub
  let : LinearOrder (ParentBlocks.Index P) := finiteIndexLinearOrder (ParentBlocks.Index P)
  let innerEmb : Sigma (VertexClass P) ↪ Sigma W :=
    vertexEmbedding (parent P) (coordinateEmbedding P) hinj
  have hparentCount : m * s ≤ Fintype.card (ParentBlocks.Index P) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective (parent P) hsurj
  have hapos : ∀ j ∈ Finset.Icc 2 (1 + 1), 0 < rankTwoAlphabet M j := by
    intro j hj
    have hj2 : j = 2 := by have := Finset.mem_Icc.mp hj; omega
    simpa only [hj2, rankTwoAlphabet_two] using hM
  have hanorm : ∀ j, j ∉ Finset.Icc 2 (1 + 1) → rankTwoAlphabet M j = 1 := by
    intro j hj
    have hj2 : j ≠ 2 := by
      intro h
      subst j
      exact hj (by simp)
    simp only [rankTwoAlphabet, hj2, ↓reduceIte]
  let S : RankHostGeometry.{u, u} 1 (Sigma V) :=
    { Index := ParentBlocks.Index P
      Vertex := VertexClass P
      order := h
      order_pos := hh
      index_pos := hms.trans_le hparentCount
      class_card := ParentBlocks.card_vertexClass P
      alphabet := rankTwoAlphabet M
      alphabet_pos := hapos
      alphabet_normalized := hanorm
      hierarchy := Q
      embedding := innerEmb.trans emb
      Outside := Unit
      outside := fun _ => () }
  have hread (j : S.Index) (x : S.Vertex j) :
      S.embedding ⟨j, x⟩ = emb ⟨parent P j, coordinateEmbedding P j x⟩ := rfl
  have hparent : ∀ j (x y : S.Vertex j),
      (S.embedding ⟨j, x⟩).1 = (S.embedding ⟨j, y⟩).1 := by
    intro j x y
    rfl
  let instRetainedNonempty : ∀ j, Nonempty (S.Vertex j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [S.class_card j]; exact S.order_pos)
  obtain ⟨τ, ι, hmap, hinj'⟩ := exists_vertexMap_of_parent_constancy S.embedding hparent
  have hcomplex : S.complexity ≤ Ufinal := by
    change max (Fintype.card (ParentBlocks.Index P))
      (max (Fintype.card Unit) ((Finset.Icc 2 (1 + 1)).sup (rankTwoAlphabet M))) ≤ _
    apply max_le_max hcount
    rw [Fintype.card_unit]
    apply max_le_max le_rfl
    apply Finset.sup_le
    intro j hj
    have hj2 : j = 2 := by have := Finset.mem_Icc.mp hj; omega
    simp only [hj2, rankTwoAlphabet_two, le_refl]
  have hgood : S.Good (q S.alphabet (Fintype.card S.Index))
      (δ S.alphabet (Fintype.card S.Index)) (σ S.alphabet (Fintype.card S.Index)) := by
    have hle : ∀ j ∈ Finset.Icc 2 2,
        δ (rankTwoAlphabet M) (Fintype.card (ParentBlocks.Index P)) 2 ≤
          δ (rankTwoAlphabet M) (Fintype.card (ParentBlocks.Index P)) j := by
      intro j hj
      have hj2 : j = 2 := by have := Finset.mem_Icc.mp hj; omega
      subst j
      exact le_rfl
    exact ⟨hreg.mono_error hle, heq, happ.mono_error hle, hbalance, hfull, hne⟩
  have hroot : S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) := by
    obtain ⟨unary, hunary⟩ := exists_unary_class_colours_of_refines Psub C hC P
    intro j x y
    have hc := (hunary j x).trans (hunary j y).symm
    let f : Sigma V → Fin (a 1) := fun x => P₀.unaryColour x.1 x.2
    have hc' : f (emb ⟨parent P j, coordinateEmbedding P j x⟩) =
        f (emb ⟨parent P j, coordinateEmbedding P j y⟩) := by
      simpa only [Psub, Labeling.unaryColour_ofUnaryColour] using hc
    exact (congrArg f (hread j x)).trans (hc'.trans (congrArg f (hread j y)).symm)
  have hfirst : ((embeddingDiscard emb).card : ℝ) ≤ ρ₀ * Fintype.card (Sigma V) := by
    have hsub := equalSubdivision_discard_le hs (fun j => hsize (e j)) (hthreshold n hn).2
    have hp := card_embeddingDiscard_add_retained emb
    have hp' := card_embeddingDiscard_add_retained splitEmb
    have hcards : Fintype.card (Sigma Vord) = Fintype.card (Sigma V) := Fintype.card_congr ordEmb
    have heqcard : (embeddingDiscard emb).card = (embeddingDiscard splitEmb).card := by omega
    rw [heqcard, ← hcards]
    exact hsub
  have hsecond : ((embeddingDiscard innerEmb).card : ℝ) ≤ ρ₀ * Fintype.card (Sigma W) := by
    have hp := card_embeddingDiscard_add_retained innerEmb
    have heqcard : (embeddingDiscard innerEmb).card = ∑ i, (P i).exceptional.card := by
      omega
    rw [heqcard]
    exact hdiscard
  have hdiscardS : S.DiscardBudget ρ := by
    have hboth : S.DiscardBudget (ρ₀ + ρ₀) :=
      card_embeddingDiscard_comp_le emb innerEmb hρ₀.le hfirst hsecond
    exact hboth.mono hρ₀total
  have hdivd : d ∣ S.order := (dvd_mul_right d (max 1 Kmax)).trans hdiv
  have horder : K S.alphabet (Fintype.card S.Index) ≤ S.order := by
    have hK : K (rankTwoAlphabet M) (Fintype.card (ParentBlocks.Index P)) ≤ Kmax :=
      Finset.le_sup (Finset.mem_range.mpr (by omega))
    have hKh : Kmax ≤ h := calc
      Kmax ≤ max 1 Kmax := Nat.le_max_right _ _
      _ = 1 * max 1 Kmax := (one_mul _).symm
      _ ≤ d * max 1 Kmax := Nat.mul_le_mul_right _ hd
      _ ≤ h := Nat.le_of_dvd hh hdiv
    exact hK.trans hKh
  refine ⟨S, τ, ι, hmap, hinj', hfloor.trans hparentCount, hcomplex,
    hgood, hroot, hdiscardS, hdivd, horder, ?_⟩
  let Hfinal : Finset (Sigma V) → Fin c := transportHostSource emb H H'
  let decodeFull : ∀ e : Face 2 S.Index, Profile e.val 2 S.alphabet → Fin c :=
    fun e p => decode e (readLocalTop e.val p e (Finset.Subset.refl _))
  refine ⟨decodeFull, Hfinal, ?_, ?_, ?_⟩
  · intro F x
    dsimp only [S, Hfinal, decodeFull]
    change transportHostSource emb H H'
      ((LocalVertices.toEdge x).image (innerEmb.trans emb)) = _
    have himage : (LocalVertices.toEdge x).image (innerEmb.trans emb) =
        ((LocalVertices.toEdge x).image innerEmb).image emb := by
      change (LocalVertices.toEdge x).image (emb ∘ innerEmb) = _
      exact Finset.image_image.symm
    rw [himage, transportHostSource_apply]
    change H' ((LocalVertices.toEdge x).image innerEmb) =
      decode F (readLocalTop F.val (ofAssignment (Q.restrict F.val) x) F (Finset.Subset.refl _))
    rw [readLocalTop_ofAssignment]
    exact hdecode F x
  · intro E hE
    by_cases hpre : ∃ F : Finset (Sigma W), F.image emb = E
    · obtain ⟨F, rfl⟩ := hpre
      rw [show Hfinal = transportHostSource emb H H' from rfl, transportHostSource_apply]
      apply houtside F
      rintro ⟨F₀, x, hx⟩
      apply hE
      refine ⟨⟨F₀, x⟩, ?_⟩
      dsimp only [S, embeddedAssignmentEdge]
      change (LocalVertices.toEdge x).image (emb ∘ innerEmb) = F.image emb
      rw [← Finset.image_image]
      exact congrArg (Finset.image emb) hx
    · exact Function.extend_apply' _ _ _ hpre
  · have hWpos : 0 < Fintype.card (Sigma W) :=
      hretpos.trans_le (Fintype.card_le_of_injective innerEmb innerEmb.injective)
    have hinnerMass : mass (hostEdgeWeight 2) (changedLabels Hsub H') ≤ ν / 2 + 1 / (m * s : ℕ) :=
      (rankTwo_mass_edits_le_normalized Hsub H').trans htotal
    have hmass := mass_changedLabels_transportHostSource_le emb hWpos 2 H H'
    exact hmass.trans (hinnerMass.trans (by linarith only [hreciprocal]))

end SingletonTransfer.Regularity
