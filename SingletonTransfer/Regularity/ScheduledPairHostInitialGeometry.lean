module

public import SingletonTransfer.Regularity.PairHostGeometry
public import SingletonTransfer.Regularity.HostRankTwoFullDomain
public import SingletonTransfer.Regularity.OrdinalHostCoordinates

/-!
# Constructing the actual initial regular pair geometry

A constant one-colour pair source is fed into the proved host constructor.
The resulting actual equal child classes and pair hierarchy are bundled
with their original-host embedding and a one-label outside partition.
No initial regular or balanced pair hierarchy is assumed. Initial unary
colours are constant on the actual retained classes, and the true discarded
set satisfies the requested original-host budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition ParentBlocks VertexRefinement

universe u

attribute [local instance] Classical.propDecidable

/-- The actual initial regular pair geometry and its size bound precede
every later divisibility request and all actual vertex and unary data. -/
theorem exists_scheduled_initial_geometry_before_divisibility
    (m : ℕ) (a : ℕ → ℕ) (hm : 0 < m)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀ ∧ ρ₀ < 1)
    (q : ℕ → ℕ → ℕ) (hq : ∀ M t, 0 < q M t) (η : ℕ → ℕ → ℝ)
    (hη : ∀ M t, 0 < η M t) :
    ∃ M U : ℕ, 0 < M ∧ 0 < U ∧
      ∀ D : ℕ, 0 < D → ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n → ∀ (V : Fin m → Type u) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) → ∀ P₀ : Labeling V 1 a,
            ∃ S : PairHostGeometry.{u, u} (Sigma V),
              S.alphabet = M ∧ D ∣ S.order ∧
              m ≤ Fintype.card S.Index ∧ Fintype.card S.Index ≤ U ∧
              S.complexity ≤ max U (max M 1) ∧ Fintype.card S.Outside = 1 ∧
              S.Good (q M (Fintype.card S.Index)) (η M (Fintype.card S.Index)) (1 / 2) ∧
              S.DiscardBudget ρ₀ ∧
              S.CapturesRoot (fun x : Sigma V => P₀.unaryColour x.1 x.2) := by
  obtain ⟨M, hM, _hM₀, _hdivM, hconstruct⟩ :=
    exists_host_rankTwo_full_domain_before_errors.{u}
      m 1 1 1 a hm (by decide) (by decide) hρ₀ (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨U, hU, hUconstruct⟩ := hconstruct (η M) (fun _ => (1 / 2 : ℝ))
    (q M) (hη M) (fun _ => by norm_num) (hq M)
  refine ⟨M, U, hM, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNconstruct⟩ := hUconstruct D hD
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀
  obtain ⟨b, h, C, P, Q, _decode, _H', hC, hh, hdiv, hcount, hsurj, hinj,
      hvolume, hdiscard, _hretpos, _hcapture, hreg, heq, happ, hbalance,
      hfull, hne, _herror, _hdecode, _houtside, _htotal⟩ :=
    hNconstruct n hn V hsize P₀ (fun _ => (0 : Fin 1))
  let : LinearOrder (ParentBlocks.Index P) := finiteIndexLinearOrder (ParentBlocks.Index P)
  have hparentCount : m ≤ Fintype.card (ParentBlocks.Index P) := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective (parent P) hsurj
  let S : PairHostGeometry.{u, u} (Sigma V) :=
    { Index := ParentBlocks.Index P
      Vertex := VertexClass P
      order := h
      order_pos := hh
      index_pos := hm.trans_le hparentCount
      class_card := ParentBlocks.card_vertexClass P
      alphabet := M
      alphabet_pos := hM
      hierarchy := Q
      embedding := ⟨vertexMap (parent P) (coordinateEmbedding P), hinj⟩
      Outside := PUnit
      outside := fun _ => PUnit.unit }
  refine ⟨S, rfl, hdiv, hparentCount, hcount, ?_, ?_,
    ⟨hreg, heq, happ, hbalance, hfull, hne⟩, ?_, ?_⟩
  · change max (Fintype.card (ParentBlocks.Index P)) (max M (Fintype.card PUnit)) ≤ _
    simpa only [Fintype.card_punit] using
      (max_le_max hcount (show max M 1 ≤ max M 1 from le_rfl))
  · exact Fintype.card_punit
  · have hpart := card_embeddingDiscard_add_retained S.embedding
    have hlocal : (embeddingDiscard S.embedding).card =
        ∑ i, (P i).exceptional.card := by
      change (embeddingDiscard S.embedding).card +
        Fintype.card (Sigma (VertexClass P)) = Fintype.card (Sigma V) at hpart
      omega
    change ((embeddingDiscard S.embedding).card : ℝ) ≤ ρ₀ * Fintype.card (Sigma V)
    rw [hlocal]
    exact hdiscard
  · obtain ⟨unary, hunary⟩ := exists_unary_class_colours_of_refines P₀ C hC P
    intro j x y
    exact (hunary j x).trans (hunary j y).symm

end SingletonTransfer.Regularity.PairHostGeometry
