module

public import SingletonTransfer.Structure.FiniteVertexDeletion
public import SingletonTransfer.Structure.FiniteNearStationarity
public import SingletonTransfer.Structure.F5Density

/-!
# Few low-degree vertices in near-extremal cancellative triple systems

This is an actual finite degree statement. The variance theorem is applied
to the finite graph's own kernel, so no representation theorem for a limit
is needed. The threshold is measured using the original order.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Filter Constructions Structure
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Vertices below the extremal triple-system degree by `ε * n²`. -/
def lowDegreeVertices (G : KGraph 3 V) (ε : ℝ) : Finset V :=
  Finset.univ.filter fun x =>
    (G.vertexDegree x : ℝ) < (1 / 9 - ε) * (Fintype.card V : ℝ)^2

theorem vertexDegree_ge_of_not_lowDegree (G : KGraph 3 V) (ε : ℝ)
    {x : V} (hx : x ∉ G.lowDegreeVertices ε) :
    (1 / 9 - ε) * (Fintype.card V : ℝ)^2 ≤ G.vertexDegree x := by
  simpa only [lowDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and,
    not_lt] using hx

/-- Near-extremality forces concentration of the actual normalized vertex
degrees, including for a varying finite vertex set. -/
theorem cancellative_vertexDegree_variance_tendsto_zero
    (N : ℕ → ℕ) (G : ∀ j, KGraph 3 (Fin (N j)))
    (hN : ∀ j, 0 < N j) (hG : ∀ j, (G j).Cancellative)
    (hnear : Tendsto (fun j => (G j).uniformValue) atTop (𝓝 (2 / 9 : ℝ))) :
    Tendsto (fun j => (∑ x : Fin (N j),
      (2 * ((G j).vertexDegree x : ℝ) / (N j : ℝ)^2 - (G j).uniformValue)^2) /
        (N j : ℝ)) atTop (𝓝 0) := by
  have ht := finite_pairDegree_row_variance_tendsto_zero (m := 1)
    (fun _ : Unit => f5) (fun _ => f5_edges_nonempty) N G hN
    (fun j _ => (hG j).homFree_f5)
    (by simpa only [density_f5] using hnear)
  have hr (j : ℕ) (x : Fin (N j)) :
      (∑ y : Fin (N j), (G j).normalizedPairDegree x y) / (N j : ℝ) =
        2 * ((G j).vertexDegree x : ℝ) / (N j : ℝ)^2 := by
    simpa only [Fintype.card_fin] using mean_normalizedPairDegree_triple (G j) x
  simpa only [hr] using ht

/-- For every fixed positive degree tolerance, the proportion of low-degree
vertices tends to zero. No minimum-degree hypothesis is imposed on the input. -/
theorem cancellative_lowDegree_fraction_tendsto_zero
    (N : ℕ → ℕ) (G : ∀ j, KGraph 3 (Fin (N j)))
    (hN : ∀ j, 0 < N j) (hG : ∀ j, (G j).Cancellative)
    (hnear : Tendsto (fun j => (G j).uniformValue) atTop (𝓝 (2 / 9 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j => (((G j).lowDegreeVertices ε).card : ℝ) / (N j : ℝ))
      atTop (𝓝 0) := by
  let q (j : ℕ) (x : Fin (N j)) : ℝ :=
    2 * ((G j).vertexDegree x : ℝ) / (N j : ℝ)^2
  let v (j : ℕ) : ℝ := (∑ x : Fin (N j), (q j x - (G j).uniformValue)^2) / (N j : ℝ)
  have hv : Tendsto v atTop (𝓝 0) :=
    cancellative_vertexDegree_variance_tendsto_zero N G hN hG hnear
  have hp : ∀ᶠ j in atTop, (2 / 9 : ℝ) - ε < (G j).uniformValue :=
    hnear.eventually (Ioi_mem_nhds (by linarith))
  have heps : 0 < ε^2 := sq_pos_of_pos hε
  have hb : ∀ᶠ j in atTop,
      (((G j).lowDegreeVertices ε).card : ℝ) / (N j : ℝ) ≤ v j / ε^2 := by
    filter_upwards [hp] with j hj
    have hn : 0 < (N j : ℝ) := Nat.cast_pos.mpr (hN j)
    have hpoint {x : Fin (N j)} (hx : x ∈ (G j).lowDegreeVertices ε) :
        ε^2 ≤ (q j x - (G j).uniformValue)^2 := by
      have hx' : ((G j).vertexDegree x : ℝ) < (1 / 9 - ε) * (N j : ℝ)^2 := by
        simpa only [lowDegreeVertices, Finset.mem_filter, Finset.mem_univ,
          true_and, Fintype.card_fin] using hx
      have hq : q j x < 2 / 9 - 2 * ε := by
        dsimp only [q]
        apply (div_lt_iff₀ (sq_pos_of_pos hn)).mpr
        nlinarith
      have hgap : ε ≤ (G j).uniformValue - q j x := by linarith
      nlinarith [mul_self_le_mul_self hε.le hgap]
    have hsum : (((G j).lowDegreeVertices ε).card : ℝ) * ε^2 ≤
        ∑ x : Fin (N j), (q j x - (G j).uniformValue)^2 := by
      calc
        _ = ∑ _x ∈ (G j).lowDegreeVertices ε, ε^2 := by simp
        _ ≤ ∑ x ∈ (G j).lowDegreeVertices ε, (q j x - (G j).uniformValue)^2 :=
          Finset.sum_le_sum fun x hx => hpoint hx
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
    apply (le_div_iff₀ heps).mpr
    calc
      _ = ((((G j).lowDegreeVertices ε).card : ℝ) * ε^2) / (N j : ℝ) := by ring
      _ ≤ v j := div_le_div_of_nonneg_right hsum hn.le
  exact squeeze_zero' (Eventually.of_forall fun _ => by positivity) hb
    (by simpa using hv.div_const (ε^2))

/-- The actual complement of the low-degree set gives a large induced
cancellative graph of high minimum degree, with an explicit deletion bound.
All scales use the original order, which is useful for later link estimates. -/
theorem eventually_highDegree_induced_cancellative
    (N : ℕ → ℕ) (G : ∀ j, KGraph 3 (Fin (N j)))
    (hN : ∀ j, 0 < N j) (hG : ∀ j, (G j).Cancellative)
    (hnear : Tendsto (fun j => (G j).uniformValue) atTop (𝓝 (2 / 9 : ℝ)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∃ S : Finset (Fin (N j)),
      (1 - ε) * (N j : ℝ) ≤ (S.card : ℝ) ∧
      (G j |>.induce S).Cancellative ∧
      (∀ x : S, (1 / 9 - 2 * ε) * (N j : ℝ)^2 ≤
        ((G j).induce S).vertexDegree x) ∧
      ((G j).edges.card : ℝ) - ((G j).induce S).edges.card ≤ ε * (N j : ℝ)^3 := by
  have ht := cancellative_lowDegree_fraction_tendsto_zero N G hN hG hnear ε hε
  have he : ∀ᶠ j in atTop,
      (((G j).lowDegreeVertices ε).card : ℝ) / (N j : ℝ) < ε :=
    ht.eventually (Iio_mem_nhds hε)
  filter_upwards [he] with j hj
  let B := (G j).lowDegreeVertices ε
  let S := Bᶜ
  have hn : 0 < (N j : ℝ) := Nat.cast_pos.mpr (hN j)
  have hb : (B.card : ℝ) ≤ ε * (N j : ℝ) :=
    ((div_lt_iff₀ hn).mp hj).le
  have hsB : Sᶜ = B := compl_compl B
  have hcard : (S.card : ℝ) + B.card = N j := by
    have h : S.card + B.card = N j := by
      simpa only [S, Fintype.card_fin] using Finset.card_compl_add_card B
    exact_mod_cast h
  refine ⟨S, by nlinarith, ?_, ?_, ?_⟩
  · exact cancellative_of_homFree_f5 ((hG j).homFree_f5.precomp
      ((G j).induceEmbedding S).toHom)
  · intro x
    have hx : x.val ∉ (G j).lowDegreeVertices ε := Finset.mem_compl.mp x.property
    have hd : (1 / 9 - ε) * (N j : ℝ)^2 ≤ (G j).vertexDegree x.val := by
      simpa only [Fintype.card_fin] using (G j).vertexDegree_ge_of_not_lowDegree ε hx
    have hl : ((G j).vertexDegree x.val : ℝ) ≤
        ((G j).induce S).vertexDegree x + (B.card : ℝ) * (N j : ℝ) := by
      exact_mod_cast (by simpa only [hsB, Fintype.card_fin] using
        (G j).vertexDegree_triple_le_induce_add S x)
    have hbn := mul_le_mul_of_nonneg_right hb hn.le
    nlinarith
  · have hc : ((G j).induce S).edges.card ≤ (G j).edges.card := by
      rw [card_edges_induce]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    have hl : ((G j).edges.card : ℝ) - ((G j).induce S).edges.card ≤
        (B.card : ℝ) * (N j : ℝ)^2 := by
      have h := (G j).card_edges_sub_induce_triple_le S
      rw [hsB, Fintype.card_fin] at h
      exact_mod_cast h
    have hm := mul_le_mul_of_nonneg_right hb (sq_nonneg (N j : ℝ))
    nlinarith

end SingletonTransfer.KGraph
