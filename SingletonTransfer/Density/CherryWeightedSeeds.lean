module

public import SingletonTransfer.Cherry.FaceColourProbability
public import SingletonTransfer.Hypergraph.OrderedEmbeddingFactorization
public import SingletonTransfer.Palette.FaceColourCounts

/-! A genuine uniform positive face-palette count above the actual cherry threshold. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.CherryDensity

open Palette WeightedKernel
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]
  [∀ i, DecidableEq (C i)]

theorem exists_weighted_face_count_le_one (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : density F < d) (hd1 : d ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type w) [Fintype V] (P : Palette 3 V) (μ : V → ℝ),
      IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ d →
        ∃ j : FaceFamily.Index F, c ≤ homDensity (FaceFamily.palette F j) P μ := by
  obtain ⟨η,hη,N,hforce⟩ := TestDensity.eventually_embeds
    ((density_nonneg hF).trans hd.le) hd1 hd
  obtain ⟨n,hn,hnpos,hprob⟩ := exists_uniform_cherry_colour_order.{w} hη N
  let T := Σ j : FaceFamily.Index F, Fin (Fintype.card (C j.1)) ↪o Fin n
  let c : ℝ := 1/(2*((Fintype.card T : ℝ)+1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hbudget : (Fintype.card T : ℝ)*c ≤ 1/2 := by
    have hden : 0 < 2*((Fintype.card T : ℝ)+1) := by positivity
    dsimp [c]
    rw [mul_one_div]
    apply (div_le_iff₀ hden).mpr
    nlinarith only [Nat.cast_nonneg (Fintype.card T) (α := ℝ)]
  refine ⟨c,hc,?_⟩
  intro V inst P μ hμ hP
  let : DecidableEq V := Classical.decEq _
  let ω := piWeight (fun _ : Face 2 (Fin n) => μ)
  have hω : IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ : Face 2 (Fin n) => hμ)
  let event (t : T) := orderedColourEvent ((F t.1.1).relabel t.1.2) P t.2
  have hcover : cherryDenseColourings P d η ⊆ Finset.univ.biUnion event := by
    intro χ hχ
    obtain ⟨i,⟨f⟩⟩ := hforce n hn (P.graphOfFaceColours χ)
      ((mem_cherryDenseColourings P d η χ).mp hχ)
    obtain ⟨e,g,_,hmap⟩ := f.exists_ordered_relabel
    exact Finset.mem_biUnion.mpr ⟨⟨⟨i,e⟩,g⟩,Finset.mem_univ _,
      mem_orderedColourEvent_of_map ((F i).relabel e) P g χ hmap⟩
  have hsum : (1/2 : ℝ) < ∑ t : T, homDensity (FaceFamily.palette F t.1) P μ := by
    have hgood := hprob V P μ hμ d hd1 hP
    apply hgood.trans_le
    calc
      _ ≤ mass ω (Finset.univ.biUnion event) := mass_mono hω.1 hcover
      _ ≤ ∑ t : T, mass ω (event t) := mass_biUnion_le hω.1 Finset.univ event
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        exact orderedColourEvent_mass ((F t.1.1).relabel t.1.2) P t.2 hμ
  by_contra hnone
  have hall (j : FaceFamily.Index F) : homDensity (FaceFamily.palette F j) P μ ≤ c := by
    exact (lt_of_not_ge (fun h => hnone ⟨j,h⟩)).le
  have hupper : (∑ t : T, homDensity (FaceFamily.palette F t.1) P μ) ≤
      (Fintype.card T : ℝ)*c := by
    calc
      _ ≤ ∑ _t : T, c := Finset.sum_le_sum fun t _ => hall t.1
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact (not_lt_of_ge (hupper.trans hbudget)) hsum

theorem exists_weighted_face_count (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ} (hd : density F < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type w) [Fintype V] (P : Palette 3 V) (μ : V → ℝ),
      IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ d →
        ∃ j : FaceFamily.Index F, c ≤ homDensity (FaceFamily.palette F j) P μ := by
  by_cases hd1 : d ≤ 1
  · exact exists_weighted_face_count_le_one F hF hd hd1
  · refine ⟨1,zero_lt_one,?_⟩
    intro V inst P μ hμ hP
    have hex : ∃ v, 0 < μ v := by
      by_contra h
      have hz : ∀ v, μ v = 0 := fun v => le_antisymm (le_of_not_gt (fun hv => h ⟨v,hv⟩)) (hμ.1 v)
      have hh := hμ.2
      simp only [hz,Finset.sum_const_zero] at hh
      norm_num at hh
    obtain ⟨v,_⟩ := hex
    have h := (hP 0 (fun _ => v)).trans (mass_le_one hμ _)
    exact (hd1 h).elim

end SingletonTransfer.CherryDensity
