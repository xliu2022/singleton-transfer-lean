module

public import SingletonTransfer.Cherry.ReducedCriterion
public import SingletonTransfer.Density.DirectedWeightedSeeds
public import SingletonTransfer.Density.DirectedBlowup

/-! Directed weighted seeds force genuine reduced copies through the proved cherry count. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

theorem exists_reduced_embedding_above_directed
    {ι : Type v} [Fintype ι] (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i+2)))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (hd : DirectedDensity.density (fun i => (F i).facePalette) < d) :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ R : ReducedGraph 3 (Fin n), R.CompletionDense d →
      ∃ i, Nonempty (ReducedGraph.Embedding (F i) R) := by
  let a := DirectedDensity.density (fun i => (F i).facePalette)
  let τ := min ((d-a)/4) (1/2)
  have hτ : 0 < τ := lt_min (div_pos (sub_pos.mpr hd) (by norm_num)) (by norm_num)
  have hτone : τ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have ha : a < d-2*τ := by
    have h := min_le_left ((d-a)/4) (1/2 : ℝ)
    change τ ≤ (d-a)/4 at h
    linarith only [hd,h]
  obtain ⟨s,hs,hseed⟩ := DirectedDensity.exists_weighted_positive_count
    (fun i => (F i).facePalette) (fun i => KGraph.facePalette_tuples_nonempty (hF i)) ha
  let mmax := ∑ i, Fintype.card (Face 2 (Fin (r i+2)))
  let hmax := ∑ i, r i
  let E := ∑ i, (F i).edges.card
  exact exists_reduced_embedding_from_seed r F mmax hmax E
    (fun i => Finset.single_le_sum (f := fun j => Fintype.card (Face 2 (Fin (r j+2))))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (fun i => Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (fun i => Finset.single_le_sum (f := fun j => (F j).edges.card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    hτ hτone hs hseed

theorem exists_reduced_embedding_of_facePalette_hom
    {r : ℕ} (H : KGraph 3 (Fin (r+2))) (hH : H.edges.Nonempty)
    {V : Type u} [Fintype V] (P : Palette 3 V) (hP : P.tuples.Nonempty) (hRainbow : P.Rainbow)
    (f : Palette.Hom H.facePalette P) {d : ℝ}
    (hd : DirectedDensity.density (fun _ : Unit => P) < d) :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ R : ReducedGraph 3 (Fin n), R.CompletionDense d →
      Nonempty (ReducedGraph.Embedding H R) := by
  have hmono := DirectedDensity.singleton_density_le_of_hom H.facePalette P
    (KGraph.facePalette_tuples_nonempty hH) hP hRainbow f
  obtain ⟨n,hn,hforce⟩ := exists_reduced_embedding_above_directed (fun _ : Unit => r)
    (fun _ => H) (fun _ => hH) (hmono.trans_lt hd)
  exact ⟨n,hn,fun R hR => (hforce R hR).choose_spec⟩

end SingletonTransfer.Cherry
