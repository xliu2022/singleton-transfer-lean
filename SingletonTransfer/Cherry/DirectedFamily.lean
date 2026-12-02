module

public import SingletonTransfer.Cherry.DirectedSeeds
public import SingletonTransfer.Palette.FaceFamily
public import SingletonTransfer.Reduced.SourceComposition

/-! The cherry reduced criterion for arbitrary finite forbidden types and all their vertex orders. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

universe u v

theorem exists_reduced_embedding_above_directed_order
    {ι : Type u} [Fintype ι] (h : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (h i)))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (hd : DirectedDensity.density (fun i => (F i).facePalette) < d) :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ R : ReducedGraph 3 (Fin n), R.CompletionDense d →
      ∃ i, Nonempty (ReducedGraph.Embedding (F i) R) := by
  have hh (i : ι) : 2 ≤ h i := by
    obtain ⟨e,he⟩ := hF i
    have hc := Finset.card_le_univ e
    rw [(F i).uniform e he,Fintype.card_fin] at hc
    omega
  obtain ⟨r,hr⟩ : ∃ r : ι → ℕ, h = fun i => r i+2 := by
    refine ⟨fun i => h i-2,funext fun i => ?_⟩
    exact (Nat.sub_add_cancel (hh i)).symm
  subst h
  exact exists_reduced_embedding_above_directed r F hF hd

theorem exists_reduced_embedding_above_directed_faceFamily
    {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph 3 (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {d : ℝ}
    (hd : DirectedDensity.density (Palette.FaceFamily.palette F) < d) :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ R : ReducedGraph 3 (Fin n), R.CompletionDense d →
      ∃ i, Nonempty (ReducedGraph.Embedding (F i) R) := by
  let H (j : Palette.FaceFamily.Index F) := (F j.1).relabel j.2
  have hH (j : Palette.FaceFamily.Index F) : (H j).edges.Nonempty := by
    simpa only [H,KGraph.relabel,Finset.image_nonempty] using hF j.1
  obtain ⟨n,hn,hforce⟩ := exists_reduced_embedding_above_directed_order
    (fun j : Palette.FaceFamily.Index F => Fintype.card (C j.1)) H hH hd
  refine ⟨n,hn,?_⟩
  intro R hR
  obtain ⟨j,⟨e⟩⟩ := hforce R hR
  exact ⟨j.1,⟨e.precomp ((F j.1).relabelEmbedding j.2)⟩⟩

end SingletonTransfer.Cherry
