module

public import SingletonTransfer.Density.Directed
public import SingletonTransfer.Palette.CompletionInduced

/-! Every sufficiently large high-codegree subset contains an actual input relation. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedDensity

open Palette

universe u v w z
variable {ι : Type u} {C : ι → Type v}

theorem eventually_embeds {F : ∀ i, Palette 3 (C i)} {a : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ha : density F < a) :
    ∃ N : ℕ, ∀ (V : Type w) [Fintype V] (P : Palette 3 V), N ≤ Fintype.card V →
      P.Rainbow → P.HasMinCodegree (a*Fintype.card V) →
        ∃ i, Nonempty (Embedding (F i) P) := by
  obtain ⟨N,hN⟩ := eventually_not_free ha0 ha1 ha
  refine ⟨N,?_⟩
  intro V inst P hsize hR hP
  let e := (Fintype.equivFin V).symm
  have hnot := hN (Fintype.card V) hsize (P.clone e) (hR.clone e)
    (hP.cloneEquiv e)
  classical
  change ¬ ∀ i, ¬ Nonempty (Embedding (F i) (P.clone e)) at hnot
  push Not at hnot
  obtain ⟨i,⟨f⟩⟩ := hnot
  exact ⟨i,⟨(cloneEmbedding P e.toEmbedding).comp f⟩⟩

theorem exists_large_subset_forcing (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) {a d w : ℝ}
    (ha : density F < a) (ha1 : a ≤ 1) (hw : 0 < w)
    (hmargin : 1-d ≤ (1-a)*w) :
    ∃ N : ℕ, 0 < N ∧ ∀ (V : Type z) [Fintype V] (P : Palette 3 V),
      N ≤ Fintype.card V → P.Rainbow → P.HasMinCodegree (d*Fintype.card V) →
      ∀ S : Finset V, w*Fintype.card V ≤ (S.card : ℝ) →
        ∃ i, Nonempty (Embedding (F i) (P.induce S)) := by
  have ha0 : 0 ≤ a := (density_nonneg hF).trans ha.le
  obtain ⟨N₀,hforce⟩ := eventually_embeds (F := F) ha0 ha1 ha
  obtain ⟨N,hN⟩ := exists_nat_gt ((N₀ : ℝ)/w+1)
  have hNpos : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < N by
      have hnonneg := div_nonneg (Nat.cast_nonneg N₀ (α := ℝ)) hw.le
      linarith only [hN,hnonneg])
  refine ⟨N,hNpos,?_⟩
  intro V inst P hn hR hP S hS
  have hnR : (N : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr hn
  have hratio : (N₀ : ℝ)/w < Fintype.card V := by linarith only [hN,hnR]
  have horder : N₀ ≤ Fintype.card S := by
    have h' := (div_lt_iff₀ hw).mp hratio
    rw [Fintype.card_coe]
    exact_mod_cast (show (N₀ : ℝ) ≤ S.card by nlinarith only [h',hS])
  apply hforce S (P.induce S) horder (hR.induce S)
  apply (hP.induce S).mono
  rw [Fintype.card_coe]
  have hs := mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr ha1)
  have hm := mul_le_mul_of_nonneg_right hmargin (Nat.cast_nonneg (Fintype.card V) (α := ℝ))
  nlinarith only [hs,hm]

end SingletonTransfer.DirectedDensity
