module

public import SingletonTransfer.Theorems.VertexPairProductSelector
public import SingletonTransfer.Palette.RainbowCoordinateDegrees
public import SingletonTransfer.Palette.RainbowRootLabelling

/-! The weighted vertex--pair product lemma for arbitrary finite palettes.
Only the forbidden source palettes are rainbow; the factors may contain
repeated-color tuples. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open scoped BigOperators
universe u v w z y
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} [Fintype W] [DecidableEq W]
  {α : Type z} [Nonempty α] {C : α → Type y} [∀ a, Fintype (C a)]
  {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W} {A : ∀ a, Palette 3 (C a)}
attribute [local instance] Classical.propDecidable

theorem exists_rootClass_image_factor_of_general_dense_shadow_product_hom {q h : ℕ}
    (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hA : ∀ a, (A a).Rainbow) (hsize : ∀ a, Fintype.card (C a) ≤ h)
    {μ : ∀ i, X i → ℝ} (hμ : ∀ i, IsProbabilityWeight (μ i))
    (hpos : ∀ i x, 0 < μ i x)
    (hdeg : ∀ i, (P i).AverageCoordinateDegreeAbove (μ i) (shadowSelectorThreshold q))
    (φ : Hom (pi P) T) (hT : RootClass A q T) :
    ∃ j, ∃ S : FinitePalette 3, RootClass A q S.palette ∧ Nonempty (Hom (P j) S.palette) := by
  classical
  let gap (i : ι) (x : X i) :=
    averageCoordinateDegree (P i) (μ i) x - shadowSelectorThreshold q
  have hgap (i : ι) (x : X i) : 0 < gap i x := sub_pos.mpr (hdeg i x (hpos i x))
  have hnat (i : ι) (x : X i) : ∃ n : ℕ, 3/gap i x < n := exists_nat_gt _
  choose n hn using hnat
  let H := max 3 h
  let L := (q+1)*(H-1)+1 + (∑ i, ∑ x : X i, n i x) + 1
  have hL : 0 < L := by dsimp only [L]; omega
  have hclone : (q+1)*(H-1)+1 ≤ L := by dsimp only [L]; omega
  have hsmall (i : ι) (x : X i) : 3/(L : ℝ) < gap i x := by
    have hnx : n i x ≤ ∑ y : X i, n i y :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    have hni : (∑ y : X i, n i y) ≤ ∑ j, ∑ y : X j, n j y :=
      Finset.single_le_sum (f := fun j : ι => ∑ y : X j, n j y)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hnL : n i x ≤ L := by dsimp only [L]; omega
    have hnLR : (n i x : ℝ) ≤ L := Nat.cast_le.mpr hnL
    have ht := (div_lt_iff₀ (hgap i x)).mp (hn i x)
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hL)).mpr
    exact ht.trans_le (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_right hnLR (hgap i x).le)
  let B (i : ι) := (P i).rainbowBlowup L
  let ν (i : ι) := splitWeight L (μ i)
  have hν (i : ι) : IsProbabilityWeight (ν i) := (hμ i).splitWeight hL
  have hνpos (i : ι) (x : X i × Fin L) : 0 < ν i x :=
    div_pos (hpos i x.1) (Nat.cast_pos.mpr hL)
  have hB (i : ι) : (B i).AverageCoordinateDegreeAbove (ν i) (shadowSelectorThreshold q) := by
    intro x _
    have hb := averageCoordinateDegree_rainbowBlowup_lower (P i) (hμ i) hL x
    have hs := hsmall i x.1
    dsimp only [gap] at hs
    exact lt_of_lt_of_le (by linarith only [hs]) hb
  let project : Hom (pi B) (pi P) :=
    piHom fun i => ((P i).rainbowBlowupHom L).comp (evalHom B i)
  obtain ⟨j,S,hS,hmap⟩ := exists_rootClass_image_factor_of_dense_shadow_product_hom hh hq
    (fun i => rainbow_rainbowBlowup (P i) L) hA hsize hν hνpos hB (φ.comp project) hT
  refine ⟨j, ?_⟩
  exact (rootClass_hom_rainbowBlowup_iff A (P j) (le_max_left 3 h) hA
    (fun a => (hsize a).trans (le_max_right 3 h)) hclone).mp ⟨S,hS,hmap⟩

end SingletonTransfer.Palette
