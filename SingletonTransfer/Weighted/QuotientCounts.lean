module

public import SingletonTransfer.Weighted.SetSections

/-!
# Finite weighted quotient counting

Factoring a color map through its image removes repeated probability factors,
so its product weight can only increase. Summing over all bounded quotient
maps costs at most the explicit finite factor `(H+1)^H`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

/-- Repeated factors in `[0,1]` can only decrease a product. -/
theorem prod_comp_surjective_le {X : Type u} {Y : Type v}
    [Fintype X] [Fintype Y] (f : X → Y) (hf : Function.Surjective f)
    (a : Y → ℝ) (ha : ∀ y, a y ∈ Set.Icc (0 : ℝ) 1) :
    (∏ x, a (f x)) ≤ ∏ y, a y := by
  let s := Function.surjInv hf
  have hs : Function.RightInverse s f := Function.surjInv_eq hf
  have hsinj : Function.Injective s := hs.injective
  let S : Finset X := Finset.univ.image s
  have hprod : (∏ x ∈ S, a (f x)) = ∏ y, a y := by
    rw [Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro y _
      rw [hs y]
    · exact fun x _ y _ h => hsinj h
  exact (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ S)
    (fun x _ => (ha (f x)).1) (fun x _ _ => (ha (f x)).2)).trans_eq hprod

variable {V : Type w} [Fintype V] {s H : ℕ}

/-- A union of quotient images has at most the summed image weights,
with an explicit factor independent of the host color set. -/
theorem mass_le_bounded_quotient_sum {μ : V → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (hs : s ≤ H) (S : Finset (Fin s → V))
    (B : ∀ r : Fin (H + 1), Finset (Fin r.val → V))
    (hcover : ∀ f ∈ S, ∃ r : Fin (H + 1), ∃ u : Fin s → Fin r.val,
      Function.Surjective u ∧ ∃ g ∈ B r, g ∘ u = f) :
    mass (piWeight (fun _ : Fin s => μ)) S ≤
      (((H + 1) ^ H : ℕ) : ℝ) *
        ∑ r : Fin (H + 1), mass (piWeight (fun _ : Fin r.val => μ)) (B r) := by
  let J := Σ r : Fin (H + 1), {u : Fin s → Fin r.val // Function.Surjective u}
  let E (p : J) : Finset (Fin s → V) := (B p.1).image (fun g => g ∘ p.2.val)
  have hsub : S ⊆ Finset.univ.biUnion E := by
    intro f hf
    obtain ⟨r, u, hu, g, hg, hfg⟩ := hcover f hf
    exact Finset.mem_biUnion.mpr ⟨⟨r, ⟨u, hu⟩⟩, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨g, hg, hfg⟩⟩
  have hμprod : ∀ f : Fin s → V, 0 ≤ piWeight (fun _ => μ) f :=
    piWeight_nonneg (fun _ => hμ.1)
  have hE (p : J) : mass (piWeight (fun _ : Fin s => μ)) (E p) ≤
      mass (piWeight (fun _ : Fin p.1.val => μ)) (B p.1) := by
    have hinj : Function.Injective (fun g : Fin p.1.val → V => g ∘ p.2.val) := by
      intro g g' he
      funext j
      obtain ⟨i, rfl⟩ := p.2.property j
      exact congrFun he i
    change (∑ f ∈ (B p.1).image (fun g => g ∘ p.2.val),
      piWeight (fun _ : Fin s => μ) f) ≤ _
    rw [Finset.sum_image (fun _ _ _ _ he => hinj he)]
    apply Finset.sum_le_sum
    intro g _
    exact prod_comp_surjective_le p.2.val p.2.property (μ ∘ g)
      (fun j => ⟨hμ.1 (g j), hμ.le_one (g j)⟩)
  have hcard (r : Fin (H + 1)) :
      (Fintype.card {u : Fin s → Fin r.val // Function.Surjective u} : ℝ) ≤
        (((H + 1) ^ H : ℕ) : ℝ) := by
    apply Nat.cast_le.mpr
    calc
      _ ≤ Fintype.card (Fin s → Fin r.val) := Fintype.card_subtype_le _
      _ = r.val ^ s := by simp only [Fintype.card_fun, Fintype.card_fin]
      _ ≤ (H + 1) ^ s := Nat.pow_le_pow_left r.isLt.le _
      _ ≤ (H + 1) ^ H := Nat.pow_le_pow_right (by omega) hs
  calc
    _ ≤ mass (piWeight (fun _ : Fin s => μ)) (Finset.univ.biUnion E) :=
      mass_mono hμprod hsub
    _ ≤ ∑ p : J, mass (piWeight (fun _ : Fin s => μ)) (E p) :=
      mass_biUnion_le hμprod _ _
    _ ≤ ∑ p : J, mass (piWeight (fun _ : Fin p.1.val => μ)) (B p.1) :=
      Finset.sum_le_sum (fun p _ => hE p)
    _ = ∑ r : Fin (H + 1),
        (Fintype.card {u : Fin s → Fin r.val // Function.Surjective u} : ℝ) *
          mass (piWeight (fun _ : Fin r.val => μ)) (B r) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro r _
      change (∑ _u : {u : Fin s → Fin r.val // Function.Surjective u},
        mass (piWeight (fun _ : Fin r.val => μ)) (B r)) = _
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ r : Fin (H + 1), (((H + 1) ^ H : ℕ) : ℝ) *
        mass (piWeight (fun _ : Fin r.val => μ)) (B r) :=
      Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_right (hcard r)
        (mass_nonneg (piWeight_nonneg (fun _ => hμ.1)) _))
    _ = _ := (Finset.mul_sum _ _ _).symm

end SingletonTransfer.WeightedKernel
