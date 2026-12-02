module

public import SingletonTransfer.Theorems.CatalogueGap

/-!
# A common capacity interface for guarded catalogues

The Boolean catalogue flag selects the full palette capacity or the ordinary
symmetric rainbow capacity. The common interface keeps the product argument
independent of this choice while retaining explicit formulas in both cases.
-/

@[expose] public section

namespace SingletonTransfer.Palette.GuardedCatalogue

universe u v w
variable {k h q : ℕ} {ι : Type u} {W : ι → Type v}

noncomputable def capacity (A : ∀ i, Palette k (W i)) (q : ℕ) (ordinary : Bool) : ℝ :=
  if ordinary then ordinaryRootClassCapacity A q else rootClassCapacity A q

@[simp] theorem capacity_false (A : ∀ i, Palette k (W i)) (q : ℕ) :
    capacity A q false = rootClassCapacity A q := rfl

@[simp] theorem capacity_true (A : ∀ i, Palette k (W i)) (q : ℕ) :
    capacity A q true = ordinaryRootClassCapacity A q := rfl

theorem capacity_nonneg (A : ∀ i, Palette k (W i)) (q : ℕ) (ordinary : Bool)
    (hAedge : ∀ i, (A i).tuples.Nonempty) : 0 ≤ capacity A q ordinary := by
  cases ordinary with
  | false => exact rootClassCapacity_nonneg A q hAedge
  | true => exact ordinaryRootClassCapacity_nonneg A q hAedge

theorem capacity_lt_one (A : ∀ i, Palette k (W i)) (q : ℕ) (ordinary : Bool)
    (hqpos : 0 < q) (hk2 : 2 ≤ k) (hAedge : ∀ i, (A i).tuples.Nonempty)
    (i : ι) [Fintype (W i)] (hR : (A i).Rainbow) : capacity A q ordinary < 1 := by
  cases ordinary with
  | false => exact rootClassCapacity_lt_one A q hqpos hk2 hAedge i hR
  | true => exact ordinaryRootClassCapacity_lt_one A q hqpos hk2 hAedge i hR

theorem lagrangian_le_capacity {V : Type w} [Fintype V] [DecidableEq V]
    {A : ∀ i, Palette k (W i)} {P : Palette k V} {ordinary : Bool}
    (hRoot : RootClass A q P) (hRainbow : P.Rainbow)
    (hsym : ordinary = true → P.Symmetric) : lagrangian P ≤ capacity A q ordinary := by
  cases ordinary with
  | false => exact lagrangian_le_rootClassCapacity hRoot
  | true => exact lagrangian_le_ordinaryRootClassCapacity hRoot hRainbow (hsym rfl)

theorem threshold_lt_sub_sample_loss_of_capacity_lt
    (A : ∀ i, Palette k (W i)) (ordinary : Bool)
    (hAedge : ∀ i, (A i).tuples.Nonempty) (hk : 3 ≤ k)
    (hq : SelectorParameters.Q k h ≤ q) {L : ℝ} (hL : capacity A q ordinary < L) :
    MomentBounds.threshold k (q : ℝ) < L - (k.choose 2 : ℝ) / ((q ^ 2 : ℕ) : ℝ) := by
  cases ordinary with
  | false => exact threshold_lt_sub_sample_loss_of_rootClassCapacity_lt A hAedge hk hq hL
  | true => exact threshold_lt_sub_sample_loss_of_ordinaryRootClassCapacity_lt A hAedge hk hq hL

end SingletonTransfer.Palette.GuardedCatalogue
