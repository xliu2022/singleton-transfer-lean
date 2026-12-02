module

public import SingletonTransfer.Palette.DirectedProductLinks
public import SingletonTransfer.Weighted.UnequalTwoSections
public import SingletonTransfer.Weighted.SingleAnchorEvent

/-! Two ordered product sections with distinct lower bounds control a cross-independent third section. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open InjectionChannel WeightedKernel Reduced.Sampling Finset

universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {V : ι → Type v} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem directedProduct_cross_unequal (P : ∀ i, Palette 3 (V i))
    (hR : ∀ i, (P i).Rainbow) {r ε : ℝ} (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card (V i)))
    (hn : ∀ i, 1 < Fintype.card (V i)) (herr : ∀ i, error (Fin 1) (V i) ≤ ε)
    (A B C : Finset (∀ i, V i))
    (hA : 0 < mass (piWeight (fun i => uniformWeight (V i))) A)
    (hB : 0 < mass (piWeight (fun i => uniformWeight (V i))) B)
    (hproduct : 36*r^2 < mass (piWeight (fun i => uniformWeight (V i))) A*
      mass (piWeight (fun i => uniformWeight (V i))) B)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C, ![x,y,z] ∉ (pi P).tuples) :
    mass (piWeight (fun i => uniformWeight (V i))) C ≤
      4*ε^2/mass (piWeight (fun i => uniformWeight (V i))) A+
      4*ε^2/mass (piWeight (fun i => uniformWeight (V i))) B := by
  classical
  let instVertex (i : ι) : Nonempty (V i) := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt (hn i))
  let instAnchor (i : ι) : Nonempty (Fin 1 ↪ V i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (hn i).le)
  let μ := piWeight (fun i => uniformWeight (V i))
  let ν := piWeight (fun i => uniformWeight (Fin 1 ↪ V i))
  let K := WeightedChannel.piKernel (fun i => InjectionChannel.kernel (J := Fin 1) (X := V i))
  let E := anchorEvent (fun _ : Fin 1 => C)
  have hμ : IsProbabilityWeight μ := isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
  have hν : IsProbabilityWeight ν := isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
  have hstat := WeightedChannel.Stationary.pi (fun i =>
    stationary (J := Fin 1) (X := V i) (by simpa using hn i))
  have hbound := meanZeroBound_pi (A := fun _ : ι => Fin 1)
    (fun i => by simpa using hn i) herr
  have hE : ∀ a ∈ E,
      WeightedChannel.apply μ K (indicator A) a*WeightedChannel.apply μ K (indicator B) a ≤ (3*r)^2 := by
    intro a ha
    have hc := (mem_anchorEvent _ a).mp ha 0
    rw [KGraph.channel_indicator_eq_punctured_mass (fun i => hn i),
      KGraph.channel_indicator_eq_punctured_mass (fun i => hn i)]
    have h := directedProductLink_cross_mass_le P hR hr hr3 hP hn a
      (KGraph.puncturedSection A a) (KGraph.puncturedSection B a) (by
        intro x hx y hy hxy
        apply hcross (fun i => (x i).val) ((KGraph.mem_puncturedSection A a x).mp hx)
          (fun i => (y i).val) ((KGraph.mem_puncturedSection B a y).mp hy) (point a 0) hc
        apply mem_pi.mpr
        intro i
        have he : (fun j => ![(fun i => (x i).val),(fun i => (y i).val),point a 0] j i) =
            ![(x i).val,(y i).val,a i 0] := by
          funext j
          fin_cases j <;> rfl
        rw [he]
        exact hxy i)
    nlinarith only [h]
  have h := hbound.two_sections hμ hν.1 hstat (indicator A) (indicator B)
    (fun x => by by_cases hx : x ∈ A <;> simp [indicator,hx])
    (fun x => by by_cases hx : x ∈ A <;> simp [indicator,hx])
    (fun x => by by_cases hx : x ∈ B <;> simp [indicator,hx])
    (fun x => by by_cases hx : x ∈ B <;> simp [indicator,hx])
    (by simpa only [mean_indicator] using hA) (by simpa only [mean_indicator] using hB)
    (by simp only [mean_indicator]; nlinarith only [hproduct]) E hE
  rw [anchorEvent_mass_one (fun i => (hn i).le)] at h
  simpa only [mean_indicator] using h

end SingletonTransfer.Palette
