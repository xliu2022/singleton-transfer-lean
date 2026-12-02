module

public import SingletonTransfer.Palette.DirectedAnchoredLinks
public import SingletonTransfer.Constructions.DirectedJoinPartition
public import SingletonTransfer.Palette.Product
public import SingletonTransfer.Hypergraph.ProductLinkEnergy

/-! Actual directed product links, cross-independent masses and conditional first energy. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open InjectionChannel WeightedKernel Reduced.Sampling Finset

universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {V : ι → Type v} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem Independent.directed_punctured_link {P : ∀ i, Palette 3 (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi P).Independent U)
    (a : ∀ i, Fin 1 ↪ V i) (ha : point a 0 ∈ U) :
    ∀ x ∈ KGraph.puncturedSection U a, ∀ y ∈ KGraph.puncturedSection U a,
      ¬ ∀ i, (P i).directedLink (a i) (x i) (y i) := by
  intro x hx y hy hxy
  let τ : Fin 3 → ∀ i, V i := ![(fun i => (x i).val),(fun i => (y i).val),point a 0]
  have ht : τ ∈ (pi P).tuples := by
    apply mem_pi.mpr
    intro i
    have he : (fun j => τ j i) = ![(x i).val,(y i).val,a i 0] := by
      funext j
      fin_cases j <;> rfl
    rw [he]
    exact hxy i
  apply hU τ ht
  intro j
  fin_cases j
  · exact (KGraph.mem_puncturedSection U a x).mp hx
  · exact (KGraph.mem_puncturedSection U a y).mp hy
  · exact ha

theorem directedProductLink_cross_mass_le (P : ∀ i, Palette 3 (V i))
    (hR : ∀ i, (P i).Rainbow) {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card (V i)))
    (hn : ∀ i, 1 < Fintype.card (V i)) (a : ∀ i, Fin 1 ↪ V i)
    (A B : Finset (∀ i, remaining (a i)))
    (hcross : ∀ x ∈ A, ∀ y ∈ B, ¬ ∀ i, (P i).directedLink (a i) (x i) (y i)) :
    mass (piWeight (fun i => uniformWeight (remaining (a i)))) A *
      mass (piWeight (fun i => uniformWeight (remaining (a i)))) B ≤ 9*r^2 := by
  classical
  let instRem (i : ι) : Nonempty (remaining (a i)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_remaining,Fintype.card_fin]
    exact Nat.sub_pos_of_lt (hn i))
  have hker (i : ι) := (hP i).exists_directedLink_kernel (hR i) hr hr3 (hn i) (a i)
  choose K hpos hsupp hstat hbound using hker
  let μ := piWeight (fun i => uniformWeight (remaining (a i)))
  have hμ : IsProbabilityWeight μ := isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)
  have hcrossK : ∀ x ∈ A, ∀ y ∈ B, piKernel K x y = 0 := by
    intro x hx y hy
    exact piKernel_supported hsupp x y (hcross x hx y hy)
  by_cases ha : mass μ A = 0
  · change mass μ A*mass μ B ≤ _
    rw [ha,zero_mul]
    positivity
  · have hapos : 0 < mass μ A := lt_of_le_of_ne (mass_nonneg hμ.1 A) (Ne.symm ha)
    have hb := cross_mass_le_pi (fun _ => isProbabilityWeight_uniformWeight)
      hstat hpos hbound A B hcrossK hapos
    have hp := (le_div_iff₀ hapos).mp hb
    change mass μ A*mass μ B ≤ _
    nlinarith only [hp]

theorem Independent.directed_punctured_firstEnergy_lower {P : ∀ i, Palette 3 (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi P).Independent U)
    (hR : ∀ i, (P i).Rainbow) {r : ℝ} (hr : 0 < r) (hr3 : r ≤ 1/3)
    (hP : ∀ i, (P i).HasMinCodegree ((1-r)*Fintype.card (V i)))
    (hn : ∀ i, 1 < Fintype.card (V i)) (a : ∀ i, Fin 1 ↪ V i) (ha : point a 0 ∈ U) :
    (mass (piWeight (fun i => uniformWeight (remaining (a i)))) (KGraph.puncturedSection U a))^2 ≤
      (3*r)*firstEnergy (fun i => uniformWeight (remaining (a i)))
        (indicator (KGraph.puncturedSection U a)) +
      (3*r)^2*mass (piWeight (fun i => uniformWeight (remaining (a i))))
        (KGraph.puncturedSection U a) := by
  classical
  let instRem (i : ι) : Nonempty (remaining (a i)) := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,card_remaining,Fintype.card_fin]
    exact Nat.sub_pos_of_lt (hn i))
  have hker (i : ι) := (hP i).exists_directedLink_kernel (hR i) hr hr3 (hn i) (a i)
  choose K hpos hsupp hstat hbound using hker
  have hind := hU.directed_punctured_link a ha
  have hkernel : ∀ x ∈ KGraph.puncturedSection U a, ∀ y ∈ KGraph.puncturedSection U a,
      piKernel K x y = 0 := by
    intro x hx y hy
    exact piKernel_supported hsupp x y (hind x hx y hy)
  have h := independent_spectral_lower_bound (fun _ => isProbabilityWeight_uniformWeight)
    hstat hpos hbound (by positivity : 0 ≤ 3*r) (KGraph.puncturedSection U a) hkernel
  rwa [← firstEnergy_eq_normSq (fun _ => isProbabilityWeight_uniformWeight)] at h

end SingletonTransfer.Palette
