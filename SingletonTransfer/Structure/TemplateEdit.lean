module

public import SingletonTransfer.Structure.TemplateRounding
public import SingletonTransfer.Structure.JoinLabelMatching
public import SingletonTransfer.Structure.EditRestriction

/-! Different rounding choices for a fixed template have vanishing edit distance. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open KGraph Palette WeightedKernel Filter
open scoped BigOperators Topology symmDiff

attribute [local instance] Classical.propDecidable

variable {k n : ℕ}

theorem mem_realize_iff (T : FiniteWeightedTemplate k) (l : Fin n → Fin T.classCount)
    (s : Finset (Fin n)) : s ∈ (T.realize l).edges ↔
      ∃ t : Fin k → Fin n, l ∘ t ∈ T.palette.tuples ∧ Function.Injective t ∧ tupleEdge t = s := by
  simp only [realize, mem_toKGraph, mem_rainbowPart, Palette.mem_clone, and_assoc]

theorem realize_relabel (T : FiniteWeightedTemplate k) (l : Fin n → Fin T.classCount)
    (e : Equiv.Perm (Fin n)) : (T.realize l).relabel e = T.realize (l ∘ e.symm) := by
  apply KGraph.ext
  ext s
  constructor
  · intro hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨t, ht, hi, rfl⟩ := (T.mem_realize_iff l d).mp hd
    apply (T.mem_realize_iff _ _).mpr
    refine ⟨e ∘ t, ?_, e.injective.comp hi, tupleEdge_comp e t⟩
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using ht
  · intro hs
    obtain ⟨t, ht, hi, rfl⟩ := (T.mem_realize_iff _ s).mp hs
    apply Finset.mem_image.mpr
    refine ⟨tupleEdge (e.symm ∘ t), (T.mem_realize_iff _ _).mpr
      ⟨e.symm ∘ t, ht, e.symm.injective.comp hi, rfl⟩, ?_⟩
    rw [← tupleEdge_comp]
    congr 1
    funext i
    exact e.apply_symm_apply (t i)

theorem mem_realize_congr_on (T : FiniteWeightedTemplate k)
    (l l' : Fin n → Fin T.classCount) (s : Finset (Fin n))
    (hl : ∀ x ∈ s, l x = l' x) :
    s ∈ (T.realize l).edges ↔ s ∈ (T.realize l').edges := by
  rw [mem_realize_iff, mem_realize_iff]
  constructor <;> rintro ⟨t, ht, hi, he⟩
  · have heq : l ∘ t = l' ∘ t := funext fun i => hl (t i) (he ▸ mem_tupleEdge_self t i)
    exact ⟨t, heq ▸ ht, hi, he⟩
  · have heq : l' ∘ t = l ∘ t := funext fun i => (hl (t i) (he ▸ mem_tupleEdge_self t i)).symm
    exact ⟨t, heq ▸ ht, hi, he⟩

theorem labeledEditDistance_realize_le (T : FiniteWeightedTemplate k) (hk : 0 < k)
    (l l' : Fin n → Fin T.classCount) (hn : 0 < n) (A : Finset (Fin n))
    (hl : ∀ x, x ∉ A → l x = l' x) :
    labeledEditDistance (T.realize l) (T.realize l') ≤ (k : ℝ) / n * A.card := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hraw : edgeDisagreement (T.realize l) (T.realize l') ≤
      A.card * (n - 1).choose (k - 1) := by
    apply (Finset.card_le_card (show (T.realize l).edges ∆ (T.realize l').edges ⊆
      incidentSets k A from ?_)).trans (by simpa only [Fintype.card_fin] using card_incidentSets_le A hk)
    intro s hs
    have hcard : s.card = k := by
      rcases Finset.mem_symmDiff.mp hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact (T.realize l).uniform s h
      · exact (T.realize l').uniform s h
    apply (mem_incidentSets A s).mpr
    refine ⟨hcard, ?_⟩
    by_contra! hnone
    have he := T.mem_realize_congr_on l l' s (fun x hx => hl x (hnone x hx))
    rcases Finset.mem_symmDiff.mp hs with ⟨h, hnot⟩ | ⟨h, hnot⟩
    · exact hnot (he.mp h)
    · exact hnot (he.mpr h)
  have hrawR : (edgeDisagreement (T.realize l) (T.realize l') : ℝ) ≤
      (A.card : ℝ) * (n - 1).choose (k - 1) := by exact_mod_cast hraw
  calc
    _ ≤ editScale k (Fin n) * ((A.card : ℝ) * (n - 1).choose (k - 1)) :=
      mul_le_mul_of_nonneg_left hrawR editScale_nonneg
    _ = (editScale k (Fin n) * (n - 1).choose (k - 1)) * A.card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [Fintype.card_fin] using editScale_mul_choose_le (U := Fin n) hk)
      (Nat.cast_nonneg _)

theorem editDistance_realize_le_surplus (T : FiniteWeightedTemplate k) (hk : 0 < k)
    (l l' : Fin n → Fin T.classCount) (hn : 0 < n) :
    editDistance (T.realize l) (T.realize l') ≤ (k : ℝ) / n *
      (∑ i, ((labelFiber l i).card - (labelFiber l' i).card) : ℕ) := by
  obtain ⟨e, _, he⟩ := exists_perm_match_labels l l'
  let A := Finset.univ.filter (fun x => l x ≠ l' (e x))
  have hb := T.labeledEditDistance_realize_le hk l (l' ∘ e) hn A (by
    intro x hx
    by_contra h
    exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have heq : (T.realize l').relabel e.symm = T.realize (l' ∘ e) := by
    simpa only [Equiv.symm_symm] using T.realize_relabel l' e.symm
  have hmin := editDistance_le (T.realize l) (T.realize l') e.symm
  rw [heq] at hmin
  exact (hmin.trans hb).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) (by positivity))

theorem pushWeight_eq_labelFiber_div (T : FiniteWeightedTemplate k)
    (l : Fin n → Fin T.classCount) (i : Fin T.classCount) :
    pushWeight l (uniformFinWeight n) i = ((labelFiber l i).card : ℝ) / n := by
  simp only [pushWeight, uniformFinWeight, labelFiber, Finset.sum_const,
    nsmul_eq_mul, mul_one_div]
  congr 2
  congr 1
  ext x
  simp

theorem editDistance_realize_le_proportions (T : FiniteWeightedTemplate k) (hk : 0 < k)
    (l l' : Fin n → Fin T.classCount) (hn : 0 < n) :
    editDistance (T.realize l) (T.realize l') ≤ (k : ℝ) *
      ∑ i, |pushWeight l (uniformFinWeight n) i - pushWeight l' (uniformFinWeight n) i| := by
  have hdiff (a b : ℕ) : ((a - b : ℕ) : ℝ) ≤ |(a : ℝ) - b| := by
    by_cases h : b ≤ a
    · rw [Nat.cast_sub h]
      exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      exact abs_nonneg _
  calc
    _ ≤ (k : ℝ) / n * (∑ i, ((labelFiber l i).card - (labelFiber l' i).card) : ℕ) :=
      T.editDistance_realize_le_surplus hk l l' hn
    _ ≤ (k : ℝ) / n * ∑ i, |((labelFiber l i).card : ℝ) - (labelFiber l' i).card| := by
      rw [Nat.cast_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => hdiff _ _)) (by positivity)
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [T.pushWeight_eq_labelFiber_div, T.pushWeight_eq_labelFiber_div,
        ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < n from Nat.cast_pos.mpr hn)]
      ring

theorem tendsto_editDistance_realize_of_proportions
    (T : FiniteWeightedTemplate k) (hk : 0 < k) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (l l' : (j : ℕ) → Fin (n j) → Fin T.classCount)
    (hl : ∀ i, Tendsto (fun j => pushWeight (l j) (uniformFinWeight (n j)) i) atTop (nhds (T.weight i)))
    (hl' : ∀ i, Tendsto (fun j => pushWeight (l' j) (uniformFinWeight (n j)) i) atTop (nhds (T.weight i))) :
    Tendsto (fun j => editDistance (T.realize (l j)) (T.realize (l' j))) atTop (nhds 0) := by
  have hb : Tendsto (fun j => (k : ℝ) * ∑ i,
      |pushWeight (l j) (uniformFinWeight (n j)) i - pushWeight (l' j) (uniformFinWeight (n j)) i|)
      atTop (nhds 0) := by
    simpa only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum Finset.univ (fun i _ => ((hl i).sub (hl' i)).abs)).const_mul (k : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun _ => editDistance_nonneg _ _) ?_ hb
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  exact T.editDistance_realize_le_proportions hk (l j) (l' j) (by omega)

end SingletonTransfer.Structure.FiniteWeightedTemplate
