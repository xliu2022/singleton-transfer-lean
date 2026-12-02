module

public import SingletonTransfer.Cherry.K5Holes
public import SingletonTransfer.Cherry.K5ClassConditioning
public import SingletonTransfer.Cherry.K5ThreeSetMass

/-!
# Bad cherries and cleaning two holes

The bad-cherry predicate is exactly the one in Section 4.7 of
Berger--Piga--Reiher--Rödl--Schacht, arXiv:2206.07354: a cherry lies in
one hole and at least `γ` of its completion mass lies outside the other
hole.  It differs from `Exceptional`, which counts completions inside
one hole.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open WeightedKernel K5Averaging
open scoped BigOperators

universe u v
attribute [local instance 10000] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

/-- A centered bad cherry, with the original outside-the-other-hole
threshold (including equality). -/
def BadCherry (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) (a b : X) : Prop :=
  (a ∈ Φ i j ∧ b ∈ Φ i k ∧
    γ ≤ event μ (fun c => A.Edge i j k a b c ∧ c ∉ Ψ j k)) ∨
  (a ∈ Ψ i j ∧ b ∈ Ψ i k ∧
    γ ≤ event μ (fun c => A.Edge i j k a b c ∧ c ∉ Φ j k))

theorem badCherry_symm (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) (a b : X) :
    A.BadCherry μ Φ Ψ γ i j k a b ↔ A.BadCherry μ Ψ Φ γ i j k a b :=
  or_comm

theorem badCherry_swap_last (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) (a b : X) :
    A.BadCherry μ Φ Ψ γ i j k a b ↔ A.BadCherry μ Φ Ψ γ i k j b a := by
  have hΦ := event_congr μ (P := fun c => A.Edge i j k a b c ∧ c ∉ Φ j k)
    (Q := fun c => A.Edge i k j b a c ∧ c ∉ Φ k j)
    (fun c => by rw [A.swap_last i j k a b c, Φ.symmetric j k])
  have hΨ := event_congr μ (P := fun c => A.Edge i j k a b c ∧ c ∉ Ψ j k)
    (Q := fun c => A.Edge i k j b a c ∧ c ∉ Ψ k j)
    (fun c => by rw [A.swap_last i j k a b c, Ψ.symmetric j k])
  unfold BadCherry
  rw [hΦ, hΨ]
  tauto

theorem badCherry_mass_swap_last (A : PairSystem I X) (μ : X → ℝ) (Φ Ψ : PairSet I X)
    (γ : ℝ) (i j k : I) :
    mean μ (fun a => event μ (A.BadCherry μ Φ Ψ γ i j k a)) =
      mean μ (fun b => event μ (A.BadCherry μ Φ Ψ γ i k j b)) := by
  rw [event_swap]
  apply congrArg (mean μ)
  funext b
  exact event_congr μ (fun a => A.badCherry_swap_last μ Φ Ψ γ i j k a b)

/-- The three orientations of bad cherries are simultaneously rare. Using
all centered distinct triples makes restriction and reindexing direct;
the swap lemma identifies the two orders of the outer indices. -/
def FewBadCherries (A : PairSystem I X) (μ : X → ℝ) (J : Finset I)
    (Φ Ψ : PairSet I X) (γ error : ℝ) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, i ≠ j → i ≠ k → j ≠ k →
    mean μ (fun a => event μ (A.BadCherry μ Φ Ψ γ i j k a)) ≤ error

theorem FewBadCherries.restrict {A : PairSystem I X} {μ : X → ℝ}
    {J K : Finset I} {Φ Ψ : PairSet I X} {γ error : ℝ}
    (h : A.FewBadCherries μ J Φ Ψ γ error) (hK : K ⊆ J) :
    A.FewBadCherries μ K Φ Ψ γ error :=
  fun i hi j hj k hk hij hik hjk => h i (hK hi) j (hK hj) k (hK hk) hij hik hjk

def cleanedClasses (Φ Ψ : PairSet I X) : PairSet I X := (Φ \ Ψ) ∪ (Ψ \ Φ)

omit [Fintype X] in
@[simp] theorem cleanedClasses_apply (Φ Ψ : PairSet I X) (i j : I) :
    cleanedClasses Φ Ψ i j = (Φ i j \ Ψ i j) ∪ (Ψ i j \ Φ i j) := rfl

def cleaningColour (Φ : PairSet I X) : Colouring I X := fun i j x => decide (x ∈ Φ i j)

omit [Fintype X] in
theorem cleaningColour_symmetric (Φ : PairSet I X) : SymmetricColouring (cleaningColour Φ) := by
  intro i j x
  simp only [cleaningColour, Φ.symmetric i j]

omit [Fintype X] in
/-- Delete the monochromatic edges of an actual pair system. -/
def withoutMonochromatic (A : PairSystem I X) (colour : Colouring I X)
    (hcolour : SymmetricColouring colour) : PairSystem I X where
  Edge i j k a b c := A.Edge i j k a b c ∧
    ¬ (colour i j a = colour i k b ∧ colour i k b = colour j k c)
  swap i j k a b c := by
    rw [A.swap i j k a b c, hcolour i j a]
    grind
  cycle i j k a b c := by
    rw [A.cycle i j k a b c, hcolour j i a, hcolour k i b]
    grind

omit [Fintype X] in
theorem withoutMonochromatic_free {A : PairSystem I X} (hfree : A.FreeFive)
    (colour : Colouring I X) (hcolour : SymmetricColouring colour) :
    (A.withoutMonochromatic colour hcolour).FreeFive := by
  rintro ⟨w⟩
  exact hfree ⟨⟨w.index, w.colour, fun i j k hij hjk => (w.edge i j k hij hjk).1⟩⟩

theorem event_mem_finset (μ : X → ℝ) (S : Finset X) :
    event μ (fun x => x ∈ S) = mass μ S := by
  rw [event_eq_mass]
  congr 1
  ext x
  simp

theorem event_conditionedOn (μ : X → ℝ) (S : Finset X) (P : X → Prop) :
    event (conditionedOn μ S) P = event μ (fun x => x ∈ S ∧ P x) / mass μ S := by
  have h := event_condition μ (fun x => x ∈ S) P
  simpa [condition, event_mem_finset] using h

theorem mass_sdiff_add_inter (μ : X → ℝ) (S T : Finset X) :
    mass μ (S \ T) + mass μ (S ∩ T) = mass μ S := by
  have hp (x : X) : indicator (S \ T) x + indicator (S ∩ T) x = indicator S x := by
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [indicator, hs, ht]
  have h := congrArg (mean μ) (funext hp)
  simpa only [mean_add, mean_indicator] using h

theorem mass_cleaned_add_twice_inter (μ : X → ℝ) (S T : Finset X) :
    mass μ ((S \ T) ∪ (T \ S)) + 2 * mass μ (S ∩ T) = mass μ S + mass μ T := by
  have hd : Disjoint (S \ T) (T \ S) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  have hu := Finset.sum_union (f := μ) hd
  change mass μ ((S \ T) ∪ (T \ S)) = mass μ (S \ T) + mass μ (T \ S) at hu
  have hs := mass_sdiff_add_inter μ S T
  have ht := mass_sdiff_add_inter μ T S
  rw [Finset.inter_comm T S] at ht
  linarith

theorem mass_cleaned_add_inter_le_one {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (S T : Finset X) :
    mass μ ((S \ T) ∪ (T \ S)) + mass μ (S ∩ T) ≤ 1 := by
  have hp (x : X) : indicator ((S \ T) ∪ (T \ S)) x + indicator (S ∩ T) x ≤ 1 := by
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> simp [indicator, hs, ht]
  have h := mean_mono hμ.1 hp
  simpa only [mean_add, mean_indicator, mean_const hμ] using h

theorem cleaned_mass_lower (μ : X → ℝ) (S T : Finset X) {ε : ℝ}
    (hS : 1 / 3 + ε ≤ mass μ S) (hT : 1 / 3 + ε ≤ mass μ T)
    (hST : mass μ (S ∩ T) < ε) :
    2 / 3 < mass μ ((S \ T) ∪ (T \ S)) := by
  have h := mass_cleaned_add_twice_inter μ S T
  linarith

theorem difference_mass_lower (μ : X → ℝ) (S T : Finset X) {ε : ℝ}
    (hS : 1 / 3 + ε ≤ mass μ S) (hST : mass μ (S ∩ T) < ε) :
    1 / 3 < mass μ (S \ T) := by
  have h := mass_sdiff_add_inter μ S T
  linarith

/-- The numerical estimate in Claim 4.21, before normalization. -/
theorem completion_in_difference_lower {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (S T : Finset X) (P : X → Prop) {ε : ℝ} (hε : 0 < ε)
    (hdegree : 1 / 3 + ε ≤ event μ P) (hST : mass μ (S ∩ T) < ε)
    (houtside : event μ (fun x => P x ∧ x ∉ T) < ε / 12) :
    (1 / 3 + ε / 4) * mass μ ((S \ T) ∪ (T \ S)) ≤
      event μ (fun x => P x ∧ x ∈ T \ S) := by
  have hp (x : X) : (if P x then (1 : ℝ) else 0) ≤
      (if P x ∧ x ∈ T \ S then (1 : ℝ) else 0) +
      (if P x ∧ x ∉ T then (1 : ℝ) else 0) + indicator (S ∩ T) x := by
    by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;> by_cases hP : P x <;>
      simp [indicator, hs, ht, hP]
  have h := mean_mono hμ.1 hp
  simp only [mean_add, mean_indicator] at h
  have h' : event μ P ≤ event μ (fun x => P x ∧ x ∈ T \ S) +
      event μ (fun x => P x ∧ x ∉ T) + mass μ (S ∩ T) := by
    simpa only [event] using h
  have hmass := mass_cleaned_add_inter_le_one hμ S T
  have hprod := mul_le_mul_of_nonneg_left hmass
    (show (0 : ℝ) ≤ 1 / 3 + ε / 4 by positivity)
  have hc0 := mass_nonneg hμ.1 (S ∩ T)
  have hec := mul_nonneg hε.le hc0
  nlinarith only [h', hdegree, houtside, hST, hprod, hec]

/-- Every nonbad monochromatic cherry in the disjoint parts of two wide
holes has conditional completion density at least `1/3 + ε/4`. -/
theorem cleaned_monochromatic_completion (A : PairSystem I X) {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (Φ Ψ : PairSet I X) {ε : ℝ} (hε : 0 < ε)
    (hdense : A.CompletionDense μ (1 / 3 + ε))
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hΦ : 1 / 3 + ε ≤ mass μ (Φ j k)) (hΨ : 1 / 3 + ε ≤ mass μ (Ψ j k))
    (hdisj : mass μ (Φ j k ∩ Ψ j k) < ε) {a b : X}
    (ha : a ∈ cleanedClasses Φ Ψ i j) (hb : b ∈ cleanedClasses Φ Ψ i k)
    (hbad : ¬ A.BadCherry μ Φ Ψ (ε / 12) i j k a b)
    (hcolour : cleaningColour Φ i j a = cleaningColour Φ i k b) :
    1 / 3 + ε / 4 ≤ event (conditionedOn μ (cleanedClasses Φ Ψ j k))
      (fun c => (A.withoutMonochromatic (cleaningColour Φ) (cleaningColour_symmetric Φ)).Edge
        i j k a b c) := by
  have hm : 0 < mass μ (cleanedClasses Φ Ψ j k) :=
    lt_trans (by norm_num) (cleaned_mass_lower μ (Φ j k) (Ψ j k) hΦ hΨ hdisj)
  rw [event_conditionedOn]
  apply (le_div_iff₀ hm).mpr
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
  · have ha' := Finset.mem_sdiff.mp ha
    have hb' := Finset.mem_sdiff.mp hb
    have hout : event μ (fun c => A.Edge i j k a b c ∧ c ∉ Ψ j k) < ε / 12 :=
      lt_of_not_ge (fun h => hbad (Or.inl ⟨ha'.1, hb'.1, h⟩))
    have h := completion_in_difference_lower hμ (Φ j k) (Ψ j k)
      (A.Edge i j k a b) hε (hdense i j k hij hik hjk a b) hdisj hout
    have he := event_congr μ (P := fun c => c ∈ cleanedClasses Φ Ψ j k ∧
        (A.withoutMonochromatic (cleaningColour Φ) (cleaningColour_symmetric Φ)).Edge i j k a b c)
      (Q := fun c => A.Edge i j k a b c ∧ c ∈ Ψ j k \ Φ j k) (fun c => by
        by_cases hcΦ : c ∈ Φ j k <;> by_cases hcΨ : c ∈ Ψ j k <;>
          simp [cleanedClasses, withoutMonochromatic, cleaningColour, ha'.1, hb'.1, hcΦ, hcΨ])
    rw [he]
    exact h
  · have ha' := Finset.mem_sdiff.mp ha
    have hb' := Finset.mem_sdiff.mp hb
    simp [cleaningColour, ha'.1, hb'.2] at hcolour
  · have ha' := Finset.mem_sdiff.mp ha
    have hb' := Finset.mem_sdiff.mp hb
    simp [cleaningColour, ha'.2, hb'.1] at hcolour
  · have ha' := Finset.mem_sdiff.mp ha
    have hb' := Finset.mem_sdiff.mp hb
    have hout : event μ (fun c => A.Edge i j k a b c ∧ c ∉ Φ j k) < ε / 12 :=
      lt_of_not_ge (fun h => hbad (Or.inr ⟨ha'.1, hb'.1, h⟩))
    have h := completion_in_difference_lower hμ (Ψ j k) (Φ j k)
      (A.Edge i j k a b) hε (hdense i j k hij hik hjk a b)
      (by simpa only [Finset.inter_comm] using hdisj) hout
    have he := event_congr μ (P := fun c => c ∈ cleanedClasses Φ Ψ j k ∧
        (A.withoutMonochromatic (cleaningColour Φ) (cleaningColour_symmetric Φ)).Edge i j k a b c)
      (Q := fun c => A.Edge i j k a b c ∧ c ∈ Φ j k \ Ψ j k) (fun c => by
        by_cases hcΦ : c ∈ Φ j k <;> by_cases hcΨ : c ∈ Ψ j k <;>
          simp [cleanedClasses, withoutMonochromatic, cleaningColour, ha'.2, hb'.2, hcΦ, hcΨ])
    rw [he]
    simpa only [cleanedClasses_apply, Finset.union_comm] using h

omit [Fintype X] in
theorem conditionedOn_le_three_halves {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (S : Finset X) (hS : 2 / 3 ≤ mass μ S) (x : X) :
    conditionedOn μ S x ≤ (3 / 2) * μ x := by
  have hm : 0 < mass μ S := by linarith
  unfold conditionedOn
  split_ifs
  · apply (div_le_iff₀ hm).mpr
    have h := mul_le_mul_of_nonneg_left hS (hμ x)
    nlinarith
  · exact mul_nonneg (by norm_num) (hμ x)

theorem mean_conditionedOn_le_three_halves {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (S : Finset X) (hS : 2 / 3 ≤ mass μ S) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    mean (conditionedOn μ S) f ≤ (3 / 2) * mean μ f := by
  calc
    _ ≤ mean μ (fun x => (3 / 2) * f x) := by
      apply Finset.sum_le_sum
      intro x _
      have h := mul_le_mul_of_nonneg_right (conditionedOn_le_three_halves hμ S hS x) (hf x)
      simpa only [mul_assoc, mul_left_comm] using h
    _ = _ := mean_const_mul μ f _

/-- Conditioning on two classes of mass at least `2/3` costs less than
the factor three used in Claim 4.22. Points outside the retained classes
can be declared bad without changing the conditioned bad mass. -/
theorem conditioned_bad_cherry_le {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (S T : Finset X) (hS : 2 / 3 ≤ mass μ S) (hT : 2 / 3 ≤ mass μ T)
    (bad : X → X → Prop) {error : ℝ}
    (hbad : mean μ (fun a => event μ (bad a)) ≤ error) :
    mean (conditionedOn μ S) (fun a => event (conditionedOn μ T)
      (fun b => a ∉ S ∨ b ∉ T ∨ bad a b)) ≤ 3 * error := by
  have hSpos : 0 < mass μ S := by linarith
  have hTpos : 0 < mass μ T := by linarith
  have hνS := isProbabilityWeight_conditionedOn hμ.1 S hSpos
  have hνT := isProbabilityWeight_conditionedOn hμ.1 T hTpos
  have he : mean (conditionedOn μ S) (fun a => event (conditionedOn μ T)
      (fun b => a ∉ S ∨ b ∉ T ∨ bad a b)) =
      mean (conditionedOn μ S) (fun a => event (conditionedOn μ T) (bad a)) := by
    simp only [event, mean]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ S
    · congr 1
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb : b ∈ T <;> simp [conditionedOn, ha, hb]
    · simp [conditionedOn, ha]
  rw [he]
  have hinner (a : X) : event (conditionedOn μ T) (bad a) ≤ (3 / 2) * event μ (bad a) :=
    mean_conditionedOn_le_three_halves hμ.1 T hT _ (fun b => by split_ifs <;> norm_num)
  have houter := mean_conditionedOn_le_three_halves hμ.1 S hS
    (fun a => event μ (bad a)) (fun a => event_nonneg hμ.1 _)
  have h := mean_mono hνS.1 hinner
  rw [mean_const_mul] at h
  have hnonneg : 0 ≤ mean μ (fun a => event μ (bad a)) :=
    mean_nonneg hμ.1 (fun a => event_nonneg hμ.1 _)
  nlinarith

theorem cleaned_colour_mass_lower {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (Φ Ψ : PairSet I X) (i j : I) {ε : ℝ}
    (hΦ : 1 / 3 + ε ≤ mass μ (Φ i j)) (hΨ : 1 / 3 + ε ≤ mass μ (Ψ i j))
    (hdisj : mass μ (Φ i j ∩ Ψ i j) < ε) (c : Bool) :
    1 / 3 < event (conditionedOn μ (cleanedClasses Φ Ψ i j))
      (fun x => cleaningColour Φ i j x = c) := by
  have hm : 0 < mass μ (cleanedClasses Φ Ψ i j) :=
    lt_trans (by norm_num) (cleaned_mass_lower μ (Φ i j) (Ψ i j) hΦ hΨ hdisj)
  have hmone := mass_le_one hμ (cleanedClasses Φ Ψ i j)
  rw [event_conditionedOn]
  apply (lt_div_iff₀ hm).mpr
  cases c with
  | false =>
    have he := event_congr μ (P := fun x => x ∈ cleanedClasses Φ Ψ i j ∧
        cleaningColour Φ i j x = false) (Q := fun x => x ∈ Ψ i j \ Φ i j) (fun x => by
          by_cases hΦx : x ∈ Φ i j <;> by_cases hΨx : x ∈ Ψ i j <;>
            simp [cleanedClasses, cleaningColour, hΦx, hΨx])
    rw [he, event_mem_finset]
    have h := difference_mass_lower μ (Ψ i j) (Φ i j) hΨ
      (by simpa only [Finset.inter_comm] using hdisj)
    linarith
  | true =>
    have he := event_congr μ (P := fun x => x ∈ cleanedClasses Φ Ψ i j ∧
        cleaningColour Φ i j x = true) (Q := fun x => x ∈ Φ i j \ Ψ i j) (fun x => by
          by_cases hΦx : x ∈ Φ i j <;> by_cases hΨx : x ∈ Ψ i j <;>
            simp [cleanedClasses, cleaningColour, hΦx, hΨx])
    rw [he, event_mem_finset]
    have h := difference_mass_lower μ (Φ i j) (Ψ i j) hΦ hdisj
    linarith

end SingletonTransfer.Cherry.PairSystem
