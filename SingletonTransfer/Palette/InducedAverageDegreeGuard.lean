module

public import SingletonTransfer.Palette.RelativeEmpiricalDegree
public import SingletonTransfer.Palette.UniformDegreeGuard

/-! Degree-preserving extensions on actual induced color sets. Prescribed
colors are padded to a fixed number of labels before sampling weights are
aggregated. Thus both the sample bound and the common integer denominator
depend only on `N` and the requested rational margin. -/

@[expose] public section

namespace SingletonTransfer.Palette

def averageGuardPrecision (δ : ℚ) : ℕ := ⌊4/δ⌋₊+1

def averageGuardSampleSize (N : ℕ) (δ : ℚ) : ℕ :=
  degreeGuardSampleSize N (averageGuardPrecision δ)

def averageGuardDenominator (N : ℕ) (δ : ℚ) : ℕ :=
  averageGuardPrecision δ * averageGuardSampleSize N δ * (N+averageGuardSampleSize N δ)

theorem averageGuardPrecision_bounds {δ : ℚ} (hδ : 0 < δ) :
    1 ≤ averageGuardPrecision δ ∧ 1/(averageGuardPrecision δ : ℝ) ≤ (δ : ℝ)/4 := by
  have hT : 1 ≤ averageGuardPrecision δ := by unfold averageGuardPrecision; omega
  have hTR : (0 : ℝ) < averageGuardPrecision δ := Nat.cast_pos.mpr (by omega)
  have hδR : (0 : ℝ) < δ := Rat.cast_pos.mpr hδ
  have hQ : 4/δ < (averageGuardPrecision δ : ℚ) := by
    simpa only [averageGuardPrecision,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (4/δ)
  have hR : 4/(δ : ℝ) < averageGuardPrecision δ := by exact_mod_cast hQ
  have hm := (div_lt_iff₀ hδR).mp hR
  refine ⟨hT,(div_le_iff₀ hTR).mpr ?_⟩
  nlinarith only [hm]

noncomputable section
open scoped BigOperators
open WeightedKernel
universe u v
variable {V : Type u} [Fintype V] {U : Type v} [Fintype U]
attribute [local instance] Classical.propDecidable

theorem Hom.averageCoordinateDegree_le {P : Palette 3 V} {Q : Palette 3 U}
    (f : Hom P Q) {w : V → ℝ} (hw : IsProbabilityWeight w) (x : V) :
    averageCoordinateDegree P w x ≤ averageCoordinateDegree Q (pushWeight f w) (f x) := by
  unfold averageCoordinateDegree
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun s _ => f.conditionalDegree_le hw s x) (by norm_num)

theorem exists_induced_average_degree_guard_of_precision (P : Palette 3 V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : P.AverageCoordinateDegreeAbove w d)
    (N T : ℕ) (hT : 1 ≤ T) (B : Finset V)
    (hB : ∀ x ∈ B, 0 < w x) (hBN : B.card ≤ N) :
    let m := degreeGuardSampleSize N T
    let D := T*m*(N+m)
    ∃ C : Finset V, B ⊆ C ∧ C.card ≤ N+m ∧ (∀ c ∈ C, 0 < w c) ∧
      ∃ counts : C → ℕ, (∀ c, 0 < counts c) ∧ (∑ c, counts c)=D ∧
        ∀ c : C, d-3/(T : ℝ) <
          averageCoordinateDegree (P.induce C) (fun x => (counts x : ℝ)/(D : ℝ)) c := by
  classical
  let m := degreeGuardSampleSize N T
  let D := T*m*(N+m)
  have hb := degreeGuardSampleSize_bounds N hT
  have hm : 2 ≤ m := hb.1
  have hm0 : 0 < m := by omega
  have hD : 0 < D := by dsimp only [D]; positivity
  have hfailure : 3*((B.card : ℝ)+m)*Real.exp (-(m : ℝ)*(1/(T : ℝ))^2/8) < 1 := by
    have hc : (B.card : ℝ) ≤ N := Nat.cast_le.mpr hBN
    exact (mul_le_mul_of_nonneg_right (by linarith only [hc]) (Real.exp_pos _).le).trans_lt hb.2.2.2
  obtain ⟨σ,hσ,hdegree⟩ := exists_relative_empirical_degree_guard P hw hm
    (by positivity : 0 ≤ 1/(T : ℝ)) hb.2.2.1 B hfailure
  let C : Finset V := B ∪ sampleSupport σ
  have hBC : B ⊆ C := Finset.subset_union_left
  have hsample (j : Fin m) : σ j ∈ C :=
    Finset.mem_union_right B ((mem_sampleSupport σ _).mpr ⟨j,rfl⟩)
  have hCpos (c : V) (hc : c ∈ C) : 0 < w c := by
    rcases Finset.mem_union.mp hc with hc | hc
    · exact hB c hc
    · obtain ⟨j,rfl⟩ := (mem_sampleSupport σ c).mp hc
      exact hσ j
  have hCcard : C.card ≤ N+m :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add hBN (card_sampleSupport_le σ))
  obtain ⟨embed⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_coe,Fintype.card_fin] using hBN :
      Fintype.card B ≤ Fintype.card (Fin N))
  let zero : Fin m := ⟨0,hm0⟩
  let b (j : Fin N) : V :=
    if h : ∃ x : B, embed x=j then h.choose.val else σ zero
  have hbcover (x : B) : b (embed x)=x.val := by
    have he : ∃ y : B, embed y=embed x := ⟨x,rfl⟩
    dsimp only [b]
    rw [dite_eq_left he]
    exact congrArg Subtype.val (embed.injective he.choose_spec)
  have hbmem (j : Fin N) : b j ∈ C := by
    dsimp only [b]
    split
    · exact hBC (Subtype.property _)
    · exact hsample zero
  let f : Fin N ⊕ Fin m → V := Sum.elim b σ
  have hfmem (x : Fin N ⊕ Fin m) : f x ∈ C := by
    cases x with
    | inl j => exact hbmem j
    | inr j => exact hsample j
  have hcenter (x : Fin N ⊕ Fin m) : ∃ y : B ⊕ Fin m,
      Sum.elim Subtype.val σ y = f x := by
    rcases Finset.mem_union.mp (hfmem x) with hx | hx
    · exact ⟨Sum.inl ⟨f x,hx⟩,rfl⟩
    · obtain ⟨j,hj⟩ := (mem_sampleSupport σ _).mp hx
      exact ⟨Sum.inr j,hj⟩
  let G := P.clone f
  let map : Hom G (P.induce C) := (cloneProjection P f).toInduce C hfmem
  have hmapsurj : Function.Surjective map := by
    intro c
    rcases Finset.mem_union.mp c.property with hc | hc
    · refine ⟨Sum.inl (embed ⟨c.val,hc⟩),Subtype.ext ?_⟩
      exact hbcover ⟨c.val,hc⟩
    · obtain ⟨j,hj⟩ := (mem_sampleSupport σ c.val).mp hc
      exact ⟨Sum.inr j,Subtype.ext hj⟩
  let weight := degreeGuardWeight (Fin N) m T
  have hweight : IsProbabilityWeight weight := isProbabilityWeight_degreeGuardWeight hm0 hT
  have hweightpos (x : Fin N ⊕ Fin m) : 0 < weight x := degreeGuardWeight_pos hm0 hT x
  have hGdegree (x : Fin N ⊕ Fin m) :
      d-3/(T : ℝ) < averageCoordinateDegree G weight x := by
    obtain ⟨y,hy⟩ := hcenter x
    have hcoord (s : Fin 3) : conditionalDegree P w s (f x)-3/(T : ℝ) ≤
        conditionalDegree G weight s x := by
      have hsampled := hdegree s y
      rw [hy] at hsampled
      have hlower := conditionalDegree_degreeGuardWeight_lower G hm0 hT s x
      have he : conditionalDegree G (degreeGuardBaseWeight (Fin N) m) s x =
          conditionalDegree P (empiricalWeight σ) s (f x) := by
        dsimp only [G]
        rw [conditionalDegree_clone]
        change conditionalDegree P
          (pushWeight (Sum.elim b σ) (degreeGuardBaseWeight (Fin N) m)) s (f x) = _
        rw [pushWeight_degreeGuardBaseWeight]
      rw [he] at hlower
      change _ ≤ conditionalDegree G weight s x at hlower
      norm_num only [div_eq_mul_inv,one_mul] at hsampled hlower ⊢
      linarith only [hsampled,hlower]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun s _ => hcoord s)
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at hs
    have hd' := hd (f x) (hCpos _ (hfmem x))
    dsimp only [averageCoordinateDegree] at hd' ⊢
    norm_num only [Nat.cast_ofNat] at hs
    linarith only [hs,hd']
  let ν := pushWeight map weight
  let counts (c : C) : ℕ :=
    ∑ x ∈ Finset.univ.filter (fun x : Fin N ⊕ Fin m => map x=c), degreeGuardCounts (Fin N) m T x
  have hν : IsProbabilityWeight ν := hweight.pushWeight map
  have hνpos (c : C) : 0 < ν c := by
    obtain ⟨x,rfl⟩ := hmapsurj c
    exact pushWeight_pos_of_pos map hweight.1 (hweightpos x)
  have hformula (c : C) : ν c = (counts c : ℝ)/(D : ℝ) := by
    dsimp only [ν,pushWeight,weight,degreeGuardWeight,counts,degreeGuardDenominator,D]
    simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Finset.sum_div]
    apply Finset.sum_congr (by ext x; simp)
    intro x _
    congr 1
  have hcountpos (c : C) : 0 < counts c := by
    have hp := hνpos c
    rw [hformula] at hp
    exact Nat.cast_pos.mp ((div_pos_iff_of_pos_right (Nat.cast_pos.mpr hD)).mp hp)
  have hcountsum : (∑ c, counts c)=D := by
    have hp := hν.2
    simp_rw [hformula] at hp
    rw [← Finset.sum_div] at hp
    have hsum := (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hD.ne')).mp hp
    exact_mod_cast hsum
  refine ⟨C,hBC,hCcard,hCpos,counts,hcountpos,hcountsum,?_⟩
  intro c
  obtain ⟨x,rfl⟩ := hmapsurj c
  have hmono := map.averageCoordinateDegree_le hweight x
  have he : (fun x : C => (counts x : ℝ)/(D : ℝ)) = ν := (funext hformula).symm
  rw [he]
  exact (hGdegree x).trans_le hmono

/-- The manuscript's average-degree extension, with an actual induced
palette and positive integer counts for one computable common denominator. -/
theorem exists_induced_average_degree_guard (N : ℕ) {δ : ℚ} (hδ : 0 < δ)
    (P : Palette 3 V) {w : V → ℝ} (hw : IsProbabilityWeight w) {γ : ℝ}
    (hd : P.AverageCoordinateDegreeAbove w (γ+(δ : ℝ)))
    (B : Finset V) (hB : ∀ x ∈ B, 0 < w x) (hBN : B.card ≤ N) :
    0 < averageGuardSampleSize N δ ∧ 0 < averageGuardDenominator N δ ∧
      ∃ C : Finset V, B ⊆ C ∧ C.card ≤ N+averageGuardSampleSize N δ ∧
        (∀ c ∈ C, 0 < w c) ∧ ∃ counts : C → ℕ,
          (∀ c, 0 < counts c) ∧ (∑ c, counts c)=averageGuardDenominator N δ ∧
          ∀ c : C, γ+(δ : ℝ)/4 < averageCoordinateDegree (P.induce C)
            (fun x => (counts x : ℝ)/(averageGuardDenominator N δ : ℝ)) c := by
  obtain ⟨hT,hprecision⟩ := averageGuardPrecision_bounds hδ
  have hm : 0 < averageGuardSampleSize N δ := by
    have h := (degreeGuardSampleSize_bounds N hT).1
    change 2 ≤ averageGuardSampleSize N δ at h
    omega
  have hD : 0 < averageGuardDenominator N δ := by
    unfold averageGuardDenominator
    exact Nat.mul_pos (Nat.mul_pos (by omega) hm) (by omega)
  obtain ⟨C,hBC,hcard,hpos,counts,hcounts,hsum,hdegree⟩ :=
    exists_induced_average_degree_guard_of_precision P hw hd N (averageGuardPrecision δ) hT B hB hBN
  refine ⟨hm,hD,C,hBC,hcard,hpos,counts,hcounts,hsum,?_⟩
  intro c
  have h := hdegree c
  have hg : γ+(δ : ℝ)/4 ≤ γ+(δ : ℝ)-3/(averageGuardPrecision δ : ℝ) := by
    norm_num only [div_eq_mul_inv,one_mul] at hprecision ⊢
    linarith only [hprecision]
  exact hg.trans_lt h

end
end SingletonTransfer.Palette
