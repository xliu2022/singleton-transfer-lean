module

public import SingletonTransfer.Weighted.BoxMean
public import SingletonTransfer.Weighted.EmpiricalSampling
public import SingletonTransfer.Palette.RandomHom
public import Mathlib.Logic.Equiv.Prod

/-!
# An injective box in a dense finite relation

The finite Jensen box estimate counts all box maps. A sharp collision bound
on the full set of `d * L` positions then leaves a globally injective box.
The resulting threshold depends only on `d`, `L`, and the density.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v w

section Collisions

variable {A : Type u} {V : Type v} [Fintype A] [DecidableEq A] [Fintype V]

/-- The birthday union bound for an arbitrary finite position type. -/
theorem mean_noninjective_le_choose {μ : V → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) {B : ℝ} (hB : 0 ≤ B)
    (hmax : ∀ v, μ v ≤ B) :
    mean (piWeight (fun _ : A => μ))
      (fun f => if Function.Injective f then 0 else 1) ≤
      ((Fintype.card A).choose 2 : ℝ) * B := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  have hinj (f : A → V) : Function.Injective (f ∘ e) ↔ Function.Injective f := by
    constructor
    · intro hf a b hab
      apply e.symm.injective
      apply hf
      simpa only [Function.comp_apply, e.apply_symm_apply] using hab
    · exact fun hf => hf.comp e.injective
  have hrestrict := Palette.sum_injective_restriction_weight hμ e e.injective
    (fun f => if Function.Injective f then (0 : ℝ) else 1)
  have heq : mean (piWeight (fun _ : A => μ))
      (fun f => if Function.Injective f then 0 else 1) =
      Palette.collisionMass (k := Fintype.card A) Set.univ μ := by
    calc
      _ = ∑ f : Fin (Fintype.card A) → V,
          (if Function.Injective f then 0 else 1) * ∏ i, μ (f i) := by
        simpa only [mean, piWeight, hinj, mul_comm] using hrestrict
      _ = Palette.collisionMass (k := Fintype.card A) Set.univ μ := by
        unfold Palette.collisionMass
        apply Finset.sum_congr rfl
        intro f _
        have hp : (∃ i j, i ≠ j ∧ f i = f j ∧ f i ∈ (Set.univ : Set V)) ↔
            ¬ Function.Injective f := by
          rw [Function.not_injective_iff]
          constructor
          · rintro ⟨i, j, hij, he, _⟩
            exact ⟨i, j, he, hij⟩
          · rintro ⟨i, j, he, hij⟩
            exact ⟨i, j, hij, he, Set.mem_univ _⟩
        simp only [hp]
        by_cases hf : Function.Injective f <;> simp [hf]
  rw [heq]
  exact Palette.collisionMass_le_choose Set.univ hμ hB (fun v _ => hmax v)

end Collisions

section Uncurry

variable {A : Type u} {B : Type v} {V : Type w}
variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype V]

theorem mean_nested_pi_uncurry (μ : V → ℝ) (g : (A × B → V) → ℝ) :
    mean (piWeight (fun _ : A => piWeight (fun _ : B => μ)))
      (fun x => g (Function.uncurry x)) =
      mean (piWeight (fun _ : A × B => μ)) g := by
  unfold mean
  apply Fintype.sum_equiv (Equiv.curry A B V).symm
  intro x
  congr 1
  simp only [piWeight, Fintype.prod_prod_type]
  rfl

end Uncurry

variable {d L n : ℕ} {V : Type u}

/-- Every transversal of the chosen rows belongs to the relation. -/
def IsBox (R : Finset (Fin d → V)) (x : Fin d → Fin L → V) : Prop :=
  ∀ a : Fin d → Fin L, (fun i => x i (a i)) ∈ R

theorem boxValue_indicator (R : Finset (Fin d → V)) (x : Fin d → Fin L → V) :
    boxValue (indicator R) x = if IsBox R x then 1 else 0 := by
  classical
  by_cases hx : IsBox R x
  · rw [ite_eq_left hx]
    exact Finset.prod_eq_one fun a _ => by simp only [indicator, ite_eq_left (hx a)]
  · rw [ite_eq_right hx]
    obtain ⟨a, ha⟩ := not_forall.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp only [indicator, ite_eq_right ha])

theorem mean_uniform_indicator (R : Finset (Fin d → Fin n)) :
    mean (piWeight (fun _ : Fin d => uniformFinWeight n)) (indicator R) =
      (R.card : ℝ) / (n : ℝ) ^ d := by
  rw [mean_indicator]
  simp only [mass, piWeight, uniformFinWeight, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.sum_const, nsmul_eq_mul, div_pow, one_pow, mul_one_div]

/-- A quantitative dense-box theorem: the homomorphism density lower bound
exceeds the mass of all global position collisions. -/
theorem exists_injective_box_of_density {δ : ℝ}
    (hn : 0 < n) (hδ : 0 ≤ δ) (R : Finset (Fin d → Fin n))
    (hdense : δ * (n : ℝ) ^ d ≤ (R.card : ℝ))
    (hcollision : ((d * L).choose 2 : ℝ) / (n : ℝ) < δ ^ (L ^ d)) :
    ∃ f : Fin d × Fin L ↪ Fin n,
      ∀ a : Fin d → Fin L, (fun i => f (i, a i)) ∈ R := by
  classical
  let μ := uniformFinWeight n
  let ν := piWeight (fun _ : Fin d => piWeight (fun _ : Fin L => μ))
  have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_uniformFinWeight hn
  have hν : Palette.IsProbabilityWeight ν :=
    isProbabilityWeight_pi (fun _ => isProbabilityWeight_pi (fun _ => hμ))
  have hmean : δ ≤ mean (piWeight (fun _ : Fin d => μ)) (indicator R) := by
    rw [mean_uniform_indicator]
    exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) d)).mpr hdense
  have hindicator (x : Fin d → Fin n) : 0 ≤ indicator R x := by
    unfold indicator
    split <;> norm_num
  have hbox : δ ^ (L ^ d) ≤ boxMean L μ (indicator R) :=
    (pow_le_pow_left₀ hδ hmean _).trans (pow_mean_le_boxMean hμ _ hindicator L)
  have hbad : mean ν (fun x => if Function.Injective (Function.uncurry x) then 0 else 1) ≤
      ((d * L).choose 2 : ℝ) / (n : ℝ) := by
    calc
      _ = mean (piWeight (fun _ : Fin d × Fin L => μ))
          (fun f => if Function.Injective f then 0 else 1) :=
        mean_nested_pi_uncurry μ (fun f => if Function.Injective f then 0 else 1)
      _ ≤ ((d * L).choose 2 : ℝ) / (n : ℝ) := by
        convert (mean_noninjective_le_choose (A := Fin d × Fin L) hμ
          (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ)) (fun _ => le_rfl)) using 1
        · congr 1
          funext f
          split_ifs <;> rfl
        · simp only [Fintype.card_prod, Fintype.card_fin, mul_one_div]
  by_contra h
  have hpoint (x : Fin d → Fin L → Fin n) :
      boxValue (indicator R) x ≤ if Function.Injective (Function.uncurry x) then 0 else 1 := by
    rw [boxValue_indicator]
    by_cases hx : IsBox R x
    · have hni : ¬ Function.Injective (Function.uncurry x) := by
        intro hi
        exact h ⟨⟨Function.uncurry x, hi⟩, hx⟩
      simp only [ite_eq_left hx, ite_eq_right hni, le_refl]
    · rw [ite_eq_right hx]
      split_ifs <;> norm_num
  have hupper : boxMean L μ (indicator R) ≤
      mean ν (fun x => if Function.Injective (Function.uncurry x) then 0 else 1) :=
    mean_mono hν.1 hpoint
  exact (not_lt_of_ge (hbox.trans (hupper.trans hbad))) hcollision

/-- Any fixed positive density forces a globally injective complete box once
the ambient set is large enough. The threshold is uniform over all relations. -/
theorem exists_dense_box (d L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ R : Finset (Fin d → Fin n),
      δ * (n : ℝ) ^ d ≤ (R.card : ℝ) →
      ∃ f : Fin d × Fin L ↪ Fin n,
        ∀ a : Fin d → Fin L, (fun i => f (i, a i)) ∈ R := by
  have hp : 0 < δ ^ (L ^ d) := pow_pos hδ _
  obtain ⟨N, hN⟩ := exists_nat_gt (((d * L).choose 2 : ℝ) / δ ^ (L ^ d) + 1)
  have hc : (0 : ℝ) ≤ ((d * L).choose 2 : ℝ) / δ ^ (L ^ d) :=
    div_nonneg (Nat.cast_nonneg _) hp.le
  have hNp : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < N by linarith only [hN, hc])
  refine ⟨N, hNp, ?_⟩
  intro n hn R hR
  have hnp : 0 < n := hNp.trans_le hn
  have hnR : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : ((d * L).choose 2 : ℝ) / δ ^ (L ^ d) < n := by
    linarith only [hN, hnR]
  have hsmall : ((d * L).choose 2 : ℝ) / (n : ℝ) < δ ^ (L ^ d) := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr hnp)).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hp).mp hratio
  exact exists_injective_box_of_density hnp hδ.le R hR hsmall

/-- The dense-box theorem with arbitrary finite coordinate and ambient types.
The same threshold works uniformly over every ambient type of sufficient cardinality. -/
theorem exists_dense_box_fintype (A : Type u) [Fintype A] (L : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (V : Type v) [Fintype V], N ≤ Fintype.card V →
      ∀ R : Finset (A → V),
        δ * (Fintype.card V : ℝ) ^ Fintype.card A ≤ (R.card : ℝ) →
        ∃ f : A × Fin L ↪ V,
          ∀ a : A → Fin L, (fun i => f (i, a i)) ∈ R := by
  classical
  obtain ⟨N, hNp, hN⟩ := exists_dense_box (Fintype.card A) L hδ
  refine ⟨N, hNp, ?_⟩
  intro V _ hn R hR
  let eA := Fintype.equivFin A
  let eV := Fintype.equivFin V
  let e : (A → V) ≃ (Fin (Fintype.card A) → Fin (Fintype.card V)) :=
    Equiv.arrowCongr eA eV
  obtain ⟨f, hf⟩ := hN (Fintype.card V) hn (R.map e.toEmbedding) (by simpa using hR)
  let f' : A × Fin L ↪ V :=
    (((eA.prodCongr (Equiv.refl (Fin L))).toEmbedding).trans f).trans eV.symm.toEmbedding
  refine ⟨f', ?_⟩
  intro a
  have hmem := Finset.mem_map_equiv.mp (hf (fun i => a (eA.symm i)))
  change (fun i => eV.symm (f (eA i, a i))) ∈ R
  change (fun i => eV.symm (f (eA i, a (eA.symm (eA i))))) ∈ R at hmem
  simpa only [eA.symm_apply_apply] using hmem

end SingletonTransfer.WeightedKernel
