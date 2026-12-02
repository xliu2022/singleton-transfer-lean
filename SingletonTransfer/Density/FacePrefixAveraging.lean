module

public import SingletonTransfer.Hypergraph.GeneralCodegree
public import SingletonTransfer.Hypergraph.Faces
public import SingletonTransfer.Density.FiniteSamplingMoments

/-! # Exact averaging of weighted faces and their ordered prefixes -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SamplingProbability

open Finset
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

theorem finiteMean_equiv {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (e : A ≃ B) (g : B → ℝ) : finiteMean (fun x => g (e x)) = finiteMean g := by
  rw [finiteMean, finiteMean, Fintype.card_congr e]
  exact congrArg (fun z : ℝ => z / Fintype.card B) (e.sum_comp g)

theorem finiteMean_prod {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    (g : A × B → ℝ) :
    finiteMean (fun x => finiteMean (fun y => g (x, y))) = finiteMean g := by
  simp only [finiteMean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type,
    ← sum_div, div_div]
  congr 1
  ring

end SingletonTransfer.SamplingProbability

namespace SingletonTransfer.FacePrefixAveraging

open Finset TestSystem SamplingProbability
open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I]

def setWeight (b : Face k I → ℝ) (E : Finset I) : ℝ :=
  if h : E.card = k then b ⟨E, h⟩ else 0

omit [Fintype I] [DecidableEq I] in
@[simp] theorem setWeight_face (b : Face k I → ℝ) (E : Face k I) :
    setWeight b E.val = b E := by
  rw [setWeight, dite_eq_left E.property]

omit [Fintype I] [DecidableEq I] in
theorem setWeight_nonneg {b : Face k I → ℝ} (hb : ∀ E, 0 ≤ b E) (E : Finset I) :
    0 ≤ setWeight b E := by
  unfold setWeight
  split
  · exact hb _
  · exact le_rfl

def tupleWeight (b : Face k I → ℝ) (x : Fin k → I) : ℝ := setWeight b (KGraph.tupleEdge x)

theorem tupleWeight_eq_sum (b : Face k I → ℝ) (x : Fin k → I) :
    tupleWeight b x = ∑ E : Face k I, if KGraph.tupleEdge x = E.val then b E else 0 := by
  by_cases hx : (KGraph.tupleEdge x).card = k
  · let E : Face k I := ⟨KGraph.tupleEdge x, hx⟩
    rw [tupleWeight, setWeight, dite_eq_left hx]
    symm
    calc
      _ = if KGraph.tupleEdge x = E.val then b E else 0 := by
        apply sum_eq_single E
        · intro F _ hFE
          have hne : KGraph.tupleEdge x ≠ F.val := fun h => hFE (Subtype.ext h.symm)
          simp only [hne, ite_false]
        · intro h
          exact False.elim (h (mem_univ E))
      _ = _ := ite_eq_left rfl
  · rw [tupleWeight, setWeight, dite_eq_right hx]
    symm
    apply sum_eq_zero
    intro E _
    have hne : KGraph.tupleEdge x ≠ E.val := fun h => hx (h ▸ E.property)
    exact ite_eq_right hne

theorem card_tuple_fiber (E : Face k I) :
    (univ.filter fun x : Fin k → I => KGraph.tupleEdge x = E.val).card = k.factorial := by
  have hcard : (univ.filter fun x : Fin k → I => KGraph.tupleEdge x = E.val).card =
      Fintype.card {x : Fin k → I // KGraph.tupleEdge x = E.val} :=
    (Fintype.card_subtype _).symm
  rw [hcard, Fintype.card_congr (KGraph.enumerationEquiv E.val E.property)]
  simpa only [Fintype.card_fin] using
    Fintype.card_equiv (Finset.equivFinOfCardEq E.property).symm

theorem sum_tupleWeight (b : Face k I → ℝ) :
    (∑ x, tupleWeight b x) = (k.factorial : ℝ) * ∑ E, b E := by
  simp_rw [tupleWeight_eq_sum]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro E _
  rw [← sum_filter, sum_const, nsmul_eq_mul, card_tuple_fiber]

theorem finiteMean_tupleWeight_le [Nonempty I] (b : Face k I → ℝ) {β : ℝ}
    (hβ : 0 ≤ β) (havg : (∑ E, b E) ≤ β * Fintype.card (Face k I)) :
    finiteMean (tupleWeight b) ≤ β := by
  rw [finiteMean, sum_tupleWeight, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  apply (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos : (0 : ℝ) < Fintype.card I) k)).mpr
  have hdesc : (k.factorial : ℝ) * Fintype.card (Face k I) ≤ (Fintype.card I : ℝ) ^ k := by
    rw [Face.card]
    exact_mod_cast (show k.factorial * (Fintype.card I).choose k ≤ Fintype.card I ^ k by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow _ _)
  calc
    _ ≤ (k.factorial : ℝ) * (β * Fintype.card (Face k I)) :=
      mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
    _ = β * ((k.factorial : ℝ) * Fintype.card (Face k I)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdesc hβ

def completeEquiv (f : Fin k) : ((OtherPositions f → I) × I) ≃ (Fin k → I) where
  toFun p := completeTuple f p.1 p.2
  invFun x := (fun i => x i.val, x f)
  left_inv p := by
    apply Prod.ext
    · funext i
      exact completeTuple_other f p.1 p.2 i
    · exact completeTuple_free f p.1 p.2
  right_inv x := completeTuple_restrict f x

def prefixMean (b : Face k I → ℝ) (f : Fin k) (x : OtherPositions f → I) : ℝ :=
  finiteMean fun v => setWeight b (insert v (KGraph.prefixEdge f x))

theorem finiteMean_prefixMean (b : Face k I → ℝ) (f : Fin k) :
    finiteMean (prefixMean b f) = finiteMean (tupleWeight b) := by
  have h : prefixMean b f =
      fun x => finiteMean (fun v => tupleWeight b (completeTuple f x v)) := by
    funext x
    simp only [prefixMean, tupleWeight, KGraph.tupleEdge_completeTuple]
  rw [h]
  exact (finiteMean_prod (fun p : (OtherPositions f → I) × I =>
    tupleWeight b (completeTuple f p.1 p.2))).trans
      (finiteMean_equiv (completeEquiv f) (tupleWeight b))

theorem prefixMean_nonneg {b : Face k I → ℝ} (hb : ∀ E, 0 ≤ b E)
    (f : Fin k) (x : OtherPositions f → I) : 0 ≤ prefixMean b f x := by
  exact div_nonneg (sum_nonneg (fun _ _ => setWeight_nonneg hb _)) (Nat.cast_nonneg _)

theorem finiteProb_bad_prefixMean_le [Nonempty I] (b : Face k I → ℝ)
    (hb : ∀ E, 0 ≤ b E) (f : Fin k) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    (havg : (∑ E, b E) ≤ β * Fintype.card (Face k I)) :
    finiteProb (fun x => γ < prefixMean b f x) ≤ β / γ := by
  calc
    _ ≤ finiteProb (fun x => γ ≤ prefixMean b f x) :=
      finiteProb_mono (fun _ h => h.le)
    _ ≤ finiteMean (prefixMean b f) / γ :=
      finiteProb_ge_le_mean_div (prefixMean_nonneg hb f) hγ
    _ ≤ β / γ := by
      rw [finiteMean_prefixMean]
      exact div_le_div_of_nonneg_right (finiteMean_tupleWeight_le b hβ havg) hγ.le

end SingletonTransfer.FacePrefixAveraging
