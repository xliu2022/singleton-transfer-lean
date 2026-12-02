module

public import SingletonTransfer.Cherry.K5AvoidingTransversals
public import SingletonTransfer.Cherry.K5PairDensity

/-! Ordered triples, their actual pair faces and the reversal from
deletion coordinates to the usual ij,ik,jk convention. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.K5Sampling

open WeightedKernel K5Averaging
attribute [local instance] Classical.propDecidable
universe u v
variable {I : Type u} [LinearOrder I] {X : Type v}

def tripleEmbedding (i j k : I) (hij : i < j) (hjk : j < k) : Fin 3 ↪o I :=
  OrderEmbedding.ofStrictMono ![i,j,k] (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> norm_num at hab
    all_goals first | exact hij | exact hjk | exact hij.trans hjk)

theorem orderedTriple_enum (i j k : I) (hij : i < j) (hjk : j < k) :
    (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne).val.orderEmbOfFin
      (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne).property =
        tripleEmbedding i j k hij hjk := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro a
  change ![i,j,k] a ∈ ({i,j,k} : Finset I)
  fin_cases a <;> simp

theorem orderedTriple_faces (i j k : I) (hij : i < j) (hjk : j < k) :
    facePositions (indexTriple i j k hij.ne (hij.trans hjk).ne hjk.ne) =
      ![indexPair j k hjk.ne,indexPair i k (hij.trans hjk).ne,indexPair i j hij.ne] := by
  funext a
  apply Subtype.ext
  simp only [facePositions,Function.Embedding.coeFn_mk,KGraph.faceTuple_val]
  rw [orderedTriple_enum i j k hij hjk]
  have henum (b : Fin 3) : tripleEmbedding i j k hij hjk b = ![i,j,k] b := rfl
  rw [henum]
  fin_cases a <;> ext x <;> simp only [indexTriple, indexPair,
    Matrix.cons_val_zero', Matrix.cons_val_succ',
    Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
  all_goals grind [hij.ne, hjk.ne, (hij.trans hjk).ne]

def pairSection (σ : Face 2 I → X) (x₀ : X) (i j : I) : X :=
  if h : i ≠ j then σ (indexPair i j h) else x₀

omit [LinearOrder I] in
@[simp] theorem pairSection_apply (σ : Face 2 I → X) (x₀ : X)
    (i j : I) (hij : i ≠ j) : pairSection σ x₀ i j = σ (indexPair i j hij) := by
  simp only [pairSection,dite_eq_left hij]

theorem pairSection_symmetric (σ : Face 2 I → X) (x₀ : X) (i j : I) :
    pairSection σ x₀ i j = pairSection σ x₀ j i := by
  by_cases hij : i = j
  · subst j
    rfl
  · rw [pairSection_apply _ _ _ _ hij,pairSection_apply _ _ _ _ (Ne.symm hij),indexPair_swap]

omit [LinearOrder I] in
theorem reverse_triple_event [Fintype X] {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (D : X → X → X → Prop) :
    event (piWeight (fun _ : Fin 3 => μ)) (fun x => D (x 2) (x 1) (x 0)) =
      mean μ (fun a => mean μ (fun b => event μ (D a b))) := by
  have hexp : event (piWeight (fun _ : Fin 3 => μ))
      (fun x => D (x 2) (x 1) (x 0)) =
        mean μ (fun c => mean μ (fun b => mean μ
          (fun a => if D a b c then (1 : ℝ) else 0))) := by
    rw [event,mean_pi_fin_succ]
    apply congrArg (mean μ)
    funext c
    rw [mean_pi_fin_succ]
    apply congrArg (mean μ)
    funext b
    rw [mean_pi_fin_succ]
    apply congrArg (mean μ)
    funext a
    simp only [Fin.cons_zero]
    exact mean_const (isProbabilityWeight_pi (fun _ : Fin 0 => hμ)) _
  rw [hexp]
  calc
    _ = mean μ (fun c => mean μ (fun a => mean μ
        (fun b => if D a b c then (1 : ℝ) else 0))) := by
      apply congrArg (mean μ)
      funext c
      exact mean_swap μ μ _
    _ = mean μ (fun a => mean μ (fun c => mean μ
        (fun b => if D a b c then (1 : ℝ) else 0))) := mean_swap μ μ _
    _ = _ := by
      apply congrArg (mean μ)
      funext a
      exact mean_swap μ μ _

end SingletonTransfer.Cherry.K5Sampling
