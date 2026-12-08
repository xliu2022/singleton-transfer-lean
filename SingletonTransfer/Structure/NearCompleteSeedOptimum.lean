module

public import SingletonTransfer.Structure.NearCompleteSeedFamily
public import SingletonTransfer.Structure.NearCompleteTripleOptimum
public import SingletonTransfer.Structure.FiniteTemplates

/-!
# The common optimum and distinct genuine profiles of the finite seed list

Each constructed graph has the same explicitly computed Lagrangian and a
unique uniform optimizer.  Its actual uniform weighted template is defined
here.  The graph itself is a homomorphism-density test separating its profile
from every other entry of the list.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.NearCompleteSeeds

open KGraph Palette NearComplete WeightedKernel
open scoped BigOperators

attribute [local irreducible] chosenLength chosenOrder

theorem chosenOrder_pos (t : ℕ) : 0 < chosenOrder t := by
  have h := chosenOrder_ge t
  omega

def commonDensity (t : ℕ) : ℝ :=
  1 - 3 / (chosenOrder t : ℝ) - 4 / (chosenOrder t : ℝ)^2

theorem commonDensity_pos (t : ℕ) : 0 < commonDensity t := by
  have hn : (1000 : ℝ) ≤ chosenOrder t := by exact_mod_cast chosenOrder_ge t
  have hn0 : (chosenOrder t : ℝ) ≠ 0 := by linarith
  have he : commonDensity t =
      ((chosenOrder t : ℝ) - 4) * ((chosenOrder t : ℝ) + 1) / (chosenOrder t : ℝ)^2 := by
    unfold commonDensity
    field_simp
    ring
  rw [he]
  exact div_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_ne_zero hn0)

theorem commonDensity_lt_one (t : ℕ) : commonDensity t < 1 := by
  have hn : (0 : ℝ) < chosenOrder t := Nat.cast_pos.mpr (chosenOrder_pos t)
  have h1 : (0 : ℝ) < 3 / (chosenOrder t : ℝ) := div_pos (by norm_num) hn
  have h2 : (0 : ℝ) ≤ 4 / (chosenOrder t : ℝ)^2 := by positivity
  unfold commonDensity
  linarith

theorem graphFamily_uniformValue (t : ℕ) (i : Fin t) :
    (graphFamily t i).uniformValue = commonDensity t := by
  simpa only [Fintype.card_fin, graphFamily, commonDensity] using
    uniformValue_tripleComplement_regular (missingFamily t i)
    (missingFamily_vertexDegree t i) (by simpa only [Fintype.card_fin] using chosenOrder_pos t)

theorem graphFamily_lagrangian (t : ℕ) (i : Fin t) :
    lagrangian (graphFamily t i).toPalette = commonDensity t := by
  exact (lagrangian_tripleComplement (missingFamily t i) (missingFamily_vertexDegree t i)
    (by simpa only [Fintype.card_fin] using chosenOrder_ge t)).trans
      (graphFamily_uniformValue t i)

theorem graphFamily_weightedValue_le (t : ℕ) (i : Fin t)
    (x : Fin (chosenOrder t) → ℝ) (hx : IsProbabilityWeight x) :
    weightedValue (graphFamily t i).toPalette x ≤ commonDensity t := by
  rw [← graphFamily_uniformValue t i]
  exact weightedValue_le_uniform (missingFamily t i) (missingFamily_vertexDegree t i)
    (by simpa only [Fintype.card_fin] using chosenOrder_ge t) x hx

theorem graphFamily_unique_optimum (t : ℕ) (i : Fin t)
    (x : Fin (chosenOrder t) → ℝ) (hx : IsProbabilityWeight x)
    (hopt : weightedValue (graphFamily t i).toPalette x =
      lagrangian (graphFamily t i).toPalette) :
    x = fun _ => 1 / (chosenOrder t : ℝ) := by
  have hge : (graphFamily t i).uniformValue ≤ weightedValue (graphFamily t i).toPalette x := by
    rw [hopt, graphFamily_lagrangian, graphFamily_uniformValue]
  simpa only [Fintype.card_fin] using
    eq_uniform_of_weightedValue_ge_uniform (missingFamily t i)
    (missingFamily_vertexDegree t i)
    (by simpa only [Fintype.card_fin] using chosenOrder_ge t) x hx hge

def uniformTemplate {n : ℕ} (G : KGraph 3 (Fin n)) (hn : 0 < n) :
    FiniteWeightedTemplate 3 where
  classCount := n
  palette := G.toPalette
  symmetric := G.toPalette_symmetric
  weight := fun _ => 1 / (n : ℝ)
  positive := fun _ => div_pos zero_lt_one (Nat.cast_pos.mpr hn)
  sum_one := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

def templateFamily (t : ℕ) (i : Fin t) : FiniteWeightedTemplate 3 :=
  uniformTemplate (graphFamily t i) (chosenOrder_pos t)

theorem templateFamily_weightedValue (t : ℕ) (i : Fin t) :
    weightedValue (graphFamily t i).toPalette (templateFamily t i).weight = commonDensity t := by
  simpa only [uniformValue, Fintype.card_fin, templateFamily, uniformTemplate] using
    graphFamily_uniformValue t i

def graphTest (t : ℕ) (i : Fin t) : FiniteGraph 3 := ⟨chosenOrder t, graphFamily t i⟩

private theorem homDensity_self_pos {n : ℕ} (G : KGraph 3 (Fin n))
    (w : Fin n → ℝ) (hw : ∀ v, 0 < w v) :
    0 < homDensity G.toPalette G.toPalette w := by
  have hid : (id : Fin n → Fin n) ∈ homFunctions G.toPalette G.toPalette := by
    apply (mem_homFunctions (P := G.toPalette) (Q := G.toPalette) (f := id)).mpr
    intro s hs
    simpa only [Function.id_comp] using hs
  change 0 < ∑ f ∈ homFunctions G.toPalette G.toPalette, ∏ v : Fin n, w (f v)
  have hp : 0 < ∏ v : Fin n, w v := Finset.prod_pos (fun v _ => hw v)
  have hle : (∏ v : Fin n, w v) ≤
      ∑ f ∈ homFunctions G.toPalette G.toPalette, ∏ v : Fin n, w (f v) :=
    Finset.single_le_sum (fun f _ => Finset.prod_nonneg (fun v _ => (hw (f v)).le)) hid
  exact hp.trans_le hle

private theorem homDensity_zero_of_not_hom {n : ℕ} (G H : KGraph 3 (Fin n))
    (hno : ¬ Nonempty (KGraph.Hom G H)) (w : Fin n → ℝ) :
    homDensity G.toPalette H.toPalette w = 0 := by
  have he : homFunctions G.toPalette H.toPalette = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact hno ⟨⟨f, (mem_homFunctions_toPalette_iff_edges G H f).mp hf⟩⟩
  simp only [homDensity, he, mass, Finset.sum_empty]

private theorem uniformTemplate_self_test_pos {n : ℕ} (G : KGraph 3 (Fin n)) (hn : 0 < n) :
    0 < ((uniformTemplate G hn).profile ⟨n, G⟩ : ℝ) := by
  exact homDensity_self_pos G _ (uniformTemplate G hn).positive

private theorem uniformTemplate_other_test_zero {n : ℕ} (G H : KGraph 3 (Fin n))
    (hn : 0 < n) (hno : ¬ Nonempty (KGraph.Hom G H)) :
    ((uniformTemplate H hn).profile ⟨n, G⟩ : ℝ) = 0 := by
  exact homDensity_zero_of_not_hom G H hno _

theorem templateFamily_self_test_pos (t : ℕ) (i : Fin t) :
    0 < ((templateFamily t i).profile (graphTest t i) : ℝ) := by
  exact uniformTemplate_self_test_pos (graphFamily t i) (chosenOrder_pos t)

theorem templateFamily_other_test_zero (t : ℕ) (i j : Fin t) (hij : i ≠ j) :
    ((templateFamily t j).profile (graphTest t i) : ℝ) = 0 := by
  exact uniformTemplate_other_test_zero (graphFamily t i) (graphFamily t j) (chosenOrder_pos t)
    (graphFamily_not_hom t i j hij)

theorem templateFamily_profile_injective (t : ℕ) :
    Function.Injective (fun i : Fin t => (templateFamily t i).profile) := by
  intro i j he
  by_contra hij
  have h := congrArg (fun p : HomProfile 3 => (p (graphTest t i) : ℝ)) he
  rw [templateFamily_other_test_zero t i j hij] at h
  exact (ne_of_gt (templateFamily_self_test_pos t i)) h

end SingletonTransfer.Structure.NearCompleteSeeds
