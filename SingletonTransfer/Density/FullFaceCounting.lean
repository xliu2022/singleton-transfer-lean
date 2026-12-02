module

public import SingletonTransfer.Constructions.ProperConstraintSections
public import SingletonTransfer.Density.Test

/-! Full-face tests count arbitrary simple uniform hypergraphs. Each
edge is inserted using its actual test section and costs one absolute
ambient-normalized error. No regularity or counting hypothesis is used. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteConstraints

open scoped BigOperators
open TestSystem KGraph

universe u v w
variable {k : ℕ} {J : Type u} {V : Type v} [Fintype J] [DecidableEq J]
  [Fintype V] [DecidableEq V] [Nonempty V]

attribute [local instance] Classical.propDecidable

omit [Nonempty V] [Fintype J] [DecidableEq V] in
theorem card_section_reindex (A : Finset J) (e : Fin k ≃ A)
    (P : (J → V) → Prop) (y : Outside A → V) :
    (sectionSolutions A P y).card =
      (Finset.univ.filter fun z : Fin k → V =>
        P (assemble A (fun a => z (e.symm a)) y)).card := by
  apply Finset.card_bij (fun x _ => x ∘ e)
  · intro x hx
    simpa only [sectionSolutions, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply, e.apply_symm_apply] using hx
  · intro x _ z _ h
    funext a
    simpa only [Function.comp_apply, e.apply_symm_apply] using congrFun h (e.symm a)
  · intro z hz
    refine ⟨fun a => z (e.symm a), ?_, ?_⟩
    · simpa only [sectionSolutions, Finset.mem_filter, Finset.mem_univ, true_and] using hz
    funext i
    simp only [Function.comp_apply, e.symm_apply_apply]

omit [Fintype J] [Fintype V] [Nonempty V] in
theorem image_assemble_reindex (A : Finset J) (e : Fin k ≃ A)
    (z : Fin k → V) (y : Outside A → V) :
    A.image (assemble A (fun a => z (e.symm a)) y) = tupleEdge z := by
  calc
    _ = (tupleEdge (fun i => (e i).val)).image
        (assemble A (fun a => z (e.symm a)) y) :=
      congrArg (fun D : Finset J => D.image (assemble A (fun a => z (e.symm a)) y))
        (tupleEdge_equiv A e).symm
    _ = _ := by
      rw [← tupleEdge_comp]
      congr 1
      funext i
      simp only [Function.comp_apply, assemble_inside, e.symm_apply_apply]

omit [Nonempty V] [Fintype J] [Fintype V] [DecidableEq J] in
theorem supportedOn_edge (G : KGraph k V) (D : Finset J) :
    SupportedOn D (fun x : J → V => D.image x ∈ G.edges) := by
  intro x y hxy
  have he : D.image x = D.image y := Finset.image_congr hxy
  change D.image x ∈ G.edges ↔ D.image y ∈ G.edges
  rw [he]

/-- A new edge whose vertex set is not contained in any old support
is governed by one full-face density inequality in each outside section. -/
theorem count_insert_fullFace_constraint {B : Type w}
    (G : KGraph k V) {d η : ℝ} (hG : G.TestDense (layer k (k - 1)) d η)
    (A : Finset J) (hA : A.card = k) (D : B → Finset J)
    (P : B → (J → V) → Prop) (hP : ∀ b, SupportedOn (D b) (P b))
    (hproper : ∀ b, ¬ A ⊆ D b) :
    d * (solutions (fun x => ∀ b, P b x)).card -
      η * (Fintype.card V : ℝ) ^ Fintype.card J ≤
        (solutions (fun x => (∀ b, P b x) ∧ A.image x ∈ G.edges)).card := by
  let e : Fin k ≃ A := (Finset.equivFinOfCardEq hA).symm
  let R : (J → V) → Prop := fun x => ∀ b, P b x
  let R' : (J → V) → Prop := fun x => R x ∧ A.image x ∈ G.edges
  have hlocal (y : Outside A → V) :
      d * (sectionSolutions A R y).card - η * (Fintype.card V : ℝ) ^ k ≤
        (sectionSolutions A R' y).card := by
    obtain ⟨Q, hQ⟩ := exists_fullFace_section A e D P hP hproper y
    have h₀ : (sectionSolutions A R y).card = (domain (layer k (k - 1)) Q).card := by
      rw [card_section_reindex A e]
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hQ z
    have h₁ : (sectionSolutions A R' y).card = edgeCount G (layer k (k - 1)) Q := by
      rw [card_section_reindex A e]
      unfold edgeCount
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, R', R,
        image_assemble_reindex, mem_toPalette]
      rw [hQ z]
    rw [h₀, h₁]
    exact hG Q
  have hsum := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => hlocal y)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  rw [← card_solutions_eq_sum_sections_real A R,
    ← card_solutions_eq_sum_sections_real A R'] at hsum
  have hcard : k + Fintype.card (Outside A) = Fintype.card J := by
    rw [← hA]
    change A.card + Fintype.card {j : J // ¬ j ∈ A} = Fintype.card J
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    exact Nat.add_sub_of_le (Finset.card_le_univ A)
  have herror : (∑ _y : Outside A → V, η * (Fintype.card V : ℝ) ^ k) =
      η * (Fintype.card V : ℝ) ^ Fintype.card J := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul,
      Nat.cast_pow]
    calc
      (Fintype.card V : ℝ) ^ Fintype.card (Outside A) *
          (η * (Fintype.card V : ℝ) ^ k) =
          η * ((Fintype.card V : ℝ) ^ k *
            (Fintype.card V : ℝ) ^ Fintype.card (Outside A)) := by ring
      _ = _ := by rw [← pow_add, hcard]
  rw [herror] at hsum
  exact hsum

/-- Actual homomorphism functions satisfying all listed unordered edges. -/
def edgeSolutions (G : KGraph k V) (T : Finset (Finset J)) : Finset (J → V) :=
  solutions (fun x => ∀ e ∈ T, e.image x ∈ G.edges)

theorem fullFace_count_lower (F : KGraph k J) (G : KGraph k V)
    {d η : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hη : 0 ≤ η)
    (hG : G.TestDense (layer k (k - 1)) d η) (T : Finset (Finset J))
    (hT : T ⊆ F.edges) :
    (d ^ T.card - (T.card : ℝ) * η) * (Fintype.card V : ℝ) ^ Fintype.card J ≤
      (edgeSolutions G T).card := by
  induction T using Finset.induction_on with
  | empty => simp [edgeSolutions, solutions]
  | @insert e T he ih =>
    have hTe : T ⊆ F.edges := fun D hD => hT (Finset.mem_insert_of_mem hD)
    have heF := hT (Finset.mem_insert_self e T)
    let D : T → Finset J := fun i => i.val
    let P : T → (J → V) → Prop := fun i x => i.val.image x ∈ G.edges
    have hP : ∀ i, SupportedOn (D i) (P i) := fun i => supportedOn_edge G i.val
    have hproper : ∀ i : T, ¬ e ⊆ D i := by
      intro i hsub
      have hcard : (D i).card ≤ e.card := by
        rw [F.uniform e heF, F.uniform i.val (hTe i.property)]
      have heq : e = D i := Finset.eq_of_subset_of_card_le hsub hcard
      exact he (heq ▸ i.property)
    have hstep := count_insert_fullFace_constraint G hG e (F.uniform e heF) D P hP hproper
    have h₀ : solutions (fun x => ∀ i, P i x) = edgeSolutions G T := by
      ext x
      simp only [solutions, edgeSolutions, Finset.mem_filter, Finset.mem_univ, true_and, P]
      exact ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
    have h₁ : solutions (fun x => (∀ i, P i x) ∧ e.image x ∈ G.edges) =
        edgeSolutions G (insert e T) := by
      ext x
      simp only [solutions, edgeSolutions, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.forall_mem_insert, P]
      constructor
      · rintro ⟨h, he'⟩
        exact ⟨he', fun i hi => h ⟨i, hi⟩⟩
      · rintro ⟨he', h⟩
        exact ⟨fun i => h i.val i.property, he'⟩
    rw [h₀, h₁] at hstep
    have hscale := mul_le_mul_of_nonneg_left (ih hTe) hd0
    have hcost := mul_le_mul_of_nonneg_right hd1
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg T.card) hη)
        (pow_nonneg (Nat.cast_nonneg (Fintype.card V)) (Fintype.card J)))
    rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, pow_succ]
    nlinarith only [hstep, hscale, hcost]

end SingletonTransfer.FiniteConstraints
