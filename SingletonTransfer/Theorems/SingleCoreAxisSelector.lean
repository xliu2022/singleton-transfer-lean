module

public import SingletonTransfer.Theorems.HigherFaceProductSelector

/-!
# The selector on the exact zero/one-core axis space

The type predicate permits at most one core coordinate, exactly as in the
manuscript. All selector estimates are replayed on this restricted domain;
no extension of its coloring to multi-core points is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SingleCoreAxis

open Finset

universe u v w z y

variable {I : Type u} [Fintype I] [DecidableEq I]
  {B : I → Type v} {A : I → Type w}

abbrev TypeSpace (B : I → Type v) (A : I → Type w) :=
  {x : ∀ i, B i ⊕ A i // (∃ i a, x i = Sum.inr a) ∧
    ∀ i j (b : B i) (c : B j), x i = Sum.inl b → x j = Sum.inl c → i = j}

variable [Nonempty I]

def auxPoint (x : ∀ i, A i) : TypeSpace B A :=
  ⟨fun i => Sum.inr (x i), by
    constructor
    · obtain ⟨i⟩ := ‹Nonempty I›
      exact ⟨i, x i, rfl⟩
    · intro i j b c hi
      cases hi⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem auxPoint_val (x : ∀ i, A i) (i : I) :
    (auxPoint (B := B) x).val i = Sum.inr (x i) := rfl

omit [Fintype I] [DecidableEq I] in
theorem auxPoint_injective : Function.Injective (auxPoint (B := B) (A := A)) := by
  intro x y h
  funext i
  exact Sum.inr_injective (congrArg (fun z => z.val i) h)

variable [Nontrivial I]

def point (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val) : TypeSpace B A :=
  ⟨(Equiv.piSplitAt j (fun i => B i ⊕ A i)).symm (Sum.inl b, fun i => Sum.inr (x i)), by
    constructor
    · obtain ⟨i, hij⟩ := exists_ne j
      refine ⟨i, x ⟨i, hij⟩, ?_⟩
      simp only [Equiv.piSplitAt_symm_apply, hij, dite_false]
    · intro i l bi bl hi hl
      have hi' : i = j := by
        by_contra hij
        simp only [Equiv.piSplitAt_symm_apply, hij, dite_false] at hi
        cases hi
      have hl' : l = j := by
        by_contra hlj
        simp only [Equiv.piSplitAt_symm_apply, hlj, dite_false] at hl
        cases hl
      exact hi'.trans hl'.symm⟩

omit [Fintype I] [Nonempty I] in
@[simp] theorem point_self (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    (point j b x).val j = Sum.inl b := by
  simp only [point, Equiv.piSplitAt_symm_apply, dite_true]

omit [Fintype I] [Nonempty I] in
theorem point_other (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val)
    (i : I) (hij : i ≠ j) : (point j b x).val i = Sum.inr (x ⟨i, hij⟩) := by
  simp only [point, Equiv.piSplitAt_symm_apply, hij, dite_false]

omit [Fintype I] [Nonempty I] in
theorem point_core_injective (j : I) (x : B j → ∀ i : {i : I // i ≠ j}, A i.val) :
    Function.Injective (fun b => point j b (x b)) := by
  intro b c h
  have he := congrArg (fun z : TypeSpace B A => z.val j) h
  simpa only [point_self, Sum.inl.injEq] using he

variable [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}

attribute [local instance] Classical.propDecidable

abbrev Profiles (C : ∀ i, ProperFace (s + 1) (A i) → Type z) :=
  ∀ i, FacePalette.Profile (C i)

def profileGraph (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (p : Profiles C) :
    KGraph (s + 1) (TypeSpace B A) :=
  (KGraph.pi (fun i => (P i).profileGraph (p i))).clone Subtype.val

def embeddingOfProjections {V : Type y} [DecidableEq V] (H : KGraph (s + 1) V)
    (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (p : Profiles C)
    (t : V → TypeSpace B A) (ht : Function.Injective t)
    (f : ∀ i, KGraph.Hom H ((P i).profileGraph (p i)))
    (hf : ∀ v i, (t v).val i = f i v) : KGraph.Embedding H (profileGraph P p) where
  toFun := t
  injective := ht
  map_edge := by
    intro E hE
    apply KGraph.mem_clone.mpr
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injective _ ht]
      exact H.uniform E hE
    · rw [image_image]
      have he : (fun v => (t v).val) = KGraph.Hom.pi f := by
        funext v i
        exact hf v i
      change E.image (fun v => (t v).val) ∈ _
      rw [he]
      exact (KGraph.Hom.pi f).map_edge E hE

def auxEmbedding (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (p : Profiles C) :
    KGraph.Embedding (KGraph.pi (fun i => (P i).aux.graphOfProfile (p i))) (profileGraph P p) :=
  embeddingOfProjections _ P p auxPoint auxPoint_injective
    (fun i => ((P i).auxEmbedding (p i)).toHom.comp
      (KGraph.coordinateHom (fun i => (P i).aux.graphOfProfile (p i)) i)) (fun _ _ => rfl)

variable {κ : Type*} {V : κ → Type*} {R : Type*}

/-- Every single shared profile induces a genuine join partition with the
same type coloring. This only refers to actual finite graphs and embeddings. -/
structure Admissible (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (V a)) (χ : TypeSpace B A → Option R) : Prop where
  independent : ∀ p : Profiles C, ∀ l (E : Finset (TypeSpace B A)),
    E ∈ (profileGraph P p).edges → ¬ ∀ x ∈ E, χ x = some l
  data_free : ∀ p : Profiles C, ∀ a (f : KGraph.Embedding (F a) (profileGraph P p)),
    ∃ v, χ (f v) ≠ none

def Admissible.partition {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
    {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}
    (h : Admissible P F χ) (p : Profiles C) : KGraph.JoinPartition F (profileGraph P p) R where
  color := χ
  independent := h.independent p
  data_free := h.data_free p

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s T : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
  {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}

def auxColor (χ : TypeSpace B A → Option R) : (∀ i, A i) → Option R := χ ∘ auxPoint

omit [Nontrivial I] in
theorem Admissible.aux_root_independent [∀ i J, Nonempty (C i J)]
    (hχ : Admissible P F χ) (l : R) :
    (KGraph.pi (fun i => (P i).aux.support)).Independent (RootPartition.fiber (auxColor χ) l) := by
  intro E hE hsub
  have hcoord (i : I) : E.image (fun x => x i) ∈ (P i).aux.support.edges :=
    (KGraph.coordinateHom (fun i => (P i).aux.support) i).map_edge E hE
  choose p hp using fun i => (P i).aux.exists_graphOfProfile_edge (hcoord i)
  have he : E ∈ (KGraph.pi (fun i => (P i).aux.graphOfProfile (p i))).edges :=
    (KGraph.mem_pi_edges_iff _ E).mpr ⟨(KGraph.pi _).uniform E hE, hp⟩
  apply hχ.independent p l (E.image (auxEmbedding P p)) ((auxEmbedding P p).map_edge E he)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  exact (RootPartition.mem_fiber (auxColor χ) l v).mp (hsub hv)

omit [Nontrivial I] [DecidableEq R] in
theorem Admissible.aux_data_mass_mul_le [∀ i, Nonempty (A i)]
    (hχ : Admissible P F χ) (a : κ) [Fintype (V a)] [DecidableEq (V a)]
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i j x, (∑ t, if t j = x then ν i t else 0) = uniformWeight (A i) x) :
    (T : ℝ) * mass (piWeight (fun i => uniformWeight (A i))) (RootPartition.data (auxColor χ)) ≤
      (Fintype.card (V a) : ℝ) - 1 := by
  classical
  apply aligned_mass_mul_le_of_count_le hν hmarg
  intro ξ hξ
  have hrow (i : I) : Function.Injective (ξ i) ∧ (P i).aux.IsClique (KGraph.tupleEdge (ξ i)) :=
    ((P i).aux.mem_cliqueTuples (ξ i)).mp (hsupp i (ξ i)
      ((prod_ne_zero_iff.mp hξ) i (mem_univ i)))
  choose p hp using fun i => (P i).aux.exists_completeTuple_of_clique (ξ i) (hrow i).1 (hrow i).2
  let D := alignedPositions (RootPartition.data (auxColor χ)) ξ
  have hcard : D.card < Fintype.card (V a) := by
    by_contra hn
    have hle : Fintype.card (V a) ≤ D.card := Nat.le_of_not_gt hn
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := V a) (s := D) hle
    let f (i : I) : KGraph.Embedding (F a) ((P i).aux.graphOfProfile (p i)) :=
      KGraph.Embedding.intoCompleteTuple (F a) _ (ξ i) (hrow i).1 (hp i) e
    let t (v : V a) : TypeSpace B A := auxPoint (alignedPoint ξ (e v))
    have ht : Function.Injective t := by
      intro v w hvw
      have hpoint := auxPoint_injective hvw
      obtain ⟨i⟩ := ‹Nonempty I›
      exact e.injective ((hrow i).1 (congrFun hpoint i))
    let emb : KGraph.Embedding (F a) (profileGraph P p) :=
      embeddingOfProjections (F a) P p t ht
        (fun i => ((P i).auxEmbedding (p i)).toHom.comp (f i).toHom) (fun _ _ => rfl)
    obtain ⟨v, hv⟩ := hχ.data_free p a emb
    have hvD : e v ∈ D := he ⟨v, rfl⟩
    have hc := (RootPartition.mem_data (auxColor χ) (alignedPoint ξ (e v))).mp
      (mem_alignedPositions.mp hvD)
    exact hv hc
  have hcR : (D.card : ℝ) + 1 ≤ Fintype.card (V a) := by exact_mod_cast Nat.succ_le_of_lt hcard
  linarith only [hcR]

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}

def sectionPoint (j : I) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) : TypeSpace B A :=
  ⟨(Equiv.piSplitAt j (fun i => B i ⊕ A i)).symm (v, fun i => Sum.inr (x i)), by
    constructor
    · obtain ⟨i, hij⟩ := exists_ne j
      exact ⟨i, x ⟨i, hij⟩, by simp only [Equiv.piSplitAt_symm_apply, hij, dite_false]⟩
    · intro i l bi bl hi hl
      have hi' : i = j := by
        by_contra hij
        simp only [Equiv.piSplitAt_symm_apply, hij, dite_false] at hi
        cases hi
      have hl' : l = j := by
        by_contra hlj
        simp only [Equiv.piSplitAt_symm_apply, hlj, dite_false] at hl
        cases hl
      exact hi'.trans hl'.symm⟩

omit [Fintype I] [Nonempty I] in
@[simp] theorem sectionPoint_self (j : I) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) : (sectionPoint j v x).val j = v := by
  simp only [sectionPoint, Equiv.piSplitAt_symm_apply, dite_true]

omit [Fintype I] [Nonempty I] in
theorem sectionPoint_other (j : I) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) (i : I) (hij : i ≠ j) :
    (sectionPoint j v x).val i = Sum.inr (x ⟨i, hij⟩) := by
  simp only [sectionPoint, Equiv.piSplitAt_symm_apply, hij, dite_false]

omit [Fintype I] in
theorem sectionPoint_aux (j : I) (a : A j) (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    sectionPoint (B := B) j (Sum.inr a) x = auxPoint ((Equiv.piSplitAt j A).symm (a, x)) := by
  apply Subtype.ext
  funext i
  by_cases hij : i = j
  · subst i
    simp only [sectionPoint_self, auxPoint_val, Equiv.piSplitAt_symm_apply, dite_true]
  · simp only [sectionPoint_other j _ x i hij, auxPoint_val, Equiv.piSplitAt_symm_apply, hij, dite_false]

omit [Fintype I] [Nonempty I] in
@[simp] theorem sectionPoint_core (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    sectionPoint j (Sum.inl b) x = point j b x := by
  apply Subtype.ext
  rfl

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {R : Type*} [DecidableEq R]

def rootSection (χ : TypeSpace B A → Option R) (j : I) (l : R) (v : B j ⊕ A j) :
    Finset (∀ i : {i : I // i ≠ j}, A i.val) :=
  univ.filter fun x => χ (sectionPoint j v x) = some l

omit [Nonempty I] [∀ i, DecidableEq (A i)] in
@[simp] theorem mem_rootSection (χ : TypeSpace B A → Option R) (j : I) (l : R) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    x ∈ rootSection χ j l v ↔ χ (sectionPoint j v x) = some l := by
  simp only [rootSection, mem_filter, mem_univ, true_and]

def rootMass (χ : TypeSpace B A → Option R) (j : I) (l : R) (v : B j ⊕ A j) : ℝ :=
  mass (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val))) (rootSection χ j l v)

omit [∀ i, DecidableEq (A i)] in
theorem rootSection_aux (χ : TypeSpace B A → Option R) (j : I) (l : R) (a : A j) :
    rootSection χ j l (Sum.inr a) = coordinateSection (RootPartition.fiber (auxColor χ) l) j a := by
  ext x
  simp only [mem_rootSection, mem_coordinateSection, RootPartition.mem_fiber, sectionPoint_aux,
    auxColor, Function.comp_apply]

omit [∀ i, DecidableEq (A i)] in
theorem rootMass_aux [∀ i, Nonempty (A i)] (χ : TypeSpace B A → Option R) (j : I) (l : R) (a : A j) :
    rootMass χ j l (Sum.inr a) =
      coordinateMean (fun i => uniformWeight (A i)) (indicator (RootPartition.fiber (auxColor χ) l)) j a := by
  rw [rootMass, rootSection_aux, mass_coordinateSection (fun _ => isProbabilityWeight_uniformWeight)]

omit [Nonempty I] [∀ i, DecidableEq (A i)] in
theorem rootMass_nonneg [∀ i, Nonempty (A i)] (χ : TypeSpace B A → Option R)
    (j : I) (l : R) (v : B j ⊕ A j) : 0 ≤ rootMass χ j l v :=
  mass_nonneg (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)).1 _

omit [Nonempty I] in
theorem sum_rootMass_eq_bad [Fintype R] [∀ i, Nonempty (A i)]
    (χ : TypeSpace B A → Option R) (j : I) (v : B j ⊕ A j) :
    ∑ l, rootMass χ j l v =
      mass (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val)))
        (univ.filter fun x => χ (sectionPoint j v x) ≠ none) := by
  let c (x : ∀ i : {i : I // i ≠ j}, A i.val) := χ (sectionPoint j v x)
  have he (l : R) : rootSection χ j l v = RootPartition.fiber c l := by
    ext x
    simp only [mem_rootSection, RootPartition.mem_fiber, c]
  have hb : (univ.filter fun x => χ (sectionPoint j v x) ≠ none) = (RootPartition.data c)ᶜ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_compl, RootPartition.mem_data, c]
  simp only [rootMass, he, hb]
  rw [mass_compl_eq_one_sub (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight))]
  have h := RootPartition.data_mass_add_root_masses c
    (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight))
  linarith only [h]

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
  {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.no_root_section_edge (hχ : Admissible P F χ) (j : I) (l : R)
    (p₀ : FacePalette.Profile (C j)) (t : Fin (s + 1) → B j ⊕ A j)
    (ht : KGraph.tupleEdge t ∈ ((P j).profileGraph p₀).edges)
    (z : Fin (s + 1) → (∀ i : {i : I // i ≠ j}, A i.val))
    (hz : ∀ a, z a ∈ rootSection χ j l (t a))
    (he : ∀ i : {i : I // i ≠ j}, KGraph.tupleEdge (fun a => z a i) ∈ (P i.val).aux.support.edges) :
    False := by
  classical
  let w (a : Fin (s + 1)) := sectionPoint j (t a) (z a)
  have hcoord (i : I) : ∃ p : FacePalette.Profile (C i),
      KGraph.tupleEdge (fun a => (w a).val i) ∈ ((P i).profileGraph p).edges := by
    by_cases hij : i = j
    · subst i
      exact ⟨p₀, by simpa only [w, sectionPoint_self] using ht⟩
    · obtain ⟨p, hp⟩ := (P i).aux.exists_graphOfProfile_edge (he ⟨i, hij⟩)
      refine ⟨p, ?_⟩
      have hf : (fun a => (w a).val i) = Sum.inr ∘ (fun a => z a ⟨i, hij⟩) := by
        funext a
        exact sectionPoint_other j (t a) (z a) i hij
      rw [hf, KGraph.tupleEdge_comp]
      exact ((P i).auxEmbedding p).map_edge _ hp
  choose p hp using hcoord
  have hit : Function.Injective t :=
    KGraph.injective_of_tupleEdge_card (((P j).profileGraph p₀).uniform _ ht)
  have hiw : Function.Injective w := by
    intro a b hab
    apply hit
    simpa only [w, sectionPoint_self] using congrArg (fun x : TypeSpace B A => x.val j) hab
  have hw : KGraph.tupleEdge w ∈ (profileGraph P p).edges := by
    apply KGraph.mem_clone.mpr
    refine ⟨KGraph.tupleEdge_card w hiw, ?_⟩
    rw [← KGraph.tupleEdge_comp]
    exact (KGraph.mem_tupleEdge_pi _ (Subtype.val ∘ w)).mpr hp
  apply hχ.independent p l _ hw
  intro x hx
  obtain ⟨a, rfl⟩ := KGraph.mem_tupleEdge.mp hx
  exact (mem_rootSection χ j l (t a) (z a)).mp (hz a)

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.root_sections_forbid_tuple (hχ : Admissible P F χ)
    {r ε : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (j : I) (l : R) (t : Fin (m + 2) → B j ⊕ A j)
    (hb : 0 < rootMass χ j l (t 0)) (hc : 0 < rootMass χ j l (t 1))
    (hcross : 36 * r ^ 2 < rootMass χ j l (t 0) * rootMass χ j l (t 1))
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / rootMass χ j l (t 0) +
      4 * ε ^ 2 / rootMass χ j l (t 1) < ∏ a : Fin m, rootMass χ j l (t a.succ.succ))
    (p₀ : FacePalette.Profile (C j)) :
    KGraph.tupleEdge t ∉ ((P j).profileGraph p₀).edges := by
  intro ht
  obtain ⟨a, ha, x, y, hx, hy, hxy⟩ := KGraph.exists_anchored_cross_edge
    (fun i : {i : I // i ≠ j} => (P i.val).aux.support)
    hr hr3 hε (fun i => hP i.val) (fun i => hm i.val) (fun d hd i => herr d hd i.val)
    (fun a : Fin m => rootSection χ j l (t a.succ.succ))
    (rootSection χ j l (t 0)) (rootSection χ j l (t 1)) hb hc hcross hbudget
  apply hχ.no_root_section_edge j l p₀ t ht (KGraph.anchoredCompletion a x y)
  · intro d
    cases d using Fin.cases with
    | zero => exact hx
    | succ d =>
      cases d using Fin.cases with
      | zero => exact hy
      | succ d => exact ha d
  · intro i
    simp only [KGraph.anchoredCompletion_coordinate, KGraph.tupleEdge_cons]
    exact hxy i

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.root_sections_forbid_of_bounds (hχ : Admissible P F χ)
    {r ε a b c : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (hcross : 36 * r ^ 2 < b * c)
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / b + 4 * ε ^ 2 / c < a ^ m)
    (j : I) (l : R) (t : Fin (m + 2) → B j ⊕ A j)
    (hfirst : b ≤ rootMass χ j l (t 0)) (hsecond : c ≤ rootMass χ j l (t 1))
    (hrest : ∀ d : Fin m, a ≤ rootMass χ j l (t d.succ.succ))
    (p₀ : FacePalette.Profile (C j)) :
    KGraph.tupleEdge t ∉ ((P j).profileGraph p₀).edges := by
  apply hχ.root_sections_forbid_tuple hr hr3 hε hP hm herr j l t
    (hb.trans_le hfirst) (hc.trans_le hsecond) ?_ ?_ p₀
  · exact hcross.trans_le (mul_le_mul hfirst hsecond hc.le (hb.le.trans hfirst))
  · have hprod : a ^ m ≤ ∏ d : Fin m, rootMass χ j l (t d.succ.succ) := by
      calc
        _ = ∏ _d : Fin m, a := by simp only [prod_const, card_univ, Fintype.card_fin]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => ha) (fun d _ => hrest d)
    have hleft := div_le_div_of_nonneg_left (show 0 ≤ 4 * ε ^ 2 by positivity) hb hfirst
    have hright := div_le_div_of_nonneg_left (show 0 ≤ 4 * ε ^ 2 by positivity) hc hsecond
    linarith only [hbudget, hprod, hleft, hright]

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

def regularCandidates (χ : TypeSpace B A → Option R) (j : I) (L : Finset R) (ell : ℝ)
    (b : B j) : Finset R := L.filter fun l => ell < rootMass χ j l (Sum.inl b)

theorem Admissible.common_candidate_labels_card_le_one (hχ : Admissible P F χ)
    {r ε ell : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hell : 0 < ell) (hcross : 36 * r ^ 2 < ell * (3 / 4))
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / ell + 4 * ε ^ 2 / (3 / 4) < ell ^ m)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (U : Face (m + 1) (B j))
    (hlink : (1 - r) * Fintype.card (A j) ≤ ((P j).links U).card) :
    (commonLabels (regularCandidates χ j L ell) U.val).card ≤ 1 := by
  classical
  let u := KGraph.enumerate U.val U.property
  have hu : KGraph.tupleEdge u = U.val := KGraph.tupleEdge_enumerate U.val U.property
  have humem (d : Fin (m + 1)) : u d ∈ U.val :=
    hu ▸ KGraph.mem_tupleEdge.mpr ⟨d, rfl⟩
  let K := commonLabels (regularCandidates χ j L ell) U.val
  have hL (l : R) (hl : l ∈ K) : l ∈ L :=
    (mem_filter.mp ((mem_filter.mp hl).2 (u 0) (humem 0))).1
  have hcore (l : R) (hl : l ∈ K) (d : Fin (m + 1)) :
      ell < rootMass χ j l (Sum.inl (u d)) :=
    (mem_filter.mp ((mem_filter.mp hl).2 (u d) (humem d))).2
  have hmiss (l : R) (hl : l ∈ K) : D l ⊆ ((P j).links U)ᶜ := by
    intro a ha
    apply mem_compl.mpr
    intro haU
    let p₀ : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
    have ht : KGraph.tupleEdge (CoreFacePalette.mixedTuple u a) ∈ ((P j).profileGraph p₀).edges := by
      rw [CoreFacePalette.tupleEdge_mixedTuple, hu]
      exact (P j).mixed_edge p₀ U haU
    exact hχ.root_sections_forbid_of_bounds hr hr3 hε hP hm herr hell.le hell
      (by norm_num : (0 : ℝ) < 3 / 4) hcross hbudget j l
      (CoreFacePalette.mixedTuple u a)
      (by simpa only [CoreFacePalette.mixedTuple_zero] using (hcore l hl 0).le)
      (by simpa only [CoreFacePalette.mixedTuple_one] using hhigh l (hL l hl) a ha)
      (fun d => by simpa only [CoreFacePalette.mixedTuple_succ_succ] using (hcore l hl d.succ).le)
      p₀ ht
  have hmissing : mass (uniformWeight (A j)) ((P j).links U)ᶜ ≤ r := by
    rw [mass_compl_eq_one_sub isProbabilityWeight_uniformWeight]
    have hmassing : mass (uniformWeight (A j)) ((P j).links U) =
        (((P j).links U).card : ℝ) / (Fintype.card (A j) : ℝ) := by
      simp only [mass, uniformWeight, sum_const, nsmul_eq_mul, mul_one_div]
    rw [hmassing]
    have hd := (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hlink
    linarith only [hd]
  apply card_le_one.mpr
  intro l hl l' hl'
  by_contra hne
  have hsub : D l ∪ D l' ⊆ ((P j).links U)ᶜ := union_subset (hmiss l hl) (hmiss l' hl')
  have hb := (mass_mono isProbabilityWeight_uniformWeight.1 hsub).trans hmissing
  have he : mass (uniformWeight (A j)) (D l ∪ D l') =
      mass (uniformWeight (A j)) (D l) + mass (uniformWeight (A j)) (D l') :=
    sum_union (hdisj l l' hne)
  rw [he] at hb
  linarith only [hb, hD l (hL l hl), hD l' (hL l' hl'), hr]

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {s T : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
  {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.not_all_core_root_sums_small (hχ : Admissible P F χ)
    (j : I) (a : κ) [Fintype (V a)] [DecidableEq (V a)]
    (f : KGraph.Embedding (F a) (P j).core)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (hT : Fintype.card (V a) ≤ T) {δ : ℝ} (hδ : (Fintype.card (V a) : ℝ) * δ < 1)
    (hsmall : ∀ v, (∑ l, rootMass χ j l (Sum.inl (f v))) ≤ δ) : False := by
  classical
  let e : V a ↪ Fin T := Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hT))
  let ω := piWeight (fun i : {i : I // i ≠ j} => ν i.val)
  let bad (v : V a) (z : ∀ i : {i : I // i ≠ j}, A i.val) : ℝ :=
    if χ (sectionPoint j (Sum.inl (f v)) z) ≠ none then 1 else 0
  let count (ξ : ∀ i : {i : I // i ≠ j}, Fin T → A i.val) : ℝ :=
    ∑ v, bad v (alignedPoint ξ (e v))
  have hbad (v : V a) :
      mean (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val))) (bad v) ≤ δ := by
    have he : mean (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val))) (bad v) =
        ∑ l, rootMass χ j l (Sum.inl (f v)) := by
      rw [sum_rootMass_eq_bad]
      have hfun : bad v = indicator (univ.filter fun z =>
          χ (sectionPoint j (Sum.inl (f v)) z) ≠ none) := by
        funext z
        simp only [bad, indicator, mem_filter, mem_univ, true_and]
      rw [hfun, mean_indicator]
    rw [he]
    exact hsmall v
  have havg : mean ω count < 1 := by
    have he : mean ω count = ∑ v, mean ω (fun ξ => bad v (alignedPoint ξ (e v))) := mean_sum _ _
    rw [he]
    have hpoint (v : V a) : mean ω (fun ξ => bad v (alignedPoint ξ (e v))) ≤ δ := by
      rw [mean_alignedPoint (fun i => hmarg i.val)]
      exact hbad v
    exact (sum_le_sum (fun v _ => hpoint v)).trans_lt (by
      simpa only [sum_const, card_univ, nsmul_eq_mul] using hδ)
  obtain ⟨ξ, hξ, hc⟩ := exists_pos_weight_of_mean_lt (isProbabilityWeight_pi (fun i => hν i.val)) havg
  have hnone (v : V a) : χ (sectionPoint j (Sum.inl (f v)) (alignedPoint ξ (e v))) = none := by
    by_contra hn
    have hs : bad v (alignedPoint ξ (e v)) ≤ count ξ := by
      change bad v (alignedPoint ξ (e v)) ≤ ∑ u, bad u (alignedPoint ξ (e u))
      exact single_le_sum (fun u _ => show 0 ≤ bad u (alignedPoint ξ (e u)) by
        dsimp only [bad]; split_ifs <;> norm_num) (mem_univ v)
    rw [show bad v (alignedPoint ξ (e v)) = 1 from ite_eq_left hn] at hs
    exact (not_lt_of_ge hs) hc
  have hrow (i : {i : I // i ≠ j}) : Function.Injective (ξ i) ∧
      (P i.val).aux.IsClique (KGraph.tupleEdge (ξ i)) :=
    ((P i.val).aux.mem_cliqueTuples _).mp (hsupp i.val (ξ i)
      ((prod_ne_zero_iff.mp (ne_of_gt hξ)) i (mem_univ i)))
  let t (v : V a) := sectionPoint j (Sum.inl (f v)) (alignedPoint ξ (e v))
  have ht : Function.Injective t := by
    intro v w hvw
    apply f.injective
    have he := congrArg (fun x : TypeSpace B A => x.val j) hvw
    simpa only [t, sectionPoint_self, Sum.inl.injEq] using he
  have hcoord (i : I) : ∃ p : FacePalette.Profile (C i),
      ∀ E ∈ (F a).edges, E.image (fun v => (t v).val i) ∈ ((P i).profileGraph p).edges := by
    by_cases hij : i = j
    · subst i
      let p : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
      refine ⟨p, ?_⟩
      intro E hE
      have he : (fun v => (t v).val j) = Sum.inl ∘ f := by funext v; exact sectionPoint_self _ _ _
      rw [he, ← image_image]
      exact ((P j).coreEmbedding p).map_edge _ (f.map_edge E hE)
    · let i' : {i : I // i ≠ j} := ⟨i, hij⟩
      obtain ⟨p, hp⟩ := (P i).aux.exists_completeTuple_of_clique (ξ i') (hrow i').1 (hrow i').2
      let g := KGraph.Embedding.intoCompleteTuple (F a) ((P i).aux.graphOfProfile p)
        (ξ i') (hrow i').1 hp e
      refine ⟨p, ?_⟩
      intro E hE
      have he : (fun v => (t v).val i) = Sum.inr ∘ g := by
        funext v
        exact sectionPoint_other _ _ _ i hij
      rw [he, ← image_image]
      exact ((P i).auxEmbedding p).map_edge _ (g.map_edge E hE)
  choose p hp using hcoord
  let g (i : I) : KGraph.Hom (F a) ((P i).profileGraph (p i)) :=
    ⟨fun v => (t v).val i, hp i⟩
  let emb := embeddingOfProjections (F a) P p t ht g (fun _ _ => rfl)
  obtain ⟨v, hv⟩ := hχ.data_free p a emb
  exact hv (hnone v)

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m T : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_core_partition_of_few_candidates (hχ : Admissible P F χ)
    {r ε s ell δ : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hs : 0 < s) (hell : 0 ≤ ell) (hcross : 36 * r ^ 2 < s * s)
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / s + 4 * ε ^ 2 / s < s ^ m)
    (j : I) (L : Finset R)
    {W : Type*} [DecidableEq W] (Q : KGraph (m + 2) W)
    (f : KGraph.Embedding Q (P j).core)
    (hfew : ∀ v, (L.filter (fun l => ell < rootMass χ j l (Sum.inl (f v)))).card ≤ 1)
    (hsum : ((Lᶜ).card : ℝ) * s + s + (Fintype.card R : ℝ) * ell ≤ δ)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (hT : ∀ a, Fintype.card (V a) ≤ T)
    (hδ : ∀ a, (Fintype.card (V a) : ℝ) * δ < 1) :
    Nonempty (KGraph.JoinPartition F Q R) := by
  classical
  let color (v : W) := thresholdRootLabel (fun l => rootMass χ j l (Sum.inl (f v))) s
  refine ⟨⟨color, ?_, ?_⟩⟩
  · intro l E hE hcolor
    let u := KGraph.enumerate E (Q.uniform E hE)
    have hu : KGraph.tupleEdge u = E := KGraph.tupleEdge_enumerate E (Q.uniform E hE)
    have hmass (d : Fin (m + 2)) : s ≤ rootMass χ j l (Sum.inl (f (u d))) := by
      have humem : u d ∈ E := hu ▸ KGraph.mem_tupleEdge.mpr ⟨d, rfl⟩
      exact (thresholdRootLabel_some (hcolor (u d) humem)).le
    let p₀ : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
    have hedge : KGraph.tupleEdge (fun d => Sum.inl (f (u d))) ∈ ((P j).profileGraph p₀).edges := by
      have he := ((P j).coreEmbedding p₀).map_edge _ (f.map_edge E hE)
      change (E.image f).image Sum.inl ∈ ((P j).profileGraph p₀).edges at he
      simpa only [← hu, KGraph.tupleEdge, image_image, Function.comp_def] using he
    exact hχ.root_sections_forbid_of_bounds hr hr3 hε hP hm herr hs.le hs hs
      hcross hbudget j l (fun d => Sum.inl (f (u d))) (hmass 0) (hmass 1)
      (fun d => hmass d.succ.succ) p₀ hedge
  · intro a g
    by_contra! hn
    apply hχ.not_all_core_root_sums_small j a (f.comp g) hν hsupp hmarg (hT a) (hδ a)
    intro v
    apply (sum_le_of_one_large_regular_label
      (fun l => rootMass χ j l (Sum.inl (f (g v)))) L hs.le hell ?_ (hfew (g v))).trans hsum
    intro l
    exact thresholdRootLabel_none (hn v) l

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {W : Type*} [Fintype W] [DecidableEq W] {B₀ : Type*} [DecidableEq B₀]
  {k M : ℕ} {Q : KGraph k W} {G : KGraph k B₀}

def coreCloneMap (f : KGraph.Embedding (Q.blowup M) G) (v : W) : Fin M ↪ B₀ where
  toFun c := f (v, c)
  inj' := by
    intro c d h
    exact congrArg Prod.snd (f.injective h)

def selectedCoreEmbedding (f : KGraph.Embedding (Q.blowup M) G) (c : W → Fin M) :
    KGraph.Embedding Q G where
  toFun v := f (v, c v)
  injective := by
    intro v w h
    exact congrArg Prod.fst (f.injective h)
  map_edge := by
    intro E hE
    have hc : Function.Injective (fun v : W => (v, c v)) := by
      intro v w h
      exact congrArg Prod.fst h
    have hedge : E.image (fun v => (v, c v)) ∈ (Q.blowup M).edges := by
      apply KGraph.mem_blowup.mpr
      constructor
      · rw [card_image_of_injective _ hc]
        exact Q.uniform E hE
      · simpa only [image_image, Function.comp_def, image_id'] using hE
    simpa only [image_image, Function.comp_def] using f.map_edge _ hedge

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_selected_core_with_few_candidates (hχ : Admissible P F χ)
    {r ε ell : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hell : 0 < ell) (hcross : 36 * r ^ 2 < ell * (3 / 4))
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / ell + 4 * ε ^ 2 / (3 / 4) < ell ^ m)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (hs : 2 ≤ m + 1) (hc : 1 ≤ (Fintype.card R).choose 2)
    (Q : KGraph (m + 2) W)
    (core : KGraph.Embedding
      (Q.blowup (LinearChromatic.witnessOrder (m + 1) ((Fintype.card R).choose 2))) (P j).core)
    (hlinks : ∀ v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).edges),
      (1 - r) * Fintype.card (A j) ≤ ((P j).links
        (Face.map (coreCloneMap core v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).uniform E hE⟩)).card) :
    ∃ f : KGraph.Embedding Q (P j).core,
      ∀ v, (regularCandidates χ j L ell (f v)).card ≤ 1 := by
  classical
  have hselect (v : W) : ∃ c, (regularCandidates χ j L ell (core (v, c))).card ≤ 1 := by
    apply exists_one_label_linearChromatic (m + 1) hs hc
      (fun c => regularCandidates χ j L ell (core (v, c)))
    intro E hE
    let U : Face (m + 1) (B j) := Face.map (coreCloneMap core v) ⟨E,
      (LinearChromatic.effectiveGraph (m + 1) ((Fintype.card R).choose 2) hs hc).uniform E hE⟩
    have hbound := hχ.common_candidate_labels_card_le_one hr hr3 hε hP hm herr
      hell hcross hbudget j L D hD hhigh hdisj U (hlinks v E hE)
    have he : commonLabels (fun c => regularCandidates χ j L ell (core (v, c))) E =
        commonLabels (regularCandidates χ j L ell) U.val := by
      ext l
      simp only [commonLabels, mem_filter, mem_univ, true_and, U, Face.map_val,
        mem_map, forall_exists_index, and_imp]
      constructor
      · intro h b c hc hcb
        subst b
        exact h c hc
      · intro h c hc
        exact h _ c hc rfl
    rw [he]
    exact hbound
  choose c hc using hselect
  exact ⟨selectedCoreEmbedding core c, hc⟩

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m T h : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
  {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

theorem Admissible.exists_core_partition_of_regular_coordinate (hχ : Admissible P F χ)
    (q : ℕ) (hqcard : Fintype.card R = q)
    {r ε B₁ : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hmixed : (m : ℝ) * ε + 4 * ε ^ 2 / (128 * r ^ 2) +
      4 * ε ^ 2 / (3 / 4) < (128 * r ^ 2) ^ m)
    (hroot : (m : ℝ) * ε + 4 * ε ^ 2 / (8 * r) + 4 * ε ^ 2 / (8 * r) < (8 * r) ^ m)
    (hqr : (q : ℝ) * r < 1)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (hexc : ((Lᶜ).card : ℝ) * r < B₁)
    (hs : 2 ≤ m + 1) (hc : 1 ≤ q.choose 2)
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i d x, (∑ t, if t d = x then ν i t else 0) = uniformWeight (A i) x)
    (horder : ∀ a, Fintype.card (V a) ≤ h) (hT : h ≤ T)
    (hsmall : (h : ℝ) * (8 * B₁ + 136 * r) < 1)
    {W : Type*} [Fintype W] [DecidableEq W] (Q : KGraph (m + 2) W)
    (core : KGraph.Embedding
      (Q.blowup (LinearChromatic.witnessOrder (m + 1) (q.choose 2))) (P j).core)
    (hlinks : ∀ v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 1) (q.choose 2) hs hc).edges),
      (1 - r) * Fintype.card (A j) ≤ ((P j).links
        (Face.map (coreCloneMap core v) ⟨E,
          (LinearChromatic.effectiveGraph (m + 1) (q.choose 2) hs hc).uniform E hE⟩)).card) :
    Nonempty (KGraph.JoinPartition F Q R) := by
  subst q
  have hsq : 0 < r ^ 2 := sq_pos_of_pos hr
  obtain ⟨f, hfew⟩ := hχ.exists_selected_core_with_few_candidates hr hr3 hε hP hm herr
    (by positivity : 0 < 128 * r ^ 2) (by nlinarith only [hsq]) hmixed
    j L D hD hhigh hdisj hs hc Q core hlinks
  have hBpos : 0 < B₁ := (show 0 ≤ ((Lᶜ).card : ℝ) * r by positivity).trans_lt hexc
  have hsum : ((Lᶜ).card : ℝ) * (8 * r) + 8 * r +
      (Fintype.card R : ℝ) * (128 * r ^ 2) ≤ 8 * B₁ + 136 * r := by
    have hmul := mul_le_mul_of_nonneg_right hqr.le hr.le
    have hex := mul_lt_mul_of_pos_left hexc (by norm_num : (0 : ℝ) < 8)
    nlinarith only [hmul, hex]
  apply hχ.exists_core_partition_of_few_candidates hr hr3 hε hP hm herr
    (by positivity : 0 < 8 * r) (by positivity : 0 ≤ 128 * r ^ 2)
    (by nlinarith only [hsq]) hroot j L Q f hfew hsum hν hsupp hmarg
    (fun a => (horder a).trans hT)
  intro a
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (horder a))
    (show 0 ≤ 8 * B₁ + 136 * r by positivity)
  exact hh.trans_lt hsmall

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

theorem exists_sampling_tolerance (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ e : ℝ, 0 < e ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ e →
      (m : ℝ) * ε + 4 * ε ^ 2 / (128 * r ^ 2) + 4 * ε ^ 2 / (3 / 4) <
        (128 * r ^ 2) ^ m ∧
      (m : ℝ) * ε + 4 * ε ^ 2 / (8 * r) + 4 * ε ^ 2 / (8 * r) < (8 * r) ^ m := by
  let a : ℝ := m + 4 / (128 * r ^ 2) + 4 / (3 / 4)
  let b : ℝ := m + 8 / (8 * r)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : 0 < b := by dsimp only [b]; positivity
  let e := min 1 (min ((128 * r ^ 2) ^ m / (2 * a)) ((8 * r) ^ m / (2 * b)))
  have he : 0 < e := by dsimp only [e]; positivity
  refine ⟨e, he, ?_⟩
  intro ε hε hεe
  have hbds : ε ≤ 1 ∧ ε ≤ (128 * r ^ 2) ^ m / (2 * a) ∧ ε ≤ (8 * r) ^ m / (2 * b) := by
    simpa only [e, le_min_iff] using hεe
  obtain ⟨hε1, hεa, hεb⟩ := hbds
  have hsq : ε ^ 2 ≤ ε := by nlinarith only [hε, hε1]
  have hella : 0 < 128 * r ^ 2 := by positivity
  have hs : 0 < 8 * r := by positivity
  have hfirst := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) hella.le
  have hsecond := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hthird := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)) hs.le
  have hlinA := (le_div_iff₀ (show 0 < 2 * a by positivity)).mp hεa
  have hlinB := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp hεb
  have hposA : 0 < (128 * r ^ 2) ^ m := pow_pos hella m
  have hposB : 0 < (8 * r) ^ m := pow_pos hs m
  have heA : a * ε = (m : ℝ) * ε + 4 * ε / (128 * r ^ 2) + 4 * ε / (3 / 4) := by dsimp only [a]; ring
  have heB : b * ε = (m : ℝ) * ε + 4 * ε / (8 * r) + 4 * ε / (8 * r) := by dsimp only [b]; ring
  constructor
  · nlinarith only [hfirst, hsecond, hlinA, hposA, heA]
  · nlinarith only [hthird, hlinB, hposB, heB]

end SingletonTransfer.SingleCoreAxis

namespace SingletonTransfer.SingleCoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z y

theorem exists_higher_face_product_selector_order (m q h T : ℕ)
    {r ξ η : ℝ} (hr : 0 < r) (hradius : r < KGraph.productClosureRadius (1 / 2))
    (hξ : 0 < ξ) (hcap : (q : ℝ) * (r + r ^ 2 / 100) < 1)
    (hcover : 2 * η + (q : ℝ) * ξ < 1 / 4) (hsec : 4 * ξ < 3 * r / 50)
    (hT : h ≤ T) (hTpos : 0 < T) (hdata : ((h : ℝ) - 1) / T ≤ η)
    (hsmall : (h : ℝ) * (8 * (104 * η + 2 * (q : ℝ) * ξ) + 136 * r) < 1)
    (hc : 1 ≤ q.choose 2) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X : Type u) [Fintype X] [DecidableEq X],
      N ≤ Fintype.card X → ∀ (t : ℕ) [Nonempty (Fin t)] [Nontrivial (Fin t)]
      (B : Fin t → Type v) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
      (C : ∀ i : Fin t, ProperFace (m + 3) X → Type w) [∀ i J, Nonempty (C i J)]
      (P : ∀ i, CoreFacePalette (m + 2) (B i) X (C i))
      (κ : Type z) (V : κ → Type y) [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
      (F : ∀ a, KGraph (m + 3) (V a)) (_a₀ : κ)
      (W : Fin t → Type*) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
      (Q : ∀ i, KGraph (m + 3) (W i))
      (core : ∀ i, KGraph.Embedding
        ((Q i).blowup (LinearChromatic.witnessOrder (m + 2) (q.choose 2))) (P i).core),
      (∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card X)) →
      (∀ i, (P i).aux.UniformCliqueMarginals T) →
      (∀ a, Fintype.card (V a) ≤ h) →
      (∀ i v E (hE : E ∈
          (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc).edges),
        (1 - r) * Fintype.card X ≤ ((P i).links
          (Face.map (coreCloneMap (core i) v) ⟨E,
            (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega) hc).uniform E hE⟩)).card) →
      ∀ χ : TypeSpace B (fun _ => X) → Option (Fin q), Admissible P F χ →
        ∃ j, Nonempty (KGraph.JoinPartition F (Q j) (Fin q)) := by
  obtain ⟨N₁, hN₁, hconcentrate⟩ :=
    KGraph.exists_product_root_concentration_order m q hr hradius hξ hcap hcover hsec
  obtain ⟨e, he, hbudget⟩ := exists_sampling_tolerance (m + 1) hr
  obtain ⟨N₂, hN₂, hN₂large, hsample⟩ := exists_uniform_sampling_order (m + 1) he
  refine ⟨max N₁ N₂, hN₁.trans_le (le_max_left _ _), ?_⟩
  intro X instFin instDec hn t instNonempty instNontrivial B instBFin instBDec C instC P
    κ V instVFin instVDec F a₀ W instWFin instWDec Q core hP hclique horder hlinks χ hχ
  have hn₁ : N₁ ≤ Fintype.card X := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ Fintype.card X := (le_max_right _ _).trans hn
  let instX : Nonempty X := Fintype.card_pos_iff.mp (hN₂.trans_le hn₂)
  have hnlarge : 4 * (m + 1) ≤ Fintype.card X := hN₂large.trans hn₂
  have hm : m + 1 < Fintype.card X := by omega
  let ε : ℝ := 2 * ((m + 1 : ℕ) : ℝ) / Fintype.card X
  have hε := hsample (Fintype.card X) hn₂
  obtain ⟨hmixed, hroot⟩ := hbudget ε hε.1 hε.2
  have herr (d : ℕ) (hd : d ≤ m + 1) : error (Fin d) X ≤ ε := by
    have hn' : Fintype.card (Fin d) < Fintype.card X := by rw [Fintype.card_fin]; omega
    have hl' : 2 * Fintype.card (Fin d) ≤ Fintype.card X := by rw [Fintype.card_fin]; omega
    apply (error_le_two_card_div hn' hl').trans
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by norm_num : (0 : ℝ) ≤ 2))
      (Nat.cast_nonneg _)
  choose ν hν hsupp hmarg using hclique
  have hmass : mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data (auxColor χ)) ≤ η := by
    have hh := hχ.aux_data_mass_mul_le a₀ hν hsupp hmarg
    have horder' : (Fintype.card (V a₀) : ℝ) ≤ h := Nat.cast_le.mpr (horder a₀)
    have hm' : mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data (auxColor χ)) ≤
        ((h : ℝ) - 1) / T :=
      (le_div_iff₀ (Nat.cast_pos.mpr hTpos)).mpr (by linarith only [hh, horder'])
    exact hm'.trans hdata
  obtain ⟨j, L, hexc, hlarge, hdisj⟩ := hconcentrate X t hn₁ (fun i => (P i).aux.support)
    (auxColor χ) hP hχ.aux_root_independent hmass
  have hr3 : r ≤ 1 / 3 := by
    have hr12 : r < 1 / 12 := (lt_min_iff.mp hradius).1
    linarith only [hr12]
  have hqr : (q : ℝ) * r < 1 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (Nat.cast_nonneg q)).trans_lt hcap
  have hhigh : ∀ l ∈ L, ∀ a ∈ RootPartition.largeSection (auxColor χ) (uniformWeight X) j l,
      3 / 4 ≤ rootMass χ j l (Sum.inr a) := by
    intro l _ a ha
    rw [rootMass_aux]
    exact (mem_filter.mp ha).2
  have hselect := hχ.exists_core_partition_of_regular_coordinate q (Fintype.card_fin q) hr hr3 hε.1 hP
    (fun _ => hm) (fun d hd _ => herr d hd) hmixed hroot
    hqr j L
    (RootPartition.largeSection (auxColor χ) (uniformWeight X) j) hlarge hhigh hdisj hexc
    (by omega) hc hν hsupp hmarg horder hT hsmall
    (Q j)
  exact ⟨j, hselect (core j) (hlinks j)⟩

end SingletonTransfer.SingleCoreAxis
