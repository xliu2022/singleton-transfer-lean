module

public import SingletonTransfer.Palette.Weight
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# The actual root extension of a finite palette

Data colors and roots are different summands.  Only a repeated root is forbidden
in a mixed tuple; repeated data colors are retained.  The ordinary hypergraph
version is obtained separately by keeping the injective tuples.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v
variable {k q : ℕ} {V : Type u} {W : Type v}

/-- A tuple uses at least one distinguished root. -/
def HasRoot (t : Fin k → V ⊕ Fin q) : Prop := ∃ i r, t i = Sum.inr r

/-- Each distinguished root occurs in at most one coordinate. -/
def DistinctRoots (t : Fin k → V ⊕ Fin q) : Prop :=
  ∀ i j r, t i = Sum.inr r → t j = Sum.inr r → i = j

theorem not_hasRoot_inl (t : Fin k → V) :
    ¬ HasRoot (Sum.inl ∘ t : Fin k → V ⊕ Fin q) := by
  rintro ⟨i, r, h⟩
  cases h

theorem distinctRoots_inl (t : Fin k → V) :
    DistinctRoots (Sum.inl ∘ t : Fin k → V ⊕ Fin q) := by
  intro i j r hi
  cases hi

theorem HasRoot.map {t : Fin k → V ⊕ Fin q} (ht : HasRoot t) (f : V → W) :
    HasRoot (Sum.map f id ∘ t) := by
  obtain ⟨i, r, hi⟩ := ht
  exact ⟨i, r, by simp [hi]⟩

theorem DistinctRoots.map {t : Fin k → V ⊕ Fin q}
    (ht : DistinctRoots t) (f : V → W) :
    DistinctRoots (Sum.map f id ∘ t) := by
  intro i j r hi hj
  apply ht i j r
  · cases h : t i <;> simp_all
  · cases h : t j <;> simp_all

theorem hasRoot_map_iff (t : Fin k → V ⊕ Fin q) (f : V → W) :
    HasRoot (Sum.map f id ∘ t) ↔ HasRoot t := by
  constructor
  · rintro ⟨i, r, hi⟩
    refine ⟨i, r, ?_⟩
    cases h : t i <;> simp_all
  · exact fun ht => ht.map f

theorem distinctRoots_map_iff (t : Fin k → V ⊕ Fin q) (f : V → W) :
    DistinctRoots (Sum.map f id ∘ t) ↔ DistinctRoots t := by
  constructor
  · intro ht i j r hi hj
    exact ht i j r (by simp [hi]) (by simp [hj])
  · exact fun ht => ht.map f

section Finite
variable [Fintype V] [Fintype W]

/-- All root-containing tuples in which no root is repeated. -/
noncomputable def mixedRoots (k q : ℕ) (V : Type u) [Fintype V] :
    Palette k (V ⊕ Fin q) := by
  classical
  exact ⟨Finset.univ.filter (fun t => HasRoot t ∧ DistinctRoots t)⟩

@[simp] theorem mem_mixedRoots {t : Fin k → V ⊕ Fin q} :
    t ∈ (mixedRoots k q V).tuples ↔ HasRoot t ∧ DistinctRoots t := by
  classical
  simp [mixedRoots]

/-- Adjoin exactly `q` roots, retaining the original data relation. -/
noncomputable def rootExtension (P : Palette k V) (q : ℕ) : Palette k (V ⊕ Fin q) := by
  classical
  exact ⟨(P.image Sum.inl).tuples ∪ (mixedRoots k q V).tuples⟩

@[simp] theorem mem_rootExtension {P : Palette k V} {t : Fin k → V ⊕ Fin q} :
    t ∈ (P.rootExtension q).tuples ↔
      (∃ s ∈ P.tuples, Sum.inl ∘ s = t) ∨ (HasRoot t ∧ DistinctRoots t) := by
  classical
  simp [rootExtension]

theorem data_mixed_disjoint [DecidableEq V] (P : Palette k V) :
    Disjoint (P.image (Sum.inl : V → V ⊕ Fin q)).tuples (mixedRoots k q V).tuples := by
  classical
  apply Finset.disjoint_left.mpr
  intro t ht hm
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  exact not_hasRoot_inl s (mem_mixedRoots.mp hm).1

/-- Inclusion of the data palette, including any unused data colors. -/
noncomputable def dataHom (P : Palette k V) (q : ℕ) : Hom P (P.rootExtension q) where
  toFun := Sum.inl
  map_tuple := fun t ht => mem_rootExtension.mpr (Or.inl ⟨t, ht, rfl⟩)

@[simp] theorem inl_mem_rootExtension_iff (P : Palette k V) (t : Fin k → V) :
    (Sum.inl ∘ t) ∈ (P.rootExtension q).tuples ↔ t ∈ P.tuples := by
  classical
  rw [mem_rootExtension]
  constructor
  · rintro (⟨s, hs, he⟩ | hm)
    · have : s = t := funext fun i => Sum.inl.inj (congrFun he i)
      simpa [this] using hs
    · exact (not_hasRoot_inl t hm.1).elim
  · intro ht
    exact Or.inl ⟨t, ht, rfl⟩

theorem rootExtension_distinctRoots (P : Palette k V)
    {t : Fin k → V ⊕ Fin q} (ht : t ∈ (P.rootExtension q).tuples) : DistinctRoots t := by
  rcases mem_rootExtension.mp ht with ⟨s, hs, rfl⟩ | hm
  · exact distinctRoots_inl s
  · exact hm.2

/-- A data homomorphism extends while keeping every root fixed. -/
noncomputable def Hom.rootExtension {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (q : ℕ) : Hom (P.rootExtension q) (Q.rootExtension q) where
  toFun := Sum.map f id
  map_tuple := by
    intro t ht
    rcases mem_rootExtension.mp ht with ⟨s, hs, rfl⟩ | hm
    · exact mem_rootExtension.mpr (Or.inl ⟨f ∘ s, f.map_tuple s hs, rfl⟩)
    · exact mem_rootExtension.mpr (Or.inr ⟨hm.1.map f, hm.2.map f⟩)

theorem Symmetric.rootExtension {P : Palette k V} (hP : P.Symmetric) :
    (P.rootExtension q).Symmetric := by
  intro σ t ht
  rcases mem_rootExtension.mp ht with ⟨s, hs, rfl⟩ | hm
  · exact mem_rootExtension.mpr (Or.inl ⟨s ∘ σ, hP σ s hs, rfl⟩)
  · apply mem_rootExtension.mpr
    right
    constructor
    · obtain ⟨i, r, hi⟩ := hm.1
      exact ⟨σ.symm i, r, by simpa using hi⟩
    · intro i j r hi hj
      exact σ.injective (hm.2 (σ i) (σ j) r hi hj)

/-- The ordinary version keeps precisely the injective tuples. -/
noncomputable def simpleRootExtension (P : Palette k V) (q : ℕ) :
    Palette k (V ⊕ Fin q) := by
  classical
  exact ⟨(P.rootExtension q).tuples.filter Function.Injective⟩

@[simp] theorem mem_simpleRootExtension {P : Palette k V} {t : Fin k → V ⊕ Fin q} :
    t ∈ (P.simpleRootExtension q).tuples ↔
      t ∈ (P.rootExtension q).tuples ∧ Function.Injective t := by
  classical
  simp [simpleRootExtension]

theorem rainbow_simpleRootExtension (P : Palette k V) :
    (P.simpleRootExtension q).Rainbow := fun _ ht => (mem_simpleRootExtension.mp ht).2

theorem Symmetric.simpleRootExtension {P : Palette k V} (hP : P.Symmetric) :
    (P.simpleRootExtension q).Symmetric := by
  intro σ t ht
  obtain ⟨ht, hi⟩ := mem_simpleRootExtension.mp ht
  exact mem_simpleRootExtension.mpr ⟨hP.rootExtension σ t ht, hi.comp σ.injective⟩

theorem Rainbow.data_simpleRootExtension_iff {P : Palette k V} (hP : P.Rainbow)
    (t : Fin k → V) :
    (Sum.inl ∘ t) ∈ (P.simpleRootExtension q).tuples ↔ t ∈ P.tuples := by
  rw [mem_simpleRootExtension, inl_mem_rootExtension_iff]
  exact ⟨And.left, fun ht => ⟨ht, Sum.inl_injective.comp (hP t ht)⟩⟩

omit [Fintype V] in
theorem weightedValue_inl [DecidableEq V] (P : Palette k V) (w : V ⊕ Fin q → ℝ) :
    weightedValue (P.image Sum.inl) w = weightedValue P (w ∘ Sum.inl) := by
  classical
  unfold weightedValue image
  rw [Finset.sum_image]
  · rfl
  · intro a ha b hb hab
    exact funext fun i => Sum.inl.inj (congrFun hab i)

/-- Exact separation of the data and mixed contributions. -/
theorem weightedValue_rootExtension (P : Palette k V) (w : V ⊕ Fin q → ℝ) :
    weightedValue (P.rootExtension q) w =
      weightedValue P (w ∘ Sum.inl) + weightedValue (mixedRoots k q V) w := by
  classical
  change (∑ t ∈ (P.image (Sum.inl : V → V ⊕ Fin q)).tuples ∪
    (mixedRoots k q V).tuples, ∏ i, w (t i)) = _
  rw [Finset.sum_union (data_mixed_disjoint P)]
  exact congrArg (fun x => x + ∑ t ∈ (mixedRoots k q V).tuples, ∏ i, w (t i))
    (weightedValue_inl P w)

/-- Collapse only the data colors.  The `q` roots remain individually labeled. -/
def rootCollapse : V ⊕ Fin q → Unit ⊕ Fin q := Sum.map (fun _ => ()) id

theorem pushWeight_rootCollapse (w : V ⊕ Fin q → ℝ) :
    pushWeight rootCollapse w =
      Sum.elim (fun _ => ∑ v, w (Sum.inl v)) (w ∘ Sum.inr) := by
  classical
  funext x
  cases x with
  | inl x =>
    cases x
    simp only [pushWeight, Finset.sum_filter]
    rw [Fintype.sum_sum_type]
    simp [rootCollapse]
  | inr r =>
    simp only [pushWeight, Finset.sum_filter]
    rw [Fintype.sum_sum_type]
    simp [rootCollapse, Function.comp_def]

/-- The mixed polynomial depends on the data weights only through their sum. -/
theorem weightedValue_mixedRoots_collapse (w : V ⊕ Fin q → ℝ) :
    weightedValue (mixedRoots k q V) w =
      weightedValue (mixedRoots k q Unit)
        (Sum.elim (fun _ => ∑ v, w (Sum.inl v)) (w ∘ Sum.inr)) := by
  classical
  rw [← pushWeight_rootCollapse, weightedValue_pushWeight]
  simp only [weightedValue, mixedRoots, Finset.sum_filter, Finset.mem_filter,
    Finset.mem_univ, true_and]
  apply Finset.sum_congr rfl
  intro t _
  simp only [rootCollapse, hasRoot_map_iff, distinctRoots_map_iff]

/-- Probability of avoiding a repeated root, for data mass `d` and root weights
`b`.  This is a concrete finite tuple sum, without an extremal assumption. -/
noncomputable def rootPolynomial (q k : ℕ) (d : ℝ) (b : Fin q → ℝ) : ℝ :=
  weightedValue ((complete k Unit).rootExtension q) (Sum.elim (fun _ => d) b)

theorem rootPolynomial_eq (d : ℝ) (b : Fin q → ℝ) :
    rootPolynomial q k d b = d ^ k +
      weightedValue (mixedRoots k q Unit) (Sum.elim (fun _ => d) b) := by
  classical
  rw [rootPolynomial, weightedValue_rootExtension, weightedValue_complete]
  simp

/-- Exact root-extension formula before balancing the root weights. -/
theorem weightedValue_rootExtension_eq (P : Palette k V) (w : V ⊕ Fin q → ℝ) :
    weightedValue (P.rootExtension q) w =
      rootPolynomial q k (∑ v, w (Sum.inl v)) (w ∘ Sum.inr) -
        (∑ v, w (Sum.inl v)) ^ k + weightedValue P (w ∘ Sum.inl) := by
  rw [weightedValue_rootExtension, weightedValue_mixedRoots_collapse, rootPolynomial_eq]
  ring

end Finite
end SingletonTransfer.Palette
