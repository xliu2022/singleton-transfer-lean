module

public import SingletonTransfer.Structure.ExchangeableArrayInternalization
public import SingletonTransfer.Structure.ExchangeableArrayEmbedding
public import SingletonTransfer.Structure.ConditionalDistributionSymmetry

/-!
# Anchored observations and a common top-color kernel

Each embedding of `Fin (k + 1)` into the main natural-number vertices reads
one pure main top face and all its internalized proper-face colors. The
observation space is independent of the embedding. Finite partial bijections
extend to actual permutations of the main vertices while all auxiliary
vertices remain fixed. Exchangeability therefore gives exactly the same
joint law at every anchor, and hence exactly the same conditional kernel.

Permuting the finite anchor only reindexes its lower observation and leaves
its top color unchanged. This proves actual almost-everywhere symmetry of
the common kernel, without a conditional-independence assumption.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ProbabilityTheory Function

variable {k : ℕ} {A C : Type*}

/-- The pure main top face on the image of an actual finite embedding. -/
def anchorFace (f : Fin (k + 1) ↪ ℕ) : Face (k + 1) (ℕ ⊕ A) :=
  ⟨(Finset.univ.map f).disjSum ∅, by simp⟩

@[simp] theorem anchorFace_toLeft (f : Fin (k + 1) ↪ ℕ) :
    (anchorFace (A := A) f).val.toLeft = Finset.univ.map f := Finset.toLeft_disjSum

@[simp] theorem anchorFace_toRight (f : Fin (k + 1) ↪ ℕ) :
    (anchorFace (A := A) f).val.toRight = ∅ := Finset.toRight_disjSum

@[simp] theorem anchorFace_card (f : Fin (k + 1) ↪ ℕ) :
    (anchorFace (A := A) f).val.card = k + 1 := by simp [anchorFace]

theorem anchorFace_isMainTopFace (f : Fin (k + 1) ↪ ℕ) :
    IsMainTopFace (anchorFace (A := A) f) :=
  ⟨anchorFace_toRight f, anchorFace_card f⟩

/-- The common observation type contains the actual internalized lower colors. -/
def anchorObservation (c0 : C) (f : Fin (k + 1) ↪ ℕ)
    (x : Array (k + 1) (ℕ ⊕ A) C) : Array k (Fin (k + 1)) (Finset A → C) :=
  relabel f (internalize c0 x)

/-- The actual source color on the pure main top face. -/
def anchorColor (f : Fin (k + 1) ↪ ℕ) (x : Array (k + 1) (ℕ ⊕ A) C) : C :=
  x (anchorFace f)

def anchorJoint (c0 : C) (f : Fin (k + 1) ↪ ℕ)
    (x : Array (k + 1) (ℕ ⊕ A) C) : Array k (Fin (k + 1)) (Finset A → C) × C :=
  (anchorObservation c0 f x, anchorColor f x)

theorem measurable_anchorObservation [MeasurableSpace C] (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) : Measurable (anchorObservation (A := A) c0 f) :=
  (measurable_relabel f).comp (measurable_internalize c0)

theorem measurable_anchorColor [MeasurableSpace C] (f : Fin (k + 1) ↪ ℕ) :
    Measurable (anchorColor (A := A) (C := C) f) := measurable_pi_apply (anchorFace f)

theorem measurable_anchorJoint [MeasurableSpace C] (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) : Measurable (anchorJoint (A := A) c0 f) :=
  (measurable_anchorObservation c0 f).prodMk (measurable_anchorColor f)

/-- Any two actual anchors are related by a permutation of the main vertices. -/
theorem exists_mainPerm_anchor_eq (f g : Fin (k + 1) ↪ ℕ) :
    ∃ p : Equiv.Perm ℕ, f.trans p.toEmbedding = g := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_extending_pair f g f.injective g.injective
  refine ⟨p, ?_⟩
  ext i
  exact hp i

theorem anchorFace_map_main [DecidableEq A] (p : Equiv.Perm ℕ)
    (f : Fin (k + 1) ↪ ℕ) :
    mapFace (Equiv.sumCongr p (Equiv.refl A)).toEmbedding (anchorFace f) =
      anchorFace (f.trans p.toEmbedding) := by
  apply Subtype.ext
  ext v
  rcases v with n | a <;>
    simp [mapFace_val, anchorFace, Finset.mem_image, Finset.mem_map]

theorem anchorObservation_relabel_main [DecidableEq A] (c0 : C)
    (p : Equiv.Perm ℕ) (f : Fin (k + 1) ↪ ℕ)
    (x : Array (k + 1) (ℕ ⊕ A) C) :
    anchorObservation c0 f (relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding x) =
      anchorObservation c0 (f.trans p.toEmbedding) x := by
  unfold anchorObservation
  rw [internalize_relabel, ← relabel_comp]

theorem anchorColor_relabel_main [DecidableEq A]
    (p : Equiv.Perm ℕ) (f : Fin (k + 1) ↪ ℕ)
    (x : Array (k + 1) (ℕ ⊕ A) C) :
    anchorColor f (relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding x) =
      anchorColor (f.trans p.toEmbedding) x := by
  unfold anchorColor
  rw [relabel_apply, anchorFace_map_main]

theorem anchorJoint_relabel_main [DecidableEq A] (c0 : C)
    (p : Equiv.Perm ℕ) (f : Fin (k + 1) ↪ ℕ)
    (x : Array (k + 1) (ℕ ⊕ A) C) :
    anchorJoint c0 f (relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding x) =
      anchorJoint c0 (f.trans p.toEmbedding) x := by
  simp only [anchorJoint, anchorObservation_relabel_main, anchorColor_relabel_main]

/-- Permuting an anchor's finite labels does not change its actual top face. -/
theorem anchorFace_precomp (f : Fin (k + 1) ↪ ℕ) (τ : Equiv.Perm (Fin (k + 1))) :
    anchorFace (A := A) (τ.toEmbedding.trans f) = anchorFace f := by
  apply Subtype.ext
  simp only [anchorFace, ← Finset.map_map, Finset.map_univ_equiv]

theorem anchorObservation_precomp (c0 : C) (f : Fin (k + 1) ↪ ℕ)
    (τ : Equiv.Perm (Fin (k + 1))) (x : Array (k + 1) (ℕ ⊕ A) C) :
    anchorObservation c0 (τ.toEmbedding.trans f) x =
      relabel τ.toEmbedding (anchorObservation c0 f x) :=
  relabel_comp τ.toEmbedding f (internalize c0 x)

theorem anchorColor_precomp (f : Fin (k + 1) ↪ ℕ)
    (τ : Equiv.Perm (Fin (k + 1))) (x : Array (k + 1) (ℕ ⊕ A) C) :
    anchorColor (τ.toEmbedding.trans f) x = anchorColor f x := by
  simp only [anchorColor, anchorFace_precomp]

section Laws

variable [DecidableEq A] [MeasurableSpace C]
  {μ : Measure (Array (k + 1) (ℕ ⊕ A) C)}

/-- Exchangeability identifies the entire actual observation/color joint laws. -/
theorem anchorJointLaw_eq (hμ : IsExchangeable μ) (c0 : C)
    (f g : Fin (k + 1) ↪ ℕ) :
    μ.map (anchorJoint c0 f) = μ.map (anchorJoint c0 g) := by
  obtain ⟨p, hp⟩ := exists_mainPerm_anchor_eq f g
  calc
    μ.map (anchorJoint c0 f) =
        (μ.map (relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding)).map
          (anchorJoint c0 f) := by rw [hμ (Equiv.sumCongr p (Equiv.refl A))]
    _ = μ.map (anchorJoint c0 f ∘
        relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding) :=
      Measure.map_map (measurable_anchorJoint c0 f)
        (measurable_relabel (Equiv.sumCongr p (Equiv.refl A)).toEmbedding)
    _ = μ.map (anchorJoint c0 g) := by
      congr 1
      funext x
      rw [Function.comp_apply, anchorJoint_relabel_main, hp]

theorem anchorObservationLaw_eq (hμ : IsExchangeable μ) (c0 : C)
    (f g : Fin (k + 1) ↪ ℕ) :
    μ.map (anchorObservation c0 f) = μ.map (anchorObservation c0 g) := by
  have h := congrArg (fun ν => ν.map Prod.fst) (anchorJointLaw_eq hμ c0 f g)
  rw [Measure.map_map measurable_fst (measurable_anchorJoint c0 f),
    Measure.map_map measurable_fst (measurable_anchorJoint c0 g)] at h
  exact h

end Laws

/-- A fixed concrete embedding chooses the common kernel's representative. -/
def canonicalAnchor (k : ℕ) : Fin (k + 1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩

section Kernels

variable [DecidableEq A] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  (μ : Measure (Array (k + 1) (ℕ ⊕ A) C)) [IsFiniteMeasure μ]

/-- The genuine conditional top-color distribution on the fixed observation space. -/
def anchorKernel (c0 : C) (f : Fin (k + 1) ↪ ℕ) :
    Kernel (Array k (Fin (k + 1)) (Finset A → C)) C :=
  condDistrib (anchorColor f) (anchorObservation c0 f) μ

instance anchorKernel_markov (c0 : C) (f : Fin (k + 1) ↪ ℕ) :
    IsMarkovKernel (anchorKernel μ c0 f) := by unfold anchorKernel; infer_instance

/-- Exact joint-law equality makes the chosen conditional kernels strictly equal. -/
theorem anchorKernel_eq (hμ : IsExchangeable μ) (c0 : C)
    (f g : Fin (k + 1) ↪ ℕ) : anchorKernel μ c0 f = anchorKernel μ c0 g := by
  simp only [anchorKernel, condDistrib]
  congr 1
  exact anchorJointLaw_eq hμ c0 f g

def canonicalAnchorKernel (c0 : C) :
    Kernel (Array k (Fin (k + 1)) (Finset A → C)) C :=
  anchorKernel μ c0 (canonicalAnchor k)

instance canonicalAnchorKernel_markov (c0 : C) : IsMarkovKernel (canonicalAnchorKernel μ c0) := by
  unfold canonicalAnchorKernel
  infer_instance

theorem anchorKernel_eq_canonical (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) : anchorKernel μ c0 f = canonicalAnchorKernel μ c0 :=
  anchorKernel_eq μ hμ c0 f (canonicalAnchor k)

/-- The common genuine kernel is almost everywhere invariant under every
permutation of the finite anchor, derived solely from exchangeability. -/
theorem anchorKernel_ae_invariant (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) (τ : Equiv.Perm (Fin (k + 1))) :
    (fun y => anchorKernel μ c0 f (relabel τ.toEmbedding y)) =ᵐ[μ.map (anchorObservation c0 f)]
      anchorKernel μ c0 f := by
  have h := condDistrib_conditioning_reindex (μ := μ)
    (anchorColor f) (anchorObservation c0 f)
    (measurable_anchorColor f) (measurable_anchorObservation c0 f)
    (relabelMeasurableEquiv (k := k) (C := Finset A → C) τ)
  have hobs : relabelMeasurableEquiv (k := k) (C := Finset A → C) τ ∘
      anchorObservation c0 f = anchorObservation c0 (τ.toEmbedding.trans f) := by
    funext x
    exact (anchorObservation_precomp c0 f τ x).symm
  have hcol : anchorColor (A := A) (C := C) f = anchorColor (τ.toEmbedding.trans f) := by
    funext x
    exact (anchorColor_precomp f τ x).symm
  have hk : condDistrib (anchorColor f)
      (relabelMeasurableEquiv (k := k) (C := Finset A → C) τ ∘ anchorObservation c0 f) μ =
      anchorKernel μ c0 f := by
    rw [hobs, hcol]
    exact anchorKernel_eq μ hμ c0 (τ.toEmbedding.trans f) f
  rw [hk] at h
  exact h

theorem canonicalAnchorKernel_ae_invariant (hμ : IsExchangeable μ) (c0 : C)
    (τ : Equiv.Perm (Fin (k + 1))) :
    (fun y => canonicalAnchorKernel μ c0 (relabel τ.toEmbedding y)) =ᵐ[
      μ.map (anchorObservation c0 (canonicalAnchor k))] canonicalAnchorKernel μ c0 :=
  anchorKernel_ae_invariant μ hμ c0 (canonicalAnchor k) τ

end Kernels

end SingletonTransfer.Structure.ExchangeableArray
