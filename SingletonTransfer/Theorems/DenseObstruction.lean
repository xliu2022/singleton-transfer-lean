module

public import SingletonTransfer.Theorems.BoundedObstruction
public import SingletonTransfer.Theorems.SmallDenseSubpalette
public import SingletonTransfer.Palette.FiniteCatalogue

/-!
# Combining a bounded obstruction with a dense sample

The union of the obstruction colors and the sampled colors retains both
properties. Integer counts push into this union unchanged in denominator.
Canonical relabeling then supplies an actual entry of the finite catalogue
and an injective homomorphism into the original palette.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v w
variable {k q h m : ℕ} {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]
  {V : Type w} [Fintype V] [DecidableEq V] {a : ℚ}

/-- The actual union `B ∪ S` retains the bounded root obstruction and the
fixed-denominator density certificate, and inherits symmetry from the host. -/
theorem exists_bounded_dense_induced_obstruction
    (A : ∀ i, Palette k (C i)) (P : Palette k V) (hP : P.Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) (hout : ¬ RootClass A q P)
    (S : Finset V) (hScard : S.card ≤ m)
    (hcert : HasDenominatorWeight (P.induce S) m a) :
    ∃ U : Finset V, U.card ≤ catalogueBound h q m ∧
      ¬ RootClass A q (P.induce U) ∧ HasDenominatorWeight (P.induce U) m a ∧
      (P.Symmetric → (P.induce U).Symmetric) := by
  classical
  obtain ⟨B, hBcard, hBout⟩ := exists_bounded_induced_obstruction A P hP hsize hout
  have hB : B ⊆ B ∪ S := fun _ hx => Finset.mem_union.mpr (Or.inl hx)
  have hS : S ⊆ B ∪ S := fun _ hx => Finset.mem_union.mpr (Or.inr hx)
  refine ⟨B ∪ S, ?_, ?_, hcert.map (induceMonoHom P hS), fun hsym => hsym.induce _⟩
  · exact (Finset.card_union_le B S).trans (Nat.add_le_add hBcard hScard)
  · intro hroot
    apply hBout
    apply hroot.of_injective_hom (induceMonoHom P hB)
    intro x y hxy
    exact Subtype.ext (congrArg (fun z : ↥(B ∪ S) => z.val) hxy)

/-- A dense induced sample and a root obstruction yield a genuine bounded
catalogue entry mapping injectively to the host. -/
theorem exists_dense_obstruction_catalogue_of_certificate
    (A : ∀ i, Palette k (C i)) (P : Palette k V) (hP : P.Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) (hout : ¬ RootClass A q P)
    (ordinary : Bool) (hsym : ordinary = true → P.Symmetric)
    (S : Finset V) (hScard : S.card ≤ m)
    (hcert : HasDenominatorWeight (P.induce S) m a) :
    ∃ B : BaseCatalogue A q h m a ordinary,
      ∃ f : Hom B.palette P, Function.Injective f := by
  classical
  obtain ⟨U, hUcard, hUout, hUcert, hUsym⟩ :=
    exists_bounded_dense_induced_obstruction A P hP hsize hout S hScard hcert
  obtain ⟨B, f, hf⟩ := exists_baseCatalogue_model A q h m a ordinary (P.induce U)
    (by simpa using hUcard) (hP.induce U) hUout hUcert (fun ho => hUsym (hsym ho))
  exact ⟨B, (induceHom P U).comp f, Subtype.val_injective.comp hf⟩

/-- The actual empirical-sampling gap supplies the certificate automatically.
The resulting palette has at most `obstructionBound h q + m` colors. -/
theorem exists_dense_obstruction_catalogue [Nonempty V]
    (A : ∀ i, Palette k (C i)) (P : Palette k V) (hP : P.Rainbow)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) (hout : ¬ RootClass A q P)
    (ordinary : Bool) (hsym : ordinary = true → P.Symmetric)
    (hm : 0 < m) (hgap : (a : ℝ) < lagrangian P - (k.choose 2 : ℝ) / (m : ℝ)) :
    ∃ B : BaseCatalogue A q h m a ordinary,
      ∃ f : Hom B.palette P, Function.Injective f := by
  classical
  obtain ⟨S, hScard, n, hn, _hprob, hv⟩ := exists_small_dense_subpalette P hP hm hgap
  have hcert : HasDenominatorWeight (P.induce S) m a :=
    (hasDenominatorWeight_iff (P.induce S) m a).mpr ⟨n, hn, hv⟩
  exact exists_dense_obstruction_catalogue_of_certificate A P hP hsize hout ordinary hsym
    S hScard hcert

end SingletonTransfer.Palette
