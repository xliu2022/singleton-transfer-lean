module

public import Mathlib.Probability.Independence.InfinitePi

/-!
# Splitting genuine infinite product coordinates

Disjoint coordinate regions of the actual infinite product measure are
independent, and splitting an index set into a predicate and its complement
has exactly the product of the two restricted product laws.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory

variable {ι : Type*} {C : ι → Type*} [∀ i, MeasurableSpace (C i)]
    (μ : ∀ i, Measure (C i)) [∀ i, IsProbabilityMeasure (μ i)]

/-- Full, possibly infinite blocks of disjoint product coordinates are independent. -/
theorem infinitePi_indep_restrictions {S T : Set ι} (hST : Disjoint S T) :
    IndepFun (S.domRestrict : (∀ i, C i) → _) (T.domRestrict : (∀ i, C i) → _)
      (Measure.infinitePi μ) := by
  rw [IndepFun_iff_Indep]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  have hi := iIndepFun_infinitePi (P := μ) (X := fun _ x => x) (fun _ => measurable_id)
  have hm (i : ι) : MeasurableSpace.comap (fun x : ∀ j, C j => x i) inferInstance ≤
      MeasurableSpace.pi := (measurable_pi_apply i).comap_le
  simpa only [iSup_subtype, Function.comp_def, Set.domRestrict_apply] using
    indep_iSup_of_disjoint hm hi.iIndep hST

/-- The exact law of splitting all coordinates into two complementary blocks. -/
theorem infinitePi_map_split (S : Set ι) :
    (Measure.infinitePi μ).map (fun x => (S.domRestrict x, Sᶜ.domRestrict x)) =
      (Measure.infinitePi (fun i : S => μ i.val)).prod
        (Measure.infinitePi (fun i : ↥(Sᶜ) => μ i.val)) := by
  have hS : Measurable (S.domRestrict : (∀ i, C i) → _) :=
    .of_eval fun _ => measurable_pi_apply _
  have hT : Measurable (Sᶜ.domRestrict : (∀ i, C i) → _) :=
    .of_eval fun _ => measurable_pi_apply _
  calc
    _ = ((Measure.infinitePi μ).map S.domRestrict).prod
        ((Measure.infinitePi μ).map Sᶜ.domRestrict) :=
      (infinitePi_indep_restrictions μ (S := S) (T := Sᶜ)
        disjoint_compl_right).map_prod_eq_prod_map_map hS.aemeasurable hT.aemeasurable
    _ = _ := by
      rw [Measure.infinitePi_map_restrict', Measure.infinitePi_map_restrict']

/-- Distinct embedded coordinate blocks of an infinite product are independent. -/
theorem infinitePi_indep_embedding_blocks {α β : Type*} (f : α ↪ ι) (g : β ↪ ι)
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    IndepFun (fun x : ∀ i, C i => fun a => x (f a))
      (fun x : ∀ i, C i => fun b => x (g b)) (Measure.infinitePi μ) := by
  have h := infinitePi_indep_restrictions μ hfg
  have hf : Measurable (fun x : ∀ i : Set.range f, C i.val =>
      fun a : α => x ⟨f a, ⟨a, rfl⟩⟩) := .of_eval fun _ => measurable_pi_apply _
  have hg : Measurable (fun x : ∀ i : Set.range g, C i.val =>
      fun b : β => x ⟨g b, ⟨b, rfl⟩⟩) := .of_eval fun _ => measurable_pi_apply _
  exact h.comp hf hg

/-- The actual joint law of two disjoint embedded coordinate blocks. -/
theorem infinitePi_map_embedding_blocks {α β : Type*} (f : α ↪ ι) (g : β ↪ ι)
    (hfg : Disjoint (Set.range f) (Set.range g)) :
    (Measure.infinitePi μ).map (fun x => ((fun a => x (f a)), fun b => x (g b))) =
      (Measure.infinitePi (fun a => μ (f a))).prod
        (Measure.infinitePi (fun b => μ (g b))) := by
  rw [(infinitePi_indep_embedding_blocks μ f g hfg).map_prod_eq_prod_map_map
    (Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable
    (Measurable.of_eval fun _ => measurable_pi_apply _).aemeasurable]
  rw [Measure.map_infinitePi_infinitePi_of_inj f.injective,
    Measure.map_infinitePi_infinitePi_of_inj g.injective]

end SingletonTransfer.Structure
