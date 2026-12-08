module

public import SingletonTransfer.Structure.SamplingKernelExtremalProfiles
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The join correspondence for profiles represented by genuine kernels

Both directions use actual measurable kernels and actual probability spaces.
The ambient finite-limit extremal space is not assumed to have a kernel
representation theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory Set Hypergraphon

universe u v w
variable {n : ℕ} {ι : Type v} {C : ι → Type w}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

attribute [local instance] Classical.propDecidable

/-- Actual extremal singleton profiles are exactly the joins of actual
extremal family profiles. The representing probability space may vary. -/
theorem kernelExtremalProfiles_forbiddenGraph_eq_join_image
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (M : OptimalJoinMasses q (n+3) (OrdinaryDensity.density F)) :
    kernelExtremalProfiles.{u, 0, _}
        (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) =
      joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one ''
        kernelExtremalProfiles.{u, v, w} F := by
  ext p
  constructor
  · rintro ⟨Ω, m, μ, hμ, W, hfree, hext, hprofile⟩
    let : MeasurableSpace Ω := m
    let : IsProbabilityMeasure μ := hμ
    obtain ⟨A, _, _, _, _, hν, hdatafree, hdataext, hjoin⟩ :=
      W.exists_residual_join_representation F hF q hq M μ (hfree ()) hext
    let : IsProbabilityMeasure μ[|zeroClassResidual A] := hν
    let := kernelJoinLabelMeasure_probability M.dataMass M.rootMass
      M.data_pos.le M.root_pos.le M.sum_one
    refine ⟨W.homProfile μ[|zeroClassResidual A],
      W.homProfile_mem_kernelExtremalProfiles F _ hdatafree hdataext, ?_⟩
    rw [← W.homProfile_kernelJoin _ M.dataMass M.rootMass
      M.data_pos.le M.root_pos.le M.sum_one]
    exact hjoin.symm.trans hprofile
  · rintro ⟨p₀, ⟨Ω, m, μ, hμ, W, hfree, hext, hprofile⟩, hp⟩
    let : MeasurableSpace Ω := m
    let : IsProbabilityMeasure μ := hμ
    let := kernelJoinLabelMeasure_probability M.dataMass M.rootMass
      M.data_pos.le M.root_pos.le M.sum_one
    obtain ⟨hjoinfree, hjoinext⟩ := W.kernelJoin_extremal F hF (by omega) q hq μ
      hfree hext M
    refine ⟨KernelJoinVertex q Ω, inferInstance,
      kernelJoinMeasure μ q M.dataMass M.rootMass, inferInstance,
      W.kernelJoin q, fun _ => hjoinfree, hjoinext, ?_⟩
    rw [W.homProfile_kernelJoin μ M.dataMass M.rootMass
      M.data_pos.le M.root_pos.le M.sum_one, hprofile]
    exact hp

/-- Membership in the represented singleton extremal space has a unique
represented data profile under the join map. -/
theorem mem_kernelExtremalProfiles_forbiddenGraph_iff_existsUnique
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (M : OptimalJoinMasses q (n+3) (OrdinaryDensity.density F))
    (p : HomProfile (n+3)) :
    p ∈ kernelExtremalProfiles.{u, 0, _}
        (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) ↔
      ∃! p₀ : HomProfile (n+3),
        p₀ ∈ kernelExtremalProfiles.{u, v, w} F ∧
        joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one p₀ = p := by
  rw [kernelExtremalProfiles_forbiddenGraph_eq_join_image F hF q hq M]
  constructor
  · rintro ⟨p₀, hp₀, he⟩
    refine ⟨p₀, ⟨hp₀, he⟩, ?_⟩
    intro p₁ hp₁
    exact joinProfile_injective q M.dataMass M.rootMass M.data_pos
      M.root_pos.le M.sum_one (hp₁.2.trans he.symm)
  · rintro ⟨p₀, ⟨hp₀, he⟩, _⟩
    exact ⟨p₀, hp₀, he⟩

/-- The manuscript's join gives a homeomorphism on the spaces whose points
are genuinely represented by measurable extremal kernels. -/
def kernelExtremalProfiles_joinHomeomorph
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (M : OptimalJoinMasses q (n+3) (OrdinaryDensity.density F)) :
    kernelExtremalProfiles.{u, v, w} F ≃ₜ
      kernelExtremalProfiles.{u, 0, _}
        (fun _ : Unit => forbiddenGraph F hF (by omega) q hq) :=
  ((isClosedEmbedding_joinProfile q M.dataMass M.rootMass M.data_pos
      M.root_pos.le M.sum_one).isEmbedding.homeomorphImage
        (kernelExtremalProfiles.{u, v, w} F)).trans
    (Homeomorph.setCongr
      (kernelExtremalProfiles_forbiddenGraph_eq_join_image F hF q hq M).symm)

@[simp]
theorem kernelExtremalProfiles_joinHomeomorph_apply
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (M : OptimalJoinMasses q (n+3) (OrdinaryDensity.density F))
    (p : kernelExtremalProfiles.{u, v, w} F) :
    ((kernelExtremalProfiles_joinHomeomorph F hF q hq M p).val : HomProfile (n+3)) =
      joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one p.val := rfl

end SingletonTransfer.Structure
