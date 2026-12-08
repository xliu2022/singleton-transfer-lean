module

public import SingletonTransfer.Structure.TemplateKernel
public import SingletonTransfer.Structure.TemplateStability
public import SingletonTransfer.Structure.EditHomDensity
public import SingletonTransfer.Structure.SamplingKernelRelabel
public import SingletonTransfer.Structure.SamplingFreeKernel

/-!
# Templates approached by actual near-extremal graphs

An approached template is itself a genuine forbidden-free extremal kernel.
This is proved from the finite edit estimate and the birthday collision
bound, so no assertion about a limiting template is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open Filter KGraph
open scoped Topology

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

def ApproachedTemplate (F : ∀ i, KGraph k (C i)) (T : FiniteWeightedTemplate k) : Prop :=
  ∃ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))),
    NearExtremal F n G ∧
      Tendsto (fun j => editDistance (G j) (T.realization (n j))) atTop (nhds 0)

namespace FiniteWeightedTemplate

theorem tendsto_finiteHomDensity_of_approach (T : FiniteWeightedTemplate k)
    (A : FiniteGraph k) (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun j => editDistance (G j) (T.realization (n j))) atTop (nhds 0)) :
    Tendsto (fun j => finiteHomDensity A (G j)) atTop (nhds (T.profile A : ℝ)) := by
  have hd' : Tendsto (fun j => editDistance (T.realization (n j)) (G j)) atTop (nhds 0) := by
    simpa only [editDistance_comm] using hd
  exact tendsto_finiteHomDensity_of_editDistance A n (fun j => T.realization (n j)) G hn hd'
    ((T.tendsto_finiteHomDensity_realization A).comp hn)

theorem kernel_homDensity_zero_of_approach (T : FiniteWeightedTemplate k)
    {U : Type u} [Fintype U] [DecidableEq U] (Q : KGraph k U)
    (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) (hfree : ∀ j, (G j).Free Q)
    (hd : Tendsto (fun j => editDistance (G j) (T.realization (n j))) atTop (nhds 0)) :
    T.kernel.homDensity T.measure Q = 0 := by
  let e := Fintype.equivFin U
  let A : FiniteGraph k := ⟨Fintype.card U, Q.relabel e⟩
  have hlim := T.tendsto_finiteHomDensity_of_approach A n G hn hd
  have hzero := tendsto_finiteHomDensity_zero_of_free A n G hn
    (fun j => (free_relabel_source Q e (G j)).mpr (hfree j))
  have hprofile := tendsto_nhds_unique hlim hzero
  have hk := T.kernel_homDensity_profile A
  change T.kernel.homDensity T.measure (Q.relabel e) = _ at hk
  rw [T.kernel.homDensity_relabel Q e T.measure] at hk
  exact hk.trans hprofile

theorem kernel_edgeDensity_of_approach (T : FiniteWeightedTemplate k)
    (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j)))
    (hn : Tendsto n atTop atTop) {a : ℝ}
    (hp : Tendsto (fun j => (G j).uniformValue) atTop (nhds a))
    (hd : Tendsto (fun j => editDistance (G j) (T.realization (n j))) atTop (nhds 0)) :
    T.kernel.edgeDensity T.measure = a := by
  have ht := T.tendsto_finiteHomDensity_of_approach (edgeTest k) n G hn hd
  simp only [finiteHomDensity_edgeTest] at ht
  have he := tendsto_nhds_unique ht hp
  have hk := T.kernel_homDensity_profile (edgeTest k)
  change T.kernel.homDensity T.measure (edgeGraph k) = _ at hk
  rw [T.kernel.homDensity_edgeGraph] at hk
  exact hk.trans he

end FiniteWeightedTemplate

theorem ApproachedTemplate.kernel_extremal
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {F : ∀ i, KGraph k (C i)} {T : FiniteWeightedTemplate k}
    (hT : ApproachedTemplate F T) :
    (∀ i, T.kernel.homDensity T.measure (F i) = 0) ∧
      T.kernel.edgeDensity T.measure = OrdinaryDensity.density F := by
  obtain ⟨n, G, hG, hd⟩ := hT
  exact ⟨fun i => T.kernel_homDensity_zero_of_approach (F i) n G hG.1
      (fun j => hG.2.1 j i) hd,
    T.kernel_edgeDensity_of_approach n G hG.1 hG.2.2 hd⟩

end SingletonTransfer.Structure
