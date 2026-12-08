module

public import SingletonTransfer.Structure.JoinProfileRealization
public import SingletonTransfer.Structure.ExtremalProfileRealization

/-!
# The join embeds the entire extremal finite-limit space

This direction uses genuine finite hom-free realizations and actual joins
of finite atomic kernels. It applies to all finite-limit profiles, with no
assumed measurable representation for the original limit.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon Palette WeightedKernel MeasureTheory Filter Set
open scoped Topology
attribute [local instance] Classical.propDecidable

variable {k q n : ℕ}

theorem finiteHomDensity_zero_of_no_hom (A : FiniteGraph k) (G : KGraph k (Fin n))
    (h : ¬ Nonempty (KGraph.Hom A.2 G)) : finiteHomDensity A G = 0 := by
  have he : homFunctions A.2.toPalette G.toPalette = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    exact h ⟨KGraph.Hom.ofPalette ⟨f, mem_homFunctions.mp hf⟩⟩
  simp only [finiteHomDensity, Palette.homDensity, mass, he, Finset.sum_empty]

universe u
variable {ι : Type u} [Fintype ι] [Nonempty ι]

theorem joinProfile_finite_forbidden_zero
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold k (fun i => Fin (F i).1) ≤ q)
    (G : KGraph k (Fin n)) (hn : 0 < n) (hG : HomFreeFamily (fun i => (F i).2) G)
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (joinProfile q b w hb hw hmass (finiteHomProfile G hn)
      (finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq)) : ℝ) = 0 := by
  let T := finiteGraphTemplate G hn
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  have hfree : ∀ i, T.kernel.homDensity T.measure (F i).2 = 0 := by
    intro i
    exact (finiteGraphTemplate_homDensity G hn (F i)).trans
      (finiteHomDensity_zero_of_no_hom (F i) G (hG i))
  have hz := T.kernel.kernelJoin_forbidden_homDensity_zero
    (fun i => (F i).2) hF hk q hq T.measure hfree b w hb hw hmass
  rw [← finiteGraphTemplate_profile G hn]
  change (joinProfile q b w hb hw hmass (T.kernel.homProfile T.measure)
    (finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq)) : ℝ) = 0
  rw [← T.kernel.homProfile_kernelJoin T.measure b w hb hw hmass]
  change (T.kernel.kernelJoin q).homDensity (kernelJoinMeasure T.measure q b w)
    (finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq)).2 = 0
  rw [homDensity_finiteTestOf]
  exact hz

/-- Every forbidden-free finite limit has a genuinely forbidden-free join. -/
theorem joinProfile_forbidden_zero_of_profile
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold k (fun i => Fin (F i).1) ≤ q)
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1)
    {p : HomProfile k} (hp : p ∈ limitProfiles k) (hfree : ∀ i, (p (F i) : ℝ) = 0) :
    (joinProfile q b w hb hw hmass p
      (finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq)) : ℝ) = 0 := by
  obtain ⟨N, B, hn, _hN, hB, hlim⟩ :=
    exists_homFree_approximating_sequence_of_profile F hk hF hp hfree
  have ht : Tendsto (fun j => finiteHomProfile (B j) (hn j)) atTop (nhds p) := by
    apply tendsto_pi_nhds.mpr
    intro A
    exact tendsto_subtype_rng.mpr (hlim A)
  have hj := (continuous_joinProfile q b w hb hw hmass).tendsto p |>.comp ht
  have hc := (continuous_profile_coordinate
    (finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq))).tendsto
      (joinProfile q b w hb hw hmass p) |>.comp hj
  have hz : Tendsto (fun j => (joinProfile q b w hb hw hmass
      (finiteHomProfile (B j) (hn j))
      (finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq)) : ℝ))
      atTop (nhds 0) := by
    simpa only [joinProfile_finite_forbidden_zero F hk hF hq _ _ (hB _) b w hb hw hmass]
      using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds 0))
  exact tendsto_nhds_unique hc hz

/-- The forward half of the full extremal-limit correspondence, without
any inverse hypergraphon representation assumption. -/
theorem joinProfile_mem_extremalProfiles
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold k (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density (fun i => (F i).2)))
    {p : HomProfile k} (hp : p ∈ extremalProfiles F) :
    joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one p ∈
      extremalProfiles (fun _ : Unit =>
        finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq)) := by
  refine ⟨joinProfile_preserves_limitProfiles (by omega) _ _ _ _ _ hp.1,
    fun _ => joinProfile_forbidden_zero_of_profile F hk hF hq _ _ _ _ _ hp.1 hp.2.1, ?_⟩
  rw [density_finiteTestOf]
  have hnum := proposition_2_3.{u, 0, 0} (fun i => (F i).2) hF hk q hq
  rw [hnum.2.2.2.2.2.1]
  have hd := joinProfile_density_deficit M (by have := hnum.1; omega) hp.1
  rw [hp.2.2, sub_self, mul_zero] at hd
  exact (sub_eq_zero.mp hd).symm

/-- In particular, the join gives an actual continuous embedding of the
entire compact source extremal space into the entire target extremal space. -/
def extremalProfileJoinEmbedding
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold k (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density (fun i => (F i).2))) :
    extremalProfiles F → extremalProfiles (fun _ : Unit =>
      finiteTestOf (forbiddenGraph (fun i => (F i).2) hF hk q hq)) :=
  fun p => ⟨joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one p.val,
    joinProfile_mem_extremalProfiles F hk hF hq M p.property⟩

theorem extremalProfileJoinEmbedding_continuous
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold k (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density (fun i => (F i).2))) :
    Continuous (extremalProfileJoinEmbedding F hk hF hq M) :=
  ((continuous_joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one).comp
    continuous_subtype_val).subtype_mk _

theorem extremalProfileJoinEmbedding_injective
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold k (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density (fun i => (F i).2))) :
    Function.Injective (extremalProfileJoinEmbedding F hk hF hq M) := by
  intro p p' he
  apply Subtype.ext
  exact joinProfile_injective q M.dataMass M.rootMass M.data_pos M.root_pos.le M.sum_one
    (congrArg Subtype.val he)

theorem extremalProfileJoinEmbedding_isClosedEmbedding
    (F : ι → FiniteGraph k) (hk : 3 ≤ k) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold k (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q k (OrdinaryDensity.density (fun i => (F i).2))) :
    Topology.IsClosedEmbedding (extremalProfileJoinEmbedding F hk hF hq M) := by
  let : CompactSpace (extremalProfiles F) := isCompact_iff_compactSpace.mp (isCompact_extremalProfiles F)
  exact (extremalProfileJoinEmbedding_continuous F hk hF hq M).isClosedEmbedding
    (extremalProfileJoinEmbedding_injective F hk hF hq M)

end SingletonTransfer.Structure
