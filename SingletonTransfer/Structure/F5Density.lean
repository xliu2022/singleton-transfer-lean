module

public import SingletonTransfer.Structure.CancellativeLagrangian
public import SingletonTransfer.Structure.ExtremalProfiles
public import SingletonTransfer.Density.OrdinaryUpper

/-!
# The ordinary Turán density of the concrete F₅ is 2/9

The lower bound is the actual one-edge three-color template and its finite
blowups. For the upper bound, the proved finite homomorphism-forcing to
embedding-forcing theorem transfers the sharp cancellative Lagrangian
bound to all sufficiently large ordinary F₅-free hosts. No quoted extremal
theorem or measurable inverse representation is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Constructions

open KGraph Structure Palette

/-- The one-edge triple system is cancellative. -/
theorem edgeGraph_three_cancellative : (edgeGraph 3).Cancellative := by
  intro A hA B hB C hC _
  have hB' : B = Finset.univ := Finset.mem_singleton.mp hB
  have hC' : C = Finset.univ := Finset.mem_singleton.mp hC
  exact hB'.trans hC'.symm

theorem edgeGraph_three_homFree_f5 : (edgeGraph 3).HomFree f5 :=
  edgeGraph_three_cancellative.homFree_f5

theorem uniformValue_edgeGraph_three : (edgeGraph 3).uniformValue = (2 / 9 : ℝ) := by
  rw [uniformValue_eq]
  norm_num [edgeGraph]

/-- The balanced complete tripartite construction supplies the true lower
bound for ordinary, injective-copy freeness. -/
theorem two_ninths_le_density_f5 :
    (2 / 9 : ℝ) ≤ OrdinaryDensity.density (fun _ : Unit => f5) := by
  calc
    _ = (edgeGraph 3).uniformValue := uniformValue_edgeGraph_three.symm
    _ ≤ lagrangian (edgeGraph 3).toPalette :=
      (edgeGraph 3).uniformValue_le_lagrangian (by decide)
    _ ≤ OrdinaryDensity.density (fun _ : Unit => f5) :=
      OrdinaryDensity.lagrangian_le_density_of_homFree (fun _ => f5_edges_nonempty)
        (edgeGraph 3) (fun _ => edgeGraph_three_homFree_f5)

/-- An actual finite F₅-hom forcing threshold, valid for every positive
host order, under the normalized edge-tuple density. -/
theorem f5_hom_of_uniformValue_gt {n : ℕ} (G : KGraph 3 (Fin n)) (hn : 0 < n)
    (hG : (2 / 9 : ℝ) < G.uniformValue) : Nonempty (Hom f5 G) := by
  by_contra hfree
  have hb := (G.uniformValue_le_lagrangian (by simpa only [Fintype.card_fin] using hn)).trans
    (lagrangian_le_two_ninths_of_homFree_f5 G hfree)
  exact (not_le_of_gt hG) hb

/-- The upper bound for ordinary F₅-free graphs, via the proved finite
homomorphism-to-embedding transfer. -/
theorem density_f5_le_two_ninths :
    OrdinaryDensity.density (fun _ : Unit => f5) ≤ (2 / 9 : ℝ) := by
  apply OrdinaryDensity.density_le (fun _ => f5_edges_nonempty)
  intro d hd
  by_contra hle
  have hforce : ∀ m : ℕ, 0 < m → ∀ G : KGraph 3 (Fin m),
      (2 / 9 : ℝ) < G.uniformValue → ∃ _i : Unit, Nonempty (Hom f5 G) := by
    intro m hm G hG
    exact ⟨(), f5_hom_of_uniformValue_gt G hm hG⟩
  obtain ⟨N, hN⟩ := OrdinaryDensity.eventually_embeds_of_hom_forcing
    (fun _ : Unit => f5) (h := 5) (fun _ => by decide) (by norm_num : (0 : ℝ) ≤ 2 / 9)
    (lt_of_not_ge hle) hforce
  obtain ⟨n, hn, G, hfree, hG⟩ := hd.2.2 N
  obtain ⟨i, hi⟩ := hN n hn G hG
  exact hfree i hi

/-- The manuscript's concrete F₅ seed density, proved without external input. -/
theorem density_f5 : OrdinaryDensity.density (fun _ : Unit => f5) = (2 / 9 : ℝ) :=
  le_antisymm density_f5_le_two_ninths two_ninths_le_density_f5

end SingletonTransfer.Constructions
