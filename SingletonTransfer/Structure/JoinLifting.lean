module

public import SingletonTransfer.Structure.JoinSequence
public import SingletonTransfer.Structure.JoinFreeness
public import SingletonTransfer.Structure.CleanupEdit

/-!
# Proposition 4.4: lifting actual near-extremal finite sequences

The spanning data graph is the minimum-deletion hom-free core.  The
rounded join is an actual graph on `Fin (n + q*floor((w/b)*n))`, avoids
the exact forbidden product, and has the required limiting density.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 800000

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology symmDiff

universe u v
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem homFree_roundedJoin_forbiddenGraph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (hq : Structure.forbiddenThreshold k C ≤ q) {n : ℕ}
    (w b : ℝ) (B : KGraph k (Fin n)) (hB : HomFreeFamily F B) :
    (roundedJoin q w b B).HomFree (Structure.forbiddenGraph F hF hk q hq) := by
  rintro ⟨f⟩
  apply Structure.canonicalJoin_not_hom_forbiddenGraph F hF hk hq B hB
    (fun _ : Fin q => Fin (roundedRootSize w b n))
  exact ⟨((canonicalJoin B (fun _ : Fin q => Fin (roundedRootSize w b n))).relabelInverseEmbedding
    (roundedJoinEquiv q w b n)).toHom.comp f⟩

/-- Hom-free near-extremal data give an actual near-extremal rounded
sequence for the exact manuscript graph. -/
theorem nearExtremal_roundedJoin
    {F : ∀ i, KGraph k (C i)} (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (hq : Structure.forbiddenThreshold k C ≤ q)
    {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (hmass : b + (q : ℝ) * w = 1)
    (hmax : phiObjective q k (OrdinaryDensity.density F) (1 - b) =
      phi q k (OrdinaryDensity.density F))
    {n : ℕ → ℕ} {G : (j : ℕ) → KGraph k (Fin (n j))}
    (hG : NearExtremal F n G) (hhom : ∀ j, HomFreeFamily F (G j)) :
    NearExtremal (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq)
      (fun j => roundedJoinOrder q w b (n j)) (fun j => roundedJoin q w b (G j)) := by
  have hprop := Structure.proposition_2_3.{u, v, 0} F hF hk q hq
  have hqpos : 0 < q := by have h := hprop.1; omega
  refine ⟨tendsto_roundedJoinOrder q w b hG.1, ?_, ?_⟩
  · intro j _
    exact (homFree_roundedJoin_forbiddenGraph F hF hk hq w b (G j) (hhom j)).free
  · have h := tendsto_uniformValue_roundedJoin hqpos hw hb hmass hG.1 G hG.2.2
    rw [hmax, ← hprop.2.2.2.2.2.1] at h
    exact h

/-- Actual finite lifting, at every order, followed by convergence of the
forbidden-free rounded sequence.  The scalar condition says precisely
that the selected part masses attain the maximum defining `phi`. -/
theorem NearExtremal.roundedJoin_homFreeCore
    {F : ∀ i, KGraph k (C i)} (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    (hq : Structure.forbiddenThreshold k C ≤ q)
    {w b : ℝ} (hw : 0 ≤ w) (hb : 0 < b) (hmass : b + (q : ℝ) * w = 1)
    (hmax : phiObjective q k (OrdinaryDensity.density F) (1 - b) =
      phi q k (OrdinaryDensity.density F))
    {n : ℕ → ℕ} {G : (j : ℕ) → KGraph k (Fin (n j))}
    (hG : NearExtremal F n G) :
    NearExtremal (fun _ : Unit => Structure.forbiddenGraph F hF hk q hq)
      (fun j => roundedJoinOrder q w b (n j))
      (fun j => roundedJoin q w b (KGraph.homFreeCore F hF (G j))) := by
  exact nearExtremal_roundedJoin hF hk hq hw hb hmass hmax (hG.homFreeCore hk hF)
    (fun j => (homFreeCore_spec F hF (G j)).2.1)

end SingletonTransfer.KGraph
