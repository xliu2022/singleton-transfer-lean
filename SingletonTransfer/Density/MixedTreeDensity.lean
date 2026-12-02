module

public import SingletonTransfer.Density.MixedTreeUpper
public import SingletonTransfer.Constructions.MixedTreeObstruction
public import SingletonTransfer.Density.JoinCapacityLower

/-! # The full simultaneous one-step density identity for the finite mixed tree family -/

@[expose] public section

namespace SingletonTransfer.MixedTree

open KGraph TestDensity

universe u

variable {s n f L : ℕ} {ι : Type u} [Fintype ι]

theorem density_graphFamily_le_psi_one (R : Finset (Fin s → Fin n))
    (F : ι → KGraph (s + 1) (Fin f)) (e : Fin L × Fin f ≃ Fin n)
    (hs : 2 ≤ s) (hL : 0 < L) (hR : LinearBoxHitter.IsHitter f R)
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem (s + 1))
    (hS : (S.biUnion id).card = s) :
    density (graph R F e) S ≤ psi 1 (density F S) := by
  apply density_le (fun σ => graph_has_edge R F e σ (by omega) hL hF)
  intro b hb
  by_contra h
  obtain ⟨d, hd, hdb⟩ := exists_between (lt_of_not_ge h)
  obtain ⟨η, hη, N, _, hforce⟩ :=
    exists_forcing_above_psi_one R F e hs hR hF S hS hd (hdb.trans_le hb.2.1)
  obtain ⟨m, hm, G, hfree, hG⟩ := hb.2.2 η hη N
  obtain ⟨σ, hσ⟩ := hforce m hm G (hG.mono_density hdb.le)
  exact hfree σ hσ

omit [Fintype ι] in
theorem psi_one_le_density_graphFamily (R : Finset (Fin s → Fin n))
    (F : ι → KGraph (s + 1) (Fin f)) (e : Fin L × Fin f ≃ Fin n)
    (hs : 2 ≤ s) (hR : LinearBoxHitter.IsHitter f R)
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem (s + 1))
    (hS : (S.biUnion id).card = s) :
    psi 1 (density F S) ≤ density (graph R F e) S := by
  rw [← JoinDensity.capacity_eq_psi hF 1 S (by omega) (by simpa using hS)]
  apply JoinDensity.capacity_le hF 1 S
  intro d hd
  apply le_density
  refine ⟨hd.1, hd.2.1, ?_⟩
  intro η hη N
  obtain ⟨m, hm, G, ⟨P⟩, hG⟩ := hd.2.2 η hη N
  refine ⟨m, hm, G, ?_, hG⟩
  intro σ
  exact P.free_of_outside (no_joinPartition_one R F e σ hR)

/-- One actual finite family, independent of the test system, has exactly
the rationally transformed density for every test union of size `k-1`. -/
theorem density_graphFamily_eq_psi_one (R : Finset (Fin s → Fin n))
    (F : ι → KGraph (s + 1) (Fin f)) (e : Fin L × Fin f ≃ Fin n)
    (hs : 2 ≤ s) (hL : 0 < L) (hR : LinearBoxHitter.IsHitter f R)
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem (s + 1))
    (hS : (S.biUnion id).card = s) :
    density (graph R F e) S = psi 1 (density F S) :=
  le_antisymm (density_graphFamily_le_psi_one R F e hs hL hR hF S hS)
    (psi_one_le_density_graphFamily R F e hs hR hF S hS)

end SingletonTransfer.MixedTree
