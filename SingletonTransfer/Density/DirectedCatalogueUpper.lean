module

public import SingletonTransfer.Density.DirectedPinnedSampling
public import SingletonTransfer.Palette.DirectedCatalogueReceives
public import SingletonTransfer.Palette.DirectedGuardMargin
public import SingletonTransfer.Density.DirectedBlowup
public import SingletonTransfer.Density.DirectedLargeSubsets

/-! A single fixed finite guard catalogue has density at most its core family. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette.DirectedGuardCatalogue

theorem exists_catalogue_upper_order (F : FiniteDirectedFamily) (q : ℕ) (hq : 1 ≤ q)
    (hbase : psi q 0 ≤ DirectedDensity.density F.relation) :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, M ≤ m →
      DirectedDensity.density (relation (F := F) (q := q) (n := m)) ≤
        DirectedDensity.density F.relation := by
  classical
  obtain ⟨ha,hab,hb,hgap⟩ := directedGuardMargin q hq
  obtain ⟨M,hM,hsample⟩ := exists_pinned_directed_guard_order (CoreColor F q) ha hab hb
  refine ⟨M,by omega,?_⟩
  intro m hm
  obtain ⟨N,_,hsample⟩ := hsample m hm
  apply DirectedDensity.density_le relation_has_tuple
  intro d hd
  by_contra hnot
  have hFd : DirectedDensity.density F.relation < d := lt_of_not_ge hnot
  have hblowup : DirectedDensity.density
      (fun b => (F.relation b).blowup (q.choose 2+1)) < d := by
    rw [DirectedDensity.density_blowup_eq F.relation F.has_tuple F.rainbow _ (Nat.succ_pos _)]
    exact hFd
  obtain ⟨N₀,hforce⟩ := DirectedDensity.eventually_embeds hd.1 hd.2.1 hblowup
  obtain ⟨n,hn,P,hP,hfree,hdegree⟩ := hd.2.2 (max N N₀)
  have hN : N ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using (le_max_left N N₀).trans hn
  have hN₀ : N₀ ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_fin] using (le_max_right N N₀).trans hn
  obtain ⟨b,⟨e⟩⟩ := hforce (Fin n) P hN₀ hP
    (by simpa only [Fintype.card_fin] using hdegree)
  let f : CoreColor F q ↪ Fin n := ⟨e,e.injective⟩
  have hsampleDegree : P.HasMinCodegree (directedGuardSampleLevel q*Fintype.card (Fin n)) := by
    simp only [Fintype.card_fin]
    exact hdegree.mono (mul_le_mul_of_nonneg_right (hgap.trans_le (hbase.trans hFd.le)).le
      (Nat.cast_nonneg n))
  obtain ⟨g,hdis,hguard⟩ := hsample (Fin n) hN P f hsampleDegree
  have hneq : ∀ x a, e x ≠ g a := by
    intro x a heq
    exact Set.disjoint_left.mp hdis (Set.mem_range_self x)
      (Set.mem_range.mpr ⟨a,heq.symm⟩)
  obtain ⟨i,hi⟩ := exists_entry_embedding hP e g hneq hguard
  exact hfree i hi

end SingletonTransfer.Palette.DirectedGuardCatalogue
