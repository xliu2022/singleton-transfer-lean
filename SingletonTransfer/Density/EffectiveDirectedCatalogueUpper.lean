module

public import SingletonTransfer.Density.DirectedCatalogueUpper
public import SingletonTransfer.Density.EffectiveDirectedPinnedSampling

/-! A computable rational guard order gives the actual catalogue density upper bound. -/

@[expose] public section

namespace SingletonTransfer.Palette.DirectedGuardCatalogue

def rationalGuardLevel (q : ℕ) : ℚ := 1-2/(2*q+1)

def rationalGuardSampleLevel (q : ℕ) : ℚ :=
  (rationalGuardLevel q+(1-1/(1+q)))/2

theorem rationalGuardLevel_cast (q : ℕ) :
    (rationalGuardLevel q : ℝ) = 1-directedGuardDeficit q := by
  simp only [rationalGuardLevel, directedGuardDeficit, Rat.cast_sub, Rat.cast_one,
    Rat.cast_div, Rat.cast_ofNat, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]

theorem rationalGuardSampleLevel_cast (q : ℕ) :
    (rationalGuardSampleLevel q : ℝ) = directedGuardSampleLevel q := by
  simp only [rationalGuardSampleLevel, directedGuardSampleLevel, rationalGuardLevel_cast,
    Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast,
    Rat.cast_ofNat, psi, sub_zero, mul_one]

def catalogueGuardBound (F : FiniteDirectedFamily) (q : ℕ) : ℕ :=
  pinnedDirectedGuardBound (CoreColor F q) (rationalGuardLevel q) (rationalGuardSampleLevel q)

theorem catalogueGuardBound_ge_two (F : FiniteDirectedFamily) (q : ℕ) :
    2 ≤ catalogueGuardBound F q := pinnedDirectedGuardBound_ge_two _ _ _

theorem catalogueGuardBound_spec (F : FiniteDirectedFamily) (q : ℕ) (hq : 1 ≤ q)
    (hbase : psi q 0 ≤ DirectedDensity.density F.relation)
    (m : ℕ) (hm : catalogueGuardBound F q ≤ m) :
    DirectedDensity.density (relation (F := F) (q := q) (n := m)) ≤
      DirectedDensity.density F.relation := by
  classical
  obtain ⟨ha,hab,hb,hgap⟩ := directedGuardMargin q hq
  have haQ : 0 ≤ rationalGuardLevel q := by
    apply (Rat.cast_nonneg (K := ℝ)).mp
    simpa only [rationalGuardLevel_cast] using ha
  have habQ : rationalGuardLevel q < rationalGuardSampleLevel q := by
    apply (Rat.cast_lt (K := ℝ)).mp
    simpa only [rationalGuardLevel_cast, rationalGuardSampleLevel_cast] using hab
  have hbQ : rationalGuardSampleLevel q ≤ 1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    simpa only [rationalGuardSampleLevel_cast, Rat.cast_one] using hb
  obtain ⟨N,_,hsample⟩ := pinnedDirectedGuardBound_spec (CoreColor F q) haQ habQ hbQ m hm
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
  obtain ⟨g,hdis,hguard⟩ := hsample (Fin n) hN P f (by simpa only [rationalGuardSampleLevel_cast] using hsampleDegree)
  rw [rationalGuardLevel_cast] at hguard
  have hneq : ∀ x a, e x ≠ g a := by
    intro x a heq
    exact Set.disjoint_left.mp hdis (Set.mem_range_self x)
      (Set.mem_range.mpr ⟨a,heq.symm⟩)
  obtain ⟨i,hi⟩ := exists_entry_embedding hP e g hneq hguard
  exact hfree i hi

end SingletonTransfer.Palette.DirectedGuardCatalogue
