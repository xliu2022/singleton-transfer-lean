module

public import SingletonTransfer.Constructions.F32StarBase
public import SingletonTransfer.Constructions.F32StarCodegreeBounds
public import SingletonTransfer.Constructions.F32CyclicTripartite
public import SingletonTransfer.Density.SmallGraphFamilies

/-! The independent-neighbourhood threshold, proved internally. The finite
double-star induction uses the already verified blow-up comparison; its
lower bound is the actual cyclic tripartite construction. -/

@[expose] public section

namespace SingletonTransfer.F32

open ThreeGraph

def starFamily (k : ℕ) := KGraph.pairFamily Direct.f32.toKGraph (star 2 k).toKGraph

theorem starFamily_has_edge {k : ℕ} (hk : 2 ≤ k) :
    ∀ i, (starFamily k i).edges.Nonempty :=
  KGraph.pairFamily_has_edge _ _ (by decide) (star_has_edge (by omega) hk)

theorem starFamily_three_density_le :
    GeneralCodegreeDensity.density (starFamily 3) ≤ (1/3:ℝ) := by
  have hh := GeneralCodegreeDensity.density_le_of_homs
    (fun _ : Unit => (star 1 3).toKGraph) (starFamily 3) (by omega)
    (fun _ => star_has_edge (by omega) (by omega)) (starFamily_has_edge (by omega))
    (fun _ => ⟨true,⟨collapseCenters 2 3⟩⟩)
  rw [CodegreeDensity.density_toKGraph] at hh
  exact hh.trans threeStar_density_le

theorem starFamily_density_succ {k : ℕ} (hk : 3 ≤ k)
    (hprev : GeneralCodegreeDensity.density (starFamily k) ≤ (1/3:ℝ)) :
    GeneralCodegreeDensity.density (starFamily (k+1)) ≤ (1/3:ℝ) := by
  let A := KGraph.tripleFamily Direct.f32.toKGraph cliqueFour.toKGraph (star 1 (k+1)).toKGraph
  let B := KGraph.tripleFamily Direct.f32.toKGraph doubleCliqueFour.toKGraph (star 2 (k+1)).toKGraph
  have hA : ∀ i, (A i).edges.Nonempty :=
    KGraph.tripleFamily_has_edge _ _ _ (by decide) cliqueFour_has_edge
      (star_has_edge (by omega) (by omega))
  have hB : ∀ i, (B i).edges.Nonempty :=
    KGraph.tripleFamily_has_edge _ _ _ (by decide) doubleCliqueFour_has_edge
      (star_has_edge (by omega) (by omega))
  have hdA : GeneralCodegreeDensity.density A ≤ (1/3:ℝ) := by
    apply GeneralCodegreeDensity.density_le hA
    intro d hd
    by_contra h
    have hd' : 1/3 < d := lt_of_not_ge h
    obtain ⟨N,hN⟩ := GeneralCodegreeDensity.eventually_not_free hd.1 hd.2.1
      (hprev.trans_lt hd')
    obtain ⟨n,hn,G,hfree,hG⟩ := hd.2.2 (max N 1)
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hg := (ThreeGraph.hasMinCodegree_toKGraph G.toThreeGraph _).mp hG
    have hf32 : G.toThreeGraph.Free Direct.f32 := by
      rintro ⟨f⟩; exact hfree none ⟨f.toKGraph⟩
    have hf4 : G.toThreeGraph.Free cliqueFour := by
      rintro ⟨f⟩; exact hfree (some false) ⟨f.toKGraph⟩
    have hfs : G.toThreeGraph.Free (star 1 (k+1)) := by
      rintro ⟨f⟩; exact hfree (some true) ⟨f.toKGraph⟩
    apply hN n (by omega) G hG
    intro b
    cases b with
    | false => exact hfree none
    | true =>
      rintro ⟨f⟩
      let S := starWitnessOfEmbedding f.toThreeGraph
      have hbound := S.doubleStar_improved_codegree_bound hk hf32 hf4 hfs hg
      simp only [Fintype.card_fin] at hbound
      nlinarith
  have hdB : GeneralCodegreeDensity.density B ≤ (1/3:ℝ) := by
    apply le_trans (GeneralCodegreeDensity.density_le_of_homs A B (by omega) hA hB ?_) hdA
    intro i
    cases i with
    | none => exact ⟨none,⟨KGraph.Hom.refl _⟩⟩
    | some b => cases b with
      | false => exact ⟨some false,⟨collapseDoubleClique⟩⟩
      | true => exact ⟨some true,⟨collapseCenters 2 (k+1)⟩⟩
  apply GeneralCodegreeDensity.density_le (starFamily_has_edge (by omega))
  intro d hd
  by_contra h
  have hd' : 1/3 < d := lt_of_not_ge h
  obtain ⟨N,hN⟩ := GeneralCodegreeDensity.eventually_not_free hd.1 hd.2.1 (hdB.trans_lt hd')
  obtain ⟨n,hn,G,hfree,hG⟩ := hd.2.2 (max N 1)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hg := (ThreeGraph.hasMinCodegree_toKGraph G.toThreeGraph _).mp hG
  have hf32 : G.toThreeGraph.Free Direct.f32 := by
    rintro ⟨f⟩; exact hfree false ⟨f.toKGraph⟩
  apply hN n (by omega) G hG
  intro i
  cases i with
  | none => exact hfree false
  | some b => cases b with
    | true => exact hfree true
    | false =>
      rintro ⟨f⟩
      have hbound := doubleClique_codegree_bound hf32 f.toThreeGraph hg
      simp only [Fintype.card_fin] at hbound
      nlinarith

theorem starFamily_density_le (k : ℕ) (hk : 3 ≤ k) :
    GeneralCodegreeDensity.density (starFamily k) ≤ (1/3:ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => exact starFamily_three_density_le
  | succ k hk ih => exact starFamily_density_succ hk ih

theorem f32_density_le_one_third : CodegreeDensity.density Direct.f32 ≤ (1/3:ℝ) := by
  apply CodegreeDensity.density_le (by decide)
  intro d hd
  by_contra h
  have hd' : 1/3 < d := lt_of_not_ge h
  have hden : 0 < 3*d-1 := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (max 3 (d/(3*d-1)))
  have hk3 : 3 ≤ k := by
    have : (3:ℝ) < k := (le_max_left _ _).trans_lt hk
    exact_mod_cast this.le
  have hkd : d/(3*d-1) < (k:ℝ) := (le_max_right _ _).trans_lt hk
  have hgap : 0 < (3*(k:ℝ)-1)*d-k := by
    have hh := (div_lt_iff₀ hden).mp hkd
    nlinarith
  obtain ⟨N,hN⟩ := GeneralCodegreeDensity.eventually_not_free hd.1 hd.2.1
    ((starFamily_density_le k hk3).trans_lt hd')
  obtain ⟨n,hn,G,hfree,hG⟩ := hd.2.2 (max N 1)
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply hN n (by omega) G.toKGraph ((ThreeGraph.hasMinCodegree_toKGraph G _).mpr hG)
  intro b
  cases b with
  | false =>
    rintro ⟨f⟩
    exact hfree ⟨f.toThreeGraph⟩
  | true =>
    rintro ⟨f⟩
    let S := starWitnessOfEmbedding f.toThreeGraph
    have hbound := S.doubleStar_codegree_bound hk3 hfree hG
    simp only [Fintype.card_fin] at hbound
    nlinarith [mul_pos hgap hn0]

/-- The numerical seed has no external density assumption. -/
theorem f32_density : CodegreeDensity.density Direct.f32 = (1/3:ℝ) :=
  le_antisymm f32_density_le_one_third one_third_le_f32_density

end SingletonTransfer.F32
