module

public import SingletonTransfer.Palette.ExactRootExtension
public import SingletonTransfer.Palette.VertexPairBoundedObstruction
public import SingletonTransfer.Constructions.ManuscriptRootPinningBudget
public import SingletonTransfer.Transforms.ManuscriptRootTolerances
public import SingletonTransfer.Transforms.ManuscriptTernaryStability

/-! The manuscript extension lemma with its literal sample size, three
tolerances, and bound `S + H * J + 3 * K + 3`. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open scoped BigOperators
open WeightedKernel
universe u v w
variable {ι : Type u} {W : ι → Type v} [∀ i, Fintype (W i)]
attribute [local instance] Classical.propDecidable

theorem exists_rootClass_obstruction_at_manuscript_bound
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (H : ℕ) (hH : 3 ≤ H) (hsize : ∀ i, Fintype.card (W i) ≤ H)
    (q m : ℕ) (hq : 100 ≤ q) (hm : 3 ≤ m)
    {a κ ρ s : ℝ} (ha0 : 0 ≤ a) (hκ : 0 < κ)
    (ha : a ≤ 1-κ) (hcap : deficientCoordinateCapacity A ≤ a)
    (hlarge : 20000 ≤ (q : ℝ)*κ)
    (hmsize : 6/(κ^2/16) ≤ (m : ℝ))
    (hmtail : 3*(m : ℝ)/((2 : ℝ)^⌊(m : ℝ)*(κ^2/16)^2/8⌋₊) <
      1/(8*((q+1 : ℕ) : ℝ)))
    (hρ : 0 < ρ) (hρκ : ρ ≤ κ/(16*(q : ℝ)))
    (hρq : ρ ≤ 1/(1000*(q : ℝ)^5))
    (hρζ : ρ ≤ manuscriptRootPinningTolerance q m/(1000*(q : ℝ)^2))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hcrossing : ternaryDegreeGap q a s=0)
    {V : Type w} [Fintype V] (Q : Palette 3 V) (hQ : Q.Rainbow)
    (μ : V → ℝ) (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (hdegree : ∀ t x, phi q 3 a < conditionalDegree Q μ t x)
    (G : Fin q → Finset V) (D : Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (hGD : ∀ i, Disjoint (G i) D)
    (hclose : ∀ i, |mass μ (G i)-s/(q : ℝ)| ≤ 2*ρ)
    (hD : 1/(2*Real.sqrt (q : ℝ)) ≤ mass μ D)
    (P : Palette 3 D) (hP : P.tuples ⊆ (Q.induce D).tuples)
    (hdata : P.CoordinateDegreeAtLeast (normalizedRestriction μ D) (a-(q : ℝ)*ρ^2))
    (hroot : ∀ i, ∀ x ∈ G i, ∀ t : Fin 3,
      mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ D))
        (fun z => if Fin.insertNth t x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0)
          ≤ 36*(q : ℝ)^2*ρ)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ G i,
      mass μ ((G j).filter fun y => ¬ Q.Cooccurs x y) ≤
        (27*(q : ℝ)^3*ρ)*mass μ (G j)) :
    ∃ U : Finset V,
      U.card ≤ manuscriptRootExtensionBound q (manuscriptRootPinningSize q m) H ∧
      ∀ T : FinitePalette 3, RootClass A q T.palette →
        ¬ Nonempty (Hom (Q.induce U) T.palette) := by
  have hq5 : 5 ≤ q := by omega
  have hq0 : 0 < q := by omega
  have hqR : (100 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hκone : κ ≤ 1 := by linarith only [ha,ha0]
  obtain ⟨hρ100,hρsq,hebudget,h36,h64⟩ :=
    manuscript_root_tolerance_bounds hqR hρ hρκ hρq hρζ
  obtain ⟨hζ,hcollision,hfailure⟩ := manuscriptRootPinningBudget hκ hm hmsize hmtail
  have hrange := manuscript_ternary_crossing_range q hq ha0 ha hκ hlarge hs hcrossing
  have hDpos : 0 < mass μ D := (by positivity : 0 < 1/(2*Real.sqrt (q : ℝ))).trans_le hD
  have hDsq := square_mass_lower_of_sqrt q hq0 hD
  have hGlower (i : Fin q) : 19/(20*(q : ℝ)) ≤ mass μ (G i) := by
    have hc := (abs_le.mp (hclose i)).1
    have hsdiv : (99/100)/(q : ℝ) ≤ s/(q : ℝ) :=
      div_le_div_of_nonneg_right hrange.1 hqpos.le
    have heq : (99/100)/(q : ℝ)-2*(1/(100*(q : ℝ)))=
        97/(100*(q : ℝ)) := by ring
    have hnum : 19/(20*(q : ℝ)) ≤ 97/(100*(q : ℝ)) := by
      convert div_le_div_of_nonneg_right (by norm_num : (19/20 : ℝ) ≤ 97/100) hqpos.le using 1 <;> ring
    have hl : 97/(100*(q : ℝ)) ≤ mass μ (G i) := by
      rw [← heq]
      linarith only [hc,hsdiv,hρ100]
    exact hnum.trans hl
  have hG (i : Fin q) : 0 < mass μ (G i) :=
    (by positivity : 0 < 19/(20*(q : ℝ))).trans_le (hGlower i)
  let v : Fin q → ℝ := fun i => mass μ (G i)
  have hv (i : Fin q) : 0 ≤ v i := (hG i).le
  have hsum : ∑ i,v i ≤ 1 := by
    have h := (sum_rootBlockMass_mem_Icc hμ (rootLabelsOfBlocks G)).2
    simpa only [rootBlockMass_rootLabelsOfBlocks G hdisj μ] using h
  have hpair (i j : Fin q) (hij : i ≠ j) : v i+v j ≤ 1 := by
    have hmass := mass_le_one hμ (G i ∪ G j)
    have heq : mass μ (G i ∪ G j)=v i+v j := Finset.sum_union (hdisj i j hij)
    rwa [heq] at hmass
  have htwo (i j : Fin q) (hij : i ≠ j) :
      (1-(mass μ (G i)+mass μ (G j)))^2 < phi q 3 a :=
    two_block_exclusion_of_lower_masses q hq (hGlower i) (hGlower j) (hpair i j hij)
      (manuscript_phi_gt_shadow_base q hq5 ha0)
  have havailable (i : Fin q) : rootLinkAvailable v i-phi q 3 a ≤
      manuscriptRootPinningTolerance q m*mass μ D^2 := by
    have hd := rootLinkAvailable_uniform_perturbation q (by omega) hs (by positivity) v hv hsum hclose i
    rw [(ternary_degrees_eq_phi_at_crossing q hq5 (by linarith only [ha,hκ]) hs hcrossing).1] at hd
    have hbound : 16*ρ ≤ manuscriptRootPinningTolerance q m/(4*(q : ℝ)) := by
      apply (le_div_iff₀ (by positivity : 0 < 4*(q : ℝ))).mpr
      nlinarith only [h64]
    have hmul := mul_le_mul_of_nonneg_left hDsq hζ.le
    have heq : manuscriptRootPinningTolerance q m*(1/(4*(q : ℝ)))=
        manuscriptRootPinningTolerance q m/(4*(q : ℝ)) := by ring
    rw [heq] at hmul
    have hd' : rootLinkAvailable v i-phi q 3 a ≤ 16*ρ := by
      nlinarith only [(abs_le.mp hd).2]
    exact hd'.trans (hbound.trans hmul)
  have hpin (x : V)
      (hx : ∀ t : Fin 3, mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ D))
        (fun z => if Fin.insertNth t x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0)
          ≤ manuscriptRootPinningTolerance q m) :
      ∃ U : Finset V, U.card ≤ manuscriptRootPinningSize q m ∧
        x ∈ U ∧ RootForcedOn A q Q U x := by
    let f : Hom P Q := (Q.induceHom D).comp (homOfSubset hP)
    obtain ⟨U,hUc,hxU,hforce⟩ := root_pinning_of_prescribed_budget A q m hκ hκone hm
      hζ.le hcollision hfailure D V P Q f x (normalizedRestriction μ D) a hcap ha
      (isProbabilityWeight_normalizedRestriction hμ.1 D hDpos)
      (hdata.mono (by linarith only [hρsq])) hx
    exact ⟨U,hUc,hxU,rootForcedOn_of_induced hxU hforce⟩
  have hnotlocal : ¬ LocallyRootLabelled A Q q
      (manuscriptRootExtensionBound q (manuscriptRootPinningSize q m) H) := by
    intro hlocal
    obtain ⟨labels,hlabels⟩ := exists_valid_root_labels_at_manuscript_bound A hA hH hsize Q hQ hμ hpos
      (fun t x _ => (hdegree t x).le) G D hdisj hGD hG hDpos
      (fun i x hx t => (hroot i x hx t).trans h36)
      (by positivity : 0 ≤ 27*(q : ℝ)^3*ρ) hebudget hcross htwo havailable hpin hlocal
    have hu := hlabels.coordinateDegreeCapacity_le_phi hA hq5 hcap
    obtain ⟨t,x,_,hx⟩ := exists_conditionalDegree_le_capacity Q (by decide) hμ
    exact (not_lt_of_ge (hx.trans hu)) (hdegree t x)
  have hex : ∃ U : Finset V,
      U.card ≤ manuscriptRootExtensionBound q (manuscriptRootPinningSize q m) H ∧
        ¬ ∃ labels : U → Option (Fin q), ValidRootLabelling A (Q.induce U) labels := by
    by_contra! hn
    exact hnotlocal hn
  obtain ⟨U,hUc,hbad⟩ := hex
  refine ⟨U,hUc,?_⟩
  intro T hT hhom
  exact hbad ((exists_rootClass_hom_iff_rootLabelling A (Q.induce U)).mp ⟨T,hT,hhom⟩)

end SingletonTransfer.Palette
