module

public import SingletonTransfer.Palette.RootRepairBlocks
public import SingletonTransfer.Palette.CoordinateDegreePushforward
public import SingletonTransfer.Weighted.AlignedSampling

/-! Literal original color sets and a deficient relation on the actual
data set, with the quantitative conclusions of manuscript Lemma 5.7. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open scoped BigOperators
open WeightedKernel
universe u v w
variable {ι : Type u} {W : ι → Type v} {V : Type w} [Fintype V]
attribute [local instance] Classical.propDecidable

structure ManuscriptStableBlocks (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    (Q : Palette 3 V) (μ : V → ℝ) (a ρ s : ℝ) where
  root : Fin q → Finset V
  data : Finset V
  relation : Palette 3 data
  relation_subset : relation.tuples ⊆ (Q.induce data).tuples
  deficient : Deficient A relation
  root_disjoint : ∀ i j, i ≠ j → Disjoint (root i) (root j)
  root_data_disjoint : ∀ i, Disjoint (root i) data
  root_pos : ∀ i, 0 < mass μ (root i)
  root_close : ∀ i, |mass μ (root i)-s/(q : ℝ)| ≤ 2*ρ
  data_lower : 1/(2*Real.sqrt (q : ℝ)) ≤ mass μ data
  data_degree : relation.CoordinateDegreeAtLeast (normalizedRestriction μ data) (a-(q : ℝ)*ρ^2)
  root_missing : ∀ i, ∀ x ∈ root i, ∀ t : Fin 3,
    mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ data))
      (fun z => if Fin.insertNth t x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0)
        ≤ 36*(q : ℝ)^2*ρ
  cross_nonneighbor : ∀ i j, i ≠ j → ∀ x ∈ root i,
    mass μ ((root j).filter fun y => ¬ Q.Cooccurs x y) ≤
      (27*(q : ℝ)^3*ρ)*mass μ (root j)

theorem manuscriptStableBlocks_of_core
    (A : ∀ i, Palette 3 (W i)) {q : ℕ} (hq : 0 < q)
    (Q : Palette 3 V) (μ : V → ℝ) (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    {a ρ s d : ℝ} (C : Finset V) (hC : 0 < mass μ C)
    (R : Palette 3 C) (hR : R.tuples ⊆ (Q.induce C).tuples)
    (labels : C → Option (Fin q)) (hlabels : ValidRootLabelling A R labels)
    (hdegree : R.CoordinateDegreeAtLeast (normalizedRestriction μ C) d)
    (hrootpos : ∀ i, 0 < rootBlockMass (normalizedRestriction μ C) labels i)
    (hclose : ∀ i, |mass μ C*rootBlockMass (normalizedRestriction μ C) labels i-s/(q : ℝ)| ≤ 2*ρ)
    (hdlower : 1/(2*Real.sqrt (q : ℝ)) ≤
      mass μ C*(1-∑ i,rootBlockMass (normalizedRestriction μ C) labels i))
    (hdataNum : dataLinkMixedAvailable (rootBlockMass (normalizedRestriction μ C) labels)+
      (a-(q : ℝ)*ρ^2)*(1-∑ i,rootBlockMass (normalizedRestriction μ C) labels i)^2 ≤ d)
    (hrootNum : ∀ i, rootLinkAvailable (rootBlockMass (normalizedRestriction μ C) labels) i-d ≤
      (36*(q : ℝ)^2*ρ)*(1-∑ j,rootBlockMass (normalizedRestriction μ C) labels j)^2)
    (hcrossNum : ∀ i j, rootLinkAvailable (rootBlockMass (normalizedRestriction μ C) labels) i-d ≤
      (27*(q : ℝ)^3*ρ)*rootBlockMass (normalizedRestriction μ C) labels j*
        (1-∑ r,rootBlockMass (normalizedRestriction μ C) labels r)) :
    Nonempty (ManuscriptStableBlocks A q Q μ a ρ s) := by
  classical
  let ν := normalizedRestriction μ C
  have hν : IsProbabilityWeight ν := isProbabilityWeight_normalizedRestriction hμ.1 C hC
  let E := rootDataColors labels
  let D : Finset V := E.image Subtype.val
  let G (i : Fin q) : Finset V := (rootBlockColors labels i).image Subtype.val
  have hDmass : mass μ D=mass μ C*(1-∑ i,rootBlockMass ν labels i) := by
    rw [show D=E.image Subtype.val from rfl,mass_image_normalizedRestriction μ C hC.ne']
    congr 1
    linarith only [rootDataMass_add_rootBlockMass hν labels]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hDpos : 0 < mass μ D := by
    rw [hDmass]
    exact (by positivity : 0 < 1/(2*Real.sqrt (q : ℝ))).trans_le hdlower
  have hEpos : 0 < mass ν E := by
    have he := mass_image_normalizedRestriction μ C hC.ne' E
    change mass μ D=mass μ C*mass ν E at he
    rw [he] at hDpos
    exact (mul_pos_iff_of_pos_left hC).mp hDpos
  let f : Hom R Q := (Q.induceHom C).comp (homOfSubset hR)
  let eFun : E → D := fun x => ⟨x.val.val,Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩
  have heinj : Function.Injective eFun := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : D => z.val) h
  have hesurj : Function.Surjective eFun := by
    intro x
    obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp x.property
    exact ⟨⟨y,hy⟩,Subtype.ext hxy⟩
  let e : E ≃ D := Equiv.ofBijective eFun ⟨heinj,hesurj⟩
  let P : Palette 3 D := (R.induce E).image e
  have hP : P.tuples ⊆ (Q.induce D).tuples := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := mem_image.mp ht
    apply mem_induce.mpr
    exact f.map_tuple _ (mem_induce.mp hr)
  have hνD : IsProbabilityWeight (normalizedRestriction ν E) :=
    isProbabilityWeight_normalizedRestriction hν.1 E hEpos
  have hweight (x : E) : normalizedRestriction ν E x=μ x.val.val/mass μ D := by
    have he := mass_image_normalizedRestriction μ C hC.ne' E
    change mass μ D=mass μ C*mass ν E at he
    rw [he]
    dsimp only [ν,normalizedRestriction]
    ring
  have hpush : pushWeight e (normalizedRestriction ν E)=normalizedRestriction μ D := by
    funext x
    simp only [pushWeight,Finset.sum_filter,← e.eq_symm_apply,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    rw [hweight]
    have heval : (e.symm x).val.val=x.val := congrArg Subtype.val (e.apply_symm_apply x)
    rw [heval]
    rfl
  have hPdegree : P.CoordinateDegreeAtLeast (normalizedRestriction μ D) (a-(q : ℝ)*ρ^2) := by
    have hd := rootLabel_data_degreeAtLeast R labels hlabels.1 hν hEpos hdegree hdataNum
    have hp := hd.pushWeight ((R.induce E).toImage e) hνD
    change P.CoordinateDegreeAtLeast (pushWeight e (normalizedRestriction ν E)) _ at hp
    rwa [hpush] at hp
  have hGmass (i : Fin q) : mass μ (G i)=mass μ C*rootBlockMass ν labels i :=
    mass_image_normalizedRestriction μ C hC.ne' _
  have hrootmissing (i : Fin q) (x : V) (hx : x ∈ G i) (t : Fin 3) :
      mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ D))
        (fun z => if Fin.insertNth t x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0)
          ≤ 36*(q : ℝ)^2*ρ := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hypos : 0 < ν y := div_pos (hpos _) hC
    have h := rootLabel_missing_data_probability_le R Q f labels hlabels.1 hν hEpos hdegree
      ((mem_rootBlockColors _ _ _).mp hy) hypos (hrootNum i) t
    rw [← hpush]
    unfold mean piWeight
    rw [sum_prod_pushWeight_mul]
    exact h
  have hcross (i j : Fin q) (hij : i ≠ j) (x : V) (hx : x ∈ G i) :
      mass μ ((G j).filter fun y => ¬ Q.Cooccurs x y) ≤
        (27*(q : ℝ)^3*ρ)*mass μ (G j) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hypos : 0 < ν y := div_pos (hpos _) hC
    have h := rootLabel_cross_nonneighbor_mass_le R Q f labels hlabels.1 hν hEpos hdegree
      hij ((mem_rootBlockColors _ _ _).mp hy) hypos (hcrossNum i j)
    calc
      _ = mass μ (((rootBlockColors labels j).filter
          fun z => ¬ Q.Cooccurs y.val z.val).image Subtype.val) := by
        congr 1
        ext z
        simp only [G,Finset.mem_filter,Finset.mem_image]
        constructor
        · rintro ⟨⟨t,ht,rfl⟩,hn⟩
          exact ⟨t,⟨ht,hn⟩,rfl⟩
        · rintro ⟨t,⟨ht,hn⟩,rfl⟩
          exact ⟨⟨t,ht,rfl⟩,hn⟩
      _ = mass μ C*mass ν ((rootBlockColors labels j).filter
          fun z => ¬ Q.Cooccurs y.val z.val) :=
        mass_image_normalizedRestriction μ C hC.ne' _
      _ ≤ mass μ C*((27*(q : ℝ)^3*ρ)*rootBlockMass ν labels j) :=
        mul_le_mul_of_nonneg_left h hC.le
      _ = _ := by rw [hGmass]; ring
  refine ⟨{
    root := G
    data := D
    relation := P
    relation_subset := hP
    deficient := (deficient_image_equiv A (R.induce E) e).mpr hlabels.2
    root_disjoint := ?_
    root_data_disjoint := ?_
    root_pos := fun i => (hGmass i).symm ▸ mul_pos hC (hrootpos i)
    root_close := fun i => (hGmass i).symm ▸ hclose i
    data_lower := hDmass.symm ▸ hdlower
    data_degree := hPdegree
    root_missing := hrootmissing
    cross_nonneighbor := hcross }⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyRoot,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
    have he : z=y := Subtype.ext hzy
    subst z
    exact Finset.disjoint_left.mp (rootBlockColors_disjoint labels hij) hyRoot hz
  · intro i
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,hyRoot,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
    have he : z=y := Subtype.ext hzy
    subst z
    exact Finset.disjoint_left.mp (rootBlockColors_disjoint_data labels i) hyRoot hz

end SingletonTransfer.Palette
