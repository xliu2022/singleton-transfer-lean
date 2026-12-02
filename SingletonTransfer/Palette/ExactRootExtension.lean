module

public import SingletonTransfer.Palette.ExactRootLabelWitnesses
public import SingletonTransfer.Palette.RootRepairOutsideTests

/-! Extending root labels with the literal manuscript witness counts.
The geometric assumptions concern actual blocks and actual missing pairs. -/

@[expose] public section

namespace SingletonTransfer.Palette

def manuscriptRootAnchorBound (q p : ℕ) : ℕ := q*p+q.choose 2
def manuscriptRootBlockBound (q p : ℕ) : ℕ := q*p+q^2
def manuscriptRootLabelBound (q p : ℕ) : ℕ := p+q*(manuscriptRootBlockBound q p+1)+1
def manuscriptRootExtensionBound (q p h : ℕ) : ℕ :=
  manuscriptRootAnchorBound q p+h*manuscriptRootLabelBound q p+
    3*manuscriptRootBlockBound q p+3

noncomputable section
open scoped BigOperators
open Finset WeightedKernel
universe u v w
variable {q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}
attribute [local instance] Classical.propDecidable

def rootLabelsOfBlocks (G : Fin q → Finset V) (x : V) : Option (Fin q) :=
  if h : ∃ i, x ∈ G i then some h.choose else none

omit [Fintype V] in
theorem rootLabelsOfBlocks_eq_some_iff (G : Fin q → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (x : V) (i : Fin q) :
    rootLabelsOfBlocks G x=some i ↔ x ∈ G i := by
  classical
  unfold rootLabelsOfBlocks
  split
  · rename_i h
    constructor
    · intro hi
      have he := Option.some.inj hi
      exact he ▸ h.choose_spec
    · intro hx
      have he : h.choose=i := by
        by_contra hi
        exact Finset.disjoint_left.mp (hdisj _ _ hi) h.choose_spec hx
      exact congrArg some he
  · rename_i h
    constructor
    · intro hi
      cases hi
    · intro hx
      exact (h ⟨i,hx⟩).elim

theorem rootBlockMass_rootLabelsOfBlocks (G : Fin q → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (μ : V → ℝ) (i : Fin q) :
    rootBlockMass μ (rootLabelsOfBlocks G) i = mass μ (G i) := by
  unfold rootBlockMass
  congr 1
  ext x
  exact (mem_rootBlockColors _ _ _).trans (rootLabelsOfBlocks_eq_some_iff G hdisj x i)

theorem missing_data_probability_le_of_root_avoidance (Q : Palette 3 V)
    (ρ : V → Option (Fin q)) (hnr : NoRepeatedRootLabels Q ρ)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (D : Finset V)
    (hD : 0 < mass μ D) (hdata : ∀ y ∈ D, ρ y=none)
    (x : V) (i : Fin q) (havoid : ∀ y, ρ y=some i → ¬ Q.Cooccurs x y)
    {β ζ : ℝ} (hbound : rootLinkAvailable (rootBlockMass μ ρ) i-β ≤ ζ*mass μ D^2)
    (s : Fin 3) (hdegree : β ≤ conditionalDegree Q μ s x) :
    mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ D))
      (fun z => if Fin.insertNth s x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0) ≤ ζ := by
  let T := fixedLinkTemplate s x (rootAvailablePairs Q ρ s i)
  have hsub : Q.tuples ⊆ T.tuples := subset_fixedLinkTemplate Q s x _
    (link_subset_rootAvailablePairs Q ρ hnr s x i havoid)
  have hallowed (y : V) (hy : y ∈ D) (z : V) (hz : z ∈ D) :
      Fin.insertNth s x ![y,z] ∈ T.tuples := by
    apply (insertNth_mem_fixedLinkTemplate s x _ ![y,z]).mpr
    exact data_pair_mem_rootAvailablePairs Q ρ s i (hdata y hy) (hdata z hz)
  have hrect := square_missing_probability_mul_mass_le Q T hsub hμ.1 D hD s x hallowed
  have htemplate : conditionalDegree T μ s x=rootLinkAvailable (rootBlockMass μ ρ) i := by
    rw [conditionalDegree_fixedLinkTemplate,mass_rootAvailablePairs Q ρ hμ]
  rw [htemplate] at hrect
  apply (mul_le_mul_iff_of_pos_left (sq_pos_of_pos hD)).mp
  nlinarith only [hrect,hbound,hdegree]

theorem exists_valid_root_labels_at_manuscript_bound
    (A : ∀ i, Palette 3 (W i)) [∀ i, Fintype (W i)]
    (hA : ∀ i, (A i).tuples.Nonempty) {H : ℕ} (hH : 3 ≤ H)
    (hsize : ∀ i, Fintype.card (W i) ≤ H)
    (Q : Palette 3 V) (hQ : Q.Rainbow) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    {β ζ e : ℝ} (hdegree : Q.CoordinateDegreeAtLeast μ β)
    (G : Fin q → Finset V) (D : Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (hGD : ∀ i, Disjoint (G i) D)
    (hG : ∀ i, 0 < mass μ (G i)) (hD : 0 < mass μ D)
    (hroot : ∀ i, ∀ x ∈ G i, ∀ s : Fin 3,
      mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ D))
        (fun z => if Fin.insertNth s x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0) ≤ ζ)
    (he : 0 ≤ e) (hbudget : ((q : ℝ)+1)*e < 1)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ G i,
      mass μ ((G j).filter fun y => ¬ Q.Cooccurs x y) ≤ e*mass μ (G j))
    (htwo : ∀ i j, i ≠ j → (1-(mass μ (G i)+mass μ (G j)))^2 < β)
    (havailable : ∀ i, rootLinkAvailable (fun j => mass μ (G j)) i-β ≤ ζ*mass μ D^2)
    {p : ℕ}
    (hpin : ∀ x : V,
      (∀ s : Fin 3, mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ D))
        (fun z => if Fin.insertNth s x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0) ≤ ζ) →
      ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x)
    (hlocal : LocallyRootLabelled A Q q (manuscriptRootExtensionBound q p H)) :
    ∃ labels : V → Option (Fin q), ValidRootLabelling A Q labels := by
  classical
  let S := manuscriptRootAnchorBound q p
  let K := manuscriptRootBlockBound q p
  let J := manuscriptRootLabelBound q p
  let M := manuscriptRootExtensionBound q p H
  have hrootpin (i : Fin q) (x : V) (hx : x ∈ G i) :
      ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x := hpin x (hroot i x hx)
  have hqbudget : (q : ℝ)*e < 1 := by nlinarith only [hbudget,he]
  obtain ⟨a,ha,hacross⟩ := exists_pairwise_shadow_transversal Q hμ.1 G hG he hqbudget hcross
  obtain ⟨R,hRa,hRbase⟩ := exists_root_anchor_system_exact A Q a (fun i => hrootpin i (a i) (ha i)) hacross
  have hRaG (i : Fin q) : R.anchor i ∈ G i := by rw [hRa]; exact ha i
  have hclass (i : Fin q) (x : V) (hx : x ∈ G i) :
      ∃ U : Finset V, U.card ≤ K ∧ x ∈ U ∧ R.Fixes U x (some i) :=
    R.exists_block_witness_exact hμ.1 G hG hRaG he hbudget hcross hrootpin i x hx
  have hbase : R.base.card ≤ S := hRbase
  have hind : ∀ i, ∀ x ∈ G i, ∀ y ∈ G i, ¬ Q.Cooccurs x y := by
    intro i x hx y hy
    obtain ⟨U,hUc,_,hUf⟩ := hclass i x hx
    obtain ⟨T,hTc,_,hTf⟩ := hclass i y hy
    have hbound : S+2*K+3 ≤ M := by dsimp only [M,manuscriptRootExtensionBound]; change S+2*K+3 ≤ S+H*J+3*K+3; omega
    exact R.not_cooccurs_of_same_witnesses hbase hbound hlocal hUc hTc hUf hTf
  let avoids (x : V) (i : Fin q) : Prop := ∀ y ∈ G i, ¬ Q.Cooccurs x y
  have hunique (x : V) (i j : Fin q) (hi : avoids x i) (hj : avoids x j) : i=j := by
    by_contra hij
    have hu : ∀ y ∈ G i ∪ G j, ¬ Q.Cooccurs x y := by
      intro y hy
      rcases mem_union.mp hy with hy | hy
      · exact hi y hy
      · exact hj y hy
    have hupper := conditionalDegree_le_square_compl_mass Q hμ 0 x (G i ∪ G j) hu
    have hmass : mass μ (G i ∪ G j)=mass μ (G i)+mass μ (G j) := Finset.sum_union (hdisj i j hij)
    rw [hmass] at hupper
    exact (not_lt_of_ge ((hdegree 0 x (hpos x)).trans hupper)) (htwo i j hij)
  let labels (x : V) : Option (Fin q) :=
    if h : ∃ i, avoids x i then some h.choose else none
  have hlabel (x : V) (i : Fin q) (hi : avoids x i) : labels x=some i := by
    have h : ∃ j, avoids x j := ⟨i,hi⟩
    dsimp only [labels]
    rw [dite_eq_left h]
    exact congrArg some (hunique x _ i h.choose_spec hi)
  let σ := rootLabelsOfBlocks G
  have hσ (x : V) (i : Fin q) : σ x=some i ↔ x ∈ G i := rootLabelsOfBlocks_eq_some_iff G hdisj x i
  have hσnr : NoRepeatedRootLabels Q σ := by
    intro t ht i j r hi hj
    by_contra hij
    exact hind r (t i) ((hσ _ _).mp hi) (t j) ((hσ _ _).mp hj)
      ⟨t,ht,i,j,hij,rfl,rfl⟩
  have hσD (x : V) (hx : x ∈ D) : σ x=none := by
    cases hl : σ x with
    | none => rfl
    | some i => exact (Finset.disjoint_left.mp (hGD i) ((hσ x i).mp hl) hx).elim
  have hmissing (x : V) (i : Fin q) (hi : avoids x i) (s : Fin 3) :
      mean (piWeight (fun _ : Fin 2 => normalizedRestriction μ D))
        (fun z => if Fin.insertNth s x ![(z 0).val,(z 1).val] ∉ Q.tuples then (1 : ℝ) else 0) ≤ ζ := by
    apply missing_data_probability_le_of_root_avoidance Q σ hσnr hμ D hD hσD x i
      (fun y hy => hi y ((hσ y i).mp hy)) ?_ s (hdegree s x (hpos x))
    have heq : rootBlockMass μ σ=(fun j => mass μ (G j)) :=
      funext (rootBlockMass_rootLabelsOfBlocks G hdisj μ)
    rw [heq]
    exact havailable i
  have hwitness (x : V) : ∃ U : Finset V, U.card ≤ J ∧ x ∈ U ∧ R.Fixes U x (labels x) := by
    apply R.exists_witness_of_neighbors_sharp
    · intro hl
      have hex : ∃ i, avoids x i := by
        by_contra hn
        exact hl (by simp only [labels,hn,dite_false])
      obtain ⟨i,hi⟩ := hex
      exact hpin x (hmissing x i hi)
    · intro j hlj
      have hex : ∃ y ∈ G j, Q.Cooccurs x y := by
        by_contra! hn
        exact hlj (hlabel x j hn)
      obtain ⟨y,hy,hxy⟩ := hex
      obtain ⟨U,hUc,hUm,hUf⟩ := hclass j y hy
      exact ⟨y,U,hUc,hUm,hUf,hxy⟩
  refine ⟨labels,?_⟩
  apply validRootLabelling_of_bounded_anchor_witnesses A hA hH hsize Q hQ
    R.base hbase R.anchor R.forced labels hwitness ?_ hlocal
  change S+H*J ≤ S+H*J+3*K+3
  omega

end
end SingletonTransfer.Palette
