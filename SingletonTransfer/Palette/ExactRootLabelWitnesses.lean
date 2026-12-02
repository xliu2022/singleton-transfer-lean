module

public import SingletonTransfer.Palette.ExactRootAnchorWitnesses
public import SingletonTransfer.Palette.RootBlockWitnesses

/-! Sharp witness counts for identifying every root-block color and every
outside color relative to a common root anchor system. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette
open scoped BigOperators
open Finset WeightedKernel
universe u v w
variable {q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
theorem RootAnchorSystem.exists_witness_from_neighbors_exact
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    (x : V) (l : Option (Fin q)) {p K : ℕ}
    (U : Finset V) (hUc : U.card ≤ p) (hUm : x ∈ U)
    (hUf : l ≠ none → RootForcedOn A q Q U x)
    (hneighbor : ∀ j, l ≠ some j → ∃ y : V, ∃ S : Finset V,
      S.card ≤ K ∧ y ∈ S ∧ R.Fixes S y (some j) ∧ Q.Cooccurs x y) :
    ∃ F : Finset V,
      F.card ≤ p+(univ.filter fun j : Fin q => l ≠ some j).card*(K+1) ∧
      x ∈ F ∧ R.Fixes F x l := by
  classical
  let active := univ.filter fun j : Fin q => l ≠ some j
  have hex (j : active) : ∃ y : V, ∃ S : Finset V,
      S.card ≤ K ∧ y ∈ S ∧ R.Fixes S y (some j.val) ∧ Q.Cooccurs x y :=
    hneighbor j.val (mem_filter.mp j.property).2
  choose y S hSc hSm hSf hxy using hex
  have hcomplete (j : active) : ∃ c : V, CooccursOn Q {x,y j,c} x (y j) :=
    (hxy j).exists_single_completion
  choose c hc using hcomplete
  let E (j : active) := insert (c j) (S j)
  let F := U ∪ univ.biUnion E
  have hUF : U ⊆ F := subset_union_left
  have hEF (j : active) : E j ⊆ F := by
    intro z hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,hz⟩)
  have hSF (j : active) : S j ⊆ F := subset_insert _ _ |>.trans (hEF j)
  have hFc : F.card ≤ p+active.card*(K+1) := by
    have hE : (univ.biUnion E).card ≤ active.card*(K+1) := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _j : active, (K+1) := sum_le_sum fun j _ =>
          (card_insert_le _ _).trans (Nat.add_le_add_right (hSc j) 1)
        _ = _ := by simp
    exact (card_union_le _ _).trans (Nat.add_le_add hUc hE)
  refine ⟨F,hFc,hUF hUm,?_⟩
  intro ρ hρ
  obtain ⟨r,hr,ha⟩ := root_anchor_labels_bijective A Q R.base R.anchor
    R.forced R.cross (hρ.mono subset_union_left)
  have hne (j : Fin q) (hlj : l ≠ some j) : ρ x ≠ ρ (R.anchor j) := by
    let jj : active := ⟨j,mem_filter.mpr ⟨mem_univ _,hlj⟩⟩
    have hfix := hSf jj ρ (hρ.mono (union_subset_union_right (hSF jj)))
    have hpair : CooccursOn Q (R.base ∪ F) x (y jj) := by
      apply (hc jj).mono
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact mem_union_right _ (hUF hUm)
      · exact mem_union_right _ (hSF jj (hSm jj))
      · exact mem_union_right _ (hEF jj (mem_insert_self _ _))
    intro heq
    have hforced := R.forced j ρ (hρ.mono subset_union_left)
    cases hj : ρ (R.anchor j) with
    | none => exact hforced hj
    | some a =>
      have hx : ρ x=some a := heq.trans hj
      have hy : ρ (y jj)=some a := hfix.trans hj
      exact (hpair.root_labels_ne hρ hx hy) rfl
  cases hl : l with
  | none => exact label_none_of_exclusions ρ R.anchor r hr.2 ha (fun j => hne j (by simp [hl]))
  | some i =>
    apply label_eq_anchor_of_exclusions ρ R.anchor r hr.2 ha
      (hUf (by simp [hl]) ρ (hρ.mono (hUF.trans subset_union_right)))
    intro j hji
    exact hne j (by simpa only [hl,ne_eq,Option.some.injEq] using Ne.symm hji)

theorem RootAnchorSystem.exists_block_witness_exact
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (G : Fin q → Finset V)
    (hG : ∀ i, 0 < mass μ (G i)) (ha : ∀ i, R.anchor i ∈ G i)
    {e : ℝ} (he : 0 ≤ e) (hbudget : ((q : ℝ)+1)*e < 1)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ G i,
      mass μ ((G j).filter fun y => ¬ Q.Cooccurs x y) ≤ e*mass μ (G j))
    {p : ℕ}
    (hpin : ∀ i, ∀ x ∈ G i, ∃ S : Finset V,
      S.card ≤ p ∧ x ∈ S ∧ RootForcedOn A q Q S x)
    (i : Fin q) (x : V) (hx : x ∈ G i) :
    ∃ S : Finset V, S.card ≤ q*p+q^2 ∧ x ∈ S ∧ R.Fixes S x (some i) := by
  classical
  obtain ⟨U,hUc,hUm,hUf⟩ := hpin i x hx
  have hneighbor (j : Fin q) (hij : (some i : Option (Fin q)) ≠ some j) :
      ∃ y : V, ∃ S : Finset V, S.card ≤ p+(q-1) ∧ y ∈ S ∧
        R.Fixes S y (some j) ∧ Q.Cooccurs x y := by
    have hij' : i ≠ j := by simpa only [ne_eq,Option.some.injEq] using hij
    let T := insert x ((univ.erase j).image R.anchor)
    have hTc : T.card ≤ q+1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans (by simp)) 1)
    have hbad (y : V) (hy : y ∈ T) :
        mass μ ((G j).filter fun z => ¬ Q.Cooccurs y z) ≤ e*mass μ (G j) := by
      rcases mem_insert.mp hy with rfl | hy
      · exact hcross i j hij' _ hx
      · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hy
        exact hcross k j (mem_erase.mp hk).1 _ (ha k)
    have hsmall : (T.card : ℝ)*e < 1 := by
      have hc : (T.card : ℝ) ≤ (q : ℝ)+1 := by exact_mod_cast hTc
      exact (mul_le_mul_of_nonneg_right hc he).trans_lt hbudget
    obtain ⟨y,hy,hneighbors⟩ := exists_common_shadow_neighbor Q hμ (G j) T (hG j) hbad hsmall
    have hdir (k : Fin q) (hkj : k ≠ j) : Q.Cooccurs y (R.anchor k) := by
      apply Cooccurs.symm
      apply hneighbors
      exact mem_insert_of_mem (Finset.mem_image.mpr ⟨k,mem_erase.mpr ⟨hkj,mem_univ _⟩,rfl⟩)
    obtain ⟨S,hSc,hSm,hSf⟩ := R.exists_direct_witness_exact (hpin j y hy) hdir
    exact ⟨y,S,hSc,hSm,hSf,hneighbors x (mem_insert_self _ _)⟩
  obtain ⟨S,hSc,hSm,hSf⟩ := R.exists_witness_from_neighbors_exact x (some i) U hUc hUm
    (fun _ => hUf) hneighbor
  refine ⟨S,?_,hSm,hSf⟩
  have hactive : (univ.filter fun j : Fin q => (some i : Option (Fin q)) ≠ some j) =
      univ.erase i := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_erase,and_true,ne_eq,Option.some.injEq]
    exact ne_comm
  rw [hactive] at hSc
  simp only [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at hSc
  have hq : 1 ≤ q := Nat.succ_le_iff.mpr (Nat.zero_le i.val |>.trans_lt i.isLt)
  have hqeq := Nat.sub_add_cancel hq
  apply hSc.trans
  nlinarith only [hqeq]

omit [Fintype V] in
theorem RootAnchorSystem.exists_witness_of_neighbors_sharp
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    (x : V) (l : Option (Fin q)) {p K : ℕ}
    (hpin : l ≠ none → ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x)
    (hneighbor : ∀ j, l ≠ some j → ∃ y : V, ∃ S : Finset V,
      S.card ≤ K ∧ y ∈ S ∧ R.Fixes S y (some j) ∧ Q.Cooccurs x y) :
    ∃ F : Finset V, F.card ≤ p+q*(K+1)+1 ∧ x ∈ F ∧ R.Fixes F x l := by
  classical
  have hU : ∃ U : Finset V, U.card ≤ p+1 ∧ x ∈ U ∧
      (l ≠ none → RootForcedOn A q Q U x) := by
    by_cases hl : l=none
    · exact ⟨{x},by simp,by simp,fun hn => (hn hl).elim⟩
    · obtain ⟨U,hUc,hUm,hUf⟩ := hpin hl
      exact ⟨U,hUc.trans (Nat.le_succ p),hUm,fun _ => hUf⟩
  obtain ⟨U,hUc,hUm,hUf⟩ := hU
  obtain ⟨F,hFc,hFm,hFf⟩ := R.exists_witness_from_neighbors_exact x l U hUc hUm hUf hneighbor
  refine ⟨F,?_,hFm,hFf⟩
  have hactive : (univ.filter fun j : Fin q => l ≠ some j).card ≤ q :=
    card_filter_le _ _ |>.trans_eq (by simp)
  have hmul := Nat.mul_le_mul_right (K+1) hactive
  omega

end SingletonTransfer.Palette
