module

public import SingletonTransfer.Palette.RootAnchorSystems
public import SingletonTransfer.Palette.AnchoredRootLabelling
public import SingletonTransfer.Palette.ShadowSelection

/-!
# Bounded canonical labels on the surviving root blocks

A common neighbor of a root color and all but one anchor gives a direct
label witness. Uniting these witnesses identifies the original color.
Local satisfiability then proves that each root block is independent in
the shadow of the original palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}

attribute [local instance] Classical.propDecidable

def rootClassWitnessBound (q p : ℕ) : ℕ := p + 1 + q * (p + 3 * q + 3)

theorem RootAnchorSystem.exists_block_witness
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (G : Fin q → Finset V)
    (hG : ∀ i, 0 < mass μ (G i)) (ha : ∀ i, R.anchor i ∈ G i)
    {e : ℝ} (he : 0 ≤ e) (hbudget : ((q : ℝ) + 1) * e < 1)
    (hcross : ∀ i j, i ≠ j → ∀ x ∈ G i,
      mass μ ((G j).filter fun y => ¬ Q.Cooccurs x y) ≤ e * mass μ (G j))
    {p : ℕ}
    (hpin : ∀ i, ∀ x ∈ G i, ∃ S : Finset V,
      S.card ≤ p ∧ x ∈ S ∧ RootForcedOn A q Q S x)
    (i : Fin q) (x : V) (hx : x ∈ G i) :
    ∃ S : Finset V, S.card ≤ rootClassWitnessBound q p ∧ x ∈ S ∧ R.Fixes S x (some i) := by
  apply R.exists_witness_of_neighbors x (some i) (fun _ => hpin i x hx)
  intro j hij
  have hij' : i ≠ j := by simpa only [ne_eq, Option.some.injEq] using hij
  let S := insert x ((Finset.univ.erase j).image R.anchor)
  have hSc : S.card ≤ q + 1 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (by simp)) 1)
  have hbad (y : V) (hy : y ∈ S) :
      mass μ ((G j).filter fun z => ¬ Q.Cooccurs y z) ≤ e * mass μ (G j) := by
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact hcross i j hij' _ hx
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      exact hcross k j (Finset.mem_erase.mp hk).1 _ (ha k)
  have hsmall : (S.card : ℝ) * e < 1 := by
    have hc : (S.card : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast hSc
    exact (mul_le_mul_of_nonneg_right hc he).trans_lt hbudget
  obtain ⟨y, hy, hneighbor⟩ := exists_common_shadow_neighbor Q hμ (G j) S (hG j) hbad hsmall
  have hdir (k : Fin q) (hkj : k ≠ j) : Q.Cooccurs y (R.anchor k) := by
    apply Cooccurs.symm
    apply hneighbor
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ _⟩, rfl⟩
  obtain ⟨F, hFc, _, hFfix⟩ := R.exists_direct_witness (hpin j y hy) hdir
  exact ⟨y, F, hFc, hFfix, hneighbor x (Finset.mem_insert_self _ _)⟩

omit [Fintype V] in
/-- Local validity prohibits any actual tuple joining two colors forced
to the same canonical root name. -/
theorem RootAnchorSystem.not_cooccurs_of_same_witnesses
    {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} (R : RootAnchorSystem A Q q)
    {b K M : ℕ} (hB : R.base.card ≤ b) (hsize : b + 2 * K + 3 ≤ M)
    (hlocal : LocallyRootLabelled A Q q M)
    {x y : V} {i : Fin q} {S T : Finset V}
    (hSc : S.card ≤ K) (hTc : T.card ≤ K)
    (hS : R.Fixes S x (some i)) (hT : R.Fixes T y (some i)) :
    ¬ Q.Cooccurs x y := by
  classical
  intro hxy
  obtain ⟨E, hEc, _, _, hEx⟩ := hxy.exists_bounded_on
  let U := R.base ∪ (S ∪ (T ∪ E))
  have hBU : R.base ⊆ U := Finset.subset_union_left
  have hSU : R.base ∪ S ⊆ U := Finset.union_subset hBU
    (Finset.subset_union_left.trans Finset.subset_union_right)
  have hTU : R.base ∪ T ⊆ U := Finset.union_subset hBU
    (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_right))
  have hEU : E ⊆ U :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)
  have hUc : U.card ≤ M := by
    have h1 := Finset.card_union_le R.base (S ∪ (T ∪ E))
    have h2 := Finset.card_union_le S (T ∪ E)
    have h3 := Finset.card_union_le T E
    dsimp only [U]
    omega
  obtain ⟨ρ, hρ⟩ := exists_validRootOn_of_local hlocal U hUc
  have hx := hS ρ (hρ.mono hSU)
  have hy := hT ρ (hρ.mono hTU)
  have hi := R.forced i ρ (hρ.mono hBU)
  cases hl : ρ (R.anchor i) with
  | none => exact hi hl
  | some a =>
    exact ((hEx.mono hEU).root_labels_ne hρ (hx.trans hl) (hy.trans hl)) rfl

end SingletonTransfer.Palette
