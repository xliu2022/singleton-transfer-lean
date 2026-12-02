module

public import SingletonTransfer.Regularity.EquitableProfileExtraction
public import SingletonTransfer.Regularity.ComplexProfileSampling

/-!
# Cleaning actual locally regular profile systems

Complex counting gives the local profile-volume bounds. Actual bad-clique
mass is then converted into local bad-profile fractions, whose exact
uniform marginals yield one common global label choice and a clean index
subset. Every selected local profile has a real vertex realization; a
single global vertex realization is neither assumed nor asserted.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

private theorem le_div_card_transport {T : Type u} {F₁ F₂ : Fintype T}
    {x c : ℝ} (h : x ≤ c / (@Fintype.card T F₁ : ℝ)) :
    x ≤ c / (@Fintype.card T F₂ : ℝ) := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  cases hF
  exact h

private theorem fraction_le_transport {T : Type u} {F₁ F₂ : Fintype T}
    {B : Finset T} {b : ℝ} (h : @ProfileMass.fraction T F₁ B ≤ b) :
    @ProfileMass.fraction T F₂ B ≤ b := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  cases hF
  exact h

private theorem filter_count_le_transport {T : Type u} {F₁ F₂ G₁ G₂ : Fintype T}
    {p : T → Prop} {D₁ D₂ : DecidablePred p} {η : ℝ}
    (h : ((@Finset.filter T p D₁ (@Finset.univ T F₁)).card : ℝ) ≤
      η * @Fintype.card T G₁) :
    ((@Finset.filter T p D₂ (@Finset.univ T F₂)).card : ℝ) ≤
      η * @Fintype.card T G₂ := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  have hG : G₁ = G₂ := Subsingleton.elim _ _
  have hD : D₁ = D₂ := Subsingleton.elim _ _
  cases hF
  cases hG
  cases hD
  exact h

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {s k m : ℕ} {a : ℕ → ℕ}

/-- Counts on the actual constituent systems supply both the cleaning
budget and the local realizations of the selected labels. -/
theorem exists_clean_profile_subset_of_regularCells
    (P : Labeling V s a)
    (q : ∀ e : Face k I, Finset e.val → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ e : Face k I, ∀ X : Finset e.val,
      2 ≤ X.card → X.card ≤ s → 0 < q e X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hreg : ∀ e : Face k I, RegularCells (P.restrict e.val) (q e) δ)
    {σ β : ℝ} (hσ : σ < 1)
    (hcount : (∑ j ∈ Finset.Icc 2 s, (k.choose j : ℝ) * δ j) ≤
      σ / (∏ j ∈ Finset.Icc 2 s, (a j : ℝ) ^ k.choose j))
    (B : ∀ e : Face k I, Finset (Profile e.val s a)) (η : Face k I → ℝ)
    (hmass : ∀ e : Face k I,
      ((Finset.univ.filter fun x : LocalVertices V e.val =>
        ofAssignment (P.restrict e.val) x ∈ B e).card : ℝ) ≤
        η e * Fintype.card (LocalVertices V e.val))
    (htotal : (∑ e : Face k I, η e) ≤ β * ((Fintype.card I).choose k : ℝ))
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I)
    (hclean : (m.choose k : ℝ) * (β / (1 - σ)) < 1) :
    ∃ p : Profile I s a, ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S →
        (fiber (P.restrict e.val) (restrictProfile p e.val)).Nonempty ∧
          restrictProfile p e.val ∉ B e := by
  have ha' : ∀ j ∈ Finset.Icc 1 s, 0 < a j := by
    intro j hj
    by_cases hj1 : j = 1
    · simpa only [hj1, ha1] using (Nat.zero_lt_succ 0)
    · apply ha
      have ht := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, ht.2⟩
  have hbudget (e : Face k I) :
      (∑ j ∈ Finset.Icc 2 s, ((Fintype.card e.val).choose j : ℝ) * δ j) ≤
        σ / Fintype.card (Profile e.val s a) := by
    have hc : Fintype.card (Profile e.val s a) =
        ∏ j ∈ Finset.Icc 2 s, a j ^ (Fintype.card e.val).choose j := by
      simpa only [Fintype.card_eq_nat_card] using card_profile_from_two e.val s a ha1
    rw [hc]
    simpa only [Fintype.card_coe, e.property, Nat.cast_prod, Nat.cast_pow] using hcount
  have hb (e : Face k I) : ProfileMass.fraction (B e) ≤ η e / (1 - σ) := by
    have h := bad_profile_fraction_le_of_regularCells
      (P.restrict e.val) (q e) δ ha1 ha (hq e) hδ (hreg e) hσ
      (le_div_card_transport (hbudget e)) (B e)
      (filter_count_le_transport (T := LocalVertices V e.val)
        (η := η e) (p := fun x => ofAssignment (P.restrict e.val) x ∈ B e) (hmass e))
    exact fraction_le_transport h
  have hfractions : (∑ e : Face k I, ProfileMass.fraction (B e)) ≤
      (β / (1 - σ)) * ((Fintype.card I).choose k : ℝ) := by
    calc
      _ ≤ ∑ e : Face k I, η e / (1 - σ) :=
        Finset.sum_le_sum fun e _ => hb e
      _ = (∑ e : Face k I, η e) / (1 - σ) := (Finset.sum_div _ _ _).symm
      _ ≤ (β * ((Fintype.card I).choose k : ℝ)) / (1 - σ) :=
        div_le_div_of_nonneg_right htotal (sub_pos.mpr hσ).le
      _ = _ := by ring
  obtain ⟨p, S, hS, hp⟩ := exists_profile_subset_avoiding_bad_profiles
    ha' B hkm hmn hfractions hclean
  refine ⟨p, S, hS, ?_⟩
  intro e he
  exact ⟨fiber_nonempty_of_regularCells (P.restrict e.val) (q e) δ
    ha1 ha (hq e) hδ (hreg e) hσ
    (le_div_card_transport (hbudget e)) _, hp e he⟩

/-- For equal nonempty clusters, one actual total bad-assignment count
supplies the entire cleaning budget, with no normalized local masses as inputs. -/
theorem exists_clean_profile_subset_of_total_bad_count
    (P : Labeling V s a)
    (q : ∀ e : Face k I, Finset e.val → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ e : Face k I, ∀ X : Finset e.val,
      2 ≤ X.card → X.card ≤ s → 0 < q e X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hreg : ∀ e : Face k I, RegularCells (P.restrict e.val) (q e) δ)
    {σ β : ℝ} (hσ : σ < 1)
    (hcount : (∑ j ∈ Finset.Icc 2 s, (k.choose j : ℝ) * δ j) ≤
      σ / (∏ j ∈ Finset.Icc 2 s, (a j : ℝ) ^ k.choose j))
    (B : ∀ e : Face k I, Finset (Profile e.val s a))
    (n : ℕ) (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (htotal : (∑ e : Face k I,
      ((Finset.univ.filter fun x : LocalVertices V e.val =>
        ofAssignment (P.restrict e.val) x ∈ B e).card : ℝ)) ≤
      β * ((Fintype.card I).choose k : ℝ) * (n : ℝ) ^ k)
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I)
    (hclean : (m.choose k : ℝ) * (β / (1 - σ)) < 1) :
    ∃ p : Profile I s a, ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S →
        (fiber (P.restrict e.val) (restrictProfile p e.val)).Nonempty ∧
          restrictProfile p e.val ∉ B e := by
  have hN (e : Face k I) : Fintype.card (LocalVertices V e.val) = n ^ k := by
    calc
      _ = ∏ i : e.val, Fintype.card (V i.val) := by
        convert LocalVertices.card (V := V) e.val using 1
      _ = _ := by simp only [hsize, Finset.prod_const, Finset.card_univ,
        Fintype.card_coe, e.property]
  have hpow : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) _
  let η (e : Face k I) : ℝ :=
    ((Finset.univ.filter fun x : LocalVertices V e.val =>
      ofAssignment (P.restrict e.val) x ∈ B e).card : ℝ) / (n : ℝ) ^ k
  have hmass (e : Face k I) :
      ((Finset.univ.filter fun x : LocalVertices V e.val =>
        ofAssignment (P.restrict e.val) x ∈ B e).card : ℝ) ≤
      η e * Fintype.card (LocalVertices V e.val) := by
    rw [hN, Nat.cast_pow]
    dsimp only [η]
    rw [div_mul_cancel₀ _ hpow.ne']
  have hη : (∑ e : Face k I, η e) ≤ β * ((Fintype.card I).choose k : ℝ) := by
    simp only [η, ← Finset.sum_div]
    exact (div_le_iff₀ hpow).mpr htotal
  exact exists_clean_profile_subset_of_regularCells P q δ ha1 ha hq hδ hreg
    hσ hcount B η hmass hη hkm hmn hclean

end SingletonTransfer.Regularity.ComplexPartition
