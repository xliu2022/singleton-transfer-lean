module

public import SingletonTransfer.Regularity.RankExtension
public import SingletonTransfer.Regularity.ComplexProfileSampling
public import SingletonTransfer.Regularity.LocalTopProfileRead

/-!
# Exact independent coordinates of one hierarchy rank

A full profile is exactly a lower profile together with one independent
label on each new top face. This actual equivalence is used both for
common lower-profile cleaning and for coherent reduced constituents.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v} {r : ℕ} {a : ℕ → ℕ}

/-- Keep the entire lower profile and attach independent top-face labels. -/
def extendProfile (p : Profile I r a) (χ : Face (r + 1) I → Fin (a (r + 1))) :
    Profile I (r + 1) a := fun Y =>
  if h : Y.val.card ≤ r then
    p ⟨Y.val, (mem_completeFaces r Y.val).mpr
      ⟨((mem_completeFaces (r + 1) Y.val).mp Y.property).1, h⟩⟩
  else
    let he : Y.val.card = r + 1 := by
      have := ((mem_completeFaces (r + 1) Y.val).mp Y.property).2
      omega
    Fin.cast (congrArg a he.symm) (χ ⟨Y.val, he⟩)

/-- Every specified lower coordinate is kept literally. -/
@[simp] theorem extendProfile_lower (p : Profile I r a)
    (χ : Face (r + 1) I → Fin (a (r + 1))) (Y : ↥(completeFaces (I := I) r)) :
    extendProfile p χ (rankFaceIncl (Nat.le_succ r) Y) = p Y := by
  have hY := ((mem_completeFaces r Y.val).mp Y.property).2
  dsimp only [extendProfile]
  split
  · rfl
  · rename_i h
    exact (h hY).elim

/-- The added top label is exactly the chosen coordinate. -/
@[simp] theorem topProfileLabel_extendProfile (p : Profile I r a)
    (χ : Face (r + 1) I → Fin (a (r + 1))) (e : Face (r + 1) I) :
    topProfileLabel (extendProfile p χ) e = χ e := by
  have hnot : ¬ e.val.card ≤ r := by rw [e.property]; omega
  apply Fin.ext
  simp only [topProfileLabel, extendProfile, hnot, ↓reduceDIte, Fin.val_cast]

@[simp] theorem truncateProfile_extendProfile (p : Profile I r a)
    (χ : Face (r + 1) I → Fin (a (r + 1))) :
    truncateProfile (extendProfile p χ) (Nat.le_succ r) = p := by
  funext Y
  exact extendProfile_lower p χ Y

/-- All original coordinates are recovered from the lower and top parts. -/
@[simp] theorem extendProfile_truncate_top (p : Profile I (r + 1) a) :
    extendProfile (truncateProfile p (Nat.le_succ r)) (topProfileLabel p) = p := by
  funext Y
  unfold extendProfile
  split
  · rfl
  · apply Fin.ext
    rfl

/-- The exact product decomposition of full independent profiles. -/
def profileRankEquiv : Profile I (r + 1) a ≃
    Profile I r a × (Face (r + 1) I → Fin (a (r + 1))) where
  toFun p := (truncateProfile p (Nat.le_succ r), topProfileLabel p)
  invFun p := extendProfile p.1 p.2
  left_inv := extendProfile_truncate_top
  right_inv p := by
    apply Prod.ext
    · exact truncateProfile_extendProfile p.1 p.2
    · funext e
      exact topProfileLabel_extendProfile p.1 p.2 e

@[simp] theorem profileRankEquiv_symm_apply
    (p : Profile I r a) (χ : Face (r + 1) I → Fin (a (r + 1))) :
    (profileRankEquiv (I := I) (r := r) (a := a)).symm (p, χ) =
      extendProfile p χ := rfl

/-- Lower labels and top labels together are exactly the actual relation. -/
theorem mem_relation_extendProfile [∀ i, Fintype (V i)]
    (P : Labeling V (r + 1) a) (p : Profile I r a)
    (χ : Face (r + 1) I → Fin (a (r + 1))) (X : Finset I)
    (x : LocalVertices V X) :
    x ∈ relation P (extendProfile p χ) X ↔
      x ∈ relation (P.truncate (Nat.le_succ r)) p X ∧
        ∀ e : Face (r + 1) I, ∀ he : e.val ⊆ X,
          P.topLabel e (LocalVertices.restrict he x) = χ e := by
  rw [mem_relation, mem_relation]
  constructor
  · intro h
    constructor
    · intro Y hY
      have hread := h (rankFaceIncl (Nat.le_succ r) Y) hY
      rw [extendProfile_lower] at hread
      exact hread
    · intro e he
      have hread := congrArg (Fin.cast (congrArg a e.property)) (h (topFace e) he)
      change P.topLabel e (LocalVertices.restrict he x) =
        topProfileLabel (extendProfile p χ) e at hread
      simpa only [topProfileLabel_extendProfile] using hread
  · rintro ⟨hlower, htop⟩ Y hY
    by_cases hc : Y.val.card ≤ r
    · let Z : ↥(completeFaces (I := I) r) := ⟨Y.val,
        (mem_completeFaces r Y.val).mpr
          ⟨((mem_completeFaces (r + 1) Y.val).mp Y.property).1, hc⟩⟩
      have hread := hlower Z hY
      rw [show extendProfile p χ Y = p Z by
        simp only [extendProfile, hc, ↓reduceDIte]
        rfl]
      exact hread
    · have ht : Y.val.card = r + 1 := by
        have := ((mem_completeFaces (r + 1) Y.val).mp Y.property).2
        omega
      have hread := htop ⟨Y.val, ht⟩ hY
      apply Fin.ext
      simpa only [Labeling.topLabel, topFace, Fin.val_cast, extendProfile,
        hc, ↓reduceDIte] using congrArg Fin.val hread

end SingletonTransfer.Regularity.ComplexPartition
