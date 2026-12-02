module

public import SingletonTransfer.Palette.HigherFaces

/-! # Restricting actual face alphabets without creating new patterns -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v}

def restrictAlphabets (P : FacePalette k A C) (S : ∀ J, Finset (C J)) :
    FacePalette k A (fun J => S J) where
  allowed e := Finset.univ.filter (fun p => mapLocal (fun _ => Subtype.val) p ∈ P.allowed e)

@[simp] theorem mem_restrictAlphabets (P : FacePalette k A C) (S : ∀ J, Finset (C J))
    (e : Face k A) (p : LocalProfile (fun J => S J) e) :
    p ∈ (P.restrictAlphabets S).allowed e ↔ mapLocal (fun _ => Subtype.val) p ∈ P.allowed e := by
  classical
  simp only [restrictAlphabets, Finset.mem_filter, Finset.mem_univ, true_and]

theorem IsClique.of_restrictAlphabets {P : FacePalette k A C} {S : ∀ J, Finset (C J)}
    {U : Finset A} (h : (P.restrictAlphabets S).IsClique U) : P.IsClique U := by
  obtain ⟨p, hp⟩ := h
  refine ⟨mapProfile (fun _ => Subtype.val) p, ?_⟩
  intro e he
  rw [restrict_mapProfile]
  exact (mem_restrictAlphabets P S e _).mp (hp e he)

def liftRetainedProfile (S : ∀ J, Finset (C J)) (hS : ∀ J, (S J).Nonempty)
    (p : Profile C) : Profile (fun J => S J) :=
  fun J => if h : p J ∈ S J then ⟨p J, h⟩ else ⟨(hS J).choose, (hS J).choose_spec⟩

omit [Fintype A] [DecidableEq A] in
theorem mapLocal_liftRetainedProfile (S : ∀ J, Finset (C J)) (hS : ∀ J, (S J).Nonempty)
    (p : Profile C) (e : Face k A) (hp : ∀ J : ProperFace k A, J.val ⊆ e.val → p J ∈ S J) :
    mapLocal (fun _ => Subtype.val) (restrict (fun J => S J) (liftRetainedProfile S hS p) e) =
      restrict C p e := by
  classical
  funext J
  simp [mapLocal, restrict, liftRetainedProfile, hp J.val J.property]

theorem IsClique.restrictAlphabets_of_witness {P : FacePalette k A C}
    (S : ∀ J, Finset (C J)) (hS : ∀ J, (S J).Nonempty) {U : Finset A}
    (p : Profile C) (hp : ∀ e : Face k A, e.val ⊆ U → restrict C p e ∈ P.allowed e)
    (hretained : ∀ J : ProperFace k A, J.val ⊆ U → p J ∈ S J) :
    (P.restrictAlphabets S).IsClique U := by
  refine ⟨liftRetainedProfile S hS p, ?_⟩
  intro e he
  apply (mem_restrictAlphabets P S e _).mpr
  rw [mapLocal_liftRetainedProfile S hS p e (fun J hJ => hretained J (hJ.trans he))]
  exact hp e he

end SingletonTransfer.FacePalette
