module

public import SingletonTransfer.Constructions.RootDegreeSections
public import SingletonTransfer.Palette.RainbowDegreeSampling

/-!
# Collapsing sampled formal roots to an actual distinguished color

At one formal root, every mixed tuple has exactly one root position. If
the corresponding actual two-data tuples are present, collapsing every
formal-root occurrence gives a genuine homomorphism of the rainbow sample
into the original palette.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

universe u v
variable {D : Type u} {V : Type v} [Fintype D] {m : ℕ}

attribute [local instance] Classical.propDecidable

theorem mem_oneRootExtension_cases (P : Palette 3 D)
    {t : Fin 3 → D ⊕ Fin 1} (ht : t ∈ (P.rootExtension 1).tuples) :
    (∃ a ∈ P.tuples, Sum.inl ∘ a = t) ∨
      ∃ s : Fin 3, ∃ a : Fin 2 → D,
        t = Fin.insertNth s (Sum.inr 0) (Sum.inl ∘ a) := by
  rcases mem_rootExtension.mp ht with hdata | ⟨⟨s, r, hr⟩, hdistinct⟩
  · exact Or.inl hdata
  · have hrzero : r = 0 := Subsingleton.elim _ _
    subst r
    have hnot (j : Fin 2) : t (s.succAbove j) ≠ Sum.inr 0 := by
      intro h
      exact s.succAbove_ne j (hdistinct s (s.succAbove j) 0 hr h).symm
    have hdata (j : Fin 2) : ∃ x : D, t (s.succAbove j) = Sum.inl x := by
      cases hx : t (s.succAbove j) with
      | inl x => exact ⟨x, rfl⟩
      | inr r =>
        have hz : r = 0 := Subsingleton.elim _ _
        exact (hnot j (hz ▸ hx)).elim
    choose a ha using hdata
    have hrest : Fin.removeNth s t = Sum.inl ∘ a := funext ha
    have he := Fin.insertNth_self_removeNth s t
    rw [hr, hrest] at he
    exact Or.inr ⟨s, a, he.symm⟩

/-- Send data along its actual map and collapse the formal root to `c`. -/
def collapseOneRoot (f : D → V) (c : V) : D ⊕ Fin 1 → V :=
  Sum.elim f (fun _ => c)

omit [Fintype D] in
@[simp] theorem collapseOneRoot_data (f : D → V) (c : V) (x : D) :
    collapseOneRoot f c (Sum.inl x) = f x := rfl

omit [Fintype D] in
@[simp] theorem collapseOneRoot_root (f : D → V) (c : V) (r : Fin 1) :
    collapseOneRoot f c (Sum.inr r) = c := rfl

/-- An actual map from every sampled formal-root tuple. Sample positions
remain distinct even when several formal roots are collapsed to `c`. -/
def oneRootSampleHom (P : Palette 3 D) (Q : Palette 3 V) (f : Hom P Q) (c : V)
    (σ : Fin m → D ⊕ Fin 1)
    (hmix : ∀ s : Fin 3, ∀ a b : Fin m, a ≠ b → ∀ x y : D,
      σ a = Sum.inl x → σ b = Sum.inl y →
        Fin.insertNth s c ![f x, f y] ∈ Q.tuples) :
    Hom (sampledRainbow (P.rootExtension 1) σ) Q where
  toFun := collapseOneRoot f c ∘ σ
  map_tuple := by
    intro t ht
    obtain ⟨hsource, hinj⟩ := (mem_sampledRainbow (P.rootExtension 1) σ t).mp ht
    rcases mem_oneRootExtension_cases P hsource with ⟨a, ha, hea⟩ | ⟨s, a, hea⟩
    · have he : (collapseOneRoot f c ∘ σ) ∘ t = f ∘ a := by
        rw [Function.comp_assoc, ← hea]
        rfl
      rw [he]
      exact f.map_tuple a ha
    · have hzero : σ (t (s.succAbove 0)) = Sum.inl (a 0) := by
        have h := congrFun hea (s.succAbove 0)
        simpa only [Function.comp_apply, Fin.insertNth_apply_succAbove] using h
      have hone : σ (t (s.succAbove 1)) = Sum.inl (a 1) := by
        have h := congrFun hea (s.succAbove 1)
        simpa only [Function.comp_apply, Fin.insertNth_apply_succAbove] using h
      have hne : t (s.succAbove 0) ≠ t (s.succAbove 1) := by
        intro h
        have h01 := s.succAbove_right_injective (hinj h)
        exact (by decide : (0 : Fin 2) ≠ 1) h01
      have hallowed := hmix s _ _ hne (a 0) (a 1) hzero hone
      have he : (collapseOneRoot f c ∘ σ) ∘ t = Fin.insertNth s c ![f (a 0), f (a 1)] := by
        rw [Function.comp_assoc, hea, comp_insertNth]
        congr 1
        funext i
        fin_cases i <;> rfl
      rw [he]
      exact hallowed

end SingletonTransfer.Palette
