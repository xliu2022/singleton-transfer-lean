module

public import SingletonTransfer.Palette.RainbowCloning
public import SingletonTransfer.Palette.RootLabellingPullback
public import Mathlib.Combinatorics.Pigeonhole

/-! Sufficiently many rainbow clones reflect maps into the root class.
The threshold is the manuscript's `(q+1)*(h-1)+1`. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset
universe u v w
variable {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}
  [∀ i, Fintype (W i)] {q h L : ℕ}
attribute [local instance] Classical.propDecidable

theorem exists_rootLabelling_of_rainbowBlowup (A : ∀ i, Palette 3 (W i))
    (P : Palette 3 V) (hh : 3 ≤ h) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (W i) ≤ h)
    (hL : (q+1)*(h-1)+1 ≤ L)
    (ρ : V × Fin L → Option (Fin q))
    (hρ : ValidRootLabelling A (P.rainbowBlowup L) ρ) :
    ∃ σ : V → Option (Fin q), ValidRootLabelling A P σ := by
  classical
  have hfiber (v : V) : ∃ a : Option (Fin q),
      h ≤ (univ.filter fun l : Fin L => ρ (v,l) = a).card := by
    obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card
      (f := fun l : Fin L => ρ (v,l)) (n := h-1) (by
        simp only [Fintype.card_option, Fintype.card_fin]
        omega)
    exact ⟨a, by omega⟩
  choose σ hσ using hfiber
  let bucket (v : V) := univ.filter fun l : Fin L => ρ (v,l) = σ v
  have hbucket (v : V) : Nonempty (Fin h ↪ bucket v) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_fin, Fintype.card_coe, bucket] using hσ v)
  let g (v : V) : Fin h ↪ bucket v := Classical.choice (hbucket v)
  let lift (v : V) (j : Fin h) : V × Fin L := (v, (g v j).val)
  have hlabel (v : V) (j : Fin h) : ρ (lift v j) = σ v :=
    (mem_filter.mp (g v j).property).2
  have hinj {v v' : V} {j j' : Fin h} (he : lift v j = lift v' j') : j = j' := by
    have hv : v = v' := congrArg Prod.fst he
    subst v'
    exact (g v).injective (Subtype.ext (congrArg Prod.snd he))
  refine ⟨σ, ?_, ?_⟩
  · intro t ht i j r hi hj
    let f : Fin 3 ↪ Fin h := Fin.castLEEmb hh
    let z : Fin 3 → V × Fin L := fun a => lift (t a) (f a)
    have hz : z ∈ (P.rainbowBlowup L).tuples := by
      apply mem_rainbowBlowup.mpr
      refine ⟨ht, ?_⟩
      intro a b hab
      exact f.injective (hinj hab)
    exact hρ.1 z hz i j r ((hlabel _ _).trans hi) ((hlabel _ _).trans hj)
  · intro i ⟨f⟩
    obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_fin] using hsize i :
        Fintype.card (W i) ≤ Fintype.card (Fin h))
    let f' : Hom (A i) ((P.rainbowBlowup L).induce (rootDataColors ρ)) := {
      toFun x := ⟨lift (f x).val (index x), (mem_rootDataColors _ _).mpr
        ((hlabel _ _).trans ((mem_rootDataColors _ _).mp (f x).property))⟩
      map_tuple := by
        intro t ht
        apply mem_induce.mpr
        apply mem_rainbowBlowup.mpr
        refine ⟨mem_induce.mp (f.map_tuple t ht), ?_⟩
        intro a b hab
        exact hA i t ht (index.injective (hinj hab)) }
    exact hρ.2 i ⟨f'⟩

theorem rootClass_hom_rainbowBlowup_iff (A : ∀ i, Palette 3 (W i))
    (P : Palette 3 V) (hh : 3 ≤ h) (hA : ∀ i, (A i).Rainbow)
    (hsize : ∀ i, Fintype.card (W i) ≤ h)
    (hL : (q+1)*(h-1)+1 ≤ L) :
    (∃ T : FinitePalette 3, RootClass A q T.palette ∧
      Nonempty (Hom (P.rainbowBlowup L) T.palette)) ↔
    (∃ T : FinitePalette 3, RootClass A q T.palette ∧ Nonempty (Hom P T.palette)) := by
  classical
  constructor
  · intro hmap
    obtain ⟨ρ,hρ⟩ := (exists_rootClass_hom_iff_rootLabelling A (P.rainbowBlowup L)).mp hmap
    exact (exists_rootClass_hom_iff_rootLabelling A P).mpr
      (exists_rootLabelling_of_rainbowBlowup A P hh hA hsize hL ρ hρ)
  · rintro ⟨T,hT,⟨f⟩⟩
    exact ⟨T,hT,⟨f.comp (P.rainbowBlowupHom L)⟩⟩

end SingletonTransfer.Palette
