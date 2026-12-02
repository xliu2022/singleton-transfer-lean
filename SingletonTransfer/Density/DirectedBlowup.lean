module

public import SingletonTransfer.Density.DirectedHomomorphism

/-! Complete directed blowups preserve the actual forbidden-copy threshold. -/

@[expose] public section

namespace SingletonTransfer.DirectedDensity

open Palette

universe u v w
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

theorem density_blowup_eq (F : ∀ i, Palette 3 (C i))
    (hF : ∀ i, (F i).tuples.Nonempty) (hR : ∀ i, (F i).Rainbow)
    (L : ℕ) (hL : 0 < L) : density (fun i => (F i).blowup L) = density F := by
  have hB (i : ι) : ((F i).blowup L).tuples.Nonempty := by
    obtain ⟨t,ht⟩ := hF i
    exact ⟨_,(blowupSection (F i) ⟨0,hL⟩).map_tuple t ht⟩
  apply le_antisymm
  · exact density_le_of_homs F (fun i => (F i).blowup L) hF hR hB
      (fun i => ⟨i,⟨cloneProjection (F i) Prod.fst⟩⟩)
  · exact density_le_of_embeddings F (fun i => (F i).blowup L) hF
      (fun i => ⟨i,⟨blowupSection (F i) ⟨0,hL⟩⟩⟩)

theorem singleton_density_le_of_hom {V : Type v} {W : Type w}
    [Fintype V] [Fintype W] (A : Palette 3 V) (B : Palette 3 W)
    (hA : A.tuples.Nonempty) (hB : B.tuples.Nonempty) (hR : B.Rainbow)
    (f : Hom A B) : density (fun _ : Unit => A) ≤ density (fun _ : Unit => B) :=
  density_le_of_homs (fun _ : Unit => B) (fun _ : Unit => A)
    (fun _ => hB) (fun _ => hR) (fun _ => hA) (fun _ => ⟨(),⟨f⟩⟩)

end SingletonTransfer.DirectedDensity
