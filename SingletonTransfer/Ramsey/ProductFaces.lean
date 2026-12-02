module

public import SingletonTransfer.Ramsey.FiniteSubset

/-! Independent homogeneous blocks for colourings of products of face sets. -/

@[expose] public section

namespace SingletonTransfer.Ramsey

universe u v w

theorem exists_mono_product_faces (r s m n : ℕ) (κ : Type w)
    [Fintype κ] [Nonempty κ] :
    ∃ N M : ℕ, ∀ C : Face r (Fin N) → Face s (Fin M) → κ,
      ∃ f : Fin m ↪o Fin N, ∃ g : Fin n ↪o Fin M, ∃ c : κ,
        ∀ e e', C (Face.map f.toEmbedding e) (Face.map g.toEmbedding e') = c := by
  obtain ⟨N,hN⟩ := exists_mono_faces r m κ
  obtain ⟨M,hM⟩ := exists_mono_faces s n (Face r (Fin N) → κ)
  refine ⟨N,M,?_⟩
  intro C
  obtain ⟨g,col,hcol⟩ := hM (fun e' e => C e e')
  obtain ⟨f,c,hc⟩ := hN col
  refine ⟨f,g,c,?_⟩
  intro e e'
  exact (congrFun (hcol e') (Face.map f.toEmbedding e)).trans (hc e)

theorem exists_mono_product_subsets (r s m n : ℕ) (κ : Type w)
    [Fintype κ] [Nonempty κ] :
    ∃ N M : ℕ, ∀ (I : Type u) [LinearOrder I] (J : Type v) [LinearOrder J]
      (K : Finset I) (L : Finset J), N ≤ K.card → M ≤ L.card →
      ∀ C : Face r I → Face s J → κ,
      ∃ K' : Finset I, ∃ L' : Finset J,
        K' ⊆ K ∧ L' ⊆ L ∧ K'.card = m ∧ L'.card = n ∧
        ∃ c : κ, ∀ e e', e.val ⊆ K' → e'.val ⊆ L' → C e e' = c := by
  obtain ⟨N,M,hNM⟩ := exists_mono_product_faces r s m n κ
  refine ⟨N,M,?_⟩
  intro I _ J _ K L hK hL C
  let k : Fin N ↪o I := (Fin.castLEOrderEmb hK).trans (K.orderEmbOfFin rfl)
  let l : Fin M ↪o J := (Fin.castLEOrderEmb hL).trans (L.orderEmbOfFin rfl)
  obtain ⟨f,g,c,hc⟩ := hNM (fun e e' => C (Face.map k.toEmbedding e)
    (Face.map l.toEmbedding e'))
  let f' := f.trans k
  let g' := g.trans l
  let K' := Finset.univ.map f'.toEmbedding
  let L' := Finset.univ.map g'.toEmbedding
  refine ⟨K',L',?_,?_,?_,?_,c,?_⟩
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact K.orderEmbOfFin_mem rfl (Fin.castLE hK (f a))
  · intro x hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
    exact L.orderEmbOfFin_mem rfl (Fin.castLE hL (g a))
  · simp only [K',Finset.card_map,Finset.card_univ,Fintype.card_fin]
  · simp only [L',Finset.card_map,Finset.card_univ,Fintype.card_fin]
  · intro e e' he he'
    obtain ⟨a,_,ha⟩ := Finset.subset_map_iff.mp he
    obtain ⟨b,_,hb⟩ := Finset.subset_map_iff.mp he'
    have hac : a.card = r := by
      have h := e.property
      rw [ha,Finset.card_map] at h
      exact h
    have hbc : b.card = s := by
      have h := e'.property
      rw [hb,Finset.card_map] at h
      exact h
    have heq : Face.map k.toEmbedding (Face.map f.toEmbedding ⟨a,hac⟩) = e := by
      rw [Face.map_comp]
      exact Subtype.ext ha.symm
    have heq' : Face.map l.toEmbedding (Face.map g.toEmbedding ⟨b,hbc⟩) = e' := by
      rw [Face.map_comp]
      exact Subtype.ext hb.symm
    rw [← heq,← heq']
    exact hc ⟨a,hac⟩ ⟨b,hbc⟩

end SingletonTransfer.Ramsey
