module

public import SingletonTransfer.Palette.Compatibility
public import SingletonTransfer.Palette.Cliques

/-!
# Completing two prescribed entries inside a clique

Any two distinct positions of a complete tuple can be placed in any two
distinct positions of an allowed tuple. A finite permutation extends the
two prescribed images, retaining the actual ambient color type.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u
variable {k n : ℕ} {V : Type u}

theorem exists_embedding_pair (hkn : k ≤ n) {s t : Fin k} (hst : s ≠ t)
    {a b : Fin n} (hab : a ≠ b) :
    ∃ e : Fin k ↪ Fin n, e s = a ∧ e t = b := by
  classical
  let incl : Fin k ↪ Fin n := Fin.castLEEmb hkn
  let f : Fin 2 → Fin n := fun i => if i = 0 then incl s else incl t
  let g : Fin 2 → Fin n := fun i => if i = 0 then a else b
  have hst' : incl s ≠ incl t := fun h => hst (incl.injective h)
  have hf : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨incl.trans σ.toEmbedding, ?_, ?_⟩
  · change σ (incl s) = a
    simpa [f, g] using hσ (0 : Fin 2)
  · change σ (incl t) = b
    simpa [f, g] using hσ (1 : Fin 2)

theorem IsCompleteTuple.compatible {P : Palette k V} {v : Fin n → V}
    (hv : IsCompleteTuple P v) (hkn : k ≤ n) {a b : Fin n} (hab : a ≠ b) :
    Compatible P (v a) (v b) := by
  intro s t hst
  obtain ⟨e, hes, het⟩ := exists_embedding_pair hkn hst hab
  exact ⟨v ∘ e, hv e, by simp [hes], by simp [het]⟩

end SingletonTransfer.Palette
