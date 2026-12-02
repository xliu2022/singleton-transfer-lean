module

public import SingletonTransfer.Palette.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.FinCases

/-!
# Ordered complete symmetric cliques

Every injective selection of `k` positions must give an allowed tuple. When
`2 ≤ k ≤ n` and the target palette is rainbow, this forces all `n` entries
to be distinct. Thus repeated sampled colors are already among the failures.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe v
variable {k n : ℕ} {V : Type v}

def IsCompleteTuple (P : Palette k V) (t : Fin n → V) : Prop :=
  ∀ e : Fin k ↪ Fin n, t ∘ e ∈ P.tuples

noncomputable def completeTuples [Fintype V] (P : Palette k V) (n : ℕ) :
    Finset (Fin n → V) := by
  classical
  exact Finset.univ.filter (IsCompleteTuple P)

@[simp] theorem mem_completeTuples [Fintype V] (P : Palette k V) (t : Fin n → V) :
    t ∈ completeTuples P n ↔ IsCompleteTuple P t := by
  classical
  simp [completeTuples]

theorem IsCompleteTuple.comp {P : Palette k V} {t : Fin n → V}
    (ht : IsCompleteTuple P t) (σ : Equiv.Perm (Fin n)) : IsCompleteTuple P (t ∘ σ) := by
  intro e
  exact ht (e.trans σ.toEmbedding)

theorem completeTuples_comp [Fintype V] (P : Palette k V)
    (σ : Equiv.Perm (Fin n)) (t : Fin n → V) (ht : t ∈ completeTuples P n) :
    t ∘ σ ∈ completeTuples P n :=
  (mem_completeTuples P _).mpr (((mem_completeTuples P t).mp ht).comp σ)

/-- Any two positions belong to an ordered `k`-tuple, so rainbow completeness
forces the entire sampled tuple to be injective. -/
theorem IsCompleteTuple.injective {P : Palette k V} (hP : P.Rainbow)
    (hk : 2 ≤ k) (hkn : k ≤ n) {t : Fin n → V} (ht : IsCompleteTuple P t) :
    Function.Injective t := by
  classical
  intro a b hab
  by_contra hne
  let f : Fin 2 ↪ Fin n := Fin.castLEEmb (hk.trans hkn)
  let g : Fin 2 → Fin n := fun i => if i = 0 then a else b
  have hg : Function.Injective g := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g f.injective hg
  let e : Fin k ↪ Fin n := (Fin.castLEEmb hkn).trans σ.toEmbedding
  let z : Fin k := ⟨0, by omega⟩
  let o : Fin k := ⟨1, by omega⟩
  have hz : e z = a := by
    have h := hσ (0 : Fin 2)
    change σ ⟨0, by omega⟩ = a at h
    exact h
  have ho : e o = b := by
    have h := hσ (1 : Fin 2)
    change σ ⟨1, by omega⟩ = b at h
    exact h
  have he : z = o := (hP _ (ht e)) (by simpa only [Function.comp_apply, hz, ho] using hab)
  have hv := congrArg Fin.val he
  change (0 : ℕ) = 1 at hv
  omega

end SingletonTransfer.Palette
