module

public import SingletonTransfer.Palette.Compatibility
public import SingletonTransfer.Palette.Product
public import SingletonTransfer.Constructions.RootClass
public import Mathlib.Logic.Equiv.Prod

/-!
# Tuple completion and distinguished-root separation

Two compatible product points can be placed in two common tuple positions.
A target root cannot occur twice in the resulting allowed target tuple.
When one coordinate is exceptional, its pair-covering tuple chooses the
positions and all remaining coordinates complete that same pair of positions.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {U : ι → Type v} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
variable {W : Type w} {k : ℕ}

theorem root_ne_of_pair_completions {E : ∀ i, Palette k (U i)} {T : Palette k W}
    (φ : Hom (pi E) T) {R : Finset W} (hR : NoRepeatedRoots T R)
    {x y : ∀ i, U i} {s t : Fin k} (hst : s ≠ t)
    (hcomplete : ∀ i, ∃ a ∈ (E i).tuples, a s = x i ∧ a t = y i)
    (hx : φ x ∈ R) : φ x ≠ φ y := by
  classical
  choose a ha hax hay using hcomplete
  let b : Fin k → ∀ i, U i := fun p i => a i p
  have hb : b ∈ (pi E).tuples := mem_pi.mpr (fun i => ha i)
  have hbs : b s = x := funext hax
  have hbt : b t = y := funext hay
  intro he
  apply hst
  apply hR (φ ∘ b) (φ.map_tuple b hb) s t
  · simpa only [Function.comp_apply, hbs] using hx
  · simpa only [Function.comp_apply, hbs, hbt] using he

theorem root_ne_of_compatible {E : ∀ i, Palette k (U i)} {T : Palette k W}
    (φ : Hom (pi E) T) {R : Finset W} (hR : NoRepeatedRoots T R)
    (hk : 2 ≤ k) {x y : ∀ i, U i}
    (hcompat : ∀ i, Compatible (E i) (x i) (y i))
    (hx : φ x ∈ R) : φ x ≠ φ y := by
  let s : Fin k := ⟨0, by omega⟩
  let t : Fin k := ⟨1, by omega⟩
  have hst : s ≠ t := by
    intro h
    have hv := congrArg Fin.val h
    change (0 : ℕ) = 1 at hv
    omega
  exact root_ne_of_pair_completions φ hR hst (fun i => hcompat i s t hst) hx

theorem root_ne_of_pair_covered {V : ι → Type z}
    {E : ∀ i, Palette k (U i)} {T : Palette k W}
    (φ : Hom (pi E) T) {R : Finset W} (hR : NoRepeatedRoots T R)
    (f : ∀ i, V i → U i) (j : ι) (hpair : CoversPairs (E j) (f j))
    {x y : ∀ i, V i} (hxy : x j ≠ y j)
    (hcompat : ∀ i, i ≠ j → Compatible (E i) (f i (x i)) (f i (y i)))
    (hx : φ (fun i => f i (x i)) ∈ R) :
    φ (fun i => f i (x i)) ≠ φ (fun i => f i (y i)) := by
  obtain ⟨s, t, hst, a, ha, has, hat⟩ := hpair (x j) (y j) hxy
  apply root_ne_of_pair_completions φ hR hst ?_ hx
  intro i
  by_cases hi : i = j
  · subst i
    exact ⟨a, ha, has, hat⟩
  · exact hcompat i hi s t hst

end SingletonTransfer.Palette
