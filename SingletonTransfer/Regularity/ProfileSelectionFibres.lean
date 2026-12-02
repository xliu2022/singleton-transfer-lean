module

public import SingletonTransfer.Regularity.ProfileSelection

/-! Disjoint profile fibres may be summed without any alphabet multiplicity in their mass. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  (P : FacePartition k I V) {J : Type w}

theorem sum_card_selectProfile_fibres (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (f : P.Profile e → J) (B : Finset J) :
    (∑ j ∈ B, (P.selectProfiles e Ω (Finset.univ.filter fun p => f p = j)).card) =
      (P.selectProfiles e Ω (Finset.univ.filter fun p => f p ∈ B)).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter Ω B (fun x => f (P.profile e x))
  simpa only [selectProfiles, Finset.mem_filter, Finset.mem_univ, true_and] using h

theorem cast_sum_card_selectProfile_fibres (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (f : P.Profile e → J) (B : Finset J) :
    (∑ j ∈ B, ((P.selectProfiles e Ω (Finset.univ.filter fun p => f p = j)).card : ℝ)) =
      ((P.selectProfiles e Ω (Finset.univ.filter fun p => f p ∈ B)).card : ℝ) := by
  exact_mod_cast P.sum_card_selectProfile_fibres e Ω f B

end SingletonTransfer.Regularity.FacePartition
