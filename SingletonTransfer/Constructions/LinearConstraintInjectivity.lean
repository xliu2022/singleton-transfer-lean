module

public import SingletonTransfer.Constructions.LinearConstraints
public import SingletonTransfer.Regularity.TypeMapCollisions

/-! # Actual injective counts after all linear constraints -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FiniteConstraints

attribute [local instance] Classical.propDecidable

universe u v w

variable {J : Type u} [Fintype J] [DecidableEq J] {n : ℕ}

theorem count_injective_filter_lower (hn : 0 < n) (T : Finset (J → Fin n)) :
    (T.card : ℝ) - ((Fintype.card J).choose 2 : ℝ) / n *
      (n : ℝ) ^ Fintype.card J ≤
        ((T.filter Function.Injective).card : ℝ) := by
  have hsplit : ((T.filter Function.Injective).card : ℝ) +
      ((T.filter fun x => ¬ Function.Injective x).card : ℝ) = T.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) Function.Injective
  have hsub : T.filter (fun x => ¬ Function.Injective x) ⊆
      Finset.univ.filter (fun x : J → Fin n => ¬ Function.Injective x) := by
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hbad := (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) (Fintype.card J))).mp
    (Regularity.PartiteComplex.card_noninjective_uniform_div_le (J := J) hn)
  have hcard : ((T.filter fun x => ¬ Function.Injective x).card : ℝ) ≤
      ((Finset.univ.filter fun x : J → Fin n => ¬ Function.Injective x).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

variable {B : Type v} {E : Type w} [DecidableEq E]

/-- Core density, rectangle lower bounds and linearity give the full
injective count, with the exact birthday loss charged only once. -/
theorem count_injective_linear_constraints_lower (hn : 0 < n)
    (D : B → Finset J) (P : B → (J → Fin n) → Prop)
    (hP : ∀ b, SupportedOn (D b) (P b))
    (A : E → Finset J) (R : ∀ e, Finset (A e → Fin n))
    (hA : ∀ e, (A e).Nonempty)
    (hlinear : ∀ e e', e ≠ e' → ((A e) ∩ A e').card ≤ 1)
    (hcore : ∀ b e, ((D b) ∩ A e).card ≤ 1)
    {p ζ δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hζ : 0 ≤ ζ)
    (hR : ∀ e, RectangleLower (A e) (R e) p ζ) (T : Finset E)
    (hbase : δ * (n : ℝ) ^ Fintype.card J ≤
      (solutions (fun x => ∀ b, P b x)).card) :
    (p ^ T.card * δ - (T.card : ℝ) * ζ - ((Fintype.card J).choose 2 : ℝ) / n) *
      (n : ℝ) ^ Fintype.card J ≤
        (((constrainedSolutions P A R T).filter Function.Injective).card : ℝ) := by
  let inst : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hraw := count_linear_constraints_lower D P hP A R hA hlinear hcore hp0 hp1 hζ hR T
  simp only [Fintype.card_fin] at hraw
  have hscale := mul_le_mul_of_nonneg_left hbase (pow_nonneg hp0 T.card)
  have hinj := count_injective_filter_lower hn (constrainedSolutions P A R T)
  nlinarith

end SingletonTransfer.FiniteConstraints
