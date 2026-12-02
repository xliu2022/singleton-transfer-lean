module

public import SingletonTransfer.Density.GoodTupleRectangles
public import SingletonTransfer.Constructions.RectangleTransport

/-! # Good-neighborhood tuples on ordinary finite coordinates -/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open TestSystem FiniteConstraints

universe u

variable {s : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def TestSystem.prefixIndex (f : Fin (s + 1)) : OtherPositions f ≃ Fin s :=
  Fintype.equivFinOfCardEq (by rw [card_otherPositions]; omega)

namespace KGraph

def goodTuples (G : KGraph (s + 1) V) (f : Fin (s + 1)) (c : ℝ) :
    Finset (Fin s → V) := coordinatePull (prefixIndex f) (G.goodPrefixes f c)

theorem goodTuples_neighbors {G : KGraph (s + 1) V} {f : Fin (s + 1)} {c : ℝ}
    {x : Fin s → V} (hx : x ∈ G.goodTuples f c) :
    c * Fintype.card V ≤ ((G.neighbors (Finset.univ.image x)).card : ℝ) := by
  have hx' := (mem_coordinatePull (prefixIndex f) (G.goodPrefixes f c) x).mp hx
  have hbound := (Finset.mem_filter.mp hx').2
  rw [completions_eq_neighbors] at hbound
  have heq : prefixEdge f (x ∘ prefixIndex f) = Finset.univ.image x := by
    ext v
    simp only [prefixEdge, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨prefixIndex f i, hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨(prefixIndex f).symm i, by simpa using hi⟩
  simpa only [heq] using hbound

theorem TestDense.goodTuples_rectangle {G : KGraph (s + 1) V}
    {S : TestSystem (s + 1)} {d η c : ℝ}
    (hG : G.TestDense S d η) (hc : c < 1) (hn : 0 < Fintype.card V)
    (f : Fin (s + 1)) (hf : Avoids S f) (hcover : CoversOthers S f) :
    ∀ Z : Fin s → Finset V,
      ((d - c) / (1 - c)) * (Fintype.piFinset Z).card -
        (η / (1 - c)) * (Fintype.card V : ℝ) ^ s ≤
          (G.goodTuples f c ∩ Fintype.piFinset Z).card := by
  have hrect := hG.goodPrefixes_rectangle hc hn f hf hcover
  have h := rectangleLower_coordinatePull (prefixIndex f) (G.goodPrefixes f c)
    (p := (d - c) / (1 - c)) (ζ := η / (1 - c))
    (by simpa only [card_otherPositions] using hrect)
  simpa only [Fintype.card_fin, goodTuples] using h

end KGraph

end SingletonTransfer
