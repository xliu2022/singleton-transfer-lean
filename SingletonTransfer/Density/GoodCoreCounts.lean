module

public import SingletonTransfer.Density.GoodTupleCoordinates
public import SingletonTransfer.Constructions.LinearConstraintInjectivity
public import SingletonTransfer.Theorems.DenseCopies

/-! # Actual positive core counts satisfying every prescribed linear neighborhood constraint -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Finset TestSystem FiniteConstraints

universe u

attribute [local instance] Classical.propDecidable

variable {s n : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

def goodCoreFunctions (C : KGraph (s + 1) B) (R : Finset (Face s B))
    (G : KGraph (s + 1) (Fin n)) (c : ℝ) : Finset (B → Fin n) :=
  (embeddingFunctions C G).filter fun f => ∀ Y ∈ R,
    c * n ≤ ((G.neighbors (Y.val.image f)).card : ℝ)

theorem mem_goodCoreFunctions (C : KGraph (s + 1) B) (R : Finset (Face s B))
    (G : KGraph (s + 1) (Fin n)) (c : ℝ) (f : B → Fin n) :
    f ∈ goodCoreFunctions C R G c ↔ f ∈ embeddingFunctions C G ∧
      ∀ Y ∈ R, c * n ≤ ((G.neighbors (Y.val.image f)).card : ℝ) :=
  mem_filter

private def faceEnumeration (Y : Face s B) : Fin s ≃ Y.val :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact Y.property)).symm

omit [Fintype B] [DecidableEq B] in
private theorem faceEnumeration_image (Y : Face s B) (x : B → Fin n) :
    univ.image (fun i => x (faceEnumeration Y i).val) = Y.val.image x := by
  ext v
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨(faceEnumeration Y i).val, (faceEnumeration Y i).property, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, hi⟩ := (faceEnumeration Y).surjective ⟨b, hb⟩
    exact ⟨i, by rw [hi]⟩

theorem goodCoreFunctions_count_lower
    (C : KGraph (s + 1) B) (R : Finset (Face s B)) (hs : 0 < s)
    (hlinear : ∀ Y ∈ R, ∀ Z ∈ R, Y ≠ Z → (Y.val ∩ Z.val).card ≤ 1)
    (hcore : ∀ e ∈ C.edges, ∀ Y ∈ R, (e ∩ Y.val).card ≤ 1)
    (G : KGraph (s + 1) (Fin n)) (hn : 0 < n)
    {tests : TestSystem (s + 1)} {d η c α : ℝ}
    (hG : G.TestDense tests d η) (f₀ : Fin (s + 1))
    (hf₀ : Avoids tests f₀) (hcover : CoversOthers tests f₀)
    (hc : c < 1) (hcd : c ≤ d) (hd : d ≤ 1) (hη : 0 ≤ η)
    (hcopies : α * (n : ℝ) ^ Fintype.card B ≤
      ((embeddingFunctions C G).card : ℝ)) :
    (((d - c) / (1 - c)) ^ R.card * α -
      (R.card : ℝ) * (η / (1 - c)) - ((Fintype.card B).choose 2 : ℝ) / n) *
        (n : ℝ) ^ Fintype.card B ≤ (goodCoreFunctions C R G c).card := by
  let : NeZero n := ⟨hn.ne'⟩
  let D : C.edges → Finset B := Subtype.val
  let P : C.edges → (B → Fin n) → Prop := fun e x => e.val.image x ∈ G.edges
  have hP : ∀ e, SupportedOn (D e) (P e) := by
    intro e x y hxy
    have he : e.val.image x = e.val.image y := image_congr (fun b hb => hxy b hb)
    change e.val.image x ∈ G.edges ↔ e.val.image y ∈ G.edges
    rw [he]
  let A : R → Finset B := fun Y => Y.val.val
  let Q : ∀ Y : R, Finset (A Y → Fin n) :=
    fun Y => reindexRelation (faceEnumeration Y.val) (G.goodTuples f₀ c)
  have hrect (Y : R) : RectangleLower (A Y) (Q Y)
      ((d - c) / (1 - c)) (η / (1 - c)) := by
    apply rectangleLower_reindex
    simpa only [Fintype.card_fin] using hG.goodTuples_rectangle hc
      (by simpa only [Fintype.card_fin] using hn) f₀ hf₀ hcover
  have hbase : α * (n : ℝ) ^ Fintype.card B ≤
      ((solutions (fun x => ∀ e, P e x)).card : ℝ) := by
    apply hcopies.trans
    have hsub : embeddingFunctions C G ⊆ solutions (fun x => ∀ e, P e x) := by
      intro x hx
      simp only [solutions, mem_filter, mem_univ, true_and]
      intro e
      exact (mem_embeddingFunctions.mp hx).2 e.val e.property
    exact Nat.cast_le.mpr (card_le_card hsub)
  have hcount := count_injective_linear_constraints_lower hn D P hP A Q
    (fun Y => card_pos.mp (by change 0 < Y.val.val.card; rw [Y.val.property]; exact hs))
    (fun Y Z hne => hlinear Y.val Y.property Z.val Z.property
      (fun he => hne (Subtype.ext he)))
    (fun e Y => hcore e.val e.property Y.val Y.property)
    (div_nonneg (sub_nonneg.mpr hcd) (sub_pos.mpr hc).le)
    ((div_le_one (sub_pos.mpr hc)).mpr (by linarith))
    (div_nonneg hη (sub_pos.mpr hc).le) hrect univ hbase
  simp only [card_univ, Fintype.card_coe] at hcount
  apply hcount.trans
  exact_mod_cast card_le_card (show
    (constrainedSolutions P A Q univ).filter Function.Injective ⊆ goodCoreFunctions C R G c from by
    intro x hx
    obtain ⟨hx, hinj⟩ := mem_filter.mp hx
    have hx' : (∀ e, P e x) ∧ ∀ Y : R, (fun i : A Y => x i.val) ∈ Q Y := by
      simpa only [constrainedSolutions, solutions, mem_filter, mem_univ, true_and,
        forall_const] using hx
    apply (mem_goodCoreFunctions C R G c x).mpr
    refine ⟨mem_embeddingFunctions.mpr ⟨hinj, fun e he => hx'.1 ⟨e, he⟩⟩, ?_⟩
    intro Y hY
    have htuple := (mem_reindexRelation (faceEnumeration Y) (G.goodTuples f₀ c) _).mp
      (hx'.2 ⟨Y, hY⟩)
    have hneigh := G.goodTuples_neighbors htuple
    simpa only [Fintype.card_fin, faceEnumeration_image] using hneigh)

end SingletonTransfer.KGraph
