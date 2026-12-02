module

public import SingletonTransfer.Hypergraph.Uniform
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod

/-! # Finite disjoint choices with independently varying source types -/

@[expose] public section

namespace SingletonTransfer.FiniteGreedy

universe u v w

variable {V : Type u} {W : Type v} {C : Type w}
  [Fintype V] [DecidableEq W]

theorem exists_disjoint_choices (map : C → V → W)
    (hinj : ∀ c, Function.Injective (map c))
    (r : ℕ) (P : Fin r → C → Prop)
    (extend : ∀ i (S : Finset W), S.card ≤ r * Fintype.card V →
      ∃ c, P i c ∧ ∀ x, map c x ∉ S) :
    ∃ c : Fin r → C, (∀ i, P i (c i)) ∧
      Function.Injective (fun p : Fin r × V => map (c p.1) p.2) := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩
    intro p
    exact Fin.elim0 p.1
  | succ r ih =>
    obtain ⟨c, hc, hcinj⟩ := ih (fun i => P i.castSucc) (by
      intro i S hS
      exact extend i.castSucc S (hS.trans (Nat.mul_le_mul_right _ (Nat.le_succ r))))
    let used : Finset W := Finset.univ.image (fun p : Fin r × V => map (c p.1) p.2)
    have hused : used.card ≤ (r + 1) * Fintype.card V := by
      calc
        used.card ≤ Fintype.card (Fin r × V) :=
          (Finset.card_image_le).trans_eq Finset.card_univ
        _ = r * Fintype.card V := by simp
        _ ≤ (r + 1) * Fintype.card V := Nat.mul_le_mul_right _ (Nat.le_succ r)
    obtain ⟨d, hd, hdavoid⟩ := extend (Fin.last r) used hused
    let all : Fin (r + 1) → C := Fin.lastCases d c
    have hall_last : all (Fin.last r) = d := by simp [all]
    have hall_cast (i : Fin r) : all i.castSucc = c i := by simp [all]
    refine ⟨all, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [hall_last] using hd
      · simpa only [hall_cast] using hc j
    · rintro ⟨i, x⟩ ⟨j, y⟩ heq
      revert heq
      refine Fin.lastCases ?_ (fun a => ?_) i
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro heq
          have hxy : x = y := hinj d (by simpa only [hall_last] using heq)
          cases hxy
          rfl
        · intro heq
          exfalso
          apply hdavoid x
          have heq' : map d x = map (c b) y := by
            simpa only [hall_last, hall_cast] using heq
          rw [heq']
          exact Finset.mem_image.mpr ⟨(b, y), Finset.mem_univ _, rfl⟩
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro heq
          exfalso
          apply hdavoid y
          have heq' : map (c a) x = map d y := by
            simpa only [hall_last, hall_cast] using heq
          rw [← heq']
          exact Finset.mem_image.mpr ⟨(a, x), Finset.mem_univ _, rfl⟩
        · intro heq
          have hp : (a, x) = (b, y) := hcinj (by simpa only [hall_cast] using heq)
          cases hp
          rfl

theorem exists_disjoint_choices_indexed (map : C → V → W)
    (hinj : ∀ c, Function.Injective (map c))
    (I : Type*) [Fintype I] (P : I → C → Prop)
    (extend : ∀ i (S : Finset W), S.card ≤ Fintype.card I * Fintype.card V →
      ∃ c, P i c ∧ ∀ x, map c x ∉ S) :
    ∃ c : I → C, (∀ i, P i (c i)) ∧
      Function.Injective (fun p : I × V => map (c p.1) p.2) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨c, hc, hcinj⟩ := exists_disjoint_choices map hinj (Fintype.card I)
    (fun i => P (e.symm i)) (fun i S hS => extend (e.symm i) S hS)
  refine ⟨fun i => c (e i), ?_, ?_⟩
  · intro i
    simpa using hc (e i)
  · exact hcinj.comp (Equiv.prodCongr e (Equiv.refl V)).injective

end SingletonTransfer.FiniteGreedy

namespace SingletonTransfer.KGraph

universe u v w

variable {k f : ℕ} {ι : Type u} {W : Type v} [DecidableEq W]

/-- The source graph can vary independently at every chosen copy. -/
theorem exists_disjoint_family_embeddings (F : ι → KGraph k (Fin f)) (G : KGraph k W)
    (I : Type w) [Fintype I]
    (P : I → (Σ i, Embedding (F i) G) → Prop)
    (extend : ∀ i (S : Finset W), S.card ≤ Fintype.card I * f →
      ∃ c : Σ j, Embedding (F j) G, P i c ∧ ∀ v, c.2 v ∉ S) :
    ∃ c : I → Σ j, Embedding (F j) G, (∀ i, P i (c i)) ∧
      Function.Injective (fun p : I × Fin f => (c p.1).2 p.2) := by
  apply FiniteGreedy.exists_disjoint_choices_indexed
    (fun c : Σ j, Embedding (F j) G => fun v => c.2 v)
    (fun c => c.2.injective) I P
  simpa only [Fintype.card_fin] using extend

end SingletonTransfer.KGraph
