module

public import SingletonTransfer.Regularity.AssignmentFibers
public import SingletonTransfer.Regularity.PolyadClique

/-!
# Slices of proper-face constraints are genuine clique tests

After fixing all vertices outside a face, a relation supported on a set
that does not contain that face depends on a proper subface. Finite
intersections of these relations therefore form an actual one-polyad
face test. No additional witness-representability assumption is used.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

namespace FacePartition

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

theorem witnessUnion_one_eq_cliqueDomain (hk : 0 < k)
    (S : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val)) (e : Face k I) :
    witnessUnion (fun X (_ : Fin 1) => S X) e = LocalVertices.cliqueDomain S e.val := by
  rw [witnessUnion_eq_cliqueUnion hk]
  ext a
  simp only [LocalVertices.mem_cliqueUnion]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨0, h⟩⟩

/-- A single face test is exactly the clique domain of a lower relation system. -/
theorem faceTest_one_iff_cliqueDomain (hk : 0 < k) (e : Face k I)
    (W : Finset (LocalVertices V e.val)) :
    FaceTest 1 e W ↔ ∃ S : ∀ X : Face (k - 1) I, Finset (LocalVertices V X.val),
      LocalVertices.cliqueDomain S e.val = W := by
  constructor
  · rintro ⟨S, hS⟩
    refine ⟨fun X => S X 0, ?_⟩
    rw [← witnessUnion_one_eq_cliqueDomain hk]
    have he : (fun X (_ : Fin 1) => S X 0) = S := by
      funext X j
      rw [Fin.eq_zero j]
    rw [he, hS]
  · rintro ⟨S, hS⟩
    exact ⟨fun X _ => S X, (witnessUnion_one_eq_cliqueDomain hk S e).trans hS⟩

theorem faceTest_one_univ (hk : 0 < k) (e : Face k I) :
    FaceTest (V := V) 1 e Finset.univ := by
  apply (faceTest_one_iff_cliqueDomain hk e _).mpr
  refine ⟨fun _ => Finset.univ, ?_⟩
  ext a
  simp [LocalVertices.mem_cliqueDomain]

theorem faceTest_one_inter (hk : 0 < k) (e : Face k I)
    {A B : Finset (LocalVertices V e.val)} (hA : FaceTest 1 e A) (hB : FaceTest 1 e B) :
    FaceTest 1 e (A ∩ B) := by
  obtain ⟨S, rfl⟩ := (faceTest_one_iff_cliqueDomain hk e A).mp hA
  obtain ⟨T, rfl⟩ := (faceTest_one_iff_cliqueDomain hk e B).mp hB
  apply (faceTest_one_iff_cliqueDomain hk e _).mpr
  exact ⟨fun X => S X ∩ T X, LocalVertices.cliqueDomain_inter S T e.val⟩

/-- Finite intersections of genuine one-tests remain genuine one-tests. -/
theorem faceTest_one_finite_inter (hk : 0 < k) (e : Face k I)
    {J : Type w} (H : Finset J) (W : J → Finset (LocalVertices V e.val))
    (hW : ∀ j ∈ H, FaceTest 1 e (W j)) :
    FaceTest 1 e (Finset.univ.filter fun a => ∀ j ∈ H, a ∈ W j) := by
  induction H using Finset.induction_on with
  | empty =>
    simpa using faceTest_one_univ (V := V) hk e
  | @insert j H hj ih =>
    have hset : (Finset.univ.filter fun a => ∀ j' ∈ insert j H, a ∈ W j') =
        W j ∩ Finset.univ.filter (fun a => ∀ j' ∈ H, a ∈ W j') := by
      ext a
      simp
    rw [hset]
    exact faceTest_one_inter hk e (hW j (Finset.mem_insert_self j H))
      (ih fun j' hj' => hW j' (Finset.mem_insert_of_mem hj'))

/-- Any actual set whose membership factors through one codimension-one
restriction is represented by an actual face test. -/
theorem faceTest_one_of_restrict_factors (hk : 0 < k) (e : Face k I)
    (X : Face (k - 1) I) (hX : X.val ⊆ e.val)
    (W : Finset (LocalVertices V e.val))
    (hW : ∀ a a', LocalVertices.restrict hX a = LocalVertices.restrict hX a' →
      (a ∈ W ↔ a' ∈ W)) : FaceTest 1 e W := by
  let S (Y : Face (k - 1) I) : Finset (LocalVertices V Y.val) :=
    if hY : Y.val ⊆ e.val then W.image (LocalVertices.restrict hY) else Finset.univ
  apply (faceTest_one_iff_cliqueDomain hk e W).mpr
  refine ⟨S, ?_⟩
  ext a
  rw [LocalVertices.mem_cliqueDomain]
  constructor
  · intro ha
    have hx := ha X hX
    simp only [S, dite_eq_left hX, Finset.mem_image] at hx
    obtain ⟨a', ha', heq⟩ := hx
    exact (hW a a' heq.symm).mpr ha'
  · intro ha Y hY
    simp only [S, dite_eq_left hY, Finset.mem_image]
    exact ⟨a, ha, rfl⟩

end FacePartition

namespace LocalVertices

variable {k : ℕ} {I : Type u} [LinearOrder I] [Fintype I]
  {V : I → Type v} [∀ i, Fintype (V i)]

omit [∀ i, Fintype (V i)] in
/-- If a constraint omits one index of `X`, its fixed-outside slice
depends only on the remaining codimension-one face. -/
theorem globalRestrict_joinGlobal_eq_of_erase
    {X Y : Finset I} {v : I} (hvY : v ∉ Y)
    (b : LocalVertices V (Finset.univ \ X)) (a a' : LocalVertices V X)
    (ha : restrict (Finset.erase_subset v X) a = restrict (Finset.erase_subset v X) a') :
    globalRestrict (joinGlobal X a b) Y = globalRestrict (joinGlobal X a' b) Y := by
  funext i
  by_cases hi : i.val ∈ X
  · have hiv : i.val ≠ v := fun heq => hvY (heq ▸ i.property)
    have hie : i.val ∈ X.erase v := Finset.mem_erase.mpr ⟨hiv, hi⟩
    have h := congrFun ha ⟨i.val, hie⟩
    simpa only [restrict, globalRestrict, joinGlobal, dite_eq_left hi] using h
  · simp only [globalRestrict, joinGlobal, dite_eq_right hi]

/-- A single constraint on a set not containing the sliced face gives a
genuine one-test after all outside vertices are fixed. -/
theorem fiber_singleton_isFaceTest (e : Face k I) (hk : 0 < k)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (Y : Finset I)
    (hY : ¬ e.val ⊆ Y) (b : LocalVertices V (Finset.univ \ e.val)) :
    FacePartition.FaceTest 1 e (fiber (globalDomain R {Y}) e.val b) := by
  obtain ⟨v, hv, hvY⟩ := Finset.not_subset.mp hY
  let X : Face (k - 1) I := ⟨e.val.erase v, by
    rw [Finset.card_erase_of_mem hv, e.property]⟩
  have hX : X.val ⊆ e.val := Finset.erase_subset v e.val
  apply FacePartition.faceTest_one_of_restrict_factors hk e X hX
  intro a a' haa'
  have he := globalRestrict_joinGlobal_eq_of_erase hvY b a a' haa'
  simp only [mem_fiber, mem_globalDomain, Finset.mem_singleton, forall_eq] 
  rw [he]

/-- Every slice of finitely many constraints with no superset of the sliced
face is an actual one-polyad face test. -/
theorem fiber_globalDomain_isFaceTest (e : Face k I) (hk : 0 < k)
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (H : Finset (Finset I))
    (hH : ∀ Y ∈ H, ¬ e.val ⊆ Y) (b : LocalVertices V (Finset.univ \ e.val)) :
    FacePartition.FaceTest 1 e (fiber (globalDomain R H) e.val b) := by
  have he : fiber (globalDomain R H) e.val b =
      Finset.univ.filter (fun a => ∀ Y ∈ H,
        a ∈ fiber (globalDomain R {Y}) e.val b) := by
    ext a
    simp only [mem_fiber, mem_globalDomain, Finset.mem_singleton, forall_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  convert FacePartition.faceTest_one_finite_inter hk e H
    (fun Y => fiber (globalDomain R {Y}) e.val b)
    (fun Y hY => fiber_singleton_isFaceTest e hk R Y (hH Y hY) b) using 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

end LocalVertices
end SingletonTransfer.Regularity
