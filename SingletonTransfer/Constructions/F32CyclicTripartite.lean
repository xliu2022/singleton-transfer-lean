module

public import SingletonTransfer.Hypergraph.F32IndependentNeighborhoods
public import SingletonTransfer.Hypergraph.Relation
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Tactic.Linarith

/-! The actual cyclic tripartite construction, including its finite codegree
error and the resulting unconditional lower bound for F₃,₂. -/

@[expose] public section

namespace SingletonTransfer.F32

open ThreeGraph

def thirdClass : Fin 3 → Fin 3 → Fin 3 := ![![1,0,2],![0,2,1],![2,1,0]]

theorem thirdClass_symm : ∀ a b : Fin 3, thirdClass a b = thirdClass b a := by decide
theorem thirdClass_rotate : ∀ a b c : Fin 3,
    c = thirdClass a b ↔ a = thirdClass b c := by decide
theorem thirdClass_irrefl : ∀ a : Fin 3, a ≠ thirdClass a a := by decide

def cyclicRelation {m : ℕ} (x y z : Fin 3 × Fin m) : Prop :=
  (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ z.1 = thirdClass x.1 y.1

instance {m : ℕ} (x y z : Fin 3 × Fin m) : Decidable (cyclicRelation x y z) :=
  inferInstanceAs (Decidable ((_ ∧ _ ∧ _) ∧ _))

def cyclicTripartite (m : ℕ) : ThreeGraph (Fin 3 × Fin m) :=
  ThreeGraph.ofRelation cyclicRelation (fun h => h.1)

theorem cyclicTripartite_edge_iff {m : ℕ} (x y z : Fin 3 × Fin m) :
    (cyclicTripartite m).Edge x y z ↔
      (x ≠ y ∧ x ≠ z ∧ y ≠ z) ∧ z.1 = thirdClass x.1 y.1 := by
  apply ThreeGraph.edge_ofRelation_iff cyclicRelation (fun h => h.1)
  · intro a b c
    constructor
    · rintro ⟨⟨hab,hac,hbc⟩,he⟩
      exact ⟨⟨hab.symm,hbc,hac⟩, he.trans (thirdClass_symm _ _)⟩
    · rintro ⟨⟨hab,hac,hbc⟩,he⟩
      exact ⟨⟨hab.symm,hbc,hac⟩, he.trans (thirdClass_symm _ _)⟩
  · intro a b c
    constructor
    · rintro ⟨⟨hab,hac,hbc⟩,he⟩
      exact ⟨⟨hbc,hab.symm,hac.symm⟩,(thirdClass_rotate _ _ _).mp he⟩
    · rintro ⟨⟨hbc,hba,hca⟩,he⟩
      exact ⟨⟨hba.symm,hca.symm,hbc⟩,(thirdClass_rotate _ _ _).mpr he⟩

theorem cyclicTripartite_free (m : ℕ) : (cyclicTripartite m).Free Direct.f32 := by
  apply (ThreeGraph.free_f32_iff _).mpr
  intro a b c d e hc hd he ht
  have hc' := ((cyclicTripartite_edge_iff a b c).mp hc).2
  have hd' := ((cyclicTripartite_edge_iff a b d).mp hd).2
  have he' := ((cyclicTripartite_edge_iff a b e).mp he).2
  have ht' := ((cyclicTripartite_edge_iff c d e).mp ht).2
  rw [hc', hd', he'] at ht'
  exact thirdClass_irrefl _ ht'

theorem cyclicTripartite_minCodegree (m : ℕ) :
    (cyclicTripartite m).HasMinCodegree ((m:ℝ)-2) := by
  classical
  intro x y hxy
  let S : Finset (Fin m) := Finset.univ \ {x.2,y.2}
  let f : Fin m → Fin 3 × Fin m := fun j => (thirdClass x.1 y.1,j)
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.snd h
  have hS : S.image f ⊆ (cyclicTripartite m).neighbors x y := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    have hj' : j ≠ x.2 ∧ j ≠ y.2 := by simpa [S] using hj
    apply (ThreeGraph.mem_neighbors _ _ _ _).mpr
    apply (cyclicTripartite_edge_iff _ _ _).mpr
    exact ⟨⟨hxy,fun h => hj'.1 (congrArg Prod.snd h).symm,
      fun h => hj'.2 (congrArg Prod.snd h).symm⟩,rfl⟩
  have hcard : S.card ≤ (cyclicTripartite m).codegree x y := by
    simpa only [Finset.card_image_of_injective _ hf, ThreeGraph.codegree] using Finset.card_le_card hS
  have hpart := Finset.card_sdiff_add_card_inter
    (Finset.univ : Finset (Fin m)) {x.2,y.2}
  have htwo : ((Finset.univ : Finset (Fin m)) ∩ {x.2,y.2}).card ≤ 2 := by
    simpa using (Finset.card_le_two : ({x.2,y.2} : Finset (Fin m)).card ≤ 2)
  simp only [Finset.card_univ,Fintype.card_fin] at hpart
  have hm : m ≤ S.card+2 := by dsimp [S]; omega
  have hm' : (m:ℝ) ≤ (S.card:ℝ)+2 := by exact_mod_cast hm
  have hc' : (S.card:ℝ) ≤ (cyclicTripartite m).codegree x y := by exact_mod_cast hcard
  linarith

theorem cyclicTripartite_realizable {d : ℝ} (hd : d < 1/3) :
    CodegreeDensity.realizable Direct.f32 d := by
  intro N
  have hpos : 0 < 1-3*d := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (max (N:ℝ) (2/(1-3*d)))
  have hmN : (N:ℝ) < m := (le_max_left _ _).trans_lt hm
  have hmD : 2/(1-3*d) < (m:ℝ) := (le_max_right _ _).trans_lt hm
  have hmD' := (div_lt_iff₀ hpos).mp hmD
  let e := Fintype.equivFin (Fin 3 × Fin m)
  refine ⟨Fintype.card (Fin 3 × Fin m), ?_, (cyclicTripartite m).relabel e,
    (ThreeGraph.free_relabel e).mpr (cyclicTripartite_free m), ?_⟩
  · simp only [Fintype.card_prod,Fintype.card_fin]
    have : N ≤ m := by exact_mod_cast hmN.le
    omega
  · apply (ThreeGraph.hasMinCodegree_relabel _ _ _).mpr
    apply (cyclicTripartite_minCodegree m).mono
    simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith

theorem one_third_le_f32_density : (1/3:ℝ) ≤ CodegreeDensity.density Direct.f32 := by
  have hF : Direct.f32.edges.Nonempty := by decide
  have h0 := CodegreeDensity.density_nonneg hF
  by_contra h
  have hlt : CodegreeDensity.density Direct.f32 < 1/3 := lt_of_not_ge h
  let d := (CodegreeDensity.density Direct.f32 + 1/3)/2
  have hd : d < 1/3 := by dsimp [d]; linarith
  have ha : CodegreeDensity.admissible Direct.f32 d :=
    ⟨by dsimp [d]; linarith, by linarith, cyclicTripartite_realizable hd⟩
  have hh := CodegreeDensity.le_density ha
  dsimp [d] at hh
  linarith

end SingletonTransfer.F32
