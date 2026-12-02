module

public import SingletonTransfer.Hypergraph.CliqueFive
public import SingletonTransfer.Palette.EncodedFaceFamily
public import SingletonTransfer.Density.IteratedDirectedTree
public import SingletonTransfer.Density.CherryUpper

/-! The directed tree iteration starts from the single ordered K₅³
incidence relation. Its finite family stays a singleton at every step. -/

@[expose] public section

namespace SingletonTransfer.CherrySeed

open Palette DirectedDensity

def seedFamily : FiniteDirectedFamily where
  size := 1
  order := Fintype.card (Face 2 (Fin 5))
  size_pos := by decide
  order_pos := by rw [Face.card,Fintype.card_fin]; decide
  relation _ := KGraph.cliqueFive.facePalette.image (MixedTree.encodedEquivFin (Face 2 (Fin 5)))
  rainbow _ := KGraph.cliqueFive.facePalette_rainbow.image (MixedTree.encodedEquivFin _).injective
  has_tuple _ := (KGraph.facePalette_tuples_nonempty KGraph.cliqueFive_edges_nonempty).image _

def treeFamily (r : ℕ) : FiniteDirectedFamily := DirectedTree.iterate seedFamily r

theorem treeFamily_size (r : ℕ) : (treeFamily r).size = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change Fintype.card (DirectedTree.StepIndex (treeFamily r)) = 1
    simp only [DirectedTree.StepIndex,Fintype.card_fun,Fintype.card_fin,ih,one_pow]

def treePalette (r : ℕ) : FinitePalette 3 :=
  ⟨(treeFamily r).order,(treeFamily r).relation ⟨0,(treeFamily r).size_pos⟩⟩

theorem treePalette_rainbow (r : ℕ) : (treePalette r).palette.Rainbow :=
  (treeFamily r).rainbow _

theorem treePalette_nonempty (r : ℕ) : (treePalette r).palette.tuples.Nonempty :=
  (treeFamily r).has_tuple _

theorem treePalette_density (r : ℕ) :
    density (fun _ : Unit => (treePalette r).palette) =
      psi r (density (fun _ : Unit => KGraph.cliqueFive.facePalette)) := by
  have hsurj : Function.Surjective
      (fun _ : Unit => (⟨0,(treeFamily r).size_pos⟩ : Fin (treeFamily r).size)) := by
    intro i
    refine ⟨(),Fin.ext ?_⟩
    have hi := i.isLt
    have hs := treeFamily_size r
    omega
  have htree := density_reindex_surjective (treeFamily r).relation (treeFamily r).has_tuple _ hsurj
  change density (fun _ : Unit => (treeFamily r).relation ⟨0,(treeFamily r).size_pos⟩) = _
  rw [htree,treeFamily,DirectedTree.density_iterate]
  congr 1
  have hbase := density_reindex_surjective seedFamily.relation seedFamily.has_tuple
    (fun _ : Unit => (0 : Fin 1)) (by
      intro i
      refine ⟨(),Fin.ext ?_⟩
      have hi := i.isLt
      change i.val < 1 at hi
      omega)
  rw [← hbase]
  exact density_image (fun _ : Unit => KGraph.cliqueFive.facePalette)
    (fun _ => KGraph.facePalette_tuples_nonempty KGraph.cliqueFive_edges_nonempty)
    (fun _ => MixedTree.encodedEquivFin (Face 2 (Fin 5)))

theorem treePalette_outside_seed (r : ℕ) :
    ¬ Nonempty (JoinPartition seedFamily.relation (treePalette r).palette (Fin r)) :=
  DirectedTree.no_joinPartition_iterate seedFamily r _

theorem cliqueFive_faceFamily_palette (j : FaceFamily.Index (fun _ : Unit => KGraph.cliqueFive)) :
    FaceFamily.palette (fun _ : Unit => KGraph.cliqueFive) j = KGraph.cliqueFive.facePalette := by
  change (KGraph.cliqueFive.relabel j.2).facePalette = _
  have he : KGraph.cliqueFive.relabel j.2 = KGraph.cliqueFive := by
    convert KGraph.cliqueFive_relabel (show Fin 5 ≃ Fin 5 from j.2) using 1
    rfl
  rw [he]
  rfl

theorem cliqueFive_cherry_eq_directed :
    CherryDensity.density (fun _ : Unit => KGraph.cliqueFive) =
      density (fun _ : Unit => KGraph.cliqueFive.facePalette) := by
  rw [CherryDensity.density_eq_directed_face_density _ (fun _ => KGraph.cliqueFive_edges_nonempty)]
  have hp := density_reindex_surjective
    (fun _ : Unit => KGraph.cliqueFive.facePalette)
    (fun _ => KGraph.facePalette_tuples_nonempty KGraph.cliqueFive_edges_nonempty)
    (fun _ : FaceFamily.Index (fun _ : Unit => KGraph.cliqueFive) => ())
    (by intro i; exact ⟨⟨(),Equiv.refl _⟩,Subsingleton.elim _ _⟩)
  have hfamily : FaceFamily.palette (fun _ : Unit => KGraph.cliqueFive) =
      (fun _ : FaceFamily.Index (fun _ : Unit => KGraph.cliqueFive) =>
        KGraph.cliqueFive.facePalette) := by
    funext j
    exact cliqueFive_faceFamily_palette j
  rw [hfamily]
  exact hp

theorem treePalette_outside_faceFamily (r : ℕ) :
    ¬ Nonempty (JoinPartition (FaceFamily.palette (fun _ : Unit => KGraph.cliqueFive))
      (treePalette r).palette (Fin r)) := by
  rintro ⟨P⟩
  apply treePalette_outside_seed r
  refine ⟨⟨P.color,P.independent,?_⟩⟩
  intro i f
  let j : FaceFamily.Index (fun _ : Unit => KGraph.cliqueFive) := ⟨(),Equiv.refl _⟩
  let e := MixedTree.encodedEquivFin (Face 2 (Fin 5))
  let g' : Embedding (FaceFamily.palette (fun _ : Unit => KGraph.cliqueFive) j)
      (treePalette r).palette :=
    { toFun := fun v => f (e v)
      injective := f.injective.comp e.injective
      map_tuple := by
        intro t ht
        rw [cliqueFive_faceFamily_palette] at ht
        exact f.map_tuple _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩) }
  obtain ⟨v,hv⟩ := P.data_free j g'
  exact ⟨e v,hv⟩

end SingletonTransfer.CherrySeed
