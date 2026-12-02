module

public import SingletonTransfer.Regularity.ComplexEmbedding

/-!
Kernel examples retain isolated vertices in the actual graph embedding.
Positive domain counts, empty edge patterns, an empty isolated cluster,
and a nonidentity injective cluster map are all exercised.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.Regularity.LocalVertices

namespace Phase16EmbeddingChecks

attribute [local instance] Classical.propDecidable

abbrev V (_ : Fin 4) := Fin 1
def a : ∀ i, V i := fun _ => 0
def e012 : Finset (Fin 4) := {0, 1, 2}

def F : KGraph 3 (Fin 4) where
  edges := {e012}
  uniform := by
    intro e he
    have he' : e = e012 := Finset.mem_singleton.mp he
    subst e
    norm_num [e012]

def G : KGraph 3 (Sigma V) where
  edges := {toEdge (globalRestrict a e012)}
  uniform := by
    intro e he
    have he' : e = toEdge (globalRestrict a e012) := Finset.mem_singleton.mp he
    subst e
    rw [card_toEdge]
    norm_num [e012]

def R (Y : Finset (Fin 4)) : Finset (LocalVertices V Y) := {globalRestrict a Y}

theorem host_condition : ∀ e ∈ F.edges, ∀ b ∈ R e, toEdge b ∈ G.edges := by
  intro e he b hb
  have he' : e = e012 := Finset.mem_singleton.mp he
  subst e
  have hb' : b = globalRestrict a e012 := Finset.mem_singleton.mp hb
  subst b
  exact Finset.mem_singleton_self _

theorem domain_nonempty : (globalDomain R F.edges).Nonempty := by
  refine ⟨a, ?_⟩
  simp [mem_globalDomain, R]

-- 1. Vertex 3 is genuinely isolated in the source graph.
example : ∀ e ∈ F.edges, (3 : Fin 4) ∉ e := by
  intro e he
  have he' : e = e012 := Finset.mem_singleton.mp he
  subst e
  decide

-- 2. The actual constrained assignment domain has positive count.
example : (globalDomain R F.edges).card = 1 := by
  apply Nat.le_antisymm
  · calc
      _ ≤ Fintype.card (∀ i, V i) := Finset.card_le_univ _
      _ = 1 := by simp
  · exact domain_nonempty.card_pos

-- 3. Positive count yields an actual embedding with four distinct images,
-- including an image in the isolated source vertex's own cluster.
example : ∃ f : KGraph.Embedding F G,
    (Finset.univ.image f).card = 4 ∧ (f 3).fst = 3 ∧ f 3 ≠ f 0 := by
  obtain ⟨f, hf⟩ := exists_embedding_of_globalDomain_card_pos F G R F.edges
    (Finset.Subset.refl _) host_condition (Nat.cast_pos.mpr domain_nonempty.card_pos)
  refine ⟨f, ?_, hf 3, ?_⟩
  · rw [Finset.card_image_of_injective _ f.injective]
    simp
  · intro h
    have h' := f.injective h
    norm_num at h'

def emptyGraph (k : ℕ) (X : Type) : KGraph k X where
  edges := ∅
  uniform := by simp

-- 4. An edgeless pattern still embeds all four source vertices.
example : ∃ f : KGraph.Embedding (emptyGraph 3 (Fin 4)) (emptyGraph 3 (Sigma V)),
    (Finset.univ.image f).card = 4 := by
  let Z : ∀ Y : Finset (Fin 4), Finset (LocalVertices V Y) := fun _ => ∅
  obtain ⟨f, _⟩ := exists_embedding_of_globalDomain_nonempty
    (emptyGraph 3 (Fin 4)) (emptyGraph 3 (Sigma V)) Z ∅
    (by simp [emptyGraph]) (by simp [emptyGraph])
    (by rw [globalDomain_empty]; exact ⟨a, Finset.mem_univ _⟩)
  refine ⟨f, ?_⟩
  rw [Finset.card_image_of_injective _ f.injective]
  simp

-- 5. An empty cluster at an isolated vertex cannot be silently discarded.
example :
    (globalDomain (V := fun _ : Fin 1 => Fin 0) (fun _ => ∅) ∅).card = 0 ∧
      ¬ Nonempty (KGraph.Embedding (emptyGraph 3 (Fin 1))
        (emptyGraph 3 (Sigma (fun _ : Fin 1 => Fin 0)))) := by
  constructor
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b _
    exact Fin.elim0 (b 0)
  · rintro ⟨f⟩
    exact Fin.elim0 (f 0).snd

def shift : Fin 2 ↪ Fin 3 where
  toFun := Fin.succ
  inj' := Fin.succ_injective 2

-- 6. A prescribed injective cluster map can skip a host cluster.
example : ∃ f : KGraph.Embedding (emptyGraph 2 (Fin 2))
    (emptyGraph 2 (Sigma (fun _ : Fin 3 => Fin 1))),
    (f 0).fst = 1 ∧ (f 1).fst = 2 := by
  let Z : ∀ Y : Finset (Fin 2), Finset (LocalVertices (fun _ => Fin 1) Y) := fun _ => ∅
  obtain ⟨f, hf⟩ := exists_indexed_embedding_of_globalDomain_nonempty
    (emptyGraph 2 (Fin 2)) (emptyGraph 2 (Sigma (fun _ : Fin 3 => Fin 1))) shift Z ∅
    (by simp [emptyGraph]) (by simp [emptyGraph])
    (by rw [globalDomain_empty]; exact ⟨fun _ => 0, Finset.mem_univ _⟩)
  exact ⟨f, hf 0, hf 1⟩

-- 7. A nonempty downward-closed complex with exact discrepancy really
-- yields the host embedding, with no positive-count premise supplied.
example : ∃ f : KGraph.Embedding F G, (f 3).fst = 3 := by
  let H := e012.powerset.erase ∅
  have hFH : F.edges ⊆ H := by
    intro e he
    have he' : e = e012 := Finset.mem_singleton.mp he
    subst e
    exact Finset.mem_erase.mpr ⟨by decide,
      Finset.mem_powerset.mpr (Finset.Subset.refl _)⟩
  have hpos : ∀ X ∈ H, 0 < X.card := by
    intro X hX
    exact Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hX).1)
  have hclosed : PartiteComplex.DownClosed H := by
    intro X hX Y hYX hY
    exact Finset.mem_erase.mpr ⟨(Finset.card_pos.mp hY).ne_empty,
      Finset.mem_powerset.mpr
        (hYX.trans (Finset.mem_powerset.mp (Finset.mem_erase.mp hX).2))⟩
  have hR (Y : Finset (Fin 4)) : R Y = Finset.univ := by
    ext b
    simp only [R, Finset.mem_singleton, Finset.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  have hdisc : ∀ X ∈ H, DiscrepancyOn (R X) (PartiteComplex.lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card (Fin 4))) 1 0 := by
    intro X _ B _ _
    rw [hR X]
    simp only [discrepancy, Finset.univ_inter, one_mul, sub_self, abs_zero,
      zero_mul, le_refl]
  have hD : instDecidableEqFin 4 =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  have hV : instDecidableEqFin 1 =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  rw [hD, hV] at hdisc
  obtain ⟨f, hf⟩ := PartiteComplex.exists_embedding_of_discrepancy_complex F G R H
    (fun _ => 1) (fun _ => 0) hFH host_condition hpos hclosed
    (by intro X _; norm_num) (by intro X _; norm_num) hdisc (by simp)
  exact ⟨f, hf 3⟩

end Phase16EmbeddingChecks
