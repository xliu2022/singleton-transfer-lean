module

public import SingletonTransfer.Cherry.ReservoirGaps

/-!
# Coordinates of the pair--external-vertex incidences of a triangle

An ordered incidence is determined by its pair and its missing vertex.
Consequently distinct triangle incidences are different independent
observation coordinates. Every coordinate keeps the manuscript order.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

attribute [local instance] Classical.propDecidable
variable {r : ℕ}

def externalIndex (p : Face 2 (Fin (r+2))) (v : Fin (r+2)) (hv : v ∉ p.val) : Fin r :=
  ((ObservationShape.externalSet p).orderIsoOfFin (ObservationShape.card_externalSet p)).symm
    ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩

@[simp] theorem external_externalIndex (p : Face 2 (Fin (r+2)))
    (v : Fin (r+2)) (hv : v ∉ p.val) :
    ObservationShape.external p (externalIndex p v hv) = v := by
  change (((ObservationShape.externalSet p).orderIsoOfFin (ObservationShape.card_externalSet p))
    (((ObservationShape.externalSet p).orderIsoOfFin (ObservationShape.card_externalSet p)).symm
      ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩⟩)).val = v
  simp only [OrderIso.apply_symm_apply]

theorem externalIndex_external (p : Face 2 (Fin (r+2))) (j : Fin r) :
    externalIndex p (ObservationShape.external p j) (ObservationShape.external_not_mem p j) = j := by
  apply (ObservationShape.external p).injective
  exact external_externalIndex _ _ _

theorem deleted_not_mem_face (e : Face 3 (Fin (r+2))) (i : Fin 3) :
    e.val.orderEmbOfFin e.property i ∉ (KGraph.faceTuple e.val e.property i).val :=
  Finset.notMem_erase _ _

def edgeIncidence (e : Face 3 (Fin (r+2))) (i : Fin 3) :
    Face 2 (Fin (r+2)) × Fin r :=
  (KGraph.faceTuple e.val e.property i,
    externalIndex _ (e.val.orderEmbOfFin e.property i) (deleted_not_mem_face e i))

@[simp] theorem edgeIncidence_fst (e : Face 3 (Fin (r+2))) (i : Fin 3) :
    (edgeIncidence e i).1 = KGraph.faceTuple e.val e.property i := rfl

@[simp] theorem external_edgeIncidence (e : Face 3 (Fin (r+2))) (i : Fin 3) :
    ObservationShape.external (edgeIncidence e i).1 (edgeIncidence e i).2 =
      e.val.orderEmbOfFin e.property i :=
  external_externalIndex (KGraph.faceTuple e.val e.property i)
    (e.val.orderEmbOfFin e.property i) (deleted_not_mem_face e i)

theorem insert_deleted_face (e : Face 3 (Fin (r+2))) (i : Fin 3) :
    insert (e.val.orderEmbOfFin e.property i) (KGraph.faceTuple e.val e.property i).val = e.val := by
  rw [KGraph.faceTuple_val, Finset.insert_erase (e.val.orderEmbOfFin_mem e.property i)]

theorem edgeIncidence_injective :
    Function.Injective (fun ei : Face 3 (Fin (r+2)) × Fin 3 => edgeIncidence ei.1 ei.2) := by
  rintro ⟨e,i⟩ ⟨e',i'⟩ heq
  have hp := congrArg Prod.fst heq
  change KGraph.faceTuple e.val e.property i = KGraph.faceTuple e'.val e'.property i' at hp
  have hv := congrArg (fun z : Face 2 (Fin (r+2)) × Fin r =>
    ObservationShape.external z.1 z.2) heq
  rw [external_edgeIncidence, external_edgeIncidence] at hv
  dsimp only at hv
  have he : e = e' := by
    apply Subtype.ext
    calc
      e.val = insert (e.val.orderEmbOfFin e.property i)
          (KGraph.faceTuple e.val e.property i).val := (insert_deleted_face e i).symm
      _ = insert (e'.val.orderEmbOfFin e'.property i')
          (KGraph.faceTuple e'.val e'.property i').val := by rw [hv, hp]
      _ = e'.val := insert_deleted_face e' i'
  subst e'
  have hi : i = i' := (e.val.orderEmbOfFin e.property).injective hv
  subst i'
  rfl

def edgeIncidenceEmbedding : (Face 3 (Fin (r+2)) × Fin 3) ↪ (Face 2 (Fin (r+2)) × Fin r) :=
  ⟨fun ei => edgeIncidence ei.1 ei.2, edgeIncidence_injective⟩

theorem edgeIncidence_sourceGap (e : Face 3 (Fin (r+2))) (i : Fin 3) :
    OrderedReservoir.sourceGap (edgeIncidence e i).1
      (ObservationShape.external (edgeIncidence e i).1 (edgeIncidence e i).2) = i := by
  rw [external_edgeIncidence]
  exact OrderedReservoir.sourceGap_eq_of_inGap _ _ _ (Face.faceTuple_inGap e i)

end SingletonTransfer.Cherry
