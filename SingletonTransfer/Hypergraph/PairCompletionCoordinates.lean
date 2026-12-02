module

public import SingletonTransfer.Hypergraph.Faces

/-! A pair and an external vertex determine its unique triangle and deleted coordinate. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Face

universe u
variable {I : Type u} [LinearOrder I]

def completePair (p : Face 2 I) (v : I) (hv : v ∉ p.val) : Face 3 I :=
  ⟨insert v p.val,by rw [Finset.card_insert_of_notMem hv,p.property]⟩

def completionPosition (p : Face 2 I) (v : I) (hv : v ∉ p.val) : Fin 3 :=
  (((completePair p v hv).val).orderIsoOfFin (completePair p v hv).property).symm
    ⟨v,Finset.mem_insert_self _ _⟩

theorem deletedOutside (e : Face 3 I) (i : Fin 3) :
    e.val.orderEmbOfFin e.property i ∉ (KGraph.faceTuple e.val e.property i).val :=
  Finset.notMem_erase _ _

theorem completePair_faceTuple (e : Face 3 I) (i : Fin 3) :
    completePair (KGraph.faceTuple e.val e.property i) (e.val.orderEmbOfFin e.property i)
      (deletedOutside e i) = e := by
  apply Subtype.ext
  exact Finset.insert_erase (e.val.orderEmbOfFin_mem e.property i)

theorem at_completionPosition (p : Face 2 I) (v : I) (hv : v ∉ p.val) :
    (completePair p v hv).val.orderEmbOfFin (completePair p v hv).property
      (completionPosition p v hv) = v := by
  exact congrArg Subtype.val (((completePair p v hv).val.orderIsoOfFin
    (completePair p v hv).property).apply_symm_apply ⟨v,Finset.mem_insert_self _ _⟩)

theorem completionPosition_faceTuple (e : Face 3 I) (i : Fin 3) :
    completionPosition (KGraph.faceTuple e.val e.property i) (e.val.orderEmbOfFin e.property i)
      (deletedOutside e i) = i := by
  apply (e.val.orderEmbOfFin e.property).injective
  have h := at_completionPosition (KGraph.faceTuple e.val e.property i)
    (e.val.orderEmbOfFin e.property i) (deletedOutside e i)
  simpa only [completePair_faceTuple] using h

end SingletonTransfer.Face
