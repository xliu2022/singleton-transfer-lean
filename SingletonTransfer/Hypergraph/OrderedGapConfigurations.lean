module

public import SingletonTransfer.Hypergraph.OrderedPair

/-! Exact two-slot and three-gap configurations around an ordered pair. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Face

universe u
attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I]

def doubleShape (g : Fin 3) : Face 2 (Fin 4) :=
  Face.ofOrderEmbedding ((Fin.succAboveOrderEmb g).trans (Fin.succAboveOrderEmb g.succ))

def doubleExternal (g : Fin 3) : Fin 2 ↪o Fin 4 :=
  OrderEmbedding.ofStrictMono (fun j => ⟨g.val+j.val, by omega⟩)
    (by intro i j hij; exact Nat.add_lt_add_left hij _)

def doubleConfigurationFunction (p : Face 2 I) (g : Fin 3) (v w : I) : Fin 4 → I :=
  if g = 0 then ![v,w,p.lower,p.upper]
  else if g = 1 then ![p.lower,v,w,p.upper]
  else ![p.lower,p.upper,v,w]

theorem doubleConfiguration_strictMono (p : Face 2 I) (g : Fin 3) (v w : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v < w) :
    StrictMono (doubleConfigurationFunction p g v w) := by
  fin_cases g
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hvw
    · exact (p.inGap_zero_iff w).mp hw
    · exact p.lower_lt_upper
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact ((p.inGap_one_iff v).mp hv).1
    · exact hvw
    · exact ((p.inGap_one_iff w).mp hw).2
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact p.lower_lt_upper
    · exact (p.inGap_two_iff v).mp hv
    · exact hvw

def doubleConfiguration (p : Face 2 I) (g : Fin 3) (v w : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v < w) : Fin 4 ↪o I :=
  OrderEmbedding.ofStrictMono (doubleConfigurationFunction p g v w)
    (doubleConfiguration_strictMono p g v w hv hw hvw)

theorem doubleConfiguration_pair (p : Face 2 I) (g : Fin 3) (v w : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v < w) :
    Face.map (doubleConfiguration p g v w hv hw hvw).toEmbedding (doubleShape g) = p := by
  rw [doubleShape, Face.map_ofOrderEmbedding]
  have he : ((Fin.succAboveOrderEmb g).trans (Fin.succAboveOrderEmb g.succ)).trans
      (doubleConfiguration p g v w hv hw hvw) = p.val.orderEmbOfFin p.property := by
    ext i
    fin_cases g <;> fin_cases i <;> rfl
  rw [he]
  apply Subtype.ext
  exact Finset.map_orderEmbOfFin_univ p.val p.property

theorem external_doubleShape (g : Fin 3) :
    ObservationShape.external (doubleShape g) = doubleExternal g := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hg
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hg
  fin_cases g <;> fin_cases i <;> fin_cases j <;> contradiction

theorem doubleConfiguration_external (p : Face 2 I) (g : Fin 3) (v w : I)
    (hv : p.InGap g v) (hw : p.InGap g w) (hvw : v < w) (j : Fin 2) :
    doubleConfiguration p g v w hv hw hvw (ObservationShape.external (doubleShape g) j) =
      ![v,w] j := by
  rw [external_doubleShape]
  fin_cases g <;> fin_cases j <;> rfl

def threeGapAnchors : Fin 2 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono ![1,3] (by decide)

def threeGapShape : Face 2 (Fin 5) := Face.ofOrderEmbedding threeGapAnchors

def threeGapExternal : Fin 3 ↪o Fin 5 :=
  OrderEmbedding.ofStrictMono ![0,2,4] (by decide)

def threeGapConfiguration (p : Face 2 I) (x : Fin 3 → I)
    (hx : ∀ g, p.InGap g (x g)) : Fin 5 ↪o I :=
  OrderEmbedding.ofStrictMono ![x 0,p.lower,x 1,p.upper,x 2] (by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact (p.inGap_zero_iff _).mp (hx 0)
    · exact ((p.inGap_one_iff _).mp (hx 1)).1
    · exact ((p.inGap_one_iff _).mp (hx 1)).2
    · exact (p.inGap_two_iff _).mp (hx 2))

theorem threeGapConfiguration_pair (p : Face 2 I) (x : Fin 3 → I)
    (hx : ∀ g, p.InGap g (x g)) :
    Face.map (threeGapConfiguration p x hx).toEmbedding threeGapShape = p := by
  rw [threeGapShape, Face.map_ofOrderEmbedding]
  have he : threeGapAnchors.trans (threeGapConfiguration p x hx) =
      p.val.orderEmbOfFin p.property := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  apply Subtype.ext
  exact Finset.map_orderEmbOfFin_univ p.val p.property

theorem external_threeGapShape :
    ObservationShape.external threeGapShape = threeGapExternal := by
  symm
  apply Finset.orderEmbOfFin_unique'
  intro j
  apply Finset.mem_sdiff.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hg
  obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hg
  fin_cases i <;> fin_cases j <;> contradiction

theorem threeGapConfiguration_external (p : Face 2 I) (x : Fin 3 → I)
    (hx : ∀ g, p.InGap g (x g)) (j : Fin 3) :
    threeGapConfiguration p x hx (ObservationShape.external threeGapShape j) = x j := by
  rw [external_threeGapShape]
  fin_cases j <;> rfl

end SingletonTransfer.Face
