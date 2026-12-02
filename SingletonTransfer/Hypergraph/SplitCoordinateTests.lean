module

public import SingletonTransfer.Hypergraph.OneFreeCoordinate

/-!
# Splitting one coordinate from the remaining coordinates

These tests are exactly arbitrary rectangles between a vertex set in one
coordinate and a relation on all the other coordinates. At arity three
they give the usual vertex–pair tests, including tuples with repetitions
in the tested domain.
-/

@[expose] public section

namespace SingletonTransfer.TestSystem

universe u
variable {k : ℕ} {V : Type u}

/-- One vertex coordinate and its complementary coordinate set are tested. -/
def splitCoordinate (s : Fin k) : TestSystem k := {{s}, Finset.univ.erase s}

def splitSingleton (s : Fin k) : splitCoordinate s := ⟨{s}, by simp [splitCoordinate]⟩

def splitOthers (s : Fin k) : splitCoordinate s :=
  ⟨Finset.univ.erase s, by simp [splitCoordinate]⟩

theorem split_member_cases (s : Fin k) (U : splitCoordinate s) :
    U = splitSingleton s ∨ U = splitOthers s := by
  have h := U.property
  simp only [splitCoordinate, Finset.mem_insert, Finset.mem_singleton] at h
  exact h.imp (fun he => Subtype.ext he) (fun he => Subtype.ext he)

theorem singleton_restrict_eq (s : Fin k) (x : Fin k → V) :
    (fun i : (splitSingleton s).val => x i.val) = fun _ => x s := by
  funext i
  exact congrArg x (Finset.mem_singleton.mp i.property)

section Finite

variable [Fintype V] [DecidableEq V]

/-- The vertex choices accepted by the singleton-coordinate test. -/
def splitVertexDomain {s : Fin k} (Q : Relations (splitCoordinate s) V) : Finset V :=
  Finset.univ.filter (fun v => (fun _ : (splitSingleton s).val => v) ∈ Q (splitSingleton s))

/-- The complementary assignments accepted by the other test. -/
def splitOtherDomain {s : Fin k} (Q : Relations (splitCoordinate s) V) :
    Finset (OtherPositions s → V) :=
  Finset.univ.filter (fun y =>
    (fun i : (splitOthers s).val => y ⟨i.val, (Finset.mem_erase.mp i.property).1⟩) ∈
      Q (splitOthers s))

theorem domain_splitCoordinate {s : Fin k} (Q : Relations (splitCoordinate s) V) :
    domain (splitCoordinate s) Q = cylinder s (splitOtherDomain Q) (splitVertexDomain Q) := by
  ext x
  simp only [mem_domain, mem_cylinder, splitOtherDomain, splitVertexDomain,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hx
    exact ⟨by simpa only [singleton_restrict_eq] using hx (splitSingleton s), hx (splitOthers s)⟩
  · rintro ⟨hv, ho⟩ U
    rcases split_member_cases s U with rfl | rfl
    · simpa only [singleton_restrict_eq] using hv
    · exact ho

theorem card_domain_splitCoordinate {s : Fin k} (Q : Relations (splitCoordinate s) V) :
    (domain (splitCoordinate s) Q).card =
      (splitVertexDomain Q).card * (splitOtherDomain Q).card := by
  rw [domain_splitCoordinate, card_cylinder]

/-- Project an actual rectangle to each of its two coordinate sets. -/
def splitRelations (s : Fin k) (A : Finset V) (B : Finset (OtherPositions s → V)) :
    Relations (splitCoordinate s) V :=
  fun U => (cylinder s B A).image (fun x => fun i : U.val => x i.val)

theorem domain_splitRelations (s : Fin k) (A : Finset V)
    (B : Finset (OtherPositions s → V)) :
    domain (splitCoordinate s) (splitRelations s A B) = cylinder s B A := by
  ext x
  constructor
  · intro hx
    have hx' := mem_domain.mp hx
    obtain ⟨y, hy, hey⟩ := Finset.mem_image.mp (hx' (splitSingleton s))
    obtain ⟨z, hz, hez⟩ := Finset.mem_image.mp (hx' (splitOthers s))
    apply mem_cylinder.mpr
    constructor
    · have hys : y s = x s := congrFun hey ⟨s, Finset.mem_singleton_self s⟩
      exact hys ▸ (mem_cylinder.mp hy).1
    · have hrest : (fun i : OtherPositions s => z i.val) = fun i => x i.val := by
        funext i
        exact congrFun hez ⟨i.val, Finset.mem_erase.mpr ⟨i.property, Finset.mem_univ _⟩⟩
      exact hrest ▸ (mem_cylinder.mp hz).2
  · intro hx
    exact mem_domain.mpr (fun U => Finset.mem_image.mpr ⟨x, hx, rfl⟩)

end Finite
end SingletonTransfer.TestSystem
