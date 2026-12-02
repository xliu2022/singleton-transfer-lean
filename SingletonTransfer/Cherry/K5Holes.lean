module

public import SingletonTransfer.Cherry.K5PairSystem

/-!
# Holes, links and exceptional cherries

Every mass below is an actual finite probability sum.  The same law can read
different genuine reduced classes by the full pair-sample construction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

open WeightedKernel K5Averaging

universe u v
attribute [local instance] Classical.propDecidable

structure PairSet (I : Type u) (X : Type v) where
  sets : I → I → Finset X
  symmetric : ∀ i j, sets i j = sets j i

namespace PairSet

variable {I : Type u} {X : Type v}

instance : CoeFun (PairSet I X) (fun _ => I → I → Finset X) := ⟨PairSet.sets⟩

def union (Φ Ψ : PairSet I X) : PairSet I X where
  sets i j := Φ i j ∪ Ψ i j
  symmetric i j := by rw [Φ.symmetric i j,Ψ.symmetric i j]

def inter (Φ Ψ : PairSet I X) : PairSet I X where
  sets i j := Φ i j ∩ Ψ i j
  symmetric i j := by rw [Φ.symmetric i j,Ψ.symmetric i j]

def diff (Φ Ψ : PairSet I X) : PairSet I X where
  sets i j := Φ i j \ Ψ i j
  symmetric i j := by rw [Φ.symmetric i j,Ψ.symmetric i j]

instance : Union (PairSet I X) := ⟨union⟩
instance : Inter (PairSet I X) := ⟨inter⟩
instance : SDiff (PairSet I X) := ⟨diff⟩

@[simp] theorem union_apply (Φ Ψ : PairSet I X) (i j : I) :
    (Φ ∪ Ψ) i j = Φ i j ∪ Ψ i j := rfl

@[simp] theorem inter_apply (Φ Ψ : PairSet I X) (i j : I) :
    (Φ ∩ Ψ) i j = Φ i j ∩ Ψ i j := rfl

@[simp] theorem diff_apply (Φ Ψ : PairSet I X) (i j : I) :
    (Φ \ Ψ) i j = Φ i j \ Ψ i j := rfl

end PairSet

namespace PairSystem

variable {I : Type u} {X : Type v} [Fintype X]

def tripleMass (A : PairSystem I X) (μ : X → ℝ) (i j k : I)
    (U V W : Finset X) : ℝ :=
  event (prodWeight μ (prodWeight μ μ))
    (fun x => x.1 ∈ U ∧ x.2.1 ∈ V ∧ x.2.2 ∈ W ∧
      A.Edge i j k x.1 x.2.1 x.2.2)

def HasWidth (μ : X → ℝ) (K : Finset I) (Φ : PairSet I X) (σ : ℝ) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, i ≠ j → σ ≤ mass μ (Φ i j)

def Hole (A : PairSystem I X) (μ : X → ℝ) (K : Finset I)
    (Φ : PairSet I X) (error width : ℝ) : Prop :=
  HasWidth μ K Φ width ∧
    ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K, i ≠ j → i ≠ k → j ≠ k →
      A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k) ≤ error

def Intersects (μ : X → ℝ) (K : Finset I) (Φ Ψ : PairSet I X) (δ : ℝ) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, i ≠ j → δ ≤ mass μ (Φ i j ∩ Ψ i j)

def DisjointAt (μ : X → ℝ) (K : Finset I) (Φ Ψ : PairSet I X) (δ : ℝ) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, i ≠ j → mass μ (Φ i j ∩ Ψ i j) < δ

def link (A : PairSystem I X) (Q : I → I → X) (l : I) : PairSet I X where
  sets i j := Finset.univ.filter (fun v => A.Edge l i j (Q i l) (Q j l) v)
  symmetric i j := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, A.swap_last]

def Inhabited (A : PairSystem I X) (K L M : Finset I)
    (Q R S : I → I → X) : Prop :=
  ∀ k ∈ K, ∀ l ∈ L, ∀ m ∈ M, A.Edge k l m (Q k l) (R k m) (S l m)

def IntersectingLinks (A : PairSystem I X) (μ : X → ℝ)
    (K L M : Finset I) (Q R : I → I → X) (δ : ℝ) : Prop :=
  ∀ l ∈ L, ∀ m ∈ M, Intersects μ K (A.link Q l) (A.link R m) δ

def DisjointLinks (A : PairSystem I X) (μ : X → ℝ)
    (K L M : Finset I) (Q R : I → I → X) (δ : ℝ) : Prop :=
  ∀ l ∈ L, ∀ m ∈ M, DisjointAt μ K (A.link Q l) (A.link R m) δ

/-- A cherry inside a pair-set with a large completion back into that set. -/
def Exceptional (A : PairSystem I X) (μ : X → ℝ) (Φ : PairSet I X)
    (ε : ℝ) (i j k : I) (a b : X) : Prop :=
  a ∈ Φ i j ∧ b ∈ Φ i k ∧
    ε ≤ event μ (fun c => c ∈ Φ j k ∧ A.Edge i j k a b c)

def Wicked (A : PairSystem I X) (μ : X → ℝ) (ε : ℝ) : Prop :=
  A.CompletionDense μ (1/3+ε) ∧ A.FreeFive

omit [Fintype X] in
theorem HasWidth.restrict {μ : X → ℝ} {K L : Finset I} {Φ : PairSet I X} {σ : ℝ}
    (h : HasWidth μ K Φ σ) (hLK : L ⊆ K) : HasWidth μ L Φ σ :=
  fun i hi j hj hij => h i (hLK hi) j (hLK hj) hij

theorem Hole.restrict {A : PairSystem I X} {μ : X → ℝ} {K L : Finset I}
    {Φ : PairSet I X} {ε σ : ℝ} (h : A.Hole μ K Φ ε σ) (hLK : L ⊆ K) :
    A.Hole μ L Φ ε σ :=
  ⟨h.1.restrict hLK,fun i hi j hj k hk hij hik hjk =>
    h.2 i (hLK hi) j (hLK hj) k (hLK hk) hij hik hjk⟩

theorem Hole.mono {A : PairSystem I X} {μ : X → ℝ} {K : Finset I}
    {Φ : PairSet I X} {ε ε' σ σ' : ℝ} (h : A.Hole μ K Φ ε σ)
    (hε : ε ≤ ε') (hσ : σ' ≤ σ) : A.Hole μ K Φ ε' σ' :=
  ⟨fun i hi j hj hij => hσ.trans (h.1 i hi j hj hij),
    fun i hi j hj k hk hij hik hjk => (h.2 i hi j hj k hk hij hik hjk).trans hε⟩

omit [Fintype X] in
theorem Intersects.symm {μ : X → ℝ} {K : Finset I} {Φ Ψ : PairSet I X} {δ : ℝ}
    (h : Intersects μ K Φ Ψ δ) : Intersects μ K Ψ Φ δ := by
  intro i hi j hj hij
  simpa only [Finset.inter_comm] using h i hi j hj hij

omit [Fintype X] in
theorem Intersects.restrict {μ : X → ℝ} {K L : Finset I} {Φ Ψ : PairSet I X} {δ : ℝ}
    (h : Intersects μ K Φ Ψ δ) (hLK : L ⊆ K) : Intersects μ L Φ Ψ δ :=
  fun i hi j hj hij => h i (hLK hi) j (hLK hj) hij

omit [Fintype X] in
theorem DisjointAt.symm {μ : X → ℝ} {K : Finset I} {Φ Ψ : PairSet I X} {δ : ℝ}
    (h : DisjointAt μ K Φ Ψ δ) : DisjointAt μ K Ψ Φ δ := by
  intro i hi j hj hij
  simpa only [Finset.inter_comm] using h i hi j hj hij

omit [Fintype X] in
theorem DisjointAt.restrict {μ : X → ℝ} {K L : Finset I} {Φ Ψ : PairSet I X} {δ : ℝ}
    (h : DisjointAt μ K Φ Ψ δ) (hLK : L ⊆ K) : DisjointAt μ L Φ Ψ δ :=
  fun i hi j hj hij => h i (hLK hi) j (hLK hj) hij

omit [Fintype X] in
theorem Inhabited.restrict {A : PairSystem I X} {K L M K' L' M' : Finset I}
    {Q R S : I → I → X} (h : A.Inhabited K L M Q R S)
    (hK : K' ⊆ K) (hL : L' ⊆ L) (hM : M' ⊆ M) : A.Inhabited K' L' M' Q R S :=
  fun k hk l hl m hm => h k (hK hk) l (hL hl) m (hM hm)

theorem CompletionDense.link_width {A : PairSystem I X} {μ : X → ℝ} {d : ℝ}
    (h : A.CompletionDense μ d) (Q : I → I → X) (K : Finset I) (l : I)
    (hl : l ∉ K) : HasWidth μ K (A.link Q l) d := by
  intro i hi j hj hij
  have hli : l ≠ i := fun he => hl (he ▸ hi)
  have hlj : l ≠ j := fun he => hl (he ▸ hj)
  have hd := h l i j hli hlj hij (Q i l) (Q j l)
  simpa only [event_eq_mass,link] using hd

end PairSystem
end SingletonTransfer.Cherry
