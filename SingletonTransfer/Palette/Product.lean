module

public import SingletonTransfer.Palette.Basic
public import Mathlib.Data.Fintype.Prod

/-! Coordinatewise finite products of palettes. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {k : ℕ} {V : Type u} {W : Type v} {U : Type w}

section Binary
variable [DecidableEq V] [DecidableEq W]

/-- A tuple in a product is permitted exactly when both projections are. -/
def prod (P : Palette k V) (Q : Palette k W) : Palette k (V × W) where
  tuples := (P.tuples ×ˢ Q.tuples).image (fun p i => (p.1 i, p.2 i))

@[simp] theorem mem_prod {P : Palette k V} {Q : Palette k W} {t : Fin k → V × W} :
    t ∈ (P.prod Q).tuples ↔
      (Prod.fst ∘ t) ∈ P.tuples ∧ (Prod.snd ∘ t) ∈ Q.tuples := by
  constructor
  · intro ht
    obtain ⟨⟨s,r⟩, hsr, he⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_product.mp hsr with ⟨hs, hr⟩
    subst t
    exact ⟨hs,hr⟩
  · intro ht
    exact Finset.mem_image.mpr ⟨(Prod.fst ∘ t, Prod.snd ∘ t),
      Finset.mem_product.mpr ht, by funext i; exact Prod.eta (t i)⟩

def fstHom (P : Palette k V) (Q : Palette k W) : Hom (P.prod Q) P where
  toFun := Prod.fst
  map_tuple := fun _ ht => (mem_prod.mp ht).1

def sndHom (P : Palette k V) (Q : Palette k W) : Hom (P.prod Q) Q where
  toFun := Prod.snd
  map_tuple := fun _ ht => (mem_prod.mp ht).2

/-- The product has the usual homomorphism universal property. -/
def liftHom {P : Palette k V} {Q : Palette k W} {A : Palette k U}
    (f : Hom A P) (g : Hom A Q) : Hom A (P.prod Q) where
  toFun x := (f x, g x)
  map_tuple := fun t ht => mem_prod.mpr ⟨f.map_tuple t ht,g.map_tuple t ht⟩

/-- Every map to a product is uniquely determined by its projected maps. -/
def homProdEquiv {P : Palette k V} {Q : Palette k W} {A : Palette k U} :
    Hom A (P.prod Q) ≃ (Hom A P × Hom A Q) where
  toFun f := ((fstHom P Q).comp f, (sndHom P Q).comp f)
  invFun fg := liftHom fg.1 fg.2
  left_inv f := Hom.ext (fun _ => rfl)
  right_inv fg := by
    apply Prod.ext <;> apply Hom.ext <;> intro x <;> rfl

theorem hom_prod_iff {P : Palette k V} {Q : Palette k W} {A : Palette k U} :
    Nonempty (Hom A (P.prod Q)) ↔ Nonempty (Hom A P) ∧ Nonempty (Hom A Q) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨⟨(fstHom P Q).comp f⟩,⟨(sndHom P Q).comp f⟩⟩
  · rintro ⟨⟨f⟩,⟨g⟩⟩
    exact ⟨liftHom f g⟩

theorem Rainbow.prod_left {P : Palette k V} {Q : Palette k W} (hP : P.Rainbow) :
    (P.prod Q).Rainbow := by
  intro t ht i j he
  apply hP _ (mem_prod.mp ht).1
  exact congrArg Prod.fst he

theorem Rainbow.prod_right {P : Palette k V} {Q : Palette k W} (hQ : Q.Rainbow) :
    (P.prod Q).Rainbow := by
  intro t ht i j he
  apply hQ _ (mem_prod.mp ht).2
  exact congrArg Prod.snd he

theorem Symmetric.prod {P : Palette k V} {Q : Palette k W}
    (hP : P.Symmetric) (hQ : Q.Symmetric) : (P.prod Q).Symmetric := by
  intro σ t ht
  exact mem_prod.mpr ⟨hP σ _ (mem_prod.mp ht).1,hQ σ _ (mem_prod.mp ht).2⟩

end Binary

section Indexed
variable {I : Type z} [Fintype I] [DecidableEq I]
  {V : I → Type u} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- The simultaneous coordinatewise product of a finite indexed family. -/
def pi (P : ∀ i, Palette k (V i)) : Palette k (∀ i, V i) where
  tuples := Finset.univ.filter (fun t => ∀ i, (fun j => t j i) ∈ (P i).tuples)

@[simp] theorem mem_pi {P : ∀ i, Palette k (V i)} {t : Fin k → ∀ i, V i} :
    t ∈ (pi P).tuples ↔ ∀ i, (fun j => t j i) ∈ (P i).tuples := by
  simp [pi]

def evalHom (P : ∀ i, Palette k (V i)) (i : I) : Hom (pi P) (P i) where
  toFun x := x i
  map_tuple := fun _ ht => mem_pi.mp ht i

def piHom {P : ∀ i, Palette k (V i)} {A : Palette k U}
    (f : ∀ i, Hom A (P i)) : Hom A (pi P) where
  toFun x i := f i x
  map_tuple := fun t ht => mem_pi.mpr (fun i => (f i).map_tuple t ht)

/-- The maps to a finite product are exactly the compatible coordinate maps. -/
def homPiEquiv {P : ∀ i, Palette k (V i)} {A : Palette k U} :
    Hom A (pi P) ≃ (∀ i, Hom A (P i)) where
  toFun f i := (evalHom P i).comp f
  invFun f := piHom f
  left_inv f := Hom.ext (fun _ => rfl)
  right_inv f := by
    funext i
    exact Hom.ext (fun _ => rfl)

theorem hom_pi_iff {P : ∀ i, Palette k (V i)} {A : Palette k U} :
    Nonempty (Hom A (pi P)) ↔ ∀ i, Nonempty (Hom A (P i)) := by
  classical
  constructor
  · rintro ⟨f⟩ i
    exact ⟨(evalHom P i).comp f⟩
  · intro h
    exact ⟨piHom (fun i => Classical.choice (h i))⟩

theorem rainbow_pi_of_factor (P : ∀ i, Palette k (V i)) (i : I)
    (hi : (P i).Rainbow) : (pi P).Rainbow := by
  intro t ht j l hjl
  apply hi _ (mem_pi.mp ht i)
  exact congrArg (fun x => x i) hjl

theorem symmetric_pi (P : ∀ i, Palette k (V i))
    (hP : ∀ i, (P i).Symmetric) : (pi P).Symmetric := by
  intro σ t ht
  exact mem_pi.mpr (fun i => hP i σ _ (mem_pi.mp ht i))

end Indexed
end SingletonTransfer.Palette
