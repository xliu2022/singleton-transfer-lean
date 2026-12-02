module

public import SingletonTransfer.Palette.DirectedGuards
public import SingletonTransfer.Density.SamplingPrefixExistence

/-! Two-slot prefix patterns combine fixed core vertices with genuinely new sample vertices. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

universe u v
attribute [local instance] Classical.propDecidable
variable {K : Type u} {V : Type v}

def PinPattern (K : Type u) :=
  {p : Fin 2 → Option K // ∀ i j k, p i = some k → p j = some k → i = j}

instance [Fintype K] : Fintype (PinPattern K) :=
  inferInstanceAs (Fintype {p : Fin 2 → Option K //
    ∀ i j k, p i = some k → p j = some k → i = j})

def fillPinPattern (p : PinPattern K) (f : K ↪ V) (z : Fin 2 → Remaining f) : Fin 2 → V :=
  fun i => match p.val i with
    | some k => f k
    | none => (z i).val

theorem fillPinPattern_injective (p : PinPattern K) (f : K ↪ V)
    (z : Fin 2 → Remaining f) (hz : Function.Injective z) :
    Function.Injective (fillPinPattern p f z) := by
  intro i j hij
  cases hi : p.val i with
  | none =>
    cases hj : p.val j with
    | none =>
      exact hz (Subtype.ext (by simpa only [fillPinPattern,hi,hj] using hij))
    | some k =>
      have h : (z i).val = f k := by simpa only [fillPinPattern,hi,hj] using hij
      exact ((z i).property ⟨k,h.symm⟩).elim
  | some k =>
    cases hj : p.val j with
    | none =>
      have h : f k = (z j).val := by simpa only [fillPinPattern,hi,hj] using hij
      exact ((z j).property ⟨k,h⟩).elim
    | some l =>
      have hkl : k = l := f.injective (by simpa only [fillPinPattern,hi,hj] using hij)
      exact p.property i j k hi (hkl ▸ hj)

def joinedCoreEmbedding {m : ℕ} (f : K ↪ V) (g : Fin m ↪ Remaining f) : K ⊕ Fin m ↪ V where
  toFun := Sum.elim f (fun j => (g j).val)
  inj' := by
    intro x y h
    cases x with
    | inl k =>
      cases y with
      | inl l => exact congrArg Sum.inl (f.injective h)
      | inr j => exact ((g j).property ⟨k,h⟩).elim
    | inr i =>
      cases y with
      | inl k => exact ((g i).property ⟨k,h.symm⟩).elim
      | inr j => exact congrArg Sum.inr (g.injective (Subtype.ext h))

@[simp] theorem joinedCoreEmbedding_inl {m : ℕ} (f : K ↪ V) (g : Fin m ↪ Remaining f) (k : K) :
    joinedCoreEmbedding f g (Sum.inl k) = f k := rfl

@[simp] theorem joinedCoreEmbedding_inr {m : ℕ} (f : K ↪ V) (g : Fin m ↪ Remaining f) (j : Fin m) :
    joinedCoreEmbedding f g (Sum.inr j) = (g j).val := rfl

theorem exists_pair_pin_pattern {m : ℕ} (hm : 2 ≤ m)
    (y : Fin 2 → K ⊕ Fin m) (hy : Function.Injective y) :
    ∃ p : PinPattern K, ∃ e : Fin 2 ↪ Fin m, ∀ i,
      y i = match p.val i with | some k => Sum.inl k | none => Sum.inr (e i) := by
  let p₀ : Fin 2 → Option K := fun i => (y i).elim some (fun _ => none)
  have hp₀ : ∀ i j k, p₀ i = some k → p₀ j = some k → i = j := by
    intro i j k hi hj
    have hval (i : Fin 2) (hi : p₀ i = some k) : y i = Sum.inl k := by
      cases h : y i with
      | inl l =>
        have hl : l = k := Option.some.inj (by simpa only [p₀,h,Sum.elim_inl] using hi)
        exact congrArg Sum.inl hl
      | inr n => simp only [p₀,h,Sum.elim_inr,reduceCtorEq] at hi
    exact hy ((hval i hi).trans (hval j hj).symm)
  let p : PinPattern K := ⟨p₀,hp₀⟩
  let : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have he : ∃ e : Fin 2 ↪ Fin m, ∀ i j, y i = Sum.inr j → e i = j := by
    cases h0 : y 0 with
    | inl k =>
      cases h1 : y 1 with
      | inl l =>
        refine ⟨Fin.castLEEmb hm,?_⟩
        intro i j hij
        fin_cases i
        · cases h0.symm.trans hij
        · cases h1.symm.trans hij
      | inr b =>
        obtain ⟨a,hab⟩ := exists_ne b
        refine ⟨⟨![a,b],(Palette.injective_pair_iff a b).mpr hab⟩,?_⟩
        intro i j hij
        fin_cases i
        · cases h0.symm.trans hij
        · exact Sum.inr.inj (h1.symm.trans hij)
    | inr a =>
      cases h1 : y 1 with
      | inl k =>
        obtain ⟨b,hba⟩ := exists_ne a
        refine ⟨⟨![a,b],(Palette.injective_pair_iff a b).mpr (Ne.symm hba)⟩,?_⟩
        intro i j hij
        fin_cases i
        · exact Sum.inr.inj (h0.symm.trans hij)
        · cases h1.symm.trans hij
      | inr b =>
        have hab : a ≠ b := by
          intro h
          have h' := hy (h0.trans ((congrArg Sum.inr h).trans h1.symm))
          exact (by decide : (0 : Fin 2) ≠ 1) h'
        refine ⟨⟨![a,b],(Palette.injective_pair_iff a b).mpr hab⟩,?_⟩
        intro i j hij
        fin_cases i
        · exact Sum.inr.inj (h0.symm.trans hij)
        · exact Sum.inr.inj (h1.symm.trans hij)
  obtain ⟨e,he⟩ := he
  refine ⟨p,e,?_⟩
  intro i
  cases hi : y i with
  | inl k => simp only [p,p₀,hi,Sum.elim_inl]
  | inr j => simp only [p,p₀,hi,Sum.elim_inr,he i j hi]

theorem fillPinPattern_joined {m : ℕ} (f : K ↪ V) (g : Fin m ↪ Remaining f)
    (y : Fin 2 → K ⊕ Fin m) (p : PinPattern K) (e : Fin 2 ↪ Fin m)
    (hrep : ∀ i, y i = match p.val i with | some k => Sum.inl k | none => Sum.inr (e i)) :
    fillPinPattern p f (g ∘ e) = joinedCoreEmbedding f g ∘ y := by
  funext i
  rw [Function.comp_apply,hrep i]
  unfold fillPinPattern
  cases p.val i <;> rfl

end SingletonTransfer.SamplingProbability
