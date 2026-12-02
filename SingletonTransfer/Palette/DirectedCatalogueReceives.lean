module

public import SingletonTransfer.Palette.DirectedGuardCatalogue

/-! Every actual disjoint core and guard extension is represented in the finite catalogue. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette.DirectedGuardCatalogue

universe u
variable {V : Type u}

def coreGuardEmbedding {F : FiniteDirectedFamily} {q n : ℕ}
    {b : Fin F.size} {P : Palette 3 V}
    (e : Embedding ((F.relation b).blowup (q.choose 2+1)) P)
    (g : Fin n ↪ V) (hdis : ∀ x a, e x ≠ g a) : Color F q n ↪ V :=
  ⟨Sum.elim e g,Sum.elim_injective.mpr ⟨e.injective,g.injective,hdis⟩⟩

theorem exists_entry_embedding {F : FiniteDirectedFamily} {q n : ℕ}
    {b : Fin F.size} {P : Palette 3 V} (hP : P.Rainbow)
    (e : Embedding ((F.relation b).blowup (q.choose 2+1)) P)
    (g : Fin n ↪ V) (hdis : ∀ x a, e x ≠ g a)
    (hguard : (P.clone (coreGuardEmbedding e g hdis)).GuardCompletionAtLeast Sum.inr
      ((1-directedGuardDeficit q)*n)) :
    ∃ i : Index F q n, Nonempty (Embedding (relation i) P) := by
  let f := coreGuardEmbedding e g hdis
  have hcore : ContainsCore F q n b (P.clone f) := by
    intro t ht
    apply mem_clone.mpr
    exact e.map_tuple t (mem_blowup.mpr ht)
  let i : Index F q n := ⟨b,⟨P.clone f,hP.clone f,hcore,(guardTest_iff _).mpr hguard⟩⟩
  exact ⟨i,⟨cloneEmbedding P f⟩⟩

end SingletonTransfer.Palette.DirectedGuardCatalogue
