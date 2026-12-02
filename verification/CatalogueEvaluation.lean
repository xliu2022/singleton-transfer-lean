module

public import SingletonTransfer.Palette.GuardedCatalogue
public meta import SingletonTransfer.Palette.GuardedCatalogue

/-! Small executable checks of the finite searches and guard constructions.
These evaluations are not used as proofs. -/

@[expose] public section

open SingletonTransfer SingletonTransfer.Palette

namespace CatalogueEvaluation

def unary : Palette 1 (Fin 1) := ⟨{fun _ => 0}⟩
def forbidden (_ : Fin 1) : Palette 1 (Fin 1) := unary

#eval decide (RootClass forbidden 0 unary)
#eval decide (RootClass forbidden 1 unary)
#eval decide (HasDenominatorWeight unary 1 (1 / 2))
#eval decide (HasDenominatorWeight unary 1 1)
#eval Fintype.card (BaseCatalogue forbidden 0 1 1 (1 / 2) false)
#eval Fintype.card (BaseCatalogue forbidden 0 1 1 (1 / 2) true)
#eval Fintype.card (GuardedCatalogue.Index forbidden 0 1 1 (1 / 2) false)
#eval (GuardedCatalogue.product forbidden 0 1 1 (1 / 2) false).tuples.card
#eval (GuardedCatalogue.product forbidden 0 1 1 (1 / 2) true).tuples.card

def emptyTwo : Palette 3 (Fin 2) := ⟨∅⟩
def emptyTwoOption : PairGuard.Options emptyTwo := fun _ => ⟨(0, 1), by decide⟩

#eval Fintype.card (PairGuard.UncoveredPair emptyTwo)
#eval Fintype.card (PairGuard.Options emptyTwo)
#eval Fintype.card (PairGuard.Color emptyTwo emptyTwoOption)
#eval (PairGuard.palette emptyTwo emptyTwoOption).tuples.card
#eval (PairGuard.symmetricPalette emptyTwo emptyTwoOption).tuples.card

end CatalogueEvaluation
