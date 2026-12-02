module

public import SingletonTransfer.Theorems.ExplicitCherrySequenceLower
public meta import SingletonTransfer.Theorems.ExplicitCherrySequenceLower

@[expose] public section

#eval (SingletonTransfer.CherrySeed.explicitSeedPalette 1).tuples.card
#eval (SingletonTransfer.CherrySeed.explicitSeedPalette 2).tuples.card
#eval SingletonTransfer.CherrySeed.explicitSeedRationalWeight 1 (Sum.inl 0)
#eval SingletonTransfer.CherrySeed.explicitSeedRationalWeight 1 (Sum.inr 0)

#print axioms SingletonTransfer.CherrySeed.explicitSeedPalette_completionDegree_exact
#print axioms SingletonTransfer.CherrySeed.explicitSeedPalette_sequence_deficient
#print axioms SingletonTransfer.CherrySeed.sequenceGraph_explicit_lower_bound
#print axioms SingletonTransfer.CherrySeed.explicitSeedPalette_no_sequence_colouring
