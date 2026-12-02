module

public import SingletonTransfer.Regularity.RankDecodedApproximation

/-!
The profile-change term in a composite decoder is essential. In this
one-point example both individual colour decodings are exact, but changing
only the lower profile makes the composite decoder wrong everywhere.
-/

@[expose] public section

open SingletonTransfer.Regularity

example :
    (changedLabels (fun _ : Unit => true)
      (fun _ : Unit => (fun b : Bool => fun _ : Unit => b) true ())).card = 0 ∧
    (changedLabels (fun _ : Unit => ()) (fun _ : Unit => ())).card = 0 ∧
    (changedLabels (fun _ : Unit => true)
      (fun _ : Unit => (fun b : Bool => fun _ : Unit => b) false ())).card = 1 := by
  simp [changedLabels]

