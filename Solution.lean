module

public import Frontier.RudolphProof10.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

/-- Completed proof of Rudolph's Conjecture (1976), matching `Challenge.lean`. -/
theorem Frontier.RudolphSmooth.rudolph : Frontier.RudolphSmooth.Rudolph :=
  Frontier.RudolphProof10.rudolph
