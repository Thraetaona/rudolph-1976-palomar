module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs
public import Frontier.RudolphJoined8.Proofs
public import Frontier.RudolphLive8.Proofs
public import Frontier.RudolphUnion9.Proofs
public import Frontier.RudolphProof10.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
open Frontier.RudolphSmooth
#check (@Frontier.RudolphProof10.rudolph : Frontier.RudolphSmooth.Rudolph)
#print Frontier.RudolphSmooth.Rudolph
#print Frontier.RudolphProof10.Independence_Stmt
#print axioms Frontier.RudolphProof10.rudolph
#print axioms Frontier.RudolphProof10.independent
#print axioms Frontier.RudolphProof10.cancel
#print axioms Frontier.RudolphGlobal10.assemble
#print axioms Frontier.RudolphReject10.eliminate
#print axioms Frontier.RudolphAnnulus8M.compare
#check (@Frontier.RudolphProof10.independent :
  LinearIndependent ℤ (Frontier.RudolphClassical7Group.value ∘ Frontier.RudolphClassical6Types.knot))
example :
  ∀ {n : ℕ} (K : Fin n → Loop) (a : Fin n → ℤ),
    (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    (∀ i j, Isotopic (K i) (K j) → i = j) →
    ∀ {m : ℕ} (idx : Fin m → Fin n) (pos : Fin m → Bool),
    (∀ i, count idx pos i = a i) →
    ∀ k d, HasSum (List.ofFn (occurrence K idx pos)) k → Disk k d → ∀ i, a i = 0
  := @Frontier.RudolphProof10.rudolph
