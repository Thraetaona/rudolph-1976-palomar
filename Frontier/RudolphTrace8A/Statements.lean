module

public import Frontier.RudolphAligned.Proofs
public import Frontier.RudolphEnds4.Proofs
public import Frontier.RudolphCurrent5.Proofs
public import Frontier.RudolphCurrent6.Proofs
public import Frontier.RudolphReturn6.Proofs
public import Frontier.RudolphJoined7.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3800000
noncomputable section
open Frontier.RudolphXHodge Frontier.RudolphHandles5Metric Module Function
open scoped Classical
namespace Frontier.RudolphTrace8A
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {ω : LinearMap.BilinForm ℝ E} {η : LinearMap.BilinForm ℝ F}
  {u : End ℝ E} {v : End ℝ F} {r s : ℝ}


/-- An equivariant real skew pairing, with its radical still present. -/
structure Action (ω : LinearMap.BilinForm ℝ E) (u : End ℝ E) : Prop where
  skew : ∀ x y, ω x y = -ω y x
  keep : ∀ x y, ω (u x) (u y) = ω x y
  torsion : ∃ n : ℕ, 0 < n ∧ u^n = 1

/-- A symplectic quotient by the full radical. No choice of complement
or intertwining section is part of this specification. -/
def Reads (ω : LinearMap.BilinForm ℝ E) (u : End ℝ E) (r : ℝ) : Prop :=
  ∃ (H : Type) (_ : AddCommGroup H) (_ : Module ℝ H) (_ : FiniteDimensional ℝ H)
    (b : LinearMap.BilinForm ℝ H) (g : End ℝ H) (p : E →ₗ[ℝ] H) (J : H ≃ₗ[ℝ] H),
    Surjective p ∧ b.Nondegenerate ∧ Compatible b J g ∧
    (∀ x y, b (p x) (p y) = ω x y) ∧ (∀ x, g (p x) = p (u x)) ∧ signed J g = r

abbrev Existence_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ω : LinearMap.BilinForm ℝ E} {u : End ℝ E}, Action ω u → ∃ r, Reads ω u r

def plus (ω : LinearMap.BilinForm ℝ E) (η : LinearMap.BilinForm ℝ F) :
    LinearMap.BilinForm ℝ (E × F) :=
  ω.comp (LinearMap.fst ℝ E F) (LinearMap.fst ℝ E F) +
  η.comp (LinearMap.snd ℝ E F) (LinearMap.snd ℝ E F)

abbrev Plus_Stmt : Prop :=
  ∀ {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {ω : LinearMap.BilinForm ℝ E} {η : LinearMap.BilinForm ℝ F}
    {u : End ℝ E} {v : End ℝ F} {r s : ℝ},
    Reads ω u r → Reads η v s → Reads (plus ω η) (u.prodMap v) (r + s)

abbrev Neg_Stmt : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] {ω : LinearMap.BilinForm ℝ E}
    {u : End ℝ E} {r : ℝ}, Reads ω u r → Reads (-ω) u (-r)

end Frontier.RudolphTrace8A
end
