module

public import Frontier.RudolphZRoots.Statements
public import Frontier.RudolphZEnds.Statements
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZSurface
open Frontier.RudolphTowers Frontier.RudolphTrace Frontier.RudolphWinding
  Frontier.RudolphReduction Frontier.RudolphXPage Frontier.RudolphYLine
  Frontier.RudolphZRoots Frontier.RudolphZEnds Frontier.RudolphXHodge
  Frontier.RudolphXTurn Frontier.RudolphCaps

noncomputable section
open scoped Classical

abbrev Turn := AddCircle (1:ℝ)

/-- θ is an actual tangent angle in positive turns. Subtract the deck
translation u to get a rotation with finite period s projecting with degree ℓ. -/
def Lift (ℓ s r : ℕ) (u a θ : ℝ) : Prop :=
  s • ((θ-u:ℝ) : Turn) = 0 ∧
  ℓ • ((θ-u:ℝ) : Turn) = (ℓ^(2*r+1)) • (a : Turn)

abbrev Local_Stmt : Prop :=
  ∀ (ℓ S s r : ℕ) (u a θ : ℝ), (ℓ : ZMod S) = -1 → S ∣ s → ℓ.Coprime s →
    S • (a : Turn) = 0 → Lift ℓ s r u a θ →
    Real.cot (Real.pi * θ) = Real.cot (Real.pi * (u + a))

variable {n : ℕ} {K E R A W : Type} [Field K] [AddCommGroup E] [Module K E]
  [Field R] [AddCommGroup A] [Module R A] [AddCommGroup W] [Module R W]
  [Finite A] [Finite W] {s : ℕ} {T : A →ₗ[R] A}
  (D : Forest n) (F : (Fin n → K) →ₗ[K] E)

abbrev CentersOf (O : Orbit T W s) := Fixed (centers T O.a O.f)

def atCenters (O : Orbit T W s) (θ : CentersOf O → ℝ) : ℝ :=
  let _ := Fintype.ofFinite (CentersOf O)
  ∑ p, Real.cot (Real.pi * θ p)

structure Points (i : Fin n) (ℓ s r : ℕ) (T : A →ₗ[R] A) (W : Type)
    [AddCommGroup W] where
  actions : (j : Fin n) → Fin (D.copies j) → Bool → Orbit T W s
  angle : ∀ j c b, CentersOf (actions j c b) → ℝ
  parent : ∀ j ∈ returning D F i, ∀ c p, Lift ℓ s r (displacement D F i j ℓ)
    (turns (D.incoming j)) (angle j c true p)
  child : ∀ j ∈ returning D F i, ∀ c p, Lift ℓ s r (-(displacement D F i j ℓ))
    (-(turns (D.outgoing j))) (angle j c false p)

def total {i : Fin n} {ℓ r : ℕ} (P : Points D F i ℓ s r T W) : ℝ :=
  ∑ j ∈ returning D F i, ∑ c : Fin (D.copies j),
    (atCenters (P.actions j c true) (P.angle j c true) +
      atCenters (P.actions j c false) (P.angle j c false))

abbrev Endpoint_Stmt : Prop :=
  ∀ {m : ℕ} (B : Forest m) (S : ℕ), Numeric B S → ∀ j,
    S • ((turns (B.incoming j)) : Turn) = 0 ∧ S • ((turns (B.outgoing j)) : Turn) = 0

/-- A contradiction to the fixed point formula, quantified over all
center actions and their actual tangent angles. -/
def mismatch (i : Fin n) (ℓ S : ℕ) : Prop :=
  ∀ {k B C : Type} [Field k] [AddCommGroup B] [Module k B] [Finite B]
    [AddCommGroup C] [Module k C] [Finite C] (s r : ℕ) (T : B →ₗ[k] B)
    (P : Points D F i ℓ s r T C), (s : k) ≠ 0 → S ∣ s → ℓ.Coprime s →
  ∀ {X V Y H : Type} [AddCommGroup X] [Module ℝ X] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H),
    ω.Nondegenerate → Compatible ω J U → Cutting X V Y ω U →
    signed J U ≠ total D F P

abbrev Surface_Stmt : Prop :=
  ∀ S : ℕ, S ≠ 0 →
  ∃ ℓ : ℕ, ∃ _ : Fact ℓ.Prime, 3 < ℓ ∧ (ℓ : ZMod S) = -1 ∧
  ∃ ζ : GaloisField ℓ 2, orderOf ζ = S ∧
  ∀ {m : ℕ} (B : Forest m), Numeric B S →
  ∃ rev : Equiv.Perm (Ix B), (∀ a, (rev a).1 = a.1) ∧
    (∀ a, ζ ^ a.2.val * ζ ^ (rev a).2.val = 1) ∧
    (∀ a, frobeniusEquiv (GaloisField ℓ 2) ℓ (ζ ^ a.2.val) = ζ ^ (rev a).2.val) ∧
  let k := GaloisField ℓ 2
  ∀ {X Y M N I Z L C : Type} [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] [Finite I]
    [AddCommGroup Z] [Module k Z] [AddCommGroup L] [Module k L] [AddCommGroup C] [Module k C]
    (Q : Window k X Y M N I) (ω : LinearMap.BilinForm k (Space B k))
    (f : X →ₗ[k] Space B k) (δ : Space B k →ₗ[k] Y),
    LinearMap.range f = LinearMap.ker δ → Stokes Q Z L C ω f δ → ω.Nondegenerate →
    (∀ v, rev.arrowCongr (frobeniusEquiv k ℓ).toEquiv v ∈ LinearMap.range f ↔
      v ∈ LinearMap.range f) →
    (∀ v ∈ LinearMap.range f, time B (fun a => ζ ^ a) v ∈ LinearMap.range f) →
    (∀ u v, ω (time B (fun a => ζ ^ a) u) (time B (fun a => ζ ^ a) v) = ω u v) →
    (∀ x u v, ω (weight B x u) v = ω u (weight B x v)) →
    (∀ i j, B.block i = B.block j ↔ ∀ x, preserves B (LinearMap.range f) x → x i = x j) →
    (B.Paired ∧ ∀ t, coefficient B t = 0) ∨
      ∃ i, least B (cups B ω f) i ∧ mismatch B (cups B ω f) i ℓ S

end
end Frontier.RudolphZSurface
