module

public import Frontier.RudolphZEnds.Statements
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCochain
open Frontier.RudolphZEnds Frontier.RudolphReduction

variable {k X V Y Z B R C : Type} [Field k]
  [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
  [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
  [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
  [AddCommGroup C] [Module k C]

/-- X, V, Y are ordinary H¹, boundary H¹, relative H².
Z consists of ordinary one-cochains restricting to boundary cocycles B.
R is relative degree two and C absolute degree three. Class maps on Z and R
are extended arbitrarily off cocycles. The two conditions about zero classes
say that boundary coboundaries extend to absolute coboundaries and that a
relative cocycle is exact exactly when it has a relative primitive. -/
structure Pair (Y Z B R C : Type) [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
    [AddCommGroup C] [Module k C] (f : X →ₗ[k] V) where
  res : Z →ₗ[k] B
  u : Z →ₗ[k] X
  q : B →ₗ[k] V
  d : Z →ₗ[k] R
  D : R →ₗ[k] C
  read : R →ₗ[k] Y
  extend : Function.Surjective res
  absRep : ∀ x, ∃ z, u z = x ∧ d z = 0
  bdRep : Function.Surjective q
  relRep : ∀ y, ∃ a, read a = y ∧ D a = 0
  natural : ∀ z, d z = 0 → q (res z) = f (u z)
  complex : ∀ z, D (d z) = 0
  extendExact : ∀ b, q b = 0 → ∃ z, res z = b ∧ d z = 0 ∧ u z = 0
  relExact : ∀ a, D a = 0 → (read a = 0 ↔ ∃ z, res z = 0 ∧ d z = a)

variable {I A L : Type} [AddCommGroup A] [Module k A] [AddCommGroup L] [Module k L]
  {f : X →ₗ[k] V} (P : Pair Y Z B R C f)

/-- The unquotiented cup products and evaluations. The last two fields
are the compact-support separation input and product-boundary normalization.
No connecting map, exact sequence, or compatible representatives are inputs. -/
structure Cups (I A L : Type) [AddCommGroup A] [Module k A] [AddCommGroup L] [Module k L]
    (ω : LinearMap.BilinForm k V) where
  positive : Submodule k R
  negative : Submodule k R
  above : EndTests I P.D P.read positive
  below : EndTests I P.D P.read negative
  cut : R →ₗ[k] R
  left : ∀ a, cut a ∈ positive
  right : ∀ a, cut a - a ∈ negative
  step1 : Z →ₗ[k] A
  step2 : R →ₗ[k] C
  d2 : A →ₗ[k] C
  restrict : A →ₗ[k] L
  line : B →ₗ[k] L
  vol : Z →ₗ[k] C →ₗ[k] k
  area : B →ₗ[k] L →ₗ[k] k
  leibniz : ∀ a, P.D a = 0 → P.D (cut a) = step2 a
  anti : ∀ z, d2 (step1 z) = -step2 (P.d z)
  natural : ∀ z, restrict (step1 z) = line (P.res z)
  stokes : ∀ z, P.d z = 0 → ∀ a, vol z (d2 a) = -area (P.res z) (restrict a)
  exactZero : ∀ z, P.d z = 0 → P.u z = 0 →
    ∀ a ∈ positive, ∀ b ∈ negative, P.D a = P.D b → vol z (P.D a) = 0
  compact : ∀ a ∈ positive, ∀ b ∈ negative, P.D a = P.D b →
    (∀ z, P.d z = 0 → vol z (P.D a) = 0) →
    ∃ c ∈ positive ⊓ negative, P.D c = P.D a
  fibers : ∀ b c, area b (line c) = ω (P.q b) (P.q c)

/-- Representatives can be chosen compatibly with *any* prescribed
sections on the boundary and in relative degree two. -/
abbrev Representatives_Stmt : Prop :=
  ∀ {k X V Y Z B R C : Type} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
    [AddCommGroup C] [Module k C] (f : X →ₗ[k] V) (P : Pair Y Z B R C f)
    (b : V →ₗ[k] B) (h : Y →ₗ[k] R),
    (∀ v, P.q (b v) = v) → (∀ y, P.read (h y) = y ∧ P.D (h y) = 0) →
    ∃ (δ : V →ₗ[k] Y) (a : X →ₗ[k] Z) (l : V →ₗ[k] Z),
      (∀ z, δ (P.q (P.res z)) = P.read (P.d z)) ∧
      LinearMap.range f = LinearMap.ker δ ∧
      (∀ x, P.u (a x) = x ∧ P.d (a x) = 0 ∧ P.res (a x) = b (f x)) ∧
      (∀ v, P.res (l v) = b v ∧ P.d (l v) = h (δ v))

/-- An endomorphism on boundary classes that commutes with restriction
of ordinary cocycles preserves the entire restriction image. It need not be linear. -/
abbrev Invariant_Stmt : Prop :=
  ∀ {k X V Y Z B R C : Type} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
    [AddCommGroup C] [Module k C] (f : X →ₗ[k] V) (P : Pair Y Z B R C f)
    (g : Z → Z) (t : V → V),
    (∀ z, P.d z = 0 → P.d (g z) = 0 ∧ P.q (P.res (g z)) = t (P.q (P.res z))) →
    ∀ v ∈ LinearMap.range f, t v ∈ LinearMap.range f

abbrev Realize_Stmt : Prop :=
  ∀ {k X V Y Z B R C : Type} [Field k]
    [AddCommGroup X] [Module k X] [AddCommGroup V] [Module k V]
    [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    [AddCommGroup B] [Module k B] [AddCommGroup R] [Module k R]
    [AddCommGroup C] [Module k C] {I A L : Type} [Finite I]
    [AddCommGroup A] [Module k A] [AddCommGroup L] [Module k L]
    (f : X →ₗ[k] V) (P : Pair Y Z B R C f) (ω : LinearMap.BilinForm k V)
    (J : Cups P I A L ω),
    ∃ (δ : V →ₗ[k] Y) (W : Window k X Y R C I) (S : Stokes W Z A L ω f δ)
      (a : X →ₗ[k] Z) (b : V →ₗ[k] B),
      (∀ z, δ (P.q (P.res z)) = P.read (P.d z)) ∧
      (∀ x, P.u (a x) = x ∧ P.d (a x) = 0 ∧ P.res (a x) = b (f x)) ∧
      (∀ v, P.q (b v) = v ∧ P.res (S.lift v) = b v) ∧
      W.d = P.D ∧ W.read = P.read ∧ W.cut = J.cut ∧ W.ev = J.vol.comp a ∧
      S.d1 = P.d ∧ S.d2 = J.d2 ∧ S.boundary = J.area.comp b ∧
      LinearMap.range f = LinearMap.ker δ ∧ DualSequence ω (pairing W) f δ ∧
      ω.orthogonal (LinearMap.range f) = LinearMap.range f

end Frontier.RudolphCochain
