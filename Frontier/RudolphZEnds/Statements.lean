module

public import Frontier.RudolphReduction.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphZEnds
open Frontier.RudolphReduction

variable {k R C X Y V Z A L : Type} [Field k] [AddCommGroup R] [Module k R]
  [AddCommGroup C] [Module k C] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
  [AddCommGroup V] [Module k V] [AddCommGroup Z] [Module k Z] [AddCommGroup A] [Module k A]
  [AddCommGroup L] [Module k L]

/-- Relative cochains in degree two. The tests are evaluations on finite
cycles representing a homology basis. For either one-sided support condition
translate the cycles far enough in the opposite direction. -/
structure EndTests (ι : Type) (d : R →ₗ[k] C) (read : R →ₗ[k] Y) (side : Submodule k R) where
  test : ι → R →ₗ[k] k
  T : R →ₗ[k] R
  detect : ∀ z, d z = 0 → (∀ i, test i z = 0) → read z = 0
  closed : ∀ z, d z = 0 → d (T z) = 0
  faithful : ∀ z, d z = 0 → read (T z) = 0 → read z = 0
  leave : ∀ z ∈ side, ∀ i, ∃ m : ℕ, ∀ n ≥ m, test i (T^[n] z) = 0

/-- R is relative C², C is absolute C³. Extend class evaluation linearly
off the cocycles. ev evaluates against absolute 1-classes on compactly
supported cochains, extended linearly if needed. pd is ordinary compact
support duality, applied to an exact ordinary cochain d u = d v which has
both support bounds. There is no assumption of cyclic duality. -/
structure Window (k X Y R C ι : Type) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup Y] [Module k Y] [AddCommGroup R] [Module k R]
    [AddCommGroup C] [Module k C] where
  d : R →ₗ[k] C
  read : R →ₗ[k] Y
  rep : Y →ₗ[k] R
  cycle : ∀ y, d (rep y) = 0
  sectionMap : ∀ y, read (rep y) = y
  ev : X →ₗ[k] C →ₗ[k] k
  positive : Submodule k R
  negative : Submodule k R
  above : EndTests ι d read positive
  below : EndTests ι d read negative
  cut : R →ₗ[k] R
  left : ∀ z, cut z ∈ positive
  right : ∀ z, cut z - z ∈ negative
  pd : ∀ u ∈ positive, ∀ v ∈ negative, d u = d v → (∀ x, ev x (d u) = 0) →
    ∃ a ∈ positive ⊓ negative, d a = d u

variable {ι : Type} (W : Window k X Y R C ι)

def pairing : X →ₗ[k] Y →ₗ[k] k where
  toFun x := (W.ev x).comp (W.d.comp (W.cut.comp W.rep))
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- Z consists of absolute 1-cochains whose boundary restriction is closed.
A and L are compactly supported absolute and boundary 2-cochains.
step1, step2 and timesLine are cup product with dρ on the three domains.
Representatives on the image of δ are chosen by lifting boundary cocycles. -/
structure Stokes (Z A L : Type) [AddCommGroup Z] [Module k Z] [AddCommGroup A] [Module k A]
    [AddCommGroup L] [Module k L] (ω : LinearMap.BilinForm k V)
    (res : X →ₗ[k] V) (δ : V →ₗ[k] Y) where
  lift : V →ₗ[k] Z
  d1 : Z →ₗ[k] R
  d2 : A →ₗ[k] C
  step1 : Z →ₗ[k] A
  step2 : R →ₗ[k] C
  restrict : A →ₗ[k] L
  timesLine : V →ₗ[k] L
  boundary : V →ₗ[k] L →ₗ[k] k
  connecting : ∀ v, d1 (lift v) = W.rep (δ v)
  leibniz : ∀ z, W.d z = 0 → W.d (W.cut z) = step2 z
  anti : ∀ a, d2 (step1 a) = -step2 (d1 a)
  natural : ∀ v, restrict (step1 (lift v)) = timesLine v
  integration : ∀ x a, W.ev x (d2 a) = -boundary (res x) (restrict a)
  fibers : ∀ x v, boundary x (timesLine v) = ω x v

abbrev Escape_Stmt : Prop :=
  ∀ {F U T H I : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup T]
    [Module F T] [AddCommGroup H] [Module F H] [Finite I]
    (d : U →ₗ[F] T) (read : U →ₗ[F] H) (side : Submodule F U),
    EndTests I d read side → ∀ z ∈ side, d z = 0 → read z = 0

abbrev Separation_Stmt : Prop :=
  ∀ {F E H U T I : Type} [Field F] [AddCommGroup E] [Module F E] [AddCommGroup H]
    [Module F H] [AddCommGroup U] [Module F U] [AddCommGroup T] [Module F T] [Finite I]
    (Q : Window F E H U T I), ∀ y, (∀ x, pairing Q x y = 0) → y = 0

abbrev Duality_Stmt : Prop :=
  ∀ {F E H U T I B D M N : Type} [Field F] [AddCommGroup E] [Module F E]
    [AddCommGroup H] [Module F H] [AddCommGroup U] [Module F U] [AddCommGroup T]
    [Module F T] [Finite I] [AddCommGroup B] [Module F B] [AddCommGroup D] [Module F D]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
    (Q : Window F E H U T I) (ω : LinearMap.BilinForm F B)
    (r : E →ₗ[F] B) (δ : B →ₗ[F] H),
    LinearMap.range r = LinearMap.ker δ → Stokes Q D M N ω r δ →
    DualSequence ω (pairing Q) r δ ∧ ω.orthogonal (LinearMap.range r) = LinearMap.range r

end Frontier.RudolphZEnds
