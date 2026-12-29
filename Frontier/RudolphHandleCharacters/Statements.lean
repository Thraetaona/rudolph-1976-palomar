module

public import Frontier.RudolphHandleSpectrum.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleCharacters
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphCircle
  Frontier.RudolphSpace Frontier.RudolphLift Frontier.RudolphTransport
  Frontier.RudolphCharacters Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphPageDual Frontier.RudolphMeasured
variable {N p : ℕ} [Fact p.Prime] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {k : Type} [Field k] {F : Type} [Field F] [Algebra F k]

def enlarge (k : Type) [Field k] {F : Type} [Field F] [Algebra F k] (z : closed F X) :
    closed k X :=
  ⟨fun e => algebraMap F k (z.val e),fun d =>
    ((algebraMap F k).map_add _ _).symm.trans (congrArg _ (z.property d))⟩

def changeField (k : Type) [Field k] {F : Type} [Field F] [Algebra F k] :
    H1 F X → H1 k X :=
  Quotient.lift (fun z : closed F X => (Submodule.Quotient.mk (enlarge k z) : H1 k X)) (by
    intro z w he
    have eq : (Submodule.Quotient.mk z : H1 F X) = Submodule.Quotient.mk w := Quotient.sound he
    obtain ⟨u,hu⟩ := (Submodule.Quotient.eq _).mp eq
    refine (Submodule.Quotient.eq _).mpr ⟨fun y => algebraMap F k (u y),fun e => ?_⟩
    exact ((algebraMap F k).map_sub _ _).symm.trans
      ((congrArg (algebraMap F k) (hu e)).trans ((algebraMap F k).map_sub _ _)))

abbrev Span_Stmt : Prop :=
  ∀ (F k X : Type) [Field F] [Field k] [Algebra F k] [Module.Finite F k] [TopologicalSpace X],
    Submodule.span k (Set.range (changeField k : H1 F X → H1 k X)) = ⊤

/-- Based projection from the actual page to the exterior group. The path
to the handle collection need not lie in the boundary. -/
def project {x : X} {deg : Travel x →+ ℤ} {Z : FiberBundleCore X X ℤ} (reg : Regular deg Z)
    {A : Set X} {h : Z.TotalSpace → ℝ} {y : Slice Z A h}
    (a : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) y.val) (b : Path y y) : Travel x :=
  cls (((a.trans (b.map continuous_subtype_val)).trans a.symm).map reg.cover.continuous)

/-- Actual scalar extension of the restriction image, evaluated on all
handle periods. Step is the forward pullback, hence precomposition by T. -/
structure ReadsRows {E V U : Type} [AddCommGroup E] [Module (ZMod p) E]
    [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U] [Algebra (ZMod p) k]
    {g : ℕ} (T : E ≃ₗ[ZMod p] E) (A : Fin g × Bool → E)
    (r : U →ₗ[k] V) (step : V →ₗ[k] V) (rows : V →ₗ[k] (Fin g × Bool → k)) where
  test : (E →+ ZMod p) → U
  span : Submodule.span k (Set.range test) = ⊤
  pairing : ∀ f i, rows (r (test f)) i = algebraMap (ZMod p) k (f (A i))
  shift : ∀ f, r (test (f.comp T.toLinearMap.toAddMonoidHom)) = step (r (test f))

abbrev Rows_Stmt : Prop :=
  ∀ {N p : ℕ} [Fact p.Prime] {D : Forest N} {d : Loop} {e : OpenPartialHomeomorph E E}
    {r a : ℝ}, RudolphTube.Tube d e r → 0 < a → a < r →
    ∀ {x : ↥(complement d)} {deg : Travel x →+ ℤ} {Z : FiberBundleCore ↥(complement d) ↥(complement d) ℤ}
    {t : Path x x} (m : Meridian deg (cls t)) (reg : Regular deg Z)
    {A : Set ↥(complement d)} (le : A ⊆ RudolphFilled.K d e a)
    {F : Motion ↥A} {h : Z.TotalSpace → ℝ} (R : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (P : Handles D (Slice Z A h)) (base : Path (⟨x,(0:ℤ)⟩ : Z.TotalSpace) P.home.val)
    (T : values deg.ker p ≃ₗ[ZMod p] values deg.ker p),
    let α := abelian deg.ker p
    (∀ g, α (rotate deg (cls t) g) = T (α g)) →
    let k := GaloisField p 2
    let walk := fun i => project reg base (P.edge i)
    (∀ i, deg (walk i) = 0) ∧
    Nonempty (ReadsRows T (fun i => α (strip m (walk i))) (restriction k le R.lines 0)
      (RudolphMeasured.action k R 1) (P.rows k))

end
end Frontier.RudolphHandleCharacters
