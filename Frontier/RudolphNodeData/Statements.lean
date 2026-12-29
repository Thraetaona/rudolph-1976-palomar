module

public import Frontier.RudolphAlternative.Proofs
public import Frontier.RudolphSeamExact.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphNodeData
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut Frontier.RudolphXHodge Frontier.RudolphReduction Frontier.RudolphGeometry Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphSeamPaths Frontier.RudolphAlternative FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}
variable {N p : ℕ} [Fact p.Prime]
    {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup C] [Module (ZMod p) C]

/-- No choice of seam displacement or homology class is left in this
predicate. The uncut form is computed from the transferred cycle. -/
def Cut {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : Forest N) (f : (Fin N → k) →ₗ[k] V) (i : Fin N)
    (R : Return F W h l u x) (T : Y ≃ₗ[ZMod p] Y) (j : C → l.ker) (s r : ℕ)
    (z : C) (c : C₂ (Slice W A h)) : Prop :=
  let g := RudolphOnSheets.motion p r (B.copies i) u (j z).val
  let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
  ∀ b : LinearMap.BilinForm ℝ (H1 ℝ (Slice W A h)), reads c b → b.Nondegenerate ∧
  ∃ (P : Points B f i p s r (T^(p^(2*r+1)*B.copies i)).toLinearMap Q)
    (H : Type) (_ : AddCommGroup H) (_ : Module ℝ H) (_ : FiniteDimensional ℝ H)
    (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H),
    RudolphXHodge.Compatible ω J U ∧ Nonempty (Surgery b (action ℝ R g) ω U) ∧
    ∃ (m : ℕ) (A : Fin m → Atlas),
      let L := fun i => (A i).curve
      Nonempty (Action L J U) ∧
      ∃ e : (Σ a, FixedPlace (L a)) ≃ Center P,
        ∀ v, ((L v.1).place v.2.val).angle = turn P (e v)

abbrev Node_Stmt : Prop :=
  ∀ {N p : ℕ} [Fact p.Prime] {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup C] [Module (ZMod p) C]
    {k V : Type} [Field k] [AddCommGroup V] [Module k V] [Finite Y] [Finite C]
    {B : Forest N} {f : (Fin N → k) →ₗ[k] V} {i : Fin N} {le : A ⊆ K}
    {R : Return F W h l u x} {T : Y ≃ₗ[ZMod p] Y} {j : C → l.ker} {s r S : ℕ}
    {z : C} {c : C₂ (Slice W A h)} {D : C₄ ↥(W.proj ⁻¹' K)},
    S ∣ s → (s : ZMod p) ≠ 0 → Total ℝ le R →
    boundary2 c = 0 → (∀ g, RudolphOriented.preserves (R.act g) c) →
    Filling R.lines (sub W.proj le) (fun y => h y.val) c D →
    Check ℝ le R c D → Cut B f i R T j s r z c → RudolphFinish.Return B f i p S

def Touch (k : Type) [Field k] (le : A ⊆ K) (R : Return F W h l u x) {B : Forest N}
    (P : Handles B (Slice W A h)) (D : C₄ ↥(W.proj ⁻¹' K)) : Prop :=
  let H := fun y : ↥(W.proj ⁻¹' K) => h y.val
  Injects k (inside W.proj K A) H D ∨
    RudolphIncidence.Normal (inside W.proj K A) H k ((sub W.proj le).comp (slice R.lines 0))
      (fun i => (P.a i).toContinuousMap) (fun i => (P.b i).toContinuousMap)

abbrev Touch_Stmt : Prop :=
  ∀ {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {N : ℕ} {B : Forest N} {le : A ⊆ K} {R : Return F W h l u x}
    {P : Handles B (Slice W A h)} {D : C₄ ↥(W.proj ⁻¹' K)}
    {c : C₂ (Slice W A h)} {f : C(Slice W A h,Slice W A h)},
    Continuous h → Tests P f k → Evaluates P c → Touch k le R P D → Check k le R c D

end
end Frontier.RudolphNodeData
