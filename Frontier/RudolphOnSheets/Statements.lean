module

public import Frontier.RudolphGeometry.Statements
public import Frontier.RudolphRealCut.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphOnSheets
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented
  Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler
  Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut
open scoped Classical
noncomputable section

variable {n m N p : ℕ} [Fact p.Prime] {kn : Fin n → Loop}
    {idx : Fin m → Fin n} {pos : Fin m → Bool}
    {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup C] [Module (ZMod p) C]

/-- The actual power and central displacement for a least node. -/
def motion (p r d : ℕ) (u w : G) : G :=
  ((p-1)/2) • w + (p^(2*r+1)*d) • u

/-- Missing geometric constructions on the same refined page.
The action on first coordinates is fixed, with the quotient of the
actual center by the indicated line as second coordinate. -/
def AtNode {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (B : Forest N) (f : (Fin N → k) →ₗ[k] V) (i : Fin N) (le : A ⊆ K)
    (R : Return F W h l u x) (T : Y ≃ₗ[ZMod p] Y) (j : C → l.ker) (s r : ℕ) : Prop :=
  ∃ z : C, z ≠ 0 ∧
  let g := motion p r (B.copies i) u (j z).val
  let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
  let H₀ := fun y : ↥(W.proj ⁻¹' K) => h y.val
  ∃ c : C₂ (Slice W A h), boundary2 c = 0 ∧ RudolphOriented.preserves (R.act g) c ∧
  ∃ D, Filling R.lines (sub W.proj le) H₀ c D ∧ Injects ℝ (inside W.proj K A) H₀ D ∧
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

variable {Z : FiberBundleCore X X ℤ} {h₀ : Z.TotalSpace → ℝ}

/-- Precisely the remaining inputs at two already chosen page returns.
Neither a dual sequence nor a trace evaluation is assumed. -/
def Remaining (D : Diagram kn idx pos) (ζ : GaloisField p 2) (rev : Equiv.Perm (Ix D.D))
    (le : A ⊆ K) (R₀ : Return F Z h₀ (AddMonoidHom.id ℤ) 1 x)
    (R : Return F W h l u x) (T : Y ≃ₗ[ZMod p] Y) (j : C → l.ker) (s r : ℕ) : Prop :=
  let k := GaloisField p 2
  let H := fun y : ↥(Z.proj ⁻¹' K) => h₀ y.val
  let V := H1 k (Slice Z A h₀)
  ∃ c : C₂ (Slice Z A h₀), boundary2 c = 0 ∧ RudolphOriented.preserves (R₀.act 1) c ∧
  ∃ L, Filling R₀.lines (sub Z.proj le) H c L ∧ Injects k (inside Z.proj K A) H L ∧
  ∃ q : V ≃ₗ[k] Space D.D k, RudolphGeometry.conjugates p D rev q ∧
    (∀ v, q (action k R₀ 1 v) = time D.D (fun a => ζ ^ a) (q v)) ∧
  ∀ ω : LinearMap.BilinForm k V, reads c ω →
    let f := q.toLinearMap.comp (restriction k le R₀.lines 0)
    let b := LinearMap.BilinForm.congr q ω
    let B := marked D.D (LinearMap.range f)
    ω.Nondegenerate ∧ (∀ x u v, b (weight D.D x u) v = b u (weight D.D x v)) ∧
      ∀ i, least B (cups B b f) i → AtNode B (cups B b f) i le R T j s r

abbrev Sheets_Stmt : Prop :=
  ∀ {n m : ℕ} {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (D : Diagram kn idx pos) (a : Fin n → ℤ) (p : ℕ) [Fact p.Prime]
    (ζ : GaloisField p 2) (rev : Equiv.Perm (Ix D.D)), Selected D a p ζ rev →
    ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X}
    {Y C : Type} [AddCommGroup Y] [Module (ZMod p) Y] [AddCommGroup C] [Module (ZMod p) C]
    [Finite Y] [Finite C] {Z : FiberBundleCore X X ℤ} {h₀ : Z.TotalSpace → ℝ}
    (le : A ⊆ K) (R₀ : Return F Z h₀ (AddMonoidHom.id ℤ) 1 x)
    (R : Return F W h l u x) (T : Y ≃ₗ[ZMod p] Y) (j : C → l.ker) (s r : ℕ),
    D.S ∣ s → (s : ZMod p) ≠ 0 → Total (GaloisField p 2) le R₀ → Total ℝ le R →
      Remaining D ζ rev le R₀ R T j s r → ∀ i, a i = 0

end
end Frontier.RudolphOnSheets
