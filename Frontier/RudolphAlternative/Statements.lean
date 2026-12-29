module

public import Frontier.RudolphIncidence.Proofs
public import Frontier.RudolphOnSheets.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphAlternative
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented Frontier.RudolphLagFinish Frontier.RudolphSmoothSigned Frontier.RudolphSmooth Frontier.RudolphXPage Frontier.RudolphTrace Frontier.RudolphYLine Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler Frontier.RudolphEichlerDivisors Frontier.RudolphRealCut Frontier.RudolphXHodge Frontier.RudolphReduction Frontier.RudolphGeometry FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
  {u : G} {h : W.TotalSpace → ℝ} {x : X}

/-- Either use degree-three cap injectivity, or give intersection numbers
on the actual handle edges together with the simplex identities. -/
def Check (k : Type) [Field k] (le : A ⊆ K) (R : Return F W h l u x)
    (c : C₂ (Slice W A h)) (D : C₄ ↥(W.proj ⁻¹' K)) : Prop :=
  let H := fun y : ↥(W.proj ⁻¹' K) => h y.val
  let j := (sub W.proj le).comp (slice R.lines 0)
  let B := inside W.proj K A
  Injects k B H D ∨
    (Continuous H ∧ ∃ (g : ℕ) (a b : Fin g → Edge (Slice W A h)),
      RudolphIncidence.Normal B H k j a b ∧ RudolphIncidence.detects k a b ∧
      ∀ ω : LinearMap.BilinForm k (H1 k (Slice W A h)), reads c ω → RudolphIncidence.expands a b ω)

abbrev Oriented_Stmt : Prop :=
  ∀ {k X G : Type} [Field k] [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X} (le : A ⊆ K)
    (R : Return F W h l u x), Total k le R →
    ∀ (c : C₂ (Slice W A h)), boundary2 c = 0 →
    ∀ g, preserves (R.act g) c →
      let H := fun y : ↥(W.proj ⁻¹' K) => h y.val
      ∀ D, Filling R.lines (sub W.proj le) H c D → Check k le R c D →
      let f := restriction k le R.lines 0
      let V := H1 k (Slice W A h)
      ∃ (ω : LinearMap.BilinForm k V) (T : V ≃ₗ[k] V),
        reads c ω ∧ ω.IsRefl ∧ T.toLinearMap = action k R g ∧
        (∀ a b, ω (T a) (T b) = ω a b) ∧
        (∀ a ∈ LinearMap.range f, T a ∈ LinearMap.range f) ∧
        ω.orthogonal (LinearMap.range f) = LinearMap.range f

abbrev Count_Stmt : Prop :=
  ∀ {n m : ℕ} {kn : Fin n → Loop} {idx : Fin m → Fin n} {pos : Fin m → Bool}
    (G : Diagram kn idx pos) (a : Fin n → ℤ) (p : ℕ) [Fact p.Prime]
    (ζ : GaloisField p 2) (rev : Equiv.Perm (Ix G.D)), Selected G a p ζ rev →
    ∀ {X : Type} [TopologicalSpace X] {K A : Set X} {F : Motion ↥A} {Z : FiberBundleCore X X ℤ}
      {h : Z.TotalSpace → ℝ} {x : X} (le : A ⊆ K) (R : Return F Z h (AddMonoidHom.id ℤ) 1 x),
    let k := GaloisField p 2
    Total k le R →
    ∀ (c : C₂ (Slice Z A h)), boundary2 c = 0 → RudolphOriented.preserves (R.act 1) c →
    let H := fun y : ↥(Z.proj ⁻¹' K) => h y.val
    ∀ D, Filling R.lines (sub Z.proj le) H c D → Check k le R c D →
    let V := H1 k (Slice Z A h)
    ∃ ω : LinearMap.BilinForm k V, reads c ω ∧
    ∀ q : V ≃ₗ[k] Space G.D k, conjugates p G rev q →
      (∀ v, q (action k R 1 v) = time G.D (fun j => ζ ^ j) (q v)) →
      let f := q.toLinearMap.comp (restriction k le R.lines 0)
      let b := LinearMap.BilinForm.congr q ω
      ω.Nondegenerate → (∀ x u v, b (weight G.D x u) v = b u (weight G.D x v)) →
      let B := marked G.D (LinearMap.range f)
      (∀ i, least B (cups B b f) i → RudolphFinish.Return B (cups B b f) i p G.S) →
      B.Paired ∧ (∀ t, coefficient B t = 0) ∧ ∀ i, a i = 0

abbrev Real_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X} (le : A ⊆ K)
    (R : Return F W h l u x), Total ℝ le R →
    ∀ (c : C₂ (Slice W A h)), boundary2 c = 0 →
    ∀ g, RudolphOriented.preserves (R.act g) c →
      let H₀ := fun y : ↥(W.proj ⁻¹' K) => h y.val
      ∀ D, Filling R.lines (sub W.proj le) H₀ c D → Check ℝ le R c D →
      let V := H1 ℝ (Slice W A h)
      ∃ b : LinearMap.BilinForm ℝ V, reads c b ∧ (b.Nondegenerate →
        ∀ {N : ℕ} (B : Forest N) {k E : Type} [Field k] [AddCommGroup E] [Module k E]
          (f : (Fin N → k) →ₗ[k] E) (i : Fin N) (p S : ℕ) [Fact p.Prime]
          {Y Z : Type} [AddCommGroup Y] [Module (ZMod p) Y] [Finite Y]
          [AddCommGroup Z] [Module (ZMod p) Z] [Finite Z]
          (s r : ℕ) (T : Y →ₗ[ZMod p] Y) (P : Points B f i p s r T Z),
        S ∣ s → (s : ZMod p) ≠ 0 →
        ∀ {H : Type} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
          (ω : LinearMap.BilinForm ℝ H) (J : H ≃ₗ[ℝ] H) (U : Module.End ℝ H),
          Compatible ω J U → Surgery b (action ℝ R g) ω U →
          ∀ (m : ℕ) (A : Fin m → Atlas),
          let L := fun i => (A i).curve
          Nonempty (Action L J U) →
          ∀ e : (Σ a, FixedPlace (L a)) ≃ Center P,
            (∀ v, ((L v.1).place v.2.val).angle = turn P (e v)) →
              RudolphFinish.Return B f i p S)

end
end Frontier.RudolphAlternative
