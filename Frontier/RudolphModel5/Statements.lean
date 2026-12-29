module

public import Frontier.RudolphReduce5.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphModel5

open Frontier.RudolphFlight Frontier.RudolphMonodromy Frontier.RudolphMeasured
  Frontier.RudolphPageDual Frontier.RudolphDual4Rank Frontier.RudolphReduce5
  Frontier.RudolphRealCut Frontier.RudolphReduction

def inc (A : Set X) : C(↥A,X) := ⟨Subtype.val,continuous_subtype_val⟩

def vanishing (A : Set X) := LinearMap.ker (pull ℝ (inc A))

def seams (b : LinearMap.BilinForm ℝ (H1 ℝ X)) (A : Set X) :=
  vanishing A ⊓ b.orthogonal (vanishing A)

abbrev Range_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (v : X ≃ₜ X) (A : Set X) (m : ℕ),
    Set.MapsTo v A A → 0 < m → (∀ x ∈ A, v^[m] x = x) →
    let t := pull ℝ (⟨v,v.continuous⟩ : C(X,X))
    (∀ x, t x ∈ vanishing A ↔ x ∈ vanishing A) ∧
      ∀ x, (t^m) x - x ∈ vanishing A

def Model (b : LinearMap.BilinForm ℝ (H1 ℝ X)) (L : Submodule ℝ (H1 ℝ X))
    (t : Module.End ℝ (H1 ℝ X)) (B : Set X) (m : ℕ) : Prop :=
  let J := seams b B
  FiniteDimensional ℝ (Page b J) ∧
  ∃ (ω : LinearMap.BilinForm ℝ (Page b J)) (U : Module.End ℝ (Page b J)),
    Descends b J t ω U ∧
    ω.Nondegenerate ∧ (∀ x y, ω x y = -ω y x) ∧ (∀ x y, ω (U x) (U y) = ω x y) ∧
    (vanishing B ≤ b.orthogonal (vanishing B) → U^m = 1) ∧
    ∃ S : Surgery b t ω U, S.seam = J ∧
    ∃ A : Submodule ℝ (Page b J), ω.orthogonal A = A ∧ (∀ x ∈ A, U x ∈ A) ∧
      ∀ x : b.orthogonal J, (projection b J x ∈ A ↔ x.val ∈ reduced b L J)

abbrev Actual_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {K A : Set X} {F : Motion ↥A} {W : FiberBundleCore X X G} {l : G →+ ℤ}
    {u : G} {h : W.TotalSpace → ℝ} {x : X} {le : A ⊆ K}
    (R : Return F W h l u x) {c : C₂ (Slice W A h)} {D : C₄ ↥(W.proj ⁻¹' K)},
    Total ℝ le R → boundary2 c = 0 →
    Filling R.lines (sub W.proj le) (fun y => h y.val) c D → Enough ℝ (sub W.proj le) →
    ∀ g, RudolphOriented.preserves (R.act g) c →
    ∀ (B : Set (Slice W A h)) (m : ℕ), Set.MapsTo (R.act g) B B → 0 < m →
    (∀ y ∈ B, (R.act g)^[m] y = y) →
    ∀ (b : LinearMap.BilinForm ℝ (H1 ℝ (Slice W A h))), reads c b → b.Nondegenerate →
    let L := LinearMap.range (restriction ℝ le R.lines 0)
    b.orthogonal L = L ∧ Model b L (action ℝ R g) B m

end Frontier.RudolphModel5
end
