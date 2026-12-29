module

public import Frontier.RudolphLiftSum.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphTogether
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphFour Frontier.RudolphStokes Frontier.RudolphShiftHomology Frontier.RudolphSpace Frontier.RudolphHeightBoundary Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageH1 Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphOriented Frontier.RudolphSweep Frontier.RudolphLiftSum Frontier.RudolphTower FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
  {A K : Set X} {F : Motion ↥A} {x : X}
  {Z : FiberBundleCore X X ℤ} {W : FiberBundleCore X X G}
  {k : W.TotalSpace → ℝ} {h : Z.TotalSpace → ℝ} {l : G →+ ℤ} {u : G}

def action0 (R : Return F W k l u x) (a : l.ker) : C(Slice W A k,Slice W A k) :=
  ⟨R.act a.val,(R.act a.val).continuous⟩

def OnBoth (le : A ⊆ K) (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
    (R : Return F W k l u x) (i : C(Slice W A k,Slice Z A h)) : Prop :=
  Principal i (action0 R) ∧
  ∀ (L : Lifts i (action0 R)) (c : C₂ (Slice Z A h)),
    boundary2 c = 0 → preserves (D.act 1) c →
    boundary2 (L.tri c) = 0 ∧ (∀ g, preserves (R.act g) (L.tri c)) ∧
    ∃ (w : C₄ ↥(Z.proj ⁻¹' K)) (v : C₄ ↥(W.proj ⁻¹' K)),
      Filling D.lines (sub Z.proj le) (fun y => h y.val) c w ∧
      Filling R.lines (sub W.proj le) (fun y => k y.val) (L.tri c) v

abbrev Together_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G]
    {A K : Set X} {F : Motion ↥A} {x : X}
    {Z : FiberBundleCore X X ℤ} {W : FiberBundleCore X X G}
    {h : Z.TotalSpace → ℝ} {l : G →+ ℤ} {u : G} [Finite l.ker]
    {deg : Travel x →+ ℤ} {π : Travel x →+ G},
    Regular deg Z → Regular π W → IsCoveringMap (forget Z W l) →
    Function.Surjective (forget Z W l) → Both Z (AddMonoidHom.id ℤ) h →
    ∀ (le : A ⊆ K), ThirdZero K →
    let f := forget Z W l
    let k := h ∘ f
    ∀ (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
      (R : Return F W k l u x) (i : C(Slice W A k,Slice Z A h)),
      IsCoveringMap i → (∀ z, (i z).val = f z.val) → Carries R.lines D.lines f 0 i →
      (∀ g y, i (R.act g y) = D.act (l g) (i y)) → OnBoth le D R i

abbrev Period_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Motion ↥A}
    {x : X} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}
    (D : Return F Z h (AddMonoidHom.id ℤ) 1 x) (c : C₂ (Slice Z A h)),
    preserves (D.act 1) c → ∀ n, preserves (D.act n) c

end
end Frontier.RudolphTogether
