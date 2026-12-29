module

public import Frontier.RudolphStride.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRevolve
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {x : X}
  {W : FiberBundleCore X X G} {A : Set X} {k : W.TotalSpace → ℝ}
  {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}
  {F : Motion ↥A} {l : G →+ ℤ} {u : G}
  {D : Return F Z h (AddMonoidHom.id ℤ) 1 x} {R : Return F W k l u x}
  {i : C(Slice W A k,Slice Z A h)} {y : Slice Z A h}

def Runs (i : C(Slice W A k,Slice Z A h)) (R : Return F W k l u x)
    (g : G) (step : ↥(i ⁻¹' {y}) → ↥(i ⁻¹' {y}))
    {v : Slice Z A h} (a : Path v y) : Prop :=
  ∀ b, ∃ q : Path (R.act g b.val) (step b).val, ∀ t, i (q t) = a t

abbrev Path_Stmt : Prop :=
  ∀ {X G : Type} [TopologicalSpace X] [AddGroup G] [TopologicalSpace G] {x : X}
    {W : FiberBundleCore X X G} {A : Set X} {k : W.TotalSpace → ℝ}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ}
    {F : Motion ↥A} {l : G →+ ℤ} {u : G}
    {D : Return F Z h (AddMonoidHom.id ℤ) 1 x} {R : Return F W k l u x}
    {i : C(Slice W A k,Slice Z A h)} {y : Slice Z A h},
    (∀ g y, i (R.act g y) = D.act (l g) (i y)) →
    ∀ (g : G) (S : Set (Slice Z A h)), y ∈ S → Set.MapsTo (D.act (l g)) S S →
    ∀ (a : Path (D.act (l g) y) y), (∀ t, a t ∈ S) →
    ∀ step, Runs i R g step a →
    ∀ n : ℕ, ∃ a' : Path (D.act (l (n • g)) y) y,
      (∀ t, a' t ∈ S) ∧ Runs i R (n • g) (step^[n]) a'

/-- Lifting a closing path in an invariant set, for instance a seam
circle, yields an actual affine center motion. The path supplied here
is entirely downstairs. There is no closing hypothesis upstairs. -/
abbrev Revolve_Stmt : Prop :=
  ∀ {p s r d : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    let M := p^(2*r+1)
    let N := p^(2*(r+1)+1)
    deg t = 1 → U^M = 1 → T^(M*s) = 1 → (∀ g : H.l.ker, p • g = 0) →
    ∀ {A : Set X} {h : Z.TotalSpace → ℝ} {k : H.W.TotalSpace → ℝ} {F : Motion ↥A}
      (D : Return F Z h (AddMonoidHom.id ℤ) 1 x)
      (R : Return F H.W k H.l (H.π t) x)
      (i : C(Slice H.W A k,Slice Z A h)),
    Principal i (action0 R) → (∀ b, (i b).val = forget Z H.W H.l b.val) →
    (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) →
    ∀ z : C,
      let g := (M*d) • H.π t
      let w := ((p-1)/2) • central H z
      let G := motion p (r+1) d (H.π t) (central H z)
      ∀ (S : Set (Slice Z A h)) (y : Slice Z A h), y ∈ S → Set.MapsTo (D.act (H.l g)) S S →
      ∀ a : Path (D.act (H.l g) y) y, (∀ t, a t ∈ S) →
      let Y := ↥(i ⁻¹' {y})
      let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
      ∀ b : Y,
        ∃ (a' : Path (D.act (H.l G) y) y) (e : H.l.ker ≃ Y) (step : Y → Y),
          (∀ t, a' t ∈ S) ∧ e 0 = b ∧ (∀ v, (e v).val.val = deck H.W v.val b.val.val) ∧
          Runs i R G step a' ∧ (∀ c : Y, (step^[s] c).val.val = deck H.W (s • w) c.val.val) ∧
          ∃ O : Orbit (T^(N*d)).toLinearMap Q s,
            ∀ c : Y, centers (T^(N*d)).toLinearMap O.a O.f (chart H z (e.symm c)) =
              chart H z (e.symm (step c))

end
end Frontier.RudolphRevolve
