module

public import Frontier.RudolphRevolve.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphRings
open Frontier.RudolphTowers Frontier.RudolphSmooth Frontier.RudolphSingular Frontier.RudolphTower Frontier.RudolphLift Frontier.RudolphSpace Frontier.RudolphTransport Frontier.RudolphMonodromy Frontier.RudolphSeamOrbit Frontier.RudolphFlight Frontier.RudolphSeamAffine Frontier.RudolphSeamLift Frontier.RudolphSeamReturn Frontier.RudolphYLine Frontier.RudolphCaps Frontier.RudolphOnSheets Frontier.RudolphLiftSum Frontier.RudolphTogether Frontier.RudolphStride Frontier.RudolphRevolve Frontier.RudolphPhase Frontier.RudolphBookCyclic Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphBookAnnuli Frontier.RudolphZRoots Frontier.RudolphWinding Frontier.RudolphXTurn FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {j : Fin n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

def rim (side : Bool) : Radial := if side then inner else outerRim

def speed (L : Forest n) (j : Fin n) (side : Bool) :=
  if side then L.incoming j else L.outgoing j

def ring (C : Cut (D := F) L j D) (c : Fin (L.copies j)) (side : Bool) :=
  Set.range (seam C (rim side) c)

abbrev Rotation_Stmt : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A : Set X} {F : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {L : Forest n} {j : Fin n} {D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}
    {S s : ℕ}, Numeric L S → S ∣ s →
    ∀ (C : Cut (D := F) L j D) (c : Fin (L.copies j)) (side : Bool) (v : Circle),
      let a := seam C (rim side) c
      (∀ m : ℕ, D.act (m*L.copies j : ℕ) (a v) =
        a (cis ((m:ℝ)*turns (speed L j side))*v)) ∧
      ∀ k : ℕ, D.act (s*k : ℕ) (a v) = a v

/-- Every point on both actual rims of every lifted collar.
For the action on centers choose the displacement along the same
seam line. Nonzero z excludes fixed points on the rims themselves. -/
abbrev Rims_Stmt : Prop :=
  ∀ {p s r : ℕ} [Fact p.Prime] {X E C : Type} [TopologicalSpace X] [AddCommGroup E]
    [Module (ZMod p) E] [AddCommGroup C] [Module (ZMod p) C] {x : X}
    {Z : FiberBundleCore X X ℤ} {deg : Travel x →+ ℤ} {t : Travel x}
    {T : E ≃ₗ[ZMod p] E} {U : C ≃ₗ[ZMod p] C} {α : Travel x → E} {B : E →+ E →+ C}
    (H : Refinement deg t Z (action deg T) (action deg U) α B),
    let _ := H.add
    let _ := H.top
    let M := p^(2*r+1)
    let N := p^(2*(r+1)+1)
    deg t = 1 → U^M = 1 → T^(M*s) = 1 → (∀ g : H.l.ker, p • g = 0) →
    ∀ {A : Set X} {h : Z.TotalSpace → ℝ} {k : H.W.TotalSpace → ℝ} {F : Book ↥A}
      (D : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x)
      (R : Return F.flow H.W k H.l (H.π t) x)
      (i : C(Slice H.W A k,Slice Z A h)),
    Principal i (action0 R) → (∀ b, (i b).val = forget Z H.W H.l b.val) →
    (∀ g y, i (R.act g y) = D.act (H.l g) (i y)) →
    ∀ {n : ℕ} {L : Forest n} {j : Fin n} {S : ℕ}, Numeric L S → S ∣ s →
    ∀ (V : Cut (D := F) L j D) (c : Fin (L.copies j)) (side : Bool) (z : C),
      let d := L.copies j
      let w := ((p-1)/2) • central H z
      let G := motion p (r+1) d (H.π t) (central H z)
      let Q := C ⧸ Submodule.span (ZMod p) ({z} : Set C)
      let A' := ring V c side
      ∀ y ∈ A', let Y := ↥(i ⁻¹' {y})
      ∀ b : Y,
        (z ≠ 0 → 3 < p → (s : ZMod p) ≠ 0 →
          (R.act ((N*d) • H.π t))^[s] b.val = b.val ∧
          ((R.act G)^[s] b.val).val = deck H.W (s • w) b.val.val ∧
          (R.act G)^[s] b.val ≠ b.val ∧ R.act G b.val ≠ b.val) ∧
        ∃ (a : Path (D.act (H.l G) y) y) (e : H.l.ker ≃ Y) (step : Y → Y),
          (∀ t, a t ∈ A') ∧ e 0 = b ∧ (∀ v, (e v).val.val = deck H.W v.val b.val.val) ∧
          Runs i R G step a ∧ (∀ q : Y, (step^[s] q).val.val = deck H.W (s • w) q.val.val) ∧
          ∃ O : Orbit (T^(N*d)).toLinearMap Q s,
            ∀ q : Y, centers (T^(N*d)).toLinearMap O.a O.f (chart H z (e.symm q)) =
              chart H z (e.symm (step q))

end
end Frontier.RudolphRings
