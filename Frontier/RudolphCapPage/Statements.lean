module

public import Frontier.RudolphFlowDisk.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCapPage
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphSmooth Frontier.RudolphDiskGluing Frontier.RudolphDiskExterior
  Frontier.RudolphFilled Frontier.RudolphTube Frontier.RudolphCircle
open scoped unitInterval
noncomputable section

variable {d : Loop} {e : OpenPartialHomeomorph E E} {a r : ℝ}
  {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)}

def orient (s : Bool) (z : Circle) := if s then z⁻¹ else z

def phase (s : Bool) (p : Solid) : Circle :=
  orient s ⟨p.2.val,by
    change p.2.val ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact p.2.property⟩

def roll (s : Bool) (t : ℝ) (p : Solid) : Solid :=
  (p.1,⟨(orient s (cis t * phase s p) : ℂ),Circle.norm_coe _⟩)

/-- Exterior page and flow with the chosen normal orientation on its rim.
The base point of the rim longitude stays fixed during the normal turn. -/
def Matches (s : Bool) (φ : C(↥(outer e a),Circle)) (F : Motion ↥(outer e a)) : Prop :=
  Advances φ F ∧ ∀ (x : ↥(outer e a)) (p : Solid), p.1.val ∈ circle1 →
    x.val = e (coord a true p) → φ x = phase s p ∧
      ∀ t : ℝ, (F.go (t,x)).val = e (coord a true (roll s t p))

/-- Cap exactly the boundary circle at normal coordinate a. -/
def bindRim (e : OpenPartialHomeomorph E E) (a : ℝ) (φ : C(↥(outer e a),Circle))
    (u v : ↥(page φ) ⊕ ↥disk2) : Prop :=
  ∃ (x : ↥(page φ)) (z : ↥disk2), z.val ∈ circle1 ∧
    x.val.val = e (z.val,(a:ℂ)) ∧ u = .inl x ∧ v = .inr z

abbrev Cap_Stmt : Prop :=
  ∀ {d : Loop} {e : OpenPartialHomeomorph E E} {r a : ℝ},
    Tube d e r → 0 < a → a < r →
    ∀ {s : Bool} {φ : C(↥(outer e a),Circle)} {F : Motion ↥(outer e a)}, Matches s φ F →
    ∃ (Φ : C(↥(full d e a),Circle)) (M : Motion ↥(full d e a)),
      Advances Φ M ∧
      (∀ {x : ↥(complement d)} (t : Path x x),
        (∀ u, (t u).val = e (1,(a:ℂ) * RudolphMeridian.angle s u)) → Based t Φ M) ∧
      ∃ P : Quot (bindRim e a φ) ≃ₜ ↥(page Φ),
        (∀ (x : ↥(page φ)) (t : ℝ),
          (M.go (t,(P (Quot.mk _ (.inl x))).val)).val.val = (F.go (t,x.val)).val) ∧
        (∀ (z : ↥disk2) (t : ℝ),
          (M.go (t,(P (Quot.mk _ (.inr z))).val)).val.val =
            e (z.val,(a:ℂ) * (orient s (cis t) : ℂ))) ∧
        ∀ z : ↥disk2, M.go (1,(P (Quot.mk _ (.inr z))).val) =
          (P (Quot.mk _ (.inr z))).val

end
end Frontier.RudolphCapPage
