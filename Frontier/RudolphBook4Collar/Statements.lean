module

public import Frontier.RudolphBook4Angle.Proofs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup
open Frontier.RudolphBook4Angle Frontier.RudolphPatternFlow

namespace Frontier.RudolphBook4Collar

def ringAt (e : OpenPartialHomeomorph E E) (a : ℝ) (p : Torus) :=
  e (p.1,a • (p.2:ℂ))

def Causes (D : C(I × Torus,Torus)) : Prop :=
  (∀ p, D (0,p) = p) ∧ ∀ t, Function.Bijective (fun p => D (t,p))

def Acts (e : OpenPartialHomeomorph E E) (a : ℝ)
    (h : ↥(outer e a) ≃ₜ ↥(outer e a)) (F : Torus → Torus) : Prop :=
  ∀ (x : ↥(outer e a)) p, x.val = ringAt e a p → (h x).val = ringAt e a (F p)

/-- Extend an arbitrary torus isotopy by the actual disk chart. The map
fixes points outside the entire band and uses the original radius a. -/
abbrev Extend_Stmt : Prop :=
  ∀ {d e r}, RudolphTube.Tube d e r → ∀ {a}, 0 < a → a < r →
    ∀ (D : C(I × Torus,Torus)), Causes D → ∃ h : ↥(outer e a) ≃ₜ ↥(outer e a),
      Acts e a h (fun p => D (1,p)) ∧ ∀ x, x.val ∈ outer e r → h x = x

/-- Any phase measured on this exact boundary has a null longitude. -/
abbrev Phase_Stmt : Prop :=
  ∀ {d e r}, RudolphTube.Tube d e r → ∀ {a}, 0 < a → a < r → Slopes e a →
    ∀ φ : C(↥(outer e a),Circle), ∃ f : C(Torus,Circle), Untwisted f ∧
      ∀ (x : ↥(outer e a)) p, x.val = ringAt e a p → f p = φ x

end Frontier.RudolphBook4Collar
end
