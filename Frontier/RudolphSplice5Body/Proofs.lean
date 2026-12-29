module

public import Frontier.RudolphSplice5Body.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Refit Frontier.RudolphSplice5Shift Frontier.RudolphBook4Frame
  Frontier.RudolphAmbientPatch Frontier.RudolphAmbientSum
open scoped ContDiff
namespace Frontier.RudolphSplice5Body

theorem unit {x} (hx : x ∈ sphere3) :
    x.1*conj x.1 + x.2*conj x.2 = 1 := by
  rw [mul_conj, mul_conj, ← ofReal_add, show normSq x.1+normSq x.2 = 1 from hx, ofReal_one]

theorem emissions : Emit_Stmt := by
  intro x hx
  have h := unit hx
  constructor
  · intro y
    apply Prod.ext <;> simp only [emit,along,across]
    · linear_combination y.1 * h
    · linear_combination y.2 * h
  intro a b
  refine ⟨?_,?_,?_⟩
  · unfold along emit
    dsimp only
    linear_combination a * h
  · unfold across emit
    dsimp only
    linear_combination b * h
  · apply Complex.ofReal_injective
    simp only [radiusSq,ofReal_add,← mul_conj,emit,map_mul,map_sub,map_add,conj_conj]
    linear_combination (a * conj a + b * conj b) * h

private theorem sides (x y p : E) (a b : ℝ) :
    along x (a • x + b • y + p) =
      (a:ℂ)*along x x + b*along x y + along x p ∧
    across x (a • x + b • y + p) =
      (b:ℂ)*across x y + across x p := by
  simp only [along,across,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul]
  constructor <;> ring

theorem span : Span_Stmt := by
  intro k w h g z hz a b d eq
  obtain ⟨e,f⟩ := sides (k z) (tangent k z) (normal k w z d) a b
  obtain ⟨j,l,_⟩ := (emissions _ (h.round hz)).2 ((alpha k w z d:ℂ)*I) (beta k w z d)
  rw [eq,normal,j,show along (k z) (k z) = 1 from unit (h.round hz),mul_one] at e
  rw [eq,normal,l] at f
  have im : b * u k z + alpha k w z d = 0 := by
    simpa [u,along,mul_im] using congrArg Complex.im e.symm
  have cr : (b:ℂ) * v k z + beta k w z d = 0 := by
    simpa [across,v] using f.symm
  have im' := congrArg Complex.ofReal im
  simp only [ofReal_add,ofReal_mul,ofReal_zero] at im'
  have diff : drift k w z * ((b:ℂ) - argX w z d) = 0 := by
    unfold beta drift at cr
    unfold drift
    linear_combination cr - w*im'
  have bx := (sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left (g.2 z hz))).symm
  unfold alpha at im
  rw [bx,ofReal_re] at im
  have hb : b = 0 := by linarith
  have hd : d = 0 := by
    rw [hb,ofReal_zero,argX] at bx
    have hn : z ≠ 0 := by
      intro h0
      have : ‖z‖ = 1 := hz
      simp [h0] at this
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp bx).resolve_right g.1)).resolve_left hn
  rw [hb,hd] at e
  have ha : a = 0 := by
    simpa [along,alpha,argX] using congrArg Complex.re e.symm
  exact ⟨ha,hb,hd⟩

end Frontier.RudolphSplice5Body
end
