module

public import Frontier.RudolphClassical7Fold.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical
namespace Frontier.RudolphClassical7Fold

theorem rootStd (z) : roofE (standard z) = roof z.re := by
  simp [roofE,standard,delta,roof]

theorem inverse : Id_Stmt := by
  intro s hs
  constructor
  · intro x
    have e : roofE (fold s x) = roofE x := rfl
    apply Prod.ext
    · apply Complex.ext
      · rfl
      change roofE (fold s x)-2*s*(s*(roofE x-x.1.im)/2) = x.1.im
      rw [e]
      linear_combination (x.1.im-roofE x)*hs
    rfl
  intro z
  apply Prod.ext
  · apply Complex.ext
    · rfl
    change s*(roofE (standard (takeIn s z)) - (roof z.re-2*s*z.im))/2 = z.im
    rw [rootStd]
    change s*(roof z.re - (roof z.re-2*s*z.im))/2 = z.im
    linear_combination z.im*hs
  rfl

theorem bound {z : ℂ} (h : z ∈ disk2) : z.re^2 + z.im^2 ≤ 1 := by
  have p : ‖z‖ ≤ 1 := h
  rw [pow_two,pow_two,← normSq_apply,normSq_eq_norm_sq]
  nlinarith [norm_nonneg z]

theorem ranges {z : ℂ} (d : z ∈ disk2) :
    |z.im| ≤ roof z.re ∧ (z ∈ circle1 ↔ |z.im| = roof z.re) := by
  have e : 0 ≤ 1-z.re^2 := by nlinarith [bound d,sq_nonneg z.im]
  have j : roof z.re^2 = 1-z.re^2 := Real.sq_sqrt e
  have q := bound d
  have a : 0 ≤ roof z.re := Real.sqrt_nonneg _
  refine ⟨by nlinarith [sq_abs z.im],fun h => (physical h).symm,?_⟩
  intro h
  have n : normSq z = 1 := by rw [normSq_apply]; nlinarith [sq_abs z.im]
  rw [normSq_eq_norm_sq] at n
  change ‖z‖ = 1
  nlinarith [norm_nonneg z]

theorem height {s : ℝ} (hs : s^2 = 1) {z} (p : z ∈ halfDisk s) : |z.im| = s*z.im := by
  have a := p.2
  have l : (s*z.im)^2 = z.im^2 := by rw [mul_pow,hs,one_mul]
  nlinarith [sq_abs z.im,abs_nonneg z.im]

theorem halves : Half_Stmt := by
  intro s hs z h
  have q := ranges h.1
  rw [height hs h] at q
  have a := h.2
  have u := q.1
  have e : roof z.re^2 = 1-z.re^2 := Real.sq_sqrt
    (by nlinarith [bound h.1,sq_nonneg z.im])
  have D : normSq (takeIn s z) = 1-4*(s*z.im)*(roof z.re-s*z.im) := by
    rw [normSq_apply]
    change z.re*z.re+(roof z.re-2*s*z.im)*(roof z.re-2*s*z.im) = _
    linear_combination e
  rw [normSq_eq_norm_sq] at D
  have m := mul_nonneg a (sub_nonneg.mpr u)
  refine ⟨show ‖takeIn s z‖ ≤ 1 from by nlinarith,?_,?_⟩
  · rw [q.2]
    change ‖takeIn s z‖ = 1 ↔ _
    constructor
    · intro r
      have n : s*z.im*(roof z.re-s*z.im) = 0 := by nlinarith
      rcases mul_eq_zero.mp n with j|j
      · exact .inl ((mul_eq_zero.mp j).resolve_left (by intro e; simp [e] at hs))
      exact .inr (by linarith)
    intro r
    have n : s*z.im*(roof z.re-s*z.im) = 0 := by
      rcases r with l|l <;> simp [l]
    nlinarith [norm_nonneg (takeIn s z)]
  intro hz
  change roof z.re-2*s*z.im = -roof z.re
  linarith [q.2.mp hz]

theorem roofBound {x} (h : x ∈ ball4) :
    0 ≤ delta x ∧ |x.1.im| ≤ roofE x ∧ (x ∈ sphere3 ↔ |x.1.im| = roofE x) := by
  have e : radiusSq x = x.1.re^2 + x.1.im^2 + normSq x.2 := by
    simp only [radiusSq,normSq_apply,pow_two]
  have l : radiusSq x ≤ 1 := h
  have a : x.1.im^2 ≤ delta x := by unfold delta;linarith
  have m := (sq_nonneg x.1.im).trans a
  have p : 0 ≤ roofE x := Real.sqrt_nonneg _
  have b : roofE x^2 = delta x := Real.sq_sqrt m
  refine ⟨m,by nlinarith [sq_abs x.1.im],?_⟩
  change radiusSq x = 1 ↔ _
  unfold delta at b
  constructor <;> intro v <;> nlinarith [sq_abs x.1.im,abs_nonneg x.1.im]

theorem folded : Fold_Stmt := by
  intro s hs x h
  obtain ⟨a,r,u⟩ := roofBound h
  obtain ⟨l,b⟩ := abs_le.mp r
  have t : s*(fold s x).1.im = (roofE x-x.1.im)/2 := by
    change s*(s*(roofE x-x.1.im)/2) = _
    linear_combination ((roofE x-x.1.im)/2)*hs
  have q : 0 ≤ s*(fold s x).1.im := by rw [t];linarith
  have v : |(fold s x).1.im| = (roofE x-x.1.im)/2 := by
    have n := congrArg (fun u => u^2) t
    rw [mul_pow,hs,one_mul] at n
    nlinarith [sq_abs (fold s x).1.im,abs_nonneg (fold s x).1.im]
  have d : fold s x ∈ ball4 := by
    have e : roofE x^2 = delta x := Real.sq_sqrt a
    have j : (fold s x).1.im^2 ≤ roofE x^2 := by
      nlinarith [sq_abs (fold s x).1.im,abs_nonneg (fold s x).1.im]
    unfold delta at e
    change x.1.re*x.1.re+(fold s x).1.im*(fold s x).1.im+normSq x.2 ≤ 1
    nlinarith
  refine ⟨d,q,?_,?_⟩
  · rw [u,← abs_eq_zero,v]
    constructor
    · intro w
      have f : x.1.im = roofE x := by linarith
      have j : 0 ≤ x.1.im := by linarith
      exact ⟨(abs_of_nonneg j).trans f,j⟩
    rintro ⟨w,j⟩
    rw [abs_of_nonneg j] at w
    linarith
  rw [(roofBound d).2.2,v,u]
  change (roofE x-x.1.im)/2 = roofE x ↔ _
  constructor
  · intro w
    have j : x.1.im ≤ 0 := by linarith
    exact ⟨(abs_of_nonpos j).trans (by linarith),j⟩
  rintro ⟨w,j⟩
  rw [abs_of_nonpos j] at w
  linarith

end Frontier.RudolphClassical7Fold
end

