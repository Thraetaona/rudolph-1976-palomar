module

public import Frontier.RudolphWeight9C.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphWeight9C
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphCaps5Arcs Frontier.RudolphPhase


private def liftArc (p : ℕ) (s : Bool) (j : ℕ) : Edge ℝ :=
  ⟨fun t => ((j:ℝ)+t) / winding p s,by fun_prop⟩

private def guide (s : Bool) : Edge ℝ :=
  if s then ⟨fun t => t,by fun_prop⟩ else ⟨fun t => (t:ℝ)-1,by fun_prop⟩

theorem subdivision : Subdivision_Stmt := by
  intro p hp s
  let q := ∑ j : Fin p, of (liftArc p s j.val)
  let a := if s then q else -q
  have hq : boundary1 q = of ((p:ℝ) / winding p s) - of (0:ℝ) := by
    let f (j : ℕ) := of ((j:ℝ) / winding p s)
    have telescope := Finset.sum_range_sub f p
    have he (j : ℕ) : boundary1 (of (liftArc p s j)) = f (j+1) - f j := by
      simp [boundary1,liftArc,f]
    unfold q
    simp only [map_sum,he]
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j+1) - f j) p,telescope]
    simp [f]
  have ca : boundary1 (a - of (guide s)) = 0 := by
    have np : (p:ℝ) ≠ 0 := by positivity
    rw [map_sub]
    cases s <;> simp [a,hq,winding,np] <;> simp [guide,boundary1]
  obtain ⟨b,hb⟩ := contract₁ 0 expand _ ca
  have eq : push₁ cis a = positive p s := by
    have he (j : ℕ) : push₁ cis (of (liftArc p s j)) = of (arc p s j) := rfl
    cases s <;> simp [a,q,positive,arcs,he]
  have ct : cis.comp (guide s) = turn.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    have e : cis (t:ℝ) = turn.toContinuousMap t := by
      change Circle.exp ((t:ℝ)*(2*Real.pi)) = Circle.exp (2*Real.pi*(t:ℝ))
      rw [mul_comm]
    cases s
    · change cis ((t:ℝ)-1) = _
      rw [cis_sub,show cis 1 = 1 by simpa using cis_int 1,div_one,e]
    exact e
  have hf : boundary2 (push₂ cis b) = positive p s - loop := by
    rw [natural₂,hb,map_sub,eq]
    change _ - of (cis.comp (guide s)) = _
    rw [ct];rfl
  refine ⟨?_,_,hf⟩
  have h := congrArg boundary1 hf
  have e : boundary1 loop = 0 := by
    change of (turn 1) - of (turn 0) = 0
    rw [turn.target,turn.source,sub_self]
  rw [zero₁,map_sub,e,sub_zero] at h
  exact h.symm

theorem roots : Roots_Stmt := by
  intro p hp s
  have np := neq hp s
  have st (j : Fin p) : arc p s j.val 0 = cis ((j.val:ℝ)/winding p s) := by
    simp [arc]
  constructor
  · intro j k h
    change arc p s j.val 0 = arc p s k.val 0 at h
    rw [st,st,← div_eq_one,← cis_sub,RudolphPhase.integer,← sub_div] at h
    obtain ⟨z,hz⟩ := h
    rw [div_eq_iff np] at hz
    have neg : -(p:ℝ) < (j.val:ℝ) - k.val := by
      linarith [show (k.val:ℝ) < p by exact_mod_cast k.isLt,Nat.cast_nonneg (α := ℝ) j.val]
    have pos : (j.val:ℝ) - k.val < (p:ℝ) := by
      linarith [show (j.val:ℝ) < p by exact_mod_cast j.isLt,Nat.cast_nonneg (α := ℝ) k.val]
    have p0 : 0 < (p:ℝ) := by positivity
    have ze : z = 0 := by
      by_contra hne
      rcases (show z ≤ -1 ∨ 1 ≤ z from by omega) with n|n
      · have n' : (z:ℝ) ≤ -1 := by exact_mod_cast n
        cases s <;> simp [winding] at hz <;> nlinarith
      have n' : (1:ℝ) ≤ z := by exact_mod_cast n
      cases s <;> simp [winding] at hz <;> nlinarith
    rw [ze,Int.cast_zero,zero_mul,sub_eq_zero] at hz
    exact Fin.ext (by exact_mod_cast hz)
  intro t h
  obtain ⟨k,hk⟩ := integer.mp h
  have n : 0 ≤ k % p := Int.emod_nonneg _ (by omega)
  have m : k % p < p := Int.emod_lt_of_pos _ (by omega)
  let j : Fin p := ⟨(k%p).toNat,by omega⟩
  have jn : (j.val:ℤ) = k%p := Int.toNat_of_nonneg n
  have hk' : (j.val:ℝ) + p * ((k / p : ℤ):ℝ) = k := by
    exact_mod_cast (show (j.val:ℤ) + p * (k/p) = k by rw [jn,Int.emod_add_mul_ediv])
  refine ⟨j,?_⟩
  rw [st,← div_eq_one,← cis_sub,RudolphPhase.integer]
  refine ⟨if s then -(k/p) else k/p,?_⟩
  rw [sub_eq_iff_eq_add,div_eq_iff np]
  cases s <;> simp [winding] at hk ⊢ <;> linarith

end Frontier.RudolphWeight9C
end
