module

public import Frontier.RudolphPull9.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
open scoped Classical

namespace Frontier.RudolphPull9
open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Mount
  Frontier.RudolphPower9 Frontier.RudolphExtend9 Frontier.RudolphBranch9
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphBookAnnuli
  Frontier.RudolphCohom6Collar
open Frontier.RudolphDown9

open Frontier.RudolphLabels9 Frontier.RudolphBridge8 Frontier.RudolphTiles8Sphere
theorem pull : Pull_Stmt := by
  intro S T B C₀ _ _ _ _ _ _ γ δ p hp i j π ex onto fib reg w u sem F cover germs
  let _ := (RudolphHaus7.haus γ).2
  let _ := (glued γ).2.2.2
  let _ := (RudolphHaus7.haus δ).2
  refine ⟨⟨cover.1.comp onto,?_,?_,?_⟩,?_⟩
  · intro y
    apply ((cover.2.1 y).biUnion (fun x _ => fib x)).subset
    intro z hz
    exact mem_biUnion (show π z ∈ F ⁻¹' {y} from hz) (show z ∈ π ⁻¹' {π z} from rfl)
  · apply IsCoveringMapOn.of_isLocalHomeomorphOn (F.comp π).continuous
    intro x hx
    have out : π x ∈ (Branch δ)ᶜ := by
      rintro ⟨k,eq⟩
      obtain ⟨c,hc,_⟩ := germs k
      have h : F (π x) ∈ ordinary := hx
      rw [← eq,hc] at h
      cases c with
      | one => exact h.2.1 rfl
      | zero => exact h.1 rfl
      | pole => exact h.2.2 rfl
    obtain ⟨e,hx',he⟩ := reg.isLocalHomeomorphOn x out
    obtain ⟨d,hy,hd⟩ := cover.2.2.1.isLocalHomeomorphOn (π x) hx
    refine ⟨e.trans d,⟨hx',show e x ∈ d.source by rw [← he];exact hy⟩,?_⟩
    funext z
    change F (π z) = d (e z)
    rw [he,hd]
  · intro x
    simp only [ContinuousMap.comp_apply,sem x,cover.2.2.2]
  intro b
  obtain ⟨c,eq,m,a,ε,hm,ha,he,law⟩ := germs (j b)
  refine ⟨c,?_,p*m,a,ε,mul_pos hp hm,ha,he,?_⟩
  · rw [ContinuousMap.comp_apply,body ex hp,(power hp).2.2.2.2.2.2,eq]
  intro z nz small
  have n : inside hp z ≠ zero := by
    intro h
    have ne : z.val ≠ 0 := fun bad => nz (Subtype.ext bad)
    exact pow_ne_zero p ne (congrArg Subtype.val h)
  have tiny : ‖(inside hp z).val‖ < ε := by
    change ‖z.val^p‖ < ε
    rw [norm_pow]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hk,pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) z.property.le)) small
  rw [ContinuousMap.comp_apply,body ex hp,law _ n tiny,pow_mul]
  rfl
end Frontier.RudolphPull9
end
