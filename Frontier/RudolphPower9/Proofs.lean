module

public import Frontier.RudolphPower9.Statements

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

namespace Frontier.RudolphPower9

theorem power : Power_Stmt := by
  intro n hn
  let _ := compact
  have ontoP : Function.Surjective (raise n) := by
    intro v
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq v.val hn
    have le : ‖w‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
      (by rw [← norm_pow,hw]; exact v.property)
    exact ⟨⟨w,le⟩,Subtype.ext hw⟩
  refine ⟨ontoP,?_,?_,?_,?_,fun _ => rfl,Subtype.ext (zero_pow hn.ne')⟩
  · have Q := (raise n).continuous.isClosedMap.isQuotientMap (raise n).continuous ontoP
    intro U hU
    apply Q.isCoinducing.isOpen_preimage.mp
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨y,hy,e⟩
    have he : y.val^n = x.val^n := congrArg Subtype.val e
    have move : ∃ c : Circle, c^n = 1 ∧ (c:ℂ)*x.val = y.val := by
      by_cases h : x.val = 0
      · have h' : y.val = 0 := by
          by_contra bad
          exact pow_ne_zero n bad (he.trans (by rw [h,zero_pow hn.ne']))
        exact ⟨1,one_pow _,by rw [h,h',mul_zero]⟩
      have u : (y.val/x.val)^n = 1 := by rw [div_pow,he,div_self (pow_ne_zero _ h)]
      have h' : ‖y.val/x.val‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp
        (by rw [← norm_pow,u,norm_one])
      let c : Circle := ⟨y.val/x.val,by change y.val/x.val ∈ Metric.sphere (0:ℂ) 1; rwa [Metric.mem_sphere,dist_zero_right]⟩
      exact ⟨c,Circle.ext (by rw [Circle.coe_pow];exact u),div_mul_cancel₀ _ h⟩
    obtain ⟨c,hc,hx⟩ := move
    have cc : Continuous (spin c) := by unfold spin; fun_prop
    have mem : spin c x ∈ U := (show spin c x = y from Subtype.ext hx).symm ▸ hy
    apply Filter.mem_of_superset ((hU.preimage cc).mem_nhds mem)
    intro z hz
    refine ⟨spin c z,hz,Subtype.ext ?_⟩
    change ((c:ℂ)*z.val)^n = z.val^n
    rw [mul_pow,← Circle.coe_pow,hc,Circle.coe_one,one_mul]
  · intro y
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (RudolphTiles8.fin hn y.val).subset
    rintro _ ⟨z,hz,rfl⟩
    exact congrArg Subtype.val (show raise n z = y from hz)
  · intro x nx
    obtain ⟨V,o,m,inj⟩ := RudolphTiles8.isolates hn x.val nx
    exact ⟨Subtype.val ⁻¹' V,o.preimage continuous_subtype_val,m,
      fun _ h _ k e => Subtype.ext (inj h k (congrArg Subtype.val e))⟩
  intro z
  exact Subtype.ext (Circle.coe_pow z n).symm

end Frontier.RudolphPower9
end
