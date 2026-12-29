module

public import Frontier.RudolphDown9.Statements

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

namespace Frontier.RudolphDown9
open Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Arcs Frontier.RudolphCaps5Mount
  Frontier.RudolphPower9 Frontier.RudolphExtend9 Frontier.RudolphBranch9
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphBookAnnuli
  Frontier.RudolphCohom6Collar

theorem orient : Rim_Stmt := by
  intro X _ n L A a sub
  refine ⟨fun k => ⟨fun z => ⟨a k.1 k.2.1 k.2.2 (longitude k.2.2 z),
    sub _ _ _ (mem_range_self _)⟩,?_⟩,fun _ _ => rfl⟩
  apply Continuous.subtype_mk
  apply Continuous.comp (a _ _ _).continuous
  unfold longitude
  split <;> fun_prop

theorem down : Down_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P A cov sur inj D C δ ori
  have ontoP : Function.Surjective (project i A) := Set.restrictPreimage_surjective _ sur
  have eq (b : Keys i a) (z : Circle) :
      project i A (D.γ b z) = δ (slot b) (z^p) := by
    obtain ⟨t,rfl⟩ := RudolphCaps5Arcs.onto z
    apply Subtype.ext
    change i (D.γ b _).val = _
    rw [D.rim,(D.frames.coord b).2.2,ori]
    congr 1
    change cis (winding p b.2.2.1 * t) = longitude b.2.2.1 (cis t ^ p)
    have h : cis (winding p true * t) = cis t ^ p := by
      simp only [winding,ite_true,RudolphPatternChart.turn_pow,mul_comm]
    cases b.2.2.1
    · change _ = (cis t ^ p)⁻¹
      rw [← h,eq_inv_iff_mul_eq_one,← cis_add]
      simp [winding,cis_zero]
    exact h
  have allL (x : ↥(i ⁻¹' A)) (k : Slot L) (z : Circle) (hx : project i A x = δ k z) :
      ∃ b t, slot b = k ∧ D.γ b t = x ∧ t^p = z := by
    obtain ⟨j,c,d⟩ := k
    have e : i x.val = a j c d (longitude d z) :=
      (congrArg Subtype.val hx).trans (ori _ _)
    obtain ⟨U,hu⟩ := RudolphCohom6Actual.components cov (a j c d) x.val ⟨_,e.symm⟩
    let b : Keys i a := ⟨j,c,d,U⟩
    have hm : x.val ∈ range (D.frames.param b) := (D.frames.coord b).2.1.symm ▸ hu
    obtain ⟨t,ht⟩ := hm
    have ht' : D.γ b t = x := Subtype.ext ((D.rim b t).trans ht)
    refine ⟨b,t,rfl,ht',?_⟩
    have same : δ (slot b) (t^p) = δ (slot b) z := by rw [← eq,ht'];exact hx
    have angle : longitude d (t^p) = longitude d z := inj j c d
      ((ori _ _).symm.trans ((congrArg Subtype.val same).trans (ori _ _)))
    cases d <;> simpa [longitude] using angle
  refine ⟨⟨hp.out.pos,cov.restrictPreimage _,ontoP,C.joint,eq,allL⟩,?_⟩
  rintro ⟨k,z⟩ ⟨k',z'⟩ same
  obtain ⟨x,hx⟩ := ontoP (δ k z)
  obtain ⟨b,t,rfl,hb,rfl⟩ := allL _ k z hx
  obtain ⟨b',t',rfl,hb',rfl⟩ := allL _ k' z' (hx.trans same)
  have eq' : (b,t) = (b',t') := C.joint (hb.trans hb'.symm)
  cases eq'
  rfl

end Frontier.RudolphDown9
end
