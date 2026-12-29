module

public import Frontier.RudolphAnnulus8C.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B
namespace Frontier.RudolphAnnulus8C

variable {k l a : Loop} {r t : ℝ} {f g : E → E}

theorem ball (K : Knot k) (L : Knot l) (H : Direct k l r a) {z} (h : z ∈ annulus r) :
    a z ∈ ball4 := (bd K L H h).2

theorem fix (P : Pair f g) (B : Keep r f) (q : r ∈ Ioo (0:ℝ) 1) : Keep r g := by
  intro x h
  have m : x ∈ ball4 := show radiusSq x ≤ 1 by nlinarith [q.1,q.2]
  have e := (P.1.2.1 x m).self_of_nhds.2
  rwa [B x h] at e

theorem carry : Carry_Stmt := by
  intro k l r a f g K L H P B
  have q := H.1.range
  have p := q.1
  have F := fix P B q
  have lowfix {x} (h : radiusSq x ≤ r^2) : g x = x := F x (by nlinarith [q.2])
  have d := fun {z} h => (localD H.1.smooth (z := z) h).self_of_nhds
  have inv := fun {z} h => (P.1.2.1 _ (ball K L H (z := z) h)).self_of_nhds.2
  have yfix (z) (h : ‖z‖ = r) : f (a z) = a z :=
    B _ (by rw [base L H.1 h]; nlinarith [q.2])
  refine ⟨make q (ofLocal ?_) ?_ ?_ ?_ ?_ ?_ ?_,?_⟩
  · intro z h
    filter_upwards [localD H.1.smooth h,(d h).continuousAt.eventually
      (P.1.2.1 _ (ball K L H h))] with y h₁ h₂
    exact h₂.1.comp y h₁
  · intro z h w j e
    exact H.1.inj h j ((inv h).symm.trans ((congrArg g e).trans (inv j)))
  · intro z h x y e
    have hf := P.1.2.1 _ (ball K L H h)
    have hg := (P.2.2.1 _ (P.1.1 (ball K L H h))).self_of_nhds.1
    have key : g ∘ f ∘ a =ᶠ[𝓝 z] a := (d h).continuousAt.eventually (hf.mono fun _ t => t.2)
    have de := fderiv_comp z (hg.differentiableAt (by simp))
      ((hf.self_of_nhds.1.comp z (d h)).differentiableAt (by simp))
    rw [key.fderiv_eq] at de
    apply H.1.immersion z h
    rw [de,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,e]
  · intro z h u
    by_contra! w
    have e := lowfix w
    rw [Function.comp_apply,inv h] at e
    rw [Function.comp_apply,← e] at w
    exact (H.1.lower _ h u).not_ge w
  · intro z h u
    apply lt_of_le_of_ne (show radiusSq _ ≤ 1 from P.1.1 (ball K L H h))
    intro m
    have e : g (f (a z)) = f (a z) := P.2.2.2 m
    rw [inv h] at e
    exact (H.1.upper _ h u).ne ((congrArg radiusSq e).trans m)
  · intro z h
    rw [Function.comp_apply,H.2.1 h]
    exact P.1.2.2 (K.round h)
  · intro z h
    rw [Function.comp_apply,yfix (r • z) (by rw [normS p,show ‖z‖ = 1 from h,mul_one]),H.2.2 z h]
  intro I z h
  have m : z ∈ annulus r := ⟨h.ge,h.le.trans q.2.le⟩
  have s : radiusSq (a z) < (r^2+1)/2 := by rw [base L H.1 h]; nlinarith [q.2]
  filter_upwards [(rsmooth.continuous.continuousAt.comp (d m).continuousAt).eventually
    (gt_mem_nhds s),I z h] with w v u
  exact (B _ v).trans u

theorem outer (q : r ∈ Ioo (0:ℝ) 1) {z} (h : z ∈ circle1) : z ∈ annulus r :=
  ⟨q.2.le.trans_eq (Eq.symm h),le_of_eq h⟩

theorem leSlope (K : Knot k) (L : Knot l) (H : Direct k l r a) (z) (h : z ∈ circle1) :
    0 ≤ outward a z := by
  have p := H.1.range.1
  have q := H.1.range.2
  have S := (rsmooth.contDiffAt.comp z (localD H.1.smooth (outer H.1.range h)).self_of_nhds).differentiableAt (by simp)
  have m : IsMaxOn (radiusSq ∘ a) (annulus r) z := by
    apply isMaxOn_iff.mpr
    intro w hw
    exact (bd K L H hw).2.trans_eq (outRad K H h).symm
  have e : segment ℝ z (r • z) ⊆ annulus r := by
    rintro _ ⟨u,v,i,j,b,rfl⟩
    have d : r ≤ u+v*r := by nlinarith
    have c : u+v*r ≤ 1 := by nlinarith
    rw [← mul_smul,← add_smul,annulus,mem_ofPred_eq,normS (p.trans_le d),show ‖z‖ = 1 from h,mul_one]
    exact ⟨d,c⟩
  have b := m.isLocalMaxOn.hasFDerivWithinAt_nonpos S.hasFDerivAt.hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset e)
  rw [show r • z - z = (r - 1) • z by rw [sub_smul,one_smul],map_smul,smul_eq_mul] at b
  unfold outward
  by_contra! j
  exact b.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr q) j)

private lemma nslope (z : ℂ) : fderiv ℝ normSq z z = 2 * normSq z := by
  have b := Complex.reCLM.hasFDerivAt (x := z)
  have i := Complex.imCLM.hasFDerivAt (x := z)
  refine (DFunLike.congr_fun ((b.mul b).add (i.mul i)).fderiv z).trans ?_
  simp [normSq_apply, smul_eq_mul]
  ring

theorem slope (K : Knot k) (L : Knot l) (H : Direct k l r a) (u : t ∈ Ioo (0:ℝ) 1)
    (z) (h : z ∈ circle1) : 0 < outward (adjust a t) z := by
  have S := (rsmooth.contDiffAt.comp z (localD H.1.smooth (outer H.1.range h)).self_of_nhds).differentiableAt (by simp)
  have e : radiusSq ∘ adjust a t =ᶠ[𝓝 z] (fun w => (1-t)*radiusSq (a w)+t*normSq w) := by
    filter_upwards [S.continuousAt.eventually (lt_mem_nhds (pos L H.1 (outer H.1.range h)))] with w hw
    exact blend hw ⟨u.1.le,u.2⟩
  have d := (S.hasFDerivAt.const_mul (1-t)).add
    (((nsmooth.differentiable (by simp) z).hasFDerivAt).const_mul t)
  unfold outward
  rw [e.fderiv_eq]
  refine lt_of_lt_of_eq ?_ (DFunLike.congr_fun d.fderiv z).symm
  have v : normSq z = 1 := by rw [normSq_eq_norm_sq,show ‖z‖ = 1 from h,one_pow]
  simp only [add_apply,smul_apply,smul_eq_mul,nslope,v]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u.2.le) (leSlope K L H z h)) (by linarith [u.1])

theorem adjustFixed (L : Knot l) (H : Direct k l r a) {z : ℂ} (h : ‖z‖ = r) :
    adjust a t z = a z := by
  have q := H.1.range
  exact unchanged (pos L H.1 ⟨h.ge,h.le.trans q.2.le⟩)
    (by rw [normSq_eq_norm_sq,h,base L H.1 h])

theorem neat : Neat_Stmt := by
  intro k l r a K L H
  have q := H.1.range
  obtain ⟨t,⟨m,_⟩,u⟩ := ((neaten K L H.1).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  have out : EqOn (adjust a t) k circle1 := by
    intro z h
    rw [unchanged (pos L H.1 (outer q h)) (by
      rw [normSq_eq_norm_sq,show ‖z‖ = 1 from h,outRad K H h,one_pow]),H.2.1 h]
  refine ⟨_,⟨m,out,?_⟩,⟨ofLocal (fun _ h => localD m.smooth (outer q h)),out,slope K L H u⟩,?_⟩
  · intro z h
    rw [adjustFixed L H (by rw [normS q.1,show ‖z‖ = 1 from h,mul_one]),H.2.2 _ h]
  intro J z h
  filter_upwards [J z h,eventually_ne_nhds (show z ≠ 0 by rw [← norm_pos_iff,h];exact q.1)] with w e n
  have j : radiusSq (a w) = ‖w‖^2 := by
    rw [e]
    exact roundSweep (constant L) n
  rw [unchanged (show 0 < radiusSq (a w) by rw [j]; exact sq_pos_of_pos (norm_pos_iff.mpr n))
    (by rw [normSq_eq_norm_sq,j]),e]

end Frontier.RudolphAnnulus8C
end
