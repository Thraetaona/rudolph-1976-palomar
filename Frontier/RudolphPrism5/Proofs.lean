module

public import Frontier.RudolphPrism5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphPrism5

theorem constant (z : closed k X) (x : X) : z.val (ContinuousMap.const I x) = 0 := by
  have h : z.val (ContinuousMap.const I x) + z.val (ContinuousMap.const I x) =
      z.val (ContinuousMap.const I x) := z.property (ContinuousMap.const Δ2 x)
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem slant : Slant_Stmt := by
  intro X k _ _ b hb
  have loop (d : C₃ (X × Circle)) : lift b (boundary3 d) = 0 := by
    have e : (lift b).comp boundary3 = 0 := by
      apply lift_ext
      intro a
      simp only [AddMonoidHom.comp_apply,boundary3,lift_apply_of,map_sub,map_add,AddMonoidHom.zero_apply]
      exact hb a
    exact DFunLike.congr_fun e d
  have h : ∀ a : Tri X, slab b (e01 a) + slab b (e12 a) = slab b (e02 a) := by
    intro a
    have he := loop (prism₂ (spin X) (of a))
    rw [prismLaw₂,sub_self,zero_sub,map_neg,neg_eq_zero,boundary2,lift_apply_of,map_sub,
      map_add,map_sub,map_add,sub_eq_zero] at he
    exact he
  refine ⟨⟨slab b,h⟩,rfl,?_⟩
  intro z c
  suffices e : (lift (back b (pre k (project X) z).val)).comp (prism₂ (spin X)) =
      cup (⟨slab b,h⟩ : closed k X) z from DFunLike.congr_fun e c
  apply lift_ext
  intro a
  simp only [AddMonoidHom.comp_apply,prism₂,lift_apply_of,map_add,map_sub,cup,back,
    e12,f0,f3,slab,prism₁]
  let s : Tri (X × Circle) := ⟨fun u => (e01 a u.val.2,turn u.val.1), by fun_prop⟩
  let t : Tri (X × Circle) := ⟨fun u => (e01 a u.val.1,turn u.val.2), by fun_prop⟩
  change b s * z.val (e12 a) - b t * z.val (e12 a) +
    b _ * z.val (ContinuousMap.const I (e12 a 1)) = (b s - b t) * z.val (e12 a)
  rw [constant,mul_zero,add_zero,sub_mul]

theorem winding (k : Type) [Field k] : ∃ v : closed k Circle, v.val turn.toContinuousMap = 1 := by
  obtain ⟨s,hs⟩ := RudolphHandle4Tests.closeUp Circle
  let a := of turn.toContinuousMap
  let t := fun c : C₁ Circle => c - s (boundary1 c)
  have add (x y) : t (x+y) = t x + t y := by simp only [t,map_add,sub_add_sub_comm]
  have h := fun c => RudolphCircle.integral.one (t c) (hs c)
  let n := fun c => (h c).choose
  have rule (x y) : n (x+y) = n x + n y := by
    apply (h (x+y)).unique (h (x+y)).choose_spec.1
    obtain ⟨b,hb⟩ := (h x).choose_spec.1
    obtain ⟨d,hd⟩ := (h y).choose_spec.1
    exact ⟨b+d,by rw [map_add,hb,hd,add,add_smul,sub_add_sub_comm]⟩
  have vanish (d : C₂ Circle) : n (boundary2 d) = 0 := by
    apply (h (boundary2 d)).unique (h (boundary2 d)).choose_spec.1
    exact ⟨d,by simp [t,zero₁]⟩
  have one : n a = 1 := by
    apply (h a).unique (h a).choose_spec.1
    have z : boundary1 a = 0 := by
      rw [show boundary1 a = of (turn 1) - of (turn 0) from lift_apply_of _ _,
        turn.target,turn.source,sub_self]
    exact ⟨0,by simp only [t,z,map_zero,sub_zero,one_smul,show of turn.toContinuousMap = a from rfl,sub_self]⟩
  let m := AddMonoidHom.mk' n rule
  refine ⟨⟨fun e => (m (of e) : k),?_⟩,?_⟩
  · intro d
    have hd : m (boundary2 (of d)) = 0 := vanish _
    rw [boundary2,lift_apply_of,map_sub,map_add,sub_eq_zero] at hd
    simpa only [Int.cast_add] using congrArg (fun i : ℤ => (i:k)) hd
  change (m (of turn.toContinuousMap) : k) = 1
  rw [show m (of turn.toContinuousMap) = 1 from one,Int.cast_one]

theorem two (w z : closed k X) :
    ∀ d, delta (fun a => w.val (e01 a) * z.val (e12 a)) d = 0 := by
  intro d
  let i := w.val (e01 (f3 d))
  let j := w.val (e12 (f3 d))
  let a := z.val (e01 (f0 d))
  let b := z.val (e12 (f0 d))
  change j*b - w.val (e02 (f3 d))*b + i*z.val (e02 (f0 d)) - i*a = 0
  rw [← w.property,← z.property]
  unfold i j a b
  ring

theorem detect : Detect_Stmt := by
  intro X k _ _ w z
  obtain ⟨v,hv⟩ := winding k
  let u := pre k (⟨Prod.snd,continuous_snd⟩ : C(X × Circle,Circle)) v
  let q := pre k (project X) w
  let b := fun a => u.val (e01 a) * q.val (e12 a)
  have h : ∀ d, delta b d = 0 := two u q
  obtain ⟨y,hy,read⟩ := slant b h
  have e : y = w := by
    apply Subtype.ext
    rw [hy]
    funext a
    simp only [slab,prism₁,lift_apply_of,map_sub,b]
    change v.val turn.toContinuousMap * w.val a -
      v.val (ContinuousMap.const I (turn 0)) * w.val (ContinuousMap.const I (a 1)) = _
    rw [hv,one_mul,constant,zero_mul,sub_zero]
  exact ⟨b,h,e ▸ read z⟩

end Frontier.RudolphPrism5
end
