module

public import Frontier.RudolphWeight9B.Statements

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
namespace Frontier.RudolphWeight9B
open Frontier.RudolphSense8F

open Frontier.RudolphCohom6Chain
variable {Y B : Type} [TopologicalSpace Y] {A : Set Y} {γ : B → C(Circle,↥A)}


theorem injEdge {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] (f : C(X,Z))
    (h : Function.Injective f) : Function.Injective (push₁ f) := by
  let g (e : Edge X) := f.comp e
  have ig : Function.Injective g := fun _ _ q => ContinuousMap.ext fun t =>
    h (DFunLike.congr_fun q t)
  let p : C₁ Z →+ C₁ X := lift (Function.extend g (fun x => of x) (fun _ => 0))
  have hw : p.comp (push₁ f) = AddMonoidHom.id _ := by
    apply lift_ext
    intro e
    change p (of (g e)) = of e
    unfold p
    rw [lift_apply_of,Function.Injective.extend_apply ig]
  exact Function.LeftInverse.injective (show Function.LeftInverse p (push₁ f) from
    fun c => DFunLike.congr_fun hw c)

theorem cp₁ {X Z W : Type} [TopologicalSpace X] [TopologicalSpace Z] [TopologicalSpace W]
    (f : C(X,Z)) (g : C(W,X)) (c : C₁ W) : push₁ f (push₁ g c) = push₁ (f.comp g) c :=
  (map_comp_apply (f := fun q => g.comp q) (g := fun q => f.comp q) c).symm

theorem rimEdge (γ : B → C(Circle,↥A)) (b : B) (z : C₁ Circle) :
    push₁ (face γ b) (push₁ perim z) = push₁ (attach γ) (push₁ (γ b) z) := by
  rw [cp₁,cp₁]
  exact congrArg (fun f => push₁ f z) (boundary γ b)

theorem rimFace (γ : B → C(Circle,↥A)) (b : B) (z : C₂ Circle) :
    push₂ (face γ b) (push₂ perim z) = push₂ (attach γ) (push₂ (γ b) z) := by
  rw [RudolphDeck5.comp,RudolphDeck5.comp]
  exact congrArg (fun f => push₂ f z) (boundary γ b)

private lemma support [T2Space Y] [Fintype B] (C : Collar A γ) (u : C₂ ↥A)
    (v : B → C₂ Disc) (h : boundary2 (capped γ u v) = 0) (b : B) :
    boundary2 (v b) ∈ (push₁ perim).range := by
  classical
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology B := ⟨rfl⟩
  obtain ⟨F,inj,ef,_⟩ := RudolphCohom6Disks.disks C
  have uniq (c : B) (x y : Disc) (he : face γ b x = face γ c y) : b = c ∧ x = y :=
    Prod.mk.inj (show (b,x) = (c,y) from inj (by rw [ef,ef]; exact he))
  let E (d : Edge Disc) := (face γ b).comp d
  have ei : Function.Injective E := fun x y e => ContinuousMap.ext fun t =>
    (uniq b (x t) (y t) (DFunLike.congr_fun e t)).2
  let p : C₁ (Space γ) →+ C₁ Disc :=
    lift fun a => if h : ∃ d, E d = a then of (Classical.choose h) else 0
  have pe (d : Edge Disc) : p (of (E d)) = of d := by
    have e : ∃ x, E x = E d := ⟨d,rfl⟩
    unfold p
    rw [lift_apply_of,dite_eq_left e,ei (Classical.choose_spec e)]
  have pd (c : B) (z : C₁ Disc) : p (push₁ (face γ c) z) = if c = b then z else 0 := by
    induction z using FreeAddCommGroup.induction_on with
    | zero => simp
    | neg z ih => rw [map_neg,map_neg,ih];split <;> simp
    | add z w ih jh => rw [map_add,map_add,ih,jh];split <;> simp
    | of d =>
      by_cases e : c = b
      · subst c
        rw [ite_eq_left rfl]
        exact pe d
      have n : ¬ ∃ a, E a = (face γ c).comp d := by
        rintro ⟨a,ha⟩
        exact e (uniq c (a 0) (d 0) (DFunLike.congr_fun ha 0)).1.symm
      change p (of ((face γ c).comp d)) = _
      unfold p
      rw [lift_apply_of,dite_eq_right n,ite_eq_right e]
  have pa (z : C₁ ↥A) : p (push₁ (attach γ) z) ∈ (push₁ perim).range := by
    induction z using FreeAddCommGroup.induction_on with
    | zero => rw [map_zero,map_zero];exact zero_mem _
    | neg z ih => rw [map_neg,map_neg];exact neg_mem ih
    | add z w ih jh => rw [map_add,map_add];exact add_mem ih jh
    | of a =>
      change p (of ((attach γ).comp a)) ∈ _
      unfold p
      rw [lift_apply_of]
      split
      next yes =>
        let d := Classical.choose yes
        have ne (t : I) : ¬ ‖(d t).val‖ < 1 := by
          intro lt
          have eq : fill γ b (d t) = base γ (a t) := DFunLike.congr_fun (Classical.choose_spec yes) t
          unfold RudolphCaps5Glue.fill at eq
          rw [dite_eq_left lt] at eq
          cases eq
        let w : Edge Circle := ⟨fun t => polar (d t) (ne t),Continuous.subtype_mk
          (continuous_subtype_val.comp d.continuous) _⟩
        exact ⟨of w,rfl⟩
      exact zero_mem _
  have m := congrArg p h
  simp only [capped,map_add,map_sum,natural₂,pd,map_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true] at m
  rw [add_comm,add_eq_zero_iff_eq_neg] at m
  rw [m]
  exact neg_mem (pa _)

theorem degrees : Degrees_Stmt := by
  intro Y B _ _ _ A γ C r hr
  obtain ⟨u,v,g,hg⟩ := RudolphWeight9A.split γ r hr
  have hc : boundary2 (capped γ u v) = 0 := by
    have eq := congrArg boundary2 hg
    rwa [map_sub,hr,zero₂,zero_sub,neg_eq_zero] at eq
  choose z hz using fun b => support C u v hc b
  have hz0 (b : B) : boundary1 (z b) = 0 := by
    apply inject_points perim (fun x y e => Subtype.ext (congrArg (fun t : Disc => t.val) e))
    rw [← natural₁,hz,zero₁,map_zero]
  choose m d hd using fun b => (RudolphCircle.integral.one _ (hz0 b)).exists
  let a := u + ∑ b, push₂ (γ b) (d b)
  let w (b : B) := v b - push₂ perim (d b)
  have eq : capped γ a w = capped γ u v := by
    simp only [a,w,capped,map_add,map_sub,map_sum,rimFace,Finset.sum_sub_distrib]
    abel
  have hw (b : B) : boundary2 (w b) = push₁ perim (m b • loop) := by
    unfold w
    rw [map_sub,natural₂,hd,map_sub,hz,sub_sub_cancel]
    rfl
  refine ⟨m,a,w,g,by rw [eq];exact hg,hw,?_⟩
  rw [← eq] at hc
  simp only [capped,map_add,natural₂,map_sum,hw,rimEdge] at hc
  apply injEdge (attach γ) (closes γ).injective
  rw [map_neg,map_sum]
  exact add_eq_zero_iff_eq_neg.mp hc

end Frontier.RudolphWeight9B
end
