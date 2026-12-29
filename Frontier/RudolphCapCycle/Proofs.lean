module

public import Frontier.RudolphCapCycle.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCapCycle
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphSmall Frontier.RudolphMayer Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem iter (n : ℕ) (c : C₂ X) (hc : boundary2 c = 0) :
    boundary2 ((end₂ ^ n) c) = 0 ∧ ∃ b : C₃ X, boundary3 b = (end₂ ^ n) c - c := by
  induction n generalizing c with
  | zero => exact ⟨hc,0,by rw [map_zero,pow_zero,AddMonoid.End.one_apply,sub_self]⟩
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h,b,hb⟩ := ih (d₂ c) (by rw [chain₂,hc,map_zero])
    refine ⟨h,b + h₂ c,?_⟩
    rw [map_add,hb,hom₂,hc,map_zero,sub_zero,sub_add_sub_cancel]
    rfl

theorem shrink : Small_Stmt := by
  intro X _ U V hU hV h c hc
  let : CompactSpace Δ2 := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_snd continuous_fst).isCompact
  have b (x y : Δ2) : dist x y ≤ 1 := by rw [twoDist]; exact max_le (bd ..) (bd ..)
  obtain ⟨n,hn⟩ := (tiny U V hU hV h v₀ b d₂ shrinks₂ c).exists
  exact ⟨_,hn,iter n c hc⟩

theorem composite (f : C(Y,Z)) (g : C(X,Y)) (c : C₂ X) :
    push₂ f (push₂ g c) = push₂ (f.comp g) c := by
  suffices h : (push₂ f).comp (push₂ g) = push₂ (f.comp g) from DFunLike.congr_fun h c
  apply lift_ext
  intro a
  simp [push₂]

theorem identity (c : C₂ X) : push₂ (ContinuousMap.id X) c = c := by
  suffices h : push₂ (ContinuousMap.id X) = AddMonoidHom.id _ from DFunLike.congr_fun h c
  apply lift_ext
  intro a
  simp [push₂]

theorem factors (i : C(Y,X)) (hi : Topology.IsEmbedding i)
    (f : C(Z,X)) (hf : ∀ y, f y ∈ Set.range i) (c : C₂ Z) :
    ∃ z, push₂ i z = push₂ f c := by
  choose g hg using hf
  let u : C(Z,Y) := ⟨g,hi.continuous_iff.mpr (by rw [show i ∘ g = f from funext hg]; exact f.continuous)⟩
  exact ⟨push₂ u c,by rw [composite,show i.comp u = f from ContinuousMap.ext hg]⟩

theorem hold : Hold_Stmt := by
  intro X Y _ _ v i hi hy act U V hU hV h f hF left right c hc
  obtain ⟨F⟩ := hF
  let q : C(X,X) := ⟨v,v.continuous⟩
  obtain ⟨y,sm,cyc,b,hb⟩ := shrink U V hU hV h c hc
  have push : ∃ z, push₂ i z = push₂ q (push₂ f y) - push₂ f y := by
    obtain ⟨_,⟨a,rfl⟩,_,⟨d,rfl⟩,rfl⟩ := AddSubgroup.mem_sup.mp sm
    change ∃ z, push₂ i z = push₂ q (push₂ f (push₂ (incl U) a + push₂ (incl V) d)) -
      push₂ f (push₂ (incl U) a + push₂ (incl V) d)
    obtain ⟨w,hw⟩ := factors i hi (f.comp (incl U)) (fun x => left x x.property) a
    obtain ⟨w',hw'⟩ := factors i hi (q.comp i) act w
    have eq : q.comp (f.comp (incl V)) = f.comp (incl V) :=
      ContinuousMap.ext fun x => right x x.property
    refine ⟨w'-w,?_⟩
    rw [map_sub,map_add,map_add,composite f,composite f,← hw,composite q,composite q,eq,
      add_sub_add_right_eq_sub,hw']
  obtain ⟨z,hz⟩ := push
  have cl : boundary2 z = 0 := by
    have inj : Function.Injective (push₁ i) :=
      push_inj (fun e : Edge Y => i.comp e) fun _ _ eq => ContinuousMap.ext fun t =>
        hi.injective (DFunLike.congr_fun eq t)
    apply inj
    rw [← natural₂,hz,map_sub,natural₂,natural₂,cyc,map_zero,map_zero,map_zero,sub_self]
  obtain ⟨d,hd⟩ := hy z cl
  let r := prism₂ F y + b
  have hr : boundary3 r = push₂ f y - c := by
    rw [show r = _ from rfl,map_add,prismLaw₂,cyc,map_zero,sub_zero,identity,hb,sub_add_sub_cancel]
  refine ⟨push₃ i d - push₃ q r + r,?_⟩
  change push₂ q c - c = _
  rw [map_add,map_sub,natural₃,natural₃,hr,hd,hz,map_sub]
  abel

end
end Frontier.RudolphCapCycle
