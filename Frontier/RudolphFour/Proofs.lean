module

public import Frontier.RudolphFour.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphFour
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphSmall Frontier.RudolphShiftHomology FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem natural₄ (p : C(X,Y)) (c : C₄ X) :
    boundary4 (push₄ p c) = push₃ p (boundary4 c) := by
  suffices h : boundary4.comp (push₄ p) = (push₃ p).comp boundary4 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary4,lift_apply_of,push₄,push₃,map_sub,map_add]
  rfl

set_option maxHeartbeats 1800000 in
theorem prism : Prism_Stmt := by
  intro A B _ _ f g H c
  suffices h : boundary4.comp (prism₃ H) = push₃ g - push₃ f - (prism₂ H).comp boundary3 from
    DFunLike.congr_fun h c
  apply lift_ext
  intro d
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,prism₃,prism₂,boundary4,boundary3,
    lift_apply_of,map_sub,map_add,d0,d1,d2,d3,d4,f0,f1,f2,f3,ContinuousMap.coe_mk,H.apply_zero,H.apply_one]
  change _ = of (g.comp d) - of (f.comp d) - _
  simp only [ContinuousMap.comp, Function.comp_def]
  abel

theorem contract₃ (a : X) (H : (ContinuousMap.const X a).Homotopy (ContinuousMap.id X)) :
    ThirdZero X := by
  intro c hc
  let k : C₃ X →+ C₄ X := lift fun _ => of (ContinuousMap.const Δ4 a)
  have hk : boundary4.comp k = push₃ (ContinuousMap.const X a) := by
    apply lift_ext
    intro e
    rw [AddMonoidHom.comp_apply,show k (of e) = of (ContinuousMap.const Δ4 a) from lift_apply_of _ _,
      boundary4,lift_apply_of]
    change of (ContinuousMap.const Δ3 a) - of (ContinuousMap.const Δ3 a) +
      of (ContinuousMap.const Δ3 a) - of (ContinuousMap.const Δ3 a) +
      of (ContinuousMap.const Δ3 a) = of (ContinuousMap.const Δ3 a)
    abel
  refine ⟨prism₃ H c + k c,?_⟩
  rw [map_add,prism,hc,map_zero,sub_zero,← AddMonoidHom.comp_apply,hk,sub_add_cancel]
  exact map_id_apply c

theorem d₃_nat (p : C(X,Y)) (c : C₃ X) : d₃ (push₃ p c) = push₃ p (d₃ c) := by
  suffices h : d₃.comp (push₃ p) = (push₃ p).comp d₃ from DFunLike.congr_fun h c
  apply lift_ext
  intro u
  change d₃ (of (p.comp u)) = push₃ p (d₃ (of u))
  simp only [d₃,lift_apply_of,map_add,map_sub]
  rfl

theorem correction₃ : ∃ w : C₄ Δ3, let b := of (ContinuousMap.id Δ3)
    boundary4 w = d₃ b - b - h₂ (boundary3 b) := by
  apply contract₃ _ expandTet
  rw [map_sub,map_sub,chain₃,hom₂,zero₂,map_zero,sub_zero,sub_self]

def h₃ : C₃ X →+ C₄ X := lift fun e => push₄ e correction₃.choose

theorem hom₃ (c : C₃ X) : boundary4 (h₃ c) = d₃ c - c - h₂ (boundary3 c) := by
  suffices h : boundary4.comp (h₃ (X := X)) = d₃ - AddMonoidHom.id _ - h₂.comp boundary3 from
    DFunLike.congr_fun h c
  apply lift_ext
  intro u
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,h₃,lift_apply_of]
  rw [natural₄,correction₃.choose_spec,map_sub,map_sub,← d₃_nat,← h₂_nat,← natural₃]
  rfl

theorem h₃_nat (p : C(X,Y)) (c : C₃ X) : h₃ (push₃ p c) = push₄ p (h₃ c) := by
  suffices h : h₃.comp (push₃ p) = (push₄ p).comp h₃ from DFunLike.congr_fun h c
  apply lift_ext
  intro u
  change h₃ (of (p.comp u)) = push₄ p (h₃ (of u))
  simp only [h₃,lift_apply_of]
  exact map_comp_apply (f := fun z => u.comp z) (g := fun z => p.comp z) correction₃.choose

def dL0L1L2L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(lo z.val.1,lo z.val.2.1,lo z.val.2.2.1,lo z.val.2.2.2),
    ml z.property.1,ml z.property.2.1,ml z.property.2.2⟩,by fun_prop⟩
def dH0L1L2L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,lo z.val.2.1,lo z.val.2.2.1,lo z.val.2.2.2),
    ml z.property.1,ml z.property.2.1,across _ _⟩,by fun_prop⟩
def dH1L0L2L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.2.1,lo z.val.1,lo z.val.2.2.1,lo z.val.2.2.2),
    ml z.property.1,ml (z.property.2.1.trans z.property.2.2),across _ _⟩,by fun_prop⟩
def dH0H1L2L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.1,lo z.val.2.2.1,lo z.val.2.2.2),
    ml z.property.1,across _ _,mh z.property.2.2⟩,by fun_prop⟩
def dH2L0L1L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.2.2.1,lo z.val.1,lo z.val.2.1,lo z.val.2.2.2),
    ml (z.property.1.trans z.property.2.1),ml z.property.2.2,across _ _⟩,by fun_prop⟩
def dH0H2L1L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.2.1,lo z.val.2.1,lo z.val.2.2.2),
    ml (z.property.1.trans z.property.2.1),across _ _,mh (z.property.2.1.trans z.property.2.2)⟩,by fun_prop⟩
def dH1H2L0L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.2.1,hi z.val.2.2.1,lo z.val.1,lo z.val.2.2.2),
    ml ((z.property.1.trans z.property.2.1).trans z.property.2.2),across _ _,mh z.property.2.1⟩,by fun_prop⟩
def dH0H1H2L3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.1,hi z.val.2.2.1,lo z.val.2.2.2),
    across _ _,mh z.property.2.1,mh z.property.2.2⟩,by fun_prop⟩
def dH3L0L1L2 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.2.2.2,lo z.val.1,lo z.val.2.1,lo z.val.2.2.1),
    ml z.property.2.1,ml z.property.2.2,across _ _⟩,by fun_prop⟩
def dH0H3L1L2 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.2.2,lo z.val.2.1,lo z.val.2.2.1),
    ml z.property.2.1,across _ _,mh ((z.property.1.trans z.property.2.1).trans z.property.2.2)⟩,by fun_prop⟩
def dH1H3L0L2 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.2.1,hi z.val.2.2.2,lo z.val.1,lo z.val.2.2.1),
    ml (z.property.2.1.trans z.property.2.2),across _ _,mh (z.property.1.trans z.property.2.1)⟩,by fun_prop⟩
def dH0H1H3L2 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.1,hi z.val.2.2.2,lo z.val.2.2.1),
    across _ _,mh (z.property.1.trans z.property.2.1),mh z.property.2.2⟩,by fun_prop⟩
def dH2H3L0L1 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.2.2.1,hi z.val.2.2.2,lo z.val.1,lo z.val.2.1),
    ml z.property.2.2,across _ _,mh z.property.1⟩,by fun_prop⟩
def dH0H2H3L1 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.2.1,hi z.val.2.2.2,lo z.val.2.1),
    across _ _,mh z.property.1,mh (z.property.2.1.trans z.property.2.2)⟩,by fun_prop⟩
def dH1H2H3L0 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.2.1,hi z.val.2.2.1,hi z.val.2.2.2,lo z.val.1),
    across _ _,mh z.property.1,mh z.property.2.1⟩,by fun_prop⟩
def dH0H1H2H3 : C(Δ4,Δ4) :=
  ⟨fun z => ⟨(hi z.val.1,hi z.val.2.1,hi z.val.2.2.1,hi z.val.2.2.2),
    mh z.property.1,mh z.property.2.1,mh z.property.2.2⟩,by fun_prop⟩

def d₄ : C₄ X →+ C₄ X := lift fun e =>
  of (e.comp dL0L1L2L3) +
  of (e.comp dH0L1L2L3) -
  of (e.comp dH1L0L2L3) +
  of (e.comp dH0H1L2L3) +
  of (e.comp dH2L0L1L3) -
  of (e.comp dH0H2L1L3) +
  of (e.comp dH1H2L0L3) +
  of (e.comp dH0H1H2L3) -
  of (e.comp dH3L0L1L2) +
  of (e.comp dH0H3L1L2) -
  of (e.comp dH1H3L0L2) -
  of (e.comp dH0H1H3L2) +
  of (e.comp dH2H3L0L1) +
  of (e.comp dH0H2H3L1) -
  of (e.comp dH1H2H3L0) +
  of (e.comp dH0H1H2H3)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
theorem chain₄ (c : C₄ X) : boundary4 (d₄ c) = d₃ (boundary4 c) := by
  suffices h : boundary4.comp (d₄ (X := X)) = d₃.comp boundary4 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary4,d₄,d₃,lift_apply_of,map_add,map_sub,
    d0,d1,d2,d3,d4,dL0L1L2L3,dH0L1L2L3,dH1L0L2L3,dH0H1L2L3,dH2L0L1L3,dH0H2L1L3,dH1H2L0L3,
    dH0H1H2L3,dH3L0L1L2,dH0H3L1L2,dH1H3L0L2,dH0H1H3L2,dH2H3L0L1,dH0H2H3L1,dH1H2H3L0,dH0H1H2H3,
    dL0L1L2,dH0L1L2,dH1L0L2,dH2L0L1,dH0H1L2,dH0H2L1,dH1H2L0,dH0H1H2,
    ContinuousMap.comp,Function.comp_def,ContinuousMap.coe_mk,low,middle,high]
  abel

theorem fourDist (s t : Δ4) : dist s t = max (dist s.val.1 t.val.1)
    (max (dist s.val.2.1 t.val.2.1) (max (dist s.val.2.2.1 t.val.2.2.1) (dist s.val.2.2.2 t.val.2.2.2))) := by
  rw [Subtype.dist_eq,Prod.dist_eq,Prod.dist_eq,Prod.dist_eq]

set_option maxHeartbeats 1200000 in
theorem shrinks₄ : Shrinks (X := X) d₄ := by
  intro f R h
  change d₄ (of f) ∈ R
  rw [d₄,lift_apply_of]
  repeat' first | apply R.add_mem | apply R.sub_mem | apply h
  all_goals
    intro s t
    rw [fourDist,fourDist]
    simp only [dL0L1L2L3,dH0L1L2L3,dH1L0L2L3,dH0H1L2L3,dH2L0L1L3,dH0H2L1L3,dH1H2L0L3,dH0H1H2L3,
      dH3L0L1L2,dH0H3L1L2,dH1H3L0L2,dH0H1H3L2,dH2H3L0L1,dH0H2H3L1,dH1H2H3L0,dH0H1H2H3,
      ContinuousMap.coe_mk,halfLo,halfHi,mul_max_of_nonneg _ _ (show (0:ℝ) ≤ 1/2 by norm_num)]
    <;> ac_rfl

def end₄ : AddMonoid.End (C₄ X) := d₄

theorem splits₄ {U V : Set X} (n : ℕ) (z : C₄ X)
    (h : boundary4 z ∈ small U V Δ3) (hs : ((end₄ (X := X)) ^ n) z ∈ small U V Δ4) :
    ∃ y ∈ small U V Δ4, boundary4 y = boundary4 z := by
  induction n generalizing z with
  | zero => exact ⟨z,by rwa [pow_zero,AddMonoid.End.one_apply] at hs,rfl⟩
  | succ n ih =>
    rw [pow_succ] at hs
    obtain ⟨y,hy,he⟩ := ih (d₄ z)
      (by rw [chain₄]; exact preserve (@d₃) (@d₃_nat) h) hs
    refine ⟨y - h₃ (boundary4 z),(small _ _ _).sub_mem hy
      (preserve (@h₃) (@h₃_nat) h),?_⟩
    rw [map_sub,he,chain₄,hom₃,boundary_boundary,map_zero,sub_zero,sub_sub_cancel]

theorem split : Split_Stmt := by
  intro A _ U V hU hV h z hz
  let : CompactSpace Δ4 := isCompact_iff_compactSpace.mp
    (show IsClosed {z : I × I × I × I |
      z.2.2.2 ≤ z.2.2.1 ∧ z.2.2.1 ≤ z.2.1 ∧ z.2.1 ≤ z.1} from
        (isClosed_le (by fun_prop) (by fun_prop)).inter
          ((isClosed_le (by fun_prop) (by fun_prop)).inter
            (isClosed_le (by fun_prop) (by fun_prop)))).isCompact
  let v : Δ4 := ⟨(0,0,0,0),le_rfl,le_rfl,le_rfl⟩
  have b (x y : Δ4) : dist x y ≤ 1 := by
    rw [fourDist]; exact max_le (bd ..) (max_le (bd ..) (max_le (bd ..) (bd ..)))
  obtain ⟨n,hn⟩ := (tiny U V hU hV h v b d₄ shrinks₄ z).exists
  exact splits₄ n z hz hn

def expandFour : (ContinuousMap.const Δ4 (⟨(0,0,0,0),le_rfl,le_rfl,le_rfl⟩:Δ4)).Homotopy
    (ContinuousMap.id Δ4) where
  toFun z := ⟨(z.1*z.2.val.1,z.1*z.2.val.2.1,z.1*z.2.val.2.2.1,z.1*z.2.val.2.2.2),
    show (z.1:ℝ) * z.2.val.2.2.2 ≤ (z.1:ℝ) * z.2.val.2.2.1 from
      mul_le_mul_of_nonneg_left z.2.property.1 z.1.property.1,
    show (z.1:ℝ) * z.2.val.2.2.1 ≤ (z.1:ℝ) * z.2.val.2.1 from
      mul_le_mul_of_nonneg_left z.2.property.2.1 z.1.property.1,
    show (z.1:ℝ) * z.2.val.2.1 ≤ (z.1:ℝ) * z.2.val.1 from
      mul_le_mul_of_nonneg_left z.2.property.2.2 z.1.property.1⟩
  continuous_toFun := by fun_prop
  map_zero_left := by intro z; simp
  map_one_left := by intro z; simp

theorem tetLift (x : Tet Circle) : ∃ y : Tet ℝ, Circle.exp.comp y = x := by
  let H : C(I × Δ3,Circle) := ⟨fun z => x (expandTet z),by fun_prop⟩
  obtain ⟨r,hr⟩ := Circle.exp_surjective (x ⟨(0,0,0),le_rfl,le_rfl⟩)
  have h₀ (a : Δ3) : H (0,a) = Circle.exp (ContinuousMap.const Δ3 r a) := by
    simp only [H,ContinuousMap.coe_mk,expandTet.apply_zero,ContinuousMap.const_apply,hr]
  let F := Circle.isCoveringMap_exp.liftHomotopy H _ h₀
  refine ⟨⟨fun z => F (1,z),by fun_prop⟩,ContinuousMap.ext fun z => ?_⟩
  have h : Circle.exp (F (1,z)) = H (1,z) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ h₀) (1,z)
  simp only [H,ContinuousMap.coe_mk,expandTet.apply_one] at h
  exact h

theorem triKernel (c : C₂ ℝ) (hc : push₂ Circle.exp c = 0) :
    ∃ v, push₂ RudolphCircle.shift v - v = c := by
  let w (y : Tri ℝ) (n : ℤ) : Tri ℝ := ⟨fun t => orbit (y t) n,by unfold orbit; fun_prop⟩
  apply orbitKernel (fun y : Tri ℝ => Circle.exp.comp y)
    (fun y => RudolphCircle.shift.comp y) w _ _ triangleLift _ c hc
  · intro x
    ext t
    simp [w,orbit]
  · intro x n
    ext t
    exact orbit_step (x t) n
  · intro x y h
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (show Circle.exp (x v₀) = Circle.exp (y v₀) from
      DFunLike.congr_fun h v₀)
    refine ⟨n,ContinuousMap.ext fun b => ?_⟩
    let g : I → ℝ := fun t => x (blow (t,b))
    let f : I → ℝ := fun t => w y n (blow (t,b))
    have e : g = f := Circle.isCoveringMap_exp.eq_of_comp_eq (by unfold g; fun_prop)
      (by unfold f; fun_prop) (funext fun t =>
        (show Circle.exp (x (blow (t,b))) = Circle.exp (y (blow (t,b))) from
          DFunLike.congr_fun h _).trans (Circle.exp_eq_exp.mpr ⟨n,rfl⟩).symm)
      0 (by unfold g f; rw [blow.apply_zero]; exact hn)
    have he := congr_fun e 1
    unfold g f at he
    rw [blow.apply_one] at he
    exact he

theorem edgeFree (c : C₁ ℝ) (h : push₁ RudolphCircle.shift c - c = 0) : c = 0 := by
  let k (x : Edge ℝ) := ⌊x 0 / (2 * Real.pi)⌋
  apply differenceFree (fun u : Edge ℝ => RudolphCircle.shift.comp u) (fun n u => walk u n) k _ _ _ c h
  · intro u; ext t; simp [walk,orbit]
  · intro n u; ext t; simp [walk,orbit,RudolphCircle.shift]; ring
  · intro u
    have pos : 2 * Real.pi ≠ 0 := by positivity
    simp only [k,RudolphCircle.shift,ContinuousMap.comp_apply,ContinuousMap.coe_mk,add_div,div_self pos,Int.floor_add_one]

theorem circle : Circle_Stmt := by
  intro c hc
  obtain ⟨a,ha⟩ := liftChains (fun u : Tet ℝ => Circle.exp.comp u) tetLift c
  change push₃ Circle.exp a = c at ha
  obtain ⟨v,hv⟩ := triKernel (boundary3 a) (by rw [← natural₃,ha,hc])
  obtain ⟨b,hb⟩ := contract₂ 0 expand v
    (edgeFree _ (by rw [← natural₂,← map_sub,hv,zero₂]))
  obtain ⟨d,hd⟩ := contract₃ 0 expand (a - (push₃ RudolphCircle.shift b - b))
    (by rw [map_sub,map_sub,natural₃,hb,hv,sub_self])
  have e : (push₃ Circle.exp).comp (push₃ RudolphCircle.shift) = push₃ Circle.exp := by
    apply lift_ext
    intro y
    change of (Circle.exp.comp (RudolphCircle.shift.comp y)) = of (Circle.exp.comp y)
    exact congrArg of (ContinuousMap.ext fun t => Circle.exp_add_two_pi (y t))
  refine ⟨push₄ Circle.exp d,?_⟩
  rw [natural₄,hd,map_sub,map_sub,ha,← AddMonoidHom.comp_apply,e,sub_self,sub_zero]

end
end Frontier.RudolphFour
