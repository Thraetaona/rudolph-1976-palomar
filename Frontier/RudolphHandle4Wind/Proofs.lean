module

public import Frontier.RudolphHandle4Wind.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
open scoped unitInterval Classical

namespace Frontier.RudolphHandle4Wind

open Frontier.RudolphCapCycle Frontier.RudolphCircle Frontier.RudolphBookSatellite
  Frontier.RudolphHandle4Rim FreeAddCommGroup
variable {X : Type} [TopologicalSpace X] (φ : C(X,Circle)) (v : Circle)

theorem up {A : Type} [TopologicalSpace A] {a : A}
    (K : (ContinuousMap.const A a).Homotopy (ContinuousMap.id A)) :
    Function.Surjective (fun y : C(A,Wind φ v) => (down φ v).comp y) := by
  intro g
  let F : C(I × A,Circle) := ⟨fun z => φ (g (K z)) / v,by fun_prop⟩
  obtain ⟨r,hr⟩ := Circle.exp_surjective (φ (g a) / v)
  have h (x : A) : F (0,x) = Circle.exp (ContinuousMap.const A r x) := by
    change φ (g (K (0,x))) / v = Circle.exp r
    rw [K.apply_zero,hr]; rfl
  let Z := Circle.isCoveringMap_exp.liftHomotopy F _ h
  have eq (x) : φ (g x) = cis (Z (1,x)/(2*Real.pi)) * v := by
    have e : Circle.exp (Z (1,x)) = φ (g (K (1,x))) / v :=
      congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts F _ h) (1,x)
    rw [K.apply_one] at e
    change _ = Circle.exp (Z (1,x)/(2*Real.pi)*(2*Real.pi)) * v
    rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),e,div_mul_cancel]
    rfl
  exact ⟨⟨fun x => ⟨(g x,Z (1,x)/(2*Real.pi)),eq x⟩,by fun_prop⟩,rfl⟩

theorem kernel (c : C₂ (Wind φ v)) (hc : push₂ (down φ v) c = 0) :
    ∃ w, push₂ (plus φ v 1) w - w = c := by
  let a : Δ2 := ⟨(0,0),le_rfl⟩
  let K : (ContinuousMap.const Δ2 a).Homotopy (ContinuousMap.id Δ2) :=
    { toFun z := ⟨(z.1*z.2.val.1,z.1*z.2.val.2),show (z.1:ℝ) * z.2.val.2 ≤ (z.1:ℝ) * z.2.val.1 from
          mul_le_mul_of_nonneg_left z.2.property z.1.property.1⟩
      continuous_toFun := by fun_prop
      map_zero_left := by intro z; simp [a]
      map_one_left := by intro z; simp }
  apply orbitKernel (fun y : Tri (Wind φ v) => (down φ v).comp y)
    (fun y => (plus φ v 1).comp y) (fun y n => (plus φ v n).comp y)
    (by intro y; ext t <;> simp [plus]) (by intro y n; ext t <;> simp [plus,add_assoc])
    (up φ v K) _ c hc
  intro y z h
  have first (t) : (y t).val.1 = (z t).val.1 := DFunLike.congr_fun h t
  have eq (t) : cis (y t).val.2 = cis (z t).val.2 := mul_right_cancel (b := v) (by
    rw [← (y t).property,first, (z t).property])
  obtain ⟨n,hn⟩ := (integer (v := (y a).val.2 - (z a).val.2)).mp (by rw [cis_sub,eq a,div_self'])
  refine ⟨n,ContinuousMap.ext fun t => Subtype.ext (Prod.ext (first t) ?_)⟩
  let g := fun s : I => (y (K (s,t))).val.2 * (2*Real.pi)
  let l := fun s : I => ((z (K (s,t))).val.2 + n) * (2*Real.pi)
  have same : g = l := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by unfold g; fun_prop) (by unfold l; fun_prop)
      ?_ 0 ?_
    · funext s
      change cis (y (K (s,t))).val.2 = cis ((z (K (s,t))).val.2+n)
      rw [eq,cis_add,cis_int,mul_one]
    · unfold g l
      rw [K.apply_zero]
      change _ = ((z a).val.2+n)*(2*Real.pi)
      rw [← hn,add_sub_cancel]
      rfl
  have endpt := congrFun same 1
  unfold g l at endpt
  rw [K.apply_one] at endpt
  exact mul_right_cancel₀ (by positivity : 2*Real.pi ≠ 0) endpt

theorem shift : Shift_Stmt := by
  intro X _ vanish φ v z b hb
  obtain ⟨c,hc⟩ := vanish (push₂ (down φ v) b) (by
    rw [natural₂,hb,map_sub]
    change push₁ _ (push₁ _ z) - _ = _
    rw [show push₁ (down φ v) (push₁ (plus φ v 1) z) = push₁ (down φ v) z from
      (map_comp_apply (f := fun a : Edge _ => (plus φ v 1).comp a)
        (g := fun a => (down φ v).comp a) z).symm,sub_self])
  obtain ⟨x,hx⟩ := liftChains _ (up φ v RudolphShiftHomology.expandTet) c
  change push₃ (down φ v) x = c at hx
  obtain ⟨w,hw⟩ := kernel φ v (b - boundary3 x) (by rw [map_sub,← natural₃,hx,hc,sub_self])
  refine ⟨w,sub_eq_zero.mp ?_⟩
  have h : push₁ (plus φ v 1) (boundary2 w - z) - (boundary2 w - z) = 0 := by
    have e := congrArg boundary2 hw
    rw [map_sub,natural₂,map_sub,hb,zero₂,sub_zero] at e
    rw [map_sub]
    rw [show push₁ (plus φ v 1) (boundary2 w) =
      push₁ (plus φ v 1) z - z + boundary2 w from sub_eq_iff_eq_add.mp e]
    abel
  exact RudolphShiftHomology.differenceFree (fun e : Edge (Wind φ v) => (plus φ v 1).comp e)
    (fun n e => (plus φ v n).comp e) (fun e => ⌊(e 0).val.2⌋)
    (by intro y; ext t <;> simp [plus]) (by intro n y; ext t <;> simp [plus,add_comm,add_assoc])
    (by intro y; simp [plus,Int.floor_add_one]) _ h

theorem longitude : Longitude_Stmt := by
  intro T r tube vanish b D mark v a eq
  let y (u : I × Circle) : Point := (u.2,(r:ℂ)*(cis u.1 * v:Circle))
  have nr (u) : ‖(y u).2‖ = r := by simp [y,Real.norm_of_nonneg tube.pos.le]
  have mem (u) : y u ∈ solid r := (nr u).le
  let f : C(I × Circle,↥(outside T r)) :=
    ⟨fun u => ⟨T (y u),(rim tube (mem u)).mpr (nr u)⟩,
      (tube.cont.comp_continuous (by unfold y; fun_prop) mem).subtype_mk _⟩
  have read (u) : D.phase (f u) = cis u.1 * v := by
    rw [(mark _ _ (nr u) rfl).1]
    unfold y
    rw [RudolphPatternFlow.direction_pos (Circle.coe_ne_zero _) tube.pos]
    exact Circle.ext (by rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,Complex.ofReal_one,div_one])
  let H : C(I × Circle,Wind D.phase v) :=
    ⟨fun u => ⟨(f u,u.1),read u⟩,by fun_prop⟩
  let g : C(Circle,Wind D.phase v) := ⟨fun z => H (0,z),by fun_prop⟩
  have HG : g.Homotopy ((plus D.phase v 1).comp g) := by
    refine ⟨H,fun _ => rfl,?_⟩
    intro z
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      change T (y (1,z)) = T (y (0,z))
      simp [y,cis_zero,show cis 1 = 1 by simpa using cis_int 1]
    change ((1:I):ℝ) = ((0:I):ℝ) + ((1:ℤ):ℝ)
    norm_num
  have zero : boundary1 (of turn.toContinuousMap) = 0 := by
    rw [boundary1,lift_apply_of]
    change of (turn 1) - of (turn 0) = 0
    rw [Path.target,Path.source,sub_self]
  have he := prismLaw₁ HG (of turn.toContinuousMap)
  rw [zero,map_zero,sub_zero] at he
  obtain ⟨w,hw⟩ := shift vanish D.phase v (push₁ g (of turn.toContinuousMap)) _ he
  let l : C(Wind D.phase v,↥(D.phase ⁻¹' {v})) := ⟨fun z =>
    ⟨D.flow.go (-z.val.2,z.val.1),by
      change D.phase _ = v
      rw [D.advance,z.property,← mul_assoc,← cis_add,neg_add_cancel,cis_zero,one_mul]⟩,by fun_prop⟩
  have proj : l.comp g = a := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change (D.flow.go (-(0:ℝ),f (0,z))).val = (a z).val.val
    rw [neg_zero,D.flow.start,eq]
    simp [f,y,cis_zero]
  refine ⟨push₂ l w,?_⟩
  rw [natural₂,hw,← proj]
  rfl

end Frontier.RudolphHandle4Wind
end
