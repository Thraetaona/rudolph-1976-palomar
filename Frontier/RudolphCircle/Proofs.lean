module

public import Frontier.RudolphCircle.Statements
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCircle
open scoped unitInterval
open Frontier.RudolphSingular FreeAddCommGroup
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev C₀ (X : Type) := FreeAddCommGroup X
abbrev C₁ (X : Type) [TopologicalSpace X] := FreeAddCommGroup (Edge X)
abbrev C₂ (X : Type) [TopologicalSpace X] := FreeAddCommGroup (Tri X)
abbrev C₃ (X : Type) [TopologicalSpace X] := FreeAddCommGroup (Tet X)
def push₀ (p : C(X,Y)) : C₀ X →+ C₀ Y := FreeAddCommGroup.map p
def push₁ (p : C(X,Y)) : C₁ X →+ C₁ Y := FreeAddCommGroup.map (fun e => p.comp e)
def push₂ (p : C(X,Y)) : C₂ X →+ C₂ Y := FreeAddCommGroup.map (fun e => p.comp e)
def push₃ (p : C(X,Y)) : C₃ X →+ C₃ Y := FreeAddCommGroup.map (fun e => p.comp e)

theorem natural₁ (p : C(X,Y)) (c : C₁ X) :
    boundary1 (push₁ p c) = push₀ p (boundary1 c) := by
  suffices h : boundary1.comp (push₁ p) = (push₀ p).comp boundary1 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary1,lift_apply_of,push₁,push₀,map_sub]
  rfl

theorem natural₂ (p : C(X,Y)) (c : C₂ X) :
    boundary2 (push₂ p c) = push₁ p (boundary2 c) := by
  suffices h : boundary2.comp (push₂ p) = (push₁ p).comp boundary2 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary2,lift_apply_of,push₂,push₁,map_sub,map_add]
  rfl

theorem natural₃ (p : C(X,Y)) (c : C₃ X) :
    boundary3 (push₃ p c) = push₂ p (boundary3 c) := by
  suffices h : boundary3.comp (push₃ p) = (push₂ p).comp boundary3 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,boundary3,lift_apply_of,push₃,push₂,map_sub,map_add]
  rfl

theorem zero₁ (c : C₂ X) : boundary1 (boundary2 c) = 0 := by
  suffices h : boundary1.comp (boundary2 (X := X)) = 0 from DFunLike.congr_fun h c
  apply lift_ext
  intro f
  simp only [AddMonoidHom.comp_apply,boundary1,boundary2,lift_apply_of,map_sub,map_add,
    e01,e12,e02,ContinuousMap.coe_mk, AddMonoidHom.zero_apply]
  abel

theorem zero₂ (c : C₃ X) : boundary2 (boundary3 c) = 0 := by
  suffices h : boundary2.comp (boundary3 (X := X)) = 0 from DFunLike.congr_fun h c
  apply lift_ext
  intro f
  simp only [AddMonoidHom.comp_apply,boundary2,boundary3,lift_apply_of,map_sub,map_add,
    e01,e12,e02,f0,f1,f2,f3,ContinuousMap.coe_mk, AddMonoidHom.zero_apply]
  abel

section prism
variable {f g : C(X,Y)} (H : f.Homotopy g)

def prism₀ : C₀ X →+ C₁ Y := lift fun x => of (⟨fun t => H (t,x),by fun_prop⟩ : Edge Y)
def prism₁ : C₁ X →+ C₂ Y := lift fun e =>
  of (⟨fun z => H (z.val.1,e z.val.2),by fun_prop⟩ : Tri Y) -
  of (⟨fun z => H (z.val.2,e z.val.1),by fun_prop⟩ : Tri Y)
def prism₂ : C₂ X →+ C₃ Y := lift fun d =>
  of (⟨fun z => H (z.val.1,d ⟨(z.val.2.1,z.val.2.2),z.property.1⟩),by fun_prop⟩ : Tet Y) -
  of (⟨fun z => H (z.val.2.1,d ⟨(z.val.1,z.val.2.2),z.property.1.trans z.property.2⟩),by fun_prop⟩ : Tet Y) +
  of (⟨fun z => H (z.val.2.2,d ⟨(z.val.1,z.val.2.1),z.property.2⟩),by fun_prop⟩ : Tet Y)

theorem prismLaw₁ (c : C₁ X) :
    boundary2 (prism₁ H c) = push₁ g c - push₁ f c - prism₀ H (boundary1 c) := by
  suffices h : boundary2.comp (prism₁ H) = push₁ g - push₁ f - (prism₀ H).comp boundary1 from
    DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,prism₁,prism₀,boundary2,boundary1,
    lift_apply_of,map_sub,e01,e12,e02,ContinuousMap.coe_mk,H.apply_zero,H.apply_one]
  change _ = of (g.comp e) - of (f.comp e) - _
  simp only [ContinuousMap.comp, Function.comp_def]
  abel

theorem prismLaw₂ (c : C₂ X) :
    boundary3 (prism₂ H c) = push₂ g c - push₂ f c - prism₁ H (boundary2 c) := by
  suffices h : boundary3.comp (prism₂ H) = push₂ g - push₂ f - (prism₁ H).comp boundary2 from
    DFunLike.congr_fun h c
  apply lift_ext
  intro d
  simp only [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,prism₂,prism₁,boundary3,boundary2,
    lift_apply_of,map_sub,map_add,e01,e12,e02,f0,f1,f2,f3,ContinuousMap.coe_mk,H.apply_zero,H.apply_one]
  change _ = of (g.comp d) - of (f.comp d) - _
  simp only [ContinuousMap.comp, Function.comp_def]
  abel

end prism

theorem contract₁ (a : X) (H : (ContinuousMap.const X a).Homotopy (ContinuousMap.id X))
    (c : C₁ X) (hc : boundary1 c = 0) : ∃ y, boundary2 y = c := by
  let k : C₁ X →+ C₂ X := lift fun _ => of (ContinuousMap.const Δ2 a)
  have hk : boundary2.comp k = push₁ (ContinuousMap.const X a) := by
    apply lift_ext
    intro e
    rw [AddMonoidHom.comp_apply,show k (of e) = of (ContinuousMap.const Δ2 a) from lift_apply_of _ _,
      boundary2,lift_apply_of]
    change of (ContinuousMap.const I a) + of (ContinuousMap.const I a) -
      of (ContinuousMap.const I a) = of (ContinuousMap.const I a)
    abel
  refine ⟨prism₁ H c + k c,?_⟩
  rw [map_add,prismLaw₁,hc,map_zero,sub_zero,← AddMonoidHom.comp_apply,hk,sub_add_cancel]
  exact map_id_apply c

theorem contract₂ (a : X) (H : (ContinuousMap.const X a).Homotopy (ContinuousMap.id X))
    (c : C₂ X) (hc : boundary2 c = 0) : ∃ y, boundary3 y = c := by
  let k : C₁ X →+ C₂ X := lift fun _ => of (ContinuousMap.const Δ2 a)
  have hk : k.comp boundary2 = push₂ (ContinuousMap.const X a) := by
    apply lift_ext
    intro d
    simp only [k,AddMonoidHom.comp_apply,boundary2,lift_apply_of,map_sub,map_add]
    rw [add_sub_cancel_right]; rfl
  refine ⟨prism₂ H c,?_⟩
  rw [prismLaw₂,← hk,AddMonoidHom.comp_apply,hc,map_zero,map_zero,sub_zero,sub_zero]
  exact map_id_apply c

/-- Homotopy domination by a retract suffices in both degrees. -/
theorem retract {a : Y} {t : Path a a} (ht : Integral t)
    (i : C(Y,X)) (r : C(X,Y))
    (h : (i.comp r).Homotopic (ContinuousMap.id X)) (e : ∀ z, r (i z) = z)
    (s : Path (i a) (i a)) (hs : ∀ u, s u = i (t u)) : Integral s := by
  obtain ⟨H⟩ := h
  have ri : push₁ r (of s.toContinuousMap) = of t.toContinuousMap := by
    change of (r.comp s.toContinuousMap) = _
    congr 1
    ext u
    exact (congrArg r (hs u)).trans (e _)
  have ti : push₁ i (of t.toContinuousMap) = of s.toContinuousMap :=
    congrArg of (show i.comp t.toContinuousMap = s.toContinuousMap from
      ContinuousMap.ext fun u => (hs u).symm)
  constructor
  · intro c hc
    have D := ht.one (push₁ r c) (by rw [natural₁,hc,map_zero])
    obtain ⟨m,y,hy⟩ := D.exists
    refine ⟨m,⟨prism₁ H c + push₂ i y,?_⟩,?_⟩
    · rw [map_add,prismLaw₁,natural₂,hy,hc,map_zero,sub_zero,map_sub,map_zsmul,ti,
        show push₁ (ContinuousMap.id X) c = c from map_id_apply c,
        show push₁ (i.comp r) c = push₁ i (push₁ r c) from
          map_comp_apply (f := fun w => r.comp w) (g := fun w => i.comp w) c]
      abel
    · rintro n ⟨z,hz⟩
      exact D.unique ⟨push₂ r z,by rw [natural₂,hz,map_sub,map_zsmul,ri]⟩ ⟨y,hy⟩
  · intro c hc
    obtain ⟨y,hy⟩ := ht.two (push₂ r c) (by rw [natural₂,hc,map_zero])
    refine ⟨prism₂ H c + push₃ i y,?_⟩
    rw [map_add,prismLaw₂,natural₃,hy,hc,map_zero,sub_zero,
      show push₂ (ContinuousMap.id X) c = c from map_id_apply c,
      show push₂ (i.comp r) c = push₂ i (push₂ r c) from
        map_comp_apply (f := fun w => r.comp w) (g := fun w => i.comp w) c,sub_add_cancel]
section difference
variable {A B : Type}

/-- Any integral chain vanishing downstairs is a finite difference of chains
when each fiber is a single orbit. No finite model of the base is needed. -/
theorem orbitKernel (p : A → B) (step : A → A) (e : A → ℤ → A)
    (h₀ : ∀ a, e a 0 = a) (h₁ : ∀ a n, e a (n+1) = step (e a n))
    (hp : Function.Surjective p) (horb : ∀ a b, p a = p b → ∃ n, a = e b n)
    (c : C₀ A) (hc : FreeAddCommGroup.map p c = 0) :
    ∃ v, FreeAddCommGroup.map step v - v = c := by
  obtain ⟨s,hs⟩ := hp.hasRightInverse
  let D := FreeAddCommGroup.map step - AddMonoidHom.id (C₀ A)
  have tel (x : A) (m : ℤ) : ∃ v, D v = of (e x m) - of x := by
    induction m using Int.induction_on with
    | zero => exact ⟨0, by rw [map_zero,h₀,sub_self]⟩
    | succ n ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v + of (e x n),?_⟩
      rw [map_add,hv,h₁]
      change _ + (of (step (e x n)) - of (e x n)) = _
      abel
    | pred n ih =>
      obtain ⟨v,hv⟩ := ih
      refine ⟨v - of (e x (-↑n-1)),?_⟩
      rw [map_sub,hv]
      change _ - (of (step (e x (-↑n-1))) - of (e x (-↑n-1))) = _
      rw [← h₁,sub_add_cancel]
      abel
  have aux (a : A) : ∃ v, D v = of a - of (s (p a)) := by
    obtain ⟨n,hn⟩ := horb a (s (p a)) (hs _).symm
    simpa only [← hn] using tel (s (p a)) n
  choose F hF using aux
  have h : D.comp (lift F) = AddMonoidHom.id (C₀ A) -
      (FreeAddCommGroup.map s).comp (FreeAddCommGroup.map p) := by
    apply lift_ext
    intro a
    rw [AddMonoidHom.comp_apply,lift_apply_of,hF]
    rfl
  refine ⟨lift F c,?_⟩
  change D (lift F c) = c
  rw [← AddMonoidHom.comp_apply,h,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
    AddMonoidHom.comp_apply,hc,map_zero,sub_zero]

private def signedSum (g : ℤ → C₀ A) : ℤ → C₀ A
  | .ofNat n => ∑ k ∈ Finset.range n, g ↑k
  | .negSucc n => -(∑ k ∈ Finset.range (n+1), g (.negSucc k))

private theorem successor (g : ℤ → C₀ A) (n : ℤ) :
    signedSum g (n+1) - signedSum g n = g n := by
  cases n with
  | ofNat n =>
    change signedSum g (.ofNat (n+1)) - signedSum g (.ofNat n) = _
    rw [signedSum,signedSum,Finset.sum_range_succ,add_sub_cancel_left]
    rfl
  | negSucc n =>
    cases n with
    | zero =>
      change signedSum g (.ofNat 0) - signedSum g (.negSucc 0) = _
      simp [signedSum]
    | succ n =>
      change signedSum g (.negSucc n) - signedSum g (.negSucc (n+1)) = _
      rw [signedSum,signedSum,Finset.sum_range_succ (fun k => g (.negSucc k)) (n+1)]
      abel

end difference

def shift : C(ℝ,ℝ) := ⟨fun x => x + 2 * Real.pi,by fun_prop⟩
def orbit (x : ℝ) (n : ℤ) : ℝ := x + n * (2 * Real.pi)
def walk (x : Edge ℝ) (n : ℤ) : Edge ℝ := ⟨fun t => orbit (x t) n,by unfold orbit; fun_prop⟩

theorem orbit_step (x : ℝ) (n : ℤ) : orbit x (n+1) = shift (orbit x n) := by
  simp only [orbit,shift,ContinuousMap.coe_mk,Int.cast_add,Int.cast_one]
  ring

theorem vertexKernel (c : C₀ ℝ) (hc : push₀ Circle.exp c = 0) :
    ∃ v, push₀ shift v - v = c :=
  orbitKernel Circle.exp shift orbit (by simp [orbit]) orbit_step Circle.exp_surjective
    (fun _ _ h => Circle.exp_eq_exp.mp h) c hc

theorem vertexFree (v : C₀ ℝ) (h : push₀ shift v - v = 0) : v = 0 := by
  let base (x : ℝ) := (Circle.exp x).val.arg
  have chart (x : ℝ) : ∃ n, x = orbit (base x) n :=
    Circle.exp_eq_exp.mp (Circle.exp_arg (Circle.exp x)).symm
  choose k hk using chart
  have sb (x : ℝ) : base (shift x) = base x := by
    simp only [shift,base,ContinuousMap.coe_mk,Circle.exp_add_two_pi]
  have sk (x : ℝ) : k (shift x) = k x + 1 := by
    have eq := hk (shift x)
    rw [sb] at eq
    have z := orbit_step (base x) (k x)
    rw [← hk x,eq] at z
    unfold orbit at z
    have e := mul_right_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 from
      (mul_pos (by norm_num) Real.pi_pos).ne') (add_left_cancel z)
    exact_mod_cast e.symm
  let P : C₀ ℝ →+ C₀ ℝ := lift fun x =>
    signedSum (fun n => of (orbit (base x) n)) (k x)
  have antiderivative : P.comp (push₀ shift - AddMonoidHom.id _) = AddMonoidHom.id _ := by
    apply lift_ext
    intro a
    change P (of (shift a) - of a) = of a
    rw [map_sub]
    simp only [P,lift_apply_of,sb,sk,successor,← hk a]
  have q := DFunLike.congr_fun antiderivative v
  change P (push₀ shift v - v) = v at q
  rw [h,map_zero] at q
  exact q.symm

theorem pathLift (x : Edge Circle) : ∃ y : Edge ℝ, Circle.exp.comp y = x := by
  obtain ⟨r,hr⟩ := Circle.exp_surjective (x 0)
  exact ⟨Circle.isCoveringMap_exp.liftPath x r hr.symm,
    ContinuousMap.ext (congr_fun (Circle.isCoveringMap_exp.liftPath_lifts x r hr.symm))⟩

theorem edgeKernel (c : C₁ ℝ) (hc : push₁ Circle.exp c = 0) :
    ∃ v, push₁ shift v - v = c := by
  apply orbitKernel (fun y : Edge ℝ => Circle.exp.comp y)
    (fun y => shift.comp y) walk _ _ pathLift _ c hc
  · intro x
    ext t
    simp [walk,orbit]
  · intro x n
    ext t
    exact orbit_step (x t) n
  · intro x y h
    obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (show Circle.exp (x 0) = Circle.exp (y 0) from
      DFunLike.congr_fun h 0)
    refine ⟨n,ContinuousMap.ext (congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
      x.continuous (walk y n).continuous ?_ (0 : I) hn))⟩
    ext1 u
    exact (show Circle.exp (x u) = Circle.exp (y u) from DFunLike.congr_fun h u).trans
      (Circle.exp_eq_exp.mpr ⟨n,rfl⟩).symm

theorem triangleLift (x : Tri Circle) : ∃ y : Tri ℝ, Circle.exp.comp y = x := by
  let v : Δ2 := ⟨(0,0),le_rfl⟩
  let H : C(I × Δ2,Circle) :=
    ⟨fun z => x ⟨(z.1 * z.2.val.1, z.1 * z.2.val.2),
      show (z.1:ℝ) * z.2.val.2 ≤ (z.1:ℝ) * z.2.val.1 from
        mul_le_mul_of_nonneg_left z.2.property z.1.property.1⟩,by fun_prop⟩
  obtain ⟨r,hr⟩ := Circle.exp_surjective (x v)
  have h₀ (a : Δ2) : H (0,a) = Circle.exp (ContinuousMap.const Δ2 r a) := by
    simp only [H,ContinuousMap.coe_mk,zero_mul,ContinuousMap.const_apply,hr]
    rfl
  let F := Circle.isCoveringMap_exp.liftHomotopy H _ h₀
  refine ⟨⟨fun z => F (1,z),by fun_prop⟩,?_⟩
  ext1 z
  have h : Circle.exp (F (1,z)) = H (1,z) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts H _ h₀) (1,z)
  simp only [H,ContinuousMap.coe_mk,one_mul] at h
  exact h

theorem liftChains {A B : Type} (p : A → B) (hp : Function.Surjective p) (c : C₀ B) :
    ∃ v, FreeAddCommGroup.map p v = c := by
  obtain ⟨s,hs⟩ := hp.hasRightInverse
  exact ⟨FreeAddCommGroup.map s c,by rw [← map_comp_apply,show p ∘ s = id from funext hs,
    map_id_apply]⟩

def expand : (ContinuousMap.const ℝ (0 : ℝ)).Homotopy (ContinuousMap.id ℝ) where
  toFun z := (z.1 : ℝ) * z.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp

def total : C₀ ℝ →+ ℤ := lift fun _ => 1

theorem total_boundary (c : C₁ ℝ) : total (boundary1 c) = 0 := by
  suffices h : total.comp boundary1 = 0 from DFunLike.congr_fun h c
  apply lift_ext
  intro e
  simp [total,boundary1]

theorem start (v : C₀ ℝ) : ∃ c : C₁ ℝ, boundary1 c = v - total v • of (0 : ℝ) := by
  let k : C₀ ℝ →+ C₁ ℝ := lift fun a => of (⟨fun u => (u : ℝ) * a,by fun_prop⟩ : Edge ℝ)
  refine ⟨k v,?_⟩
  induction v using FreeAddCommGroup.induction_on with
  | zero => simp
  | of x => simp [k,boundary1,total]
  | neg x h => rw [map_neg,map_neg,map_neg,h,neg_smul]; abel
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,add_smul]; abel

def line : C₁ ℝ := of (⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩ : Edge ℝ)
theorem endLine : boundary1 line = push₀ shift (of (0 : ℝ)) - of (0 : ℝ) := by
  simp [line,boundary1]
  change of (2*Real.pi) = of (0+2*Real.pi)
  rw [zero_add]

theorem projects (v : C₁ ℝ) : push₁ Circle.exp (push₁ shift v - v) = 0 := by
  rw [map_sub]
  apply sub_eq_zero.mpr
  suffices h : (push₁ Circle.exp).comp (push₁ shift) = push₁ Circle.exp from
    DFunLike.congr_fun h v
  apply lift_ext
  intro e
  change of (Circle.exp.comp (shift.comp e)) = of (Circle.exp.comp e)
  congr 1
  ext1 u
  exact Circle.exp_add_two_pi (e u)

theorem uniqueDegree (m : ℤ) (y : C₂ Circle)
    (hy : boundary2 y = m • of turn.toContinuousMap) : m = 0 := by
  obtain ⟨z,rfl⟩ := liftChains (fun d : Tri ℝ => Circle.exp.comp d) triangleLift y
  have h : push₁ Circle.exp (boundary2 z - m • line) = 0 := by
    rw [map_sub,← natural₂,map_zsmul,sub_eq_zero]
    exact hy
  obtain ⟨v,hv⟩ := edgeKernel _ h
  have eq := congrArg boundary1 hv
  rw [map_sub,map_sub,natural₁,zero₁,map_zsmul,endLine] at eq
  have he := vertexFree (boundary1 v + m • of (0 : ℝ)) (by
    rw [map_add,map_zsmul,add_sub_add_comm,eq,smul_sub]
    abel)
  have ht := congrArg total he
  rw [map_add,total_boundary,map_zsmul,map_zero,zero_add] at ht
  simpa [total] using ht

theorem integral : Integral_Stmt := by
  constructor
  · intro c hc
    obtain ⟨w,hw⟩ := liftChains (fun d : Edge ℝ => Circle.exp.comp d) pathLift c
    change push₁ Circle.exp w = c at hw
    obtain ⟨v,hv⟩ := vertexKernel (boundary1 w) (by rw [← natural₁,hw,hc])
    obtain ⟨a,ha⟩ := start v
    let m := total v
    have closed : boundary1 (w - (push₁ shift a - a) - m • line) = 0 := by
      rw [map_sub,map_sub,map_sub,natural₁,ha,← hv,map_sub,map_zsmul,map_zsmul,endLine,smul_sub]
      unfold m
      abel
    obtain ⟨z,hz⟩ := contract₁ 0 expand _ closed
    have hy : boundary2 (push₂ Circle.exp z) = c - m • of turn.toContinuousMap := by
      rw [natural₂,hz,map_sub,map_sub,hw,projects,sub_zero,map_zsmul]
      rfl
    refine ⟨m,⟨_,hy⟩,?_⟩
    rintro n ⟨y,hn⟩
    apply sub_eq_zero.mp
    exact uniqueDegree _ (push₂ Circle.exp z - y) (by rw [map_sub,hy,hn,sub_smul]; abel)
  · intro c hc
    obtain ⟨w,hw⟩ := liftChains (fun d : Tri ℝ => Circle.exp.comp d) triangleLift c
    change push₂ Circle.exp w = c at hw
    obtain ⟨a,ha⟩ := edgeKernel (boundary2 w) (by rw [← natural₂,hw,hc])
    have closed := vertexFree (boundary1 a) (by
      rw [← natural₁,← map_sub,ha,zero₁])
    obtain ⟨v,hv⟩ := contract₁ 0 expand _ closed
    have cyc : boundary2 (w - (push₂ shift v - v)) = 0 := by
      rw [map_sub,map_sub,natural₂,hv,ha,sub_self]
    obtain ⟨z,hz⟩ := contract₂ 0 expand _ cyc
    refine ⟨push₃ Circle.exp z,?_⟩
    rw [natural₃,hz,map_sub,hw,map_sub]
    have q : (push₂ Circle.exp).comp (push₂ shift) = push₂ Circle.exp := by
      apply lift_ext
      intro e
      change of (Circle.exp.comp (shift.comp e)) = of (Circle.exp.comp e)
      congr 1
      ext1 u
      exact Circle.exp_add_two_pi (e u)
    rw [← AddMonoidHom.comp_apply,q,sub_self,sub_zero]

theorem transfer : Transfer_Stmt := by
  intro X _ i r h e t ht
  exact retract integral i r h e t ht

end
end Frontier.RudolphCircle
