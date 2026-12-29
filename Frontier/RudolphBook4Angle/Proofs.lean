module

public import Frontier.RudolphBook4Angle.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Topology
open scoped unitInterval
open Frontier.RudolphSmooth Frontier.RudolphTube Frontier.RudolphDiskExterior
  Frontier.RudolphZeroSurgery Frontier.RudolphCapPage Frontier.RudolphBookSum
  Frontier.RudolphMeridianLog Frontier.RudolphSingular Frontier.RudolphCircle
  Frontier.RudolphBookActual Frontier.RudolphBookGlue Frontier.RudolphBookSatellite
  FreeAddCommGroup

namespace Frontier.RudolphBook4Angle

theorem logarithm : Log_Stmt := by
  rintro f ⟨y,hy⟩
  let _ : LocallyPathConnectedSpace Circle :=
    (Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).locallyPathConnectedSpace
  refine RudolphMeridianLog.logarithm 1 (first f) ?_
  intro c hc
  obtain ⟨m,⟨w,hw⟩,_⟩ := integral.one c hc
  have k : changeArg (push₁ (first f) (of turn.toContinuousMap)) = 0 := by
    have h := cycles y
    rw [hy] at h
    exact h
  have q := cycles (push₂ (first f) w)
  rw [natural₂,hw,map_sub,map_zsmul,map_sub,map_zsmul,k,smul_zero,sub_zero] at q
  exact q

abbrev τ := 2 * Real.pi
theorem pos : 0 < τ := Real.two_pi_pos

theorem onto : Function.Surjective turn := by
  intro z
  obtain ⟨u,rfl⟩ := Circle.exp_surjective z
  let t : I := ⟨Int.fract (u / τ),Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  refine ⟨t,Eq.symm (Circle.exp_eq_exp.mpr ⟨⌊u / τ⌋,?_⟩)⟩
  change u = τ * Int.fract (u/τ) + _ * τ
  rw [mul_comm τ,← add_mul,Int.fract_add_floor,div_mul_cancel₀ _ pos.ne']

theorem close {u v : ℝ} (e : Circle.exp u = Circle.exp v) (a : u < v) : u + τ ≤ v := by
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp e.symm
  have p : (0:ℝ) < n * τ := by change v = u + ↑n*τ at hn; linarith
  have pn : 0 < n := Int.cast_pos.mp (pos_of_mul_pos_left p pos.le)
  have l : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact (add_le_add_right (le_mul_of_one_le_left pos.le l) u).trans_eq hn.symm

theorem ends {s t : I} (lt : s < t) (e : turn s = turn t) : s = 0 ∧ t = 1 := by
  have b := close e (mul_lt_mul_of_pos_left (show (s : ℝ) < t from lt) pos)
  change τ * (s:ℝ) + τ ≤ τ * (t:ℝ) at b
  have q := (mul_le_mul_iff_right₀ pos).mp
    (show τ * ((s:ℝ)+1) ≤ τ * (t:ℝ) by rw [mul_add,mul_one]; exact b)
  constructor
  · exact Subtype.ext (show (s:ℝ) = 0 by linarith [s.property.1,t.property.2])
  · exact Subtype.ext (show (t:ℝ) = 1 by linarith [s.property.1,t.property.2])

theorem distinct (v : C(I,ℝ)) (inj : ∀ s t, Circle.exp (v s) = Circle.exp (v t) →
    turn s = turn t) : v 0 ≠ v 1 := by
  intro eq
  let a : I := ⟨1/3,by constructor <;> norm_num⟩
  let b : I := ⟨2/3,by constructor <;> norm_num⟩
  have p : 0 < a := by change (0:ℝ) < 1/3; norm_num
  have q : a < b := by change (1:ℝ)/3 < 2/3; norm_num
  have r : b < 1 := by change (2:ℝ)/3 < 1; norm_num
  have one {s t : I} (l : s < t) (e : v t = v s) : s = 0 ∧ t = 1 :=
    ends l (inj _ _ (congrArg Circle.exp e.symm))
  rcases le_total (v 0) (v a) with h|h <;> rcases le_total (v a) (v b) with k|k
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' r.le v.continuous.continuousOn
      (show v a ∈ Icc (v 1) (v b) from ⟨eq ▸ h,k⟩)
    exact p.ne' (one (q.trans_le ht.1) he).1
  · by_cases j : v 0 ≤ v b
    · obtain ⟨t,ht,he⟩ := intermediate_value_Icc p.le v.continuous.continuousOn
        (show v b ∈ Icc (v 0) (v a) from ⟨j,k⟩)
      exact r.ne (one (ht.2.trans_lt q) he.symm).2
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' q.le v.continuous.continuousOn
      (show v 0 ∈ Icc (v b) (v a) from ⟨le_of_not_ge j,h⟩)
    exact (ht.2.trans_lt r).ne (one (p.trans_le ht.1) he).2
  · by_cases j : v b ≤ v 0
    · obtain ⟨t,ht,he⟩ := intermediate_value_Icc' p.le v.continuous.continuousOn
        (show v b ∈ Icc (v a) (v 0) from ⟨k,j⟩)
      exact r.ne (one (ht.2.trans_lt q) he.symm).2
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc q.le v.continuous.continuousOn
      (show v 0 ∈ Icc (v a) (v b) from ⟨h,le_of_not_ge j⟩)
    exact (ht.2.trans_lt r).ne (one (p.trans_le ht.1) he).2
  · obtain ⟨t,ht,he⟩ := intermediate_value_Icc r.le v.continuous.continuousOn
      (show v a ∈ Icc (v b) (v 1) from ⟨k,eq ▸ h⟩)
    exact p.ne' (one (q.trans_le ht.1) he).1

theorem up (v : C(I,ℝ)) (base : v 0 < v 1)
    (inj : ∀ s t, Circle.exp (v s) = Circle.exp (v t) → turn s = turn t)
    (per : Circle.exp (v 0) = Circle.exp (v 1)) :
    StrictMono v ∧ v 1 = v 0 + τ := by
  have b := close per base
  obtain ⟨t,he⟩ := intermediate_value_univ 0 1 v.continuous
    (show v 0 + τ ∈ Icc (v 0) (v 1) from ⟨le_add_of_nonneg_right pos.le,b⟩)
  have t0 : 0 < t := lt_of_le_of_ne t.property.1 (fun eq => by
    rw [← eq] at he; exact (lt_add_of_pos_right _ pos).ne he)
  have t1 := (ends t0 (inj _ _ (by rw [he]; exact (Circle.exp_add_two_pi _).symm))).2
  rw [t1] at he
  refine ⟨?_,he⟩
  have hi : Function.Injective v := by
    intro s t h
    rcases lt_trichotomy s t with l|l|l
    · obtain ⟨rfl,rfl⟩ := ends l (inj _ _ (congrArg Circle.exp h))
      exact (base.ne h).elim
    · exact l
    obtain ⟨rfl,rfl⟩ := ends l (inj _ _ (congrArg Circle.exp h.symm))
    exact (base.ne' h).elim
  exact fun s t l => ContinuousOn.strictMonoOn_of_injOn_Icc (show (0:I) ≤ 1 from zero_le_one)
    base.le v.continuous.continuousOn hi.injOn s.property t.property l

theorem positive (f : C(Torus,Circle)) (h : Fiberwise f) (u : Untwisted f) :
    ∃ (s : Bool) (v : C(I × Circle,ℝ)),
      (∀ t z, Circle.exp (v (t,z)) = orient s (f (z,turn t))) ∧
      ∀ z, StrictMono (fun t => v (t,z)) ∧ v (1,z) = v (0,z) + τ := by
  obtain ⟨g,hg⟩ := logarithm f u
  let H : Motion := ⟨fun p => f (p.2.1,turn p.1),by fun_prop⟩
  let K : C(I × Circle,Circle) := ⟨fun p => H (p.1,p.2,1),by fun_prop⟩
  have zero : ∀ z, K (0,z) = Circle.exp (g z) := by
    intro z
    change f (z,turn 0) = _
    rw [turn.source,hg]
  let V := Circle.isCoveringMap_exp.liftHomotopy K g zero
  have hv (t z) : Circle.exp (V (t,z)) = f (z,turn t) :=
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts K g zero) (t,z)
  have hi (z s t) : Circle.exp (V (s,z)) = Circle.exp (V (t,z)) → turn s = turn t := by
    rw [hv,hv]
    exact fun e => h z e
  have same (z) : V (1,z) - V (0,z) = V (1,1) - V (0,1) := by
    apply Circle.isCoveringMap_exp.const_of_comp
      (show Continuous (fun a => V (1,a) - V (0,a)) by fun_prop) _ z 1
    intro a b
    simp only [Circle.exp_sub,hv,turn.source,turn.target,div_self']
  have ne := distinct ⟨fun t => V (t,1),by fun_prop⟩ (hi 1)
  obtain ⟨s,v,k,positive⟩ :
      ∃ (s : Bool) (v : C(I × Circle,ℝ)),
        (∀ t z, Circle.exp (v (t,z)) = orient s (f (z,turn t))) ∧
        ∀ z, v (0,z) < v (1,z) := by
    change V (0,1) ≠ V (1,1) at ne
    rcases lt_or_gt_of_ne ne with l|l
    · exact ⟨false,V,hv,fun z => by linarith [same z]⟩
    refine ⟨true,⟨fun p => -V p,by fun_prop⟩,?_,fun z => ?_⟩
    · intro t z
      exact (Circle.exp_neg _).trans (congrArg Inv.inv (hv t z))
    · change -V (0,z) < -V (1,z)
      linarith [same z]
  refine ⟨s,v,k,fun z => up ⟨fun t => v (t,z),by fun_prop⟩ (positive z) ?_ ?_⟩
  · intro x y e
    change Circle.exp (v (x,z)) = Circle.exp (v (y,z)) at e
    rw [k,k] at e
    exact h z ((Function.LeftInverse.injective (f := orient s) (g := orient s)
      (twice s)) e)
  · change Circle.exp (v (0,z)) = Circle.exp (v (1,z))
    rw [k,k,turn.source,turn.target]

theorem turn_bijective (v : C(I,ℝ)) (mono : StrictMono v) (shift : v 1 = v 0 + τ)
    (f : Circle → Circle) (h : ∀ t, f (turn t) = Circle.exp (v t)) : Function.Bijective f := by
  constructor
  · have edge {x y : I} (l : x < y) (eq : Circle.exp (v x) = Circle.exp (v y)) :
        turn x = turn y := by
      have lo := close eq (mono l)
      have a := mono.monotone (show 0 ≤ x from x.property.1)
      have b := mono.monotone (show y ≤ 1 from y.property.2)
      obtain rfl : x = 0 := mono.injective (by linarith)
      obtain rfl : y = 1 := mono.injective (by linarith)
      rw [turn.source,turn.target]
    intro x y
    obtain ⟨x,rfl⟩ := onto x
    obtain ⟨y,rfl⟩ := onto y
    rw [h,h]
    intro e
    rcases lt_trichotomy x y with l|l|l
    · exact edge l e
    · exact congrArg turn l
    · exact (edge l e.symm).symm
  intro z
  obtain ⟨x,hx⟩ := onto (z / Circle.exp (v 0))
  have mem : v 0 + τ * (x:ℝ) ∈ Icc (v 0) (v 1) := by
    rw [shift]
    exact ⟨le_add_of_nonneg_right (mul_nonneg pos.le x.property.1),
      add_le_add_right (mul_le_of_le_one_right pos.le x.property.2) _⟩
  obtain ⟨y,hy⟩ := intermediate_value_univ 0 1 v.continuous mem
  refine ⟨turn y,?_⟩
  rw [h,hy,Circle.exp_add,show Circle.exp (τ * (x:ℝ)) = turn x from rfl,hx,
    mul_div_cancel _ _]

theorem angle : Angle_Stmt := by
  intro f hf h
  obtain ⟨s,v,ev,mv⟩ := positive f hf h
  let b (t : I) (z : Circle) : C(I,ℝ) := ⟨fun u =>
    (1-(t:ℝ))*(τ*(u:ℝ)) + (t:ℝ)*v (u,z),by fun_prop⟩
  have mono (t z) : StrictMono (b t z) := by
    intro u w l
    change (1-(t:ℝ))*(τ*(u:ℝ)) + (t:ℝ)*v (u,z) <
      (1-(t:ℝ))*(τ*(w:ℝ)) + (t:ℝ)*v (w,z)
    have a := mul_lt_mul_of_pos_left (show (u:ℝ) < w from l) pos
    have d := (mv z).1 l
    rcases t.property.2.eq_or_lt with e|e
    · simpa [e] using d
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left a (sub_pos.mpr e))
      (mul_le_mul_of_nonneg_left d.le t.property.1)
  have shift (t z) : b t z 1 = b t z 0 + τ := by
    simp only [b,ContinuousMap.coe_mk,show ((0:I):ℝ) = 0 from rfl,
      show ((1:I):ℝ) = 1 from rfl,(mv z).2]
    ring
  let J : C(I × Circle × I,I × Torus) :=
    ⟨fun p => (p.1,p.2.1,turn p.2.2),by fun_prop⟩
  have q : IsQuotientMap J := J.continuous.isClosedMap.isQuotientMap J.continuous (by
    rintro ⟨t,z,w⟩
    obtain ⟨u,rfl⟩ := onto w
    exact ⟨(t,z,u),rfl⟩)
  let B : C(I × Circle × I,Circle) :=
    ⟨fun p => Circle.exp (b p.1 p.2.1 p.2.2),by simp only [b,ContinuousMap.coe_mk]; fun_prop⟩
  have ok : Function.FactorsThrough B J := by
    rintro ⟨t,z,x⟩ ⟨u,v,y⟩ he
    change (t,z,turn x) = (u,v,turn y) at he
    obtain ⟨rfl,rfl,eq⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    have pair {x y : I} (l : x < y) (e : turn x = turn y) :
        B (t,z,x) = B (t,z,y) := by
      obtain ⟨rfl,rfl⟩ := ends l e
      change Circle.exp (b t z 0) = Circle.exp (b t z 1)
      rw [shift,Circle.exp_add_two_pi]
    rcases lt_trichotomy x y with l|l|l
    · exact pair l eq
    · rw [l]
    · exact (pair l eq.symm).symm
  let D := q.lift B ok
  have exp (t z u) : D (t,z,turn u) = Circle.exp (b t z u) :=
    DFunLike.congr_fun (q.lift_comp B ok) (t,z,u)
  refine ⟨s,⟨fun p => orient s (D p),by cases s <;> simp only [orient,ite_true,Bool.false_eq_true,
    ite_false] <;> fun_prop⟩,?_,?_,?_⟩
  · intro z w
    obtain ⟨u,rfl⟩ := onto w
    exact congrArg (orient s) ((exp 0 z u).trans
      (by simp only [b,ContinuousMap.coe_mk,show ((0:I):ℝ) = 0 from rfl,sub_zero,one_mul,
        zero_mul,add_zero]; rfl))
  · intro z w
    obtain ⟨u,rfl⟩ := onto w
    change orient s (D (1,z,turn u)) = _
    rw [exp]
    have last : b 1 z u = v (u,z) := by simp [b]
    rw [last,ev,twice]
  intro t z
  exact (show Function.Involutive (orient s) from twice s).bijective.comp
    (turn_bijective _ (mono t z) (shift t z) (fun w => D (t,z,w)) (exp t z))

end Frontier.RudolphBook4Angle
end
