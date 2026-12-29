module

public import Frontier.RudolphReturn7B.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7B
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Complex

theorem discrete_speed : Speed_Stmt := by
  intro X _ f x s cf hs hx
  have cont : ContinuousAt (fun y => s*f y) x := continuousAt_const.mul cf
  obtain ⟨n,hn⟩ := integer.mp hx
  filter_upwards [cont (Ioo_mem_nhds (sub_one_lt (s*f x)) (lt_add_one (s*f x)))] with y hy he
  obtain ⟨m,hm⟩ := integer.mp he
  change s*f x - 1 < s*f y ∧ s*f y < s*f x + 1 at hy
  rw [hn,hm] at hy
  have lt : n - 1 < m ∧ m < n + 1 := by exact_mod_cast hy
  exact mul_left_cancel₀ hs (hm.trans (by rw [hn,show m = n by omega]))

theorem advance_one {X : Type} [TopologicalSpace X] {A : Book X} {t : ℝ} {x : X}
    (h : Fix A t x) : cis t = 1 := by
  apply mul_right_cancel (b := A.phase x)
  rw [← A.advance,show A.flow.go (t,x) = x from h,one_mul]

variable {p q : ℕ} {b : ℝ} {A : Book ↥(shell p q)}

private theorem roll_iff (hp : 0 < p) (cop : p.Coprime q) (a : Pattern p q b A)
    (x : ↥(shell p q)) (hx : ‖value p q x.val‖ ≤ 1/2) (t : ℝ) :
    Fix A t x ↔ cis (t * speed p q b (value p q x.val)) = 1 ∧ cis t = 1 := by
  obtain ⟨z,hz⟩ := onto hp cop (x := x.val) hx
  let u : Point := (z,value p q x.val)
  have hu : u ∈ annulus := ⟨hx,x.property.2⟩
  have eq : x.val = normal p q u := hz.symm
  have r := a.collar x u hu eq t
  constructor
  · intro h
    have mv : roll (speed p q b u.2) t u ∈ solid (1/2) := by
      change ‖(roll _ _ _).2‖ ≤ 1/2
      rw [roll_norm]
      exact hx
    have same := RudolphPatternChart.injective hp cop mv hu.1
      (r.symm.trans ((congrArg Subtype.val (show A.flow.go (t,x) = x from h)).trans eq))
    refine ⟨?_,advance_one h⟩
    exact mul_right_cancel ((congrArg Prod.fst same).trans (one_mul u.1).symm)
  rintro ⟨l,k⟩
  apply Subtype.ext
  have key : cis (t * speed p q b u.2) = 1 := l
  rw [r,roll,key,k,Circle.coe_one,one_mul,one_mul]
  exact hz

private theorem band (hp : 0 < p) (cop : p.Coprime q) (a : Pattern p q b A) :
    Through A {x | ¬ Core x} {x | ‖value p q x.val‖ ≤ 1/2} := by
  intro s t hs x xs xt
  left
  have c : Continuous (fun y : ↥(shell p q) => ‖value p q y.val‖) :=
    ((cont_value p q).comp continuous_subtype_val).norm
  by_cases hx : ‖value p q x.val‖ ≤ 1/2
  · let f := fun y : ↥(shell p q) => speed p q b (value p q y.val)
    have cf : Continuous f := by
      have cc : Continuous (fun y : ↥(shell p q) => value p q y.val) :=
        (cont_value p q).comp continuous_subtype_val
      unfold f speed
      fun_prop
    have z := discrete_speed (cf.continuousAt (x := x)) hs ((roll_iff hp cop a x hx s).mp xs).1
    filter_upwards [z] with y eq hy ys
    have ef := eq ((roll_iff hp cop a y hy s).mp ys).1
    apply (roll_iff hp cop a y hy t).mpr
    change cis (t * f y) = 1 ∧ cis t = 1
    rw [ef]
    exact (roll_iff hp cop a x hx t).mp xt
  filter_upwards [c.continuousAt (x := x) (lt_mem_nhds (not_le.mp hx))] with y hy mem
  exact ((not_le.mpr hy) mem).elim

private theorem axis_val {x : ↥(shell p q)} (h : x.val.2 = 0) (hp : 0 < p) :
    value p q x.val = -(x.val.1:ℂ)^q := by
  rw [value,h,zero_pow hp.ne',zero_sub,show cutoff 0 = 1 by norm_num [cutoff],ofReal_one,one_mul]

private theorem center (hq : 0 < q) (a : Pattern p q b A) :
    Through A {x | ¬ Core x} {x | 1/2 ≤ ‖value p q x.val‖} := by
  intro s t _ x _ xt
  have c : Continuous (fun y : ↥(shell p q) => ‖value p q y.val‖) :=
    ((cont_value p q).comp continuous_subtype_val).norm
  by_cases hx : 1/2 ≤ ‖value p q x.val‖
  · have rot (y : ↥(shell p q)) (hy : 1/2 ≤ ‖value p q y.val‖) (yt : Fix A t y) :
        spin p q t y.val = y.val :=
      (a.rigid y hy t).symm.trans (congrArg Subtype.val (show A.flow.go (t,y) = y from yt))
    have one : cis (t/q) = 1 :=
      mul_right_cancel ((congrArg Prod.fst (rot x hx xt)).trans (one_mul x.val.1).symm)
    by_cases na : (cis (t/p) : ℂ) = 1
    · left
      filter_upwards with y hy _
      apply Subtype.ext
      rw [a.rigid y hy,spin,one,na,one_mul,one_mul]
    have hp : 0 < p := Nat.pos_of_ne_zero fun h => by
      rw [h,Nat.cast_zero,div_zero,cis_zero,Circle.coe_one] at na
      exact na rfl
    have zero (y : ↥(shell p q)) (hy : 1/2 ≤ ‖value p q y.val‖) (yt : Fix A t y) :
        y.val.2 = 0 := by
      by_contra n
      exact na (mul_right_cancel₀ n ((congrArg Prod.snd (rot y hy yt)).trans (one_mul _).symm))
    have zx := zero x hx xt
    have arg (y : ↥(shell p q)) (hy : y.val.2 = 0) :
        (A.phase y : ℂ) = -(y.val.1:ℂ)^q ∧ ‖value p q y.val‖ = 1 := by
      rw [a.phase,axis_val hy hp,direction_val (neg_ne_zero.mpr (pow_ne_zero _ (Circle.coe_ne_zero _)))]
      simp
    right
    have len := (arg x zx).2
    refine ⟨fun k => k ⟨by rw [zx,norm_zero];norm_num,by rw [len];norm_num⟩,?_⟩
    let u : C(↥(shell p q),Circle) := ⟨fun y => y.val.1,by fun_prop⟩
    have near : 1/2 < ‖value p q x.val‖ := by rw [len];norm_num
    filter_upwards [c.continuousAt (x := x) (lt_mem_nhds near),rootNear u hq x] with y hy ey phase yt
    have zy := zero y (le_of_lt hy) yt
    refine Subtype.ext (Prod.ext (ey ?_) (zy.trans zx.symm))
    apply Circle.ext
    rw [Circle.coe_pow,Circle.coe_pow]
    exact neg_injective ((arg y zy).1.symm.trans ((congrArg (fun z : Circle => (z:ℂ)) phase).trans (arg x zx).1))
  left
  filter_upwards [c.continuousAt (x := x) (gt_mem_nhds (not_le.mp hx))] with y hy mem
  exact ((not_le.mpr hy) mem).elim

theorem axis : Axis_Stmt := by
  intro p q b A hp hq cop a
  exact combine (center hq a) (band hp cop a) fun x => le_total (1/2) ‖value p q x.val‖

theorem basis : Basis_Stmt := by
  intro b D phase go s t _ x _ xt
  have eq := advance_one xt
  by_cases one : (cis (t*b):ℂ) = 1
  · left
    filter_upwards with y _
    apply Subtype.ext
    rw [go,RudolphBookBasis.rotate,one,eq,Circle.coe_one,one_mul,one_mul]
  have unit (y : ↥(outside initial (1/4))) (fix : Fix D t y) :
      y.val.1 = 0 ∧ ‖y.val.2‖ = 1 ∧ (D.phase y : ℂ) = y.val.2 := by
    have z : y.val.1 = 0 := by
      by_contra nz
      have rot : RudolphBookBasis.rotate b t y.val = y.val :=
        (go _ _).symm.trans (congrArg Subtype.val (show D.flow.go (t,y) = y from fix))
      exact one (mul_right_cancel₀ nz ((congrArg Prod.fst rot).trans (one_mul _).symm))
    have len : normSq y.val.1 + normSq y.val.2 = 1 := y.property.1
    rw [z,map_zero,zero_add,normSq_eq_norm_sq] at len
    have e : ‖y.val.2‖ = 1 := by nlinarith [norm_nonneg y.val.2]
    have nz : y.val.2 ≠ 0 := norm_pos_iff.mp (by rw [e]; norm_num)
    exact ⟨z,e,by rw [phase,direction_val nz,e,ofReal_one,div_one]⟩
  obtain ⟨zx,len,ux⟩ := unit x xt
  right
  constructor
  · rintro ⟨v,hv,ev⟩
    rw [← ev] at len
    change ‖v.2‖ = 1 at len
    exact (not_le.mpr (show 1/4 < ‖v.2‖ by rw [len];norm_num)) hv
  filter_upwards with y he fix
  obtain ⟨zy,_,uy⟩ := unit y fix
  exact Subtype.ext (Prod.ext (zy.trans zx.symm) (uy.symm.trans ((congrArg (fun z : Circle => (z:ℂ)) he).trans ux)))

end Frontier.RudolphReturn7B
end
