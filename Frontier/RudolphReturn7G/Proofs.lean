module

public import Frontier.RudolphReturn7G.Statements
import all Mathlib.Data.Set.Defs
import all Mathlib.Order.Filter.Defs

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7G
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphReturn7F
open Complex

theorem ray : Ray_Stmt := by
  intro u v w hu hv hw eq
  have nz (x : ℂ) (h : ‖u - x‖ = 1) : x ≠ 0 := by
    rintro rfl
    rw [sub_zero] at h
    exact hu.ne h
  have rep (x : ℂ) (h : ‖u - x‖ = 1) : ‖x‖ • (direction x : ℂ) = x := by
    rw [Complex.real_smul,direction_val (nz x h),mul_div_cancel₀ _ (ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (nz x h)))]
  have a := rep v hv
  have b := rep w hw
  rw [eq] at a
  have formula (x : ℂ) (h : ‖u - x‖ = 1) (r : ‖x‖ • (direction w : ℂ) = x) :
      ‖u‖^2 - 2 * (‖x‖ * inner ℝ u (direction w : ℂ)) + ‖x‖^2 = 1 := by
    have e := norm_sub_sq_real u (‖x‖ • (direction w : ℂ))
    rw [real_inner_smul_right,norm_smul_of_nonneg (norm_nonneg x),Circle.norm_coe,mul_one,
      r,h,one_pow] at e
    exact e.symm
  have one := formula _ hv a
  have two := formula _ hw b
  have d : (‖v‖ - ‖w‖) * (‖v‖ + ‖w‖ - 2 * inner ℝ u (direction w : ℂ)) = 0 := by
    linarith
  rcases mul_eq_zero.mp d with e|e
  · rw [sub_eq_zero.mp e] at a
    exact a.symm.trans b
  nlinarith [congrArg (fun z : ℝ => ‖v‖ * z) e,norm_nonneg u,mul_nonneg (norm_nonneg v) (norm_nonneg w)]

theorem root_window (x : Circle) {n : ℕ} (hn : 0 < n) :
    ∃ T ∈ 𝓝 x, InjOn (fun z : Circle => z ^ n) T := by
  have h := hasStrictDerivAt_pow n (x : ℂ)
  have nz : (n:ℂ) * (x : ℂ)^(n-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ (Circle.coe_ne_zero _))
  have cf : Continuous (fun y : Circle => (y : ℂ)) := by fun_prop
  have inv := (cf.continuousAt (x := x)).tendsto.eventually (h.eventually_left_inverse nz)
  refine ⟨_,inv,?_⟩
  intro a ha b hb eq
  change a ^ n = b ^ n at eq
  have e : (a : ℂ)^n = (b : ℂ)^n := by rw [← Circle.coe_pow,← Circle.coe_pow,eq]
  apply Circle.ext
  exact ha.symm.trans ((congrArg _ e).trans hb)

variable {p q : ℕ} {b : ℝ} {A : Book ↥(shell p q)}

private theorem spinChart (hp : 0 < p) (hq : 0 < q) (a : Pattern p q b A)
    {x : ↥(shell p q)} (zx : x.val.2 = 0) {t : ℝ} (nt : (cis (t/p) : ℂ) ≠ 1) :
    Zoom A t x := by
  obtain ⟨T,mt,i⟩ := root_window x.val.1 hq
  let U : Set ↥(shell p q) := {y | ‖y.val.2‖ < 1 ∧ y.val.1 ∈ T}
  have h₁ : Continuous (fun y : ↥(shell p q) => y.val.1) := by fun_prop
  have h₂ : Continuous (fun y : ↥(shell p q) => y.val.2) := by fun_prop
  have small : ‖x.val.2‖ < 1 := by rw [zx,norm_zero];norm_num
  have m : U ∈ 𝓝 x := inter_mem ((h₂.norm.continuousAt (x := x)).preimage_mem_nhds (gt_mem_nhds small))
    ((h₁.continuousAt (x := x)).preimage_mem_nhds mt)
  have formula (y : ↥(shell p q)) (h : ‖y.val.2‖ < 1) :
      y.val.2 ^ p - value p q y.val = (y.val.1:ℂ) ^ q := by
    have cutoff₁ : cutoff y.val.2 = 1 := by
      rw [cutoff,min_eq_left (by linarith),max_eq_right (by norm_num)]
    rw [value,cutoff₁,ofReal_one,one_mul,sub_sub_cancel]
  have un (y : ↥(shell p q)) (h : ‖y.val.2‖ < 1) :
      ‖y.val.2 ^ p - value p q y.val‖ = 1 := by rw [formula y h,norm_pow,Circle.norm_coe,one_pow]
  refine ⟨_,cis (t/p),U,h₂.continuousAt,zx,fun e => nt (by rw [e,Circle.coe_one]),m,?_,?_⟩
  · rintro y ⟨⟨hy,my⟩,py⟩ z ⟨⟨hz,mz⟩,pz⟩ e
    change y.val.2 = z.val.2 at e
    have ph : direction (value p q y.val) = direction (value p q z.val) := by
      rw [← a.phase,← a.phase]
      exact Eq.trans py (Eq.symm pz)
    have uz := un z hz
    rw [← e] at uz
    have ev := ray (by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hy hp.ne') (un y hy) uz ph
    refine Subtype.ext (Prod.ext (i my mz ?_) e)
    apply Circle.ext
    dsimp only
    rw [Circle.coe_pow,Circle.coe_pow,← formula y hy,← formula z hz,ev,e]
  have c := ((cont_value p q).comp (continuous_subtype_val (p := fun z => z ∈ shell p q))).norm
  have len := un x small
  rw [zx,zero_pow hp.ne',zero_sub,norm_neg] at len
  have near : 1/2 < ‖value p q x.val‖ := by rw [len];norm_num
  filter_upwards [c.continuousAt (x := x) (lt_mem_nhds near)] with y hy
  rw [a.rigid y (le_of_lt hy)]
  rfl

open Frontier.RudolphReturn7B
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
    Across A {x | ¬ Core x} {x | ‖value p q x.val‖ ≤ 1/2} := by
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
    Across A {x | ¬ Core x} {x | 1/2 ≤ ‖value p q x.val‖} := by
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
    exact spinChart hp hq a zx na
  left
  filter_upwards [c.continuousAt (x := x) (gt_mem_nhds (not_le.mp hx))] with y hy mem
  exact ((not_le.mpr hy) mem).elim

theorem axis : RudolphReturn7G.Axis_Stmt := by
  intro p q b A hp hq cop a
  exact RudolphReturn7F.combine (center hq a) (band hp cop a) fun x => le_total (1/2) ‖value p q x.val‖

theorem basis : RudolphReturn7G.Basis_Stmt := by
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
  let f := fun y : ↥(outside initial (1/4)) => y.val.1
  have cf : Continuous f := by unfold f;fun_prop
  refine ⟨f,cis (t*b),univ,cf.continuousAt,zx,fun e => one (by rw [e,Circle.coe_one]),univ_mem,?_,?_⟩
  · rintro y ⟨_,py⟩ z ⟨_,pz⟩ e
    change y.val.1 = z.val.1 at e
    have sy : normSq y.val.1 + normSq y.val.2 = 1 := y.property.1
    have sz : normSq z.val.1 + normSq z.val.2 = 1 := z.property.1
    rw [e] at sy
    have nn : normSq y.val.2 = normSq z.val.2 := by linarith
    rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at nn
    have ne : ‖y.val.2‖ = ‖z.val.2‖ := by nlinarith [norm_nonneg y.val.2,norm_nonneg z.val.2]
    have nz (u : ↥(outside initial (1/4))) : u.val.2 ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) ((Set.ext_iff.mp (RudolphBookBasis.cover
        (by norm_num : (1:ℝ)/4 < 1)) _).mp u.property).2)
    have ph : D.phase y = D.phase z := Eq.trans py (Eq.symm pz)
    have d := congrArg (fun u : Circle => (u:ℂ)) ph
    change (D.phase y : ℂ) = (D.phase z : ℂ) at d
    rw [phase,phase,direction_val (nz _),direction_val (nz _),ne] at d
    exact Subtype.ext (Prod.ext e ((div_left_inj' (ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr (nz z)))).mp d))
  filter_upwards with y
  unfold f
  rw [go]
  rfl

end Frontier.RudolphReturn7G
end
