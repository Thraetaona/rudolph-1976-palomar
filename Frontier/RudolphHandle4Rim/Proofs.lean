module

public import Frontier.RudolphHandle4Rim.Statements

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

namespace Frontier.RudolphHandle4Rim

open Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphTrace Frontier.RudolphSmoothProfile
  Frontier.RudolphCircle FreeAddCommGroup
variable {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X} {n p q : ℕ}

theorem chain : Chain_Stmt := by
  rintro Y _ r u ⟨H⟩ ⟨w,hw⟩ c hc
  obtain ⟨m,y,hy⟩ := (RudolphCircle.integral.one c hc).exists
  refine ⟨push₂ r y + m • w - prism₁ H c,?_⟩
  rw [map_sub,map_add,natural₂,hy,map_sub,map_zsmul,map_zsmul,hw,prismLaw₁,hc,map_zero]
  abel

def leg (p q : ℕ) (a : Circle) (j : ℕ) : Edge Circle :=
  ⟨fun s => cis (((p:ℝ)*j)/q) * (arc p q a s).1,by
    change Continuous (fun s : I => cis (((p:ℝ)*j)/q) * (cis ((p:ℝ)*s/q)*a))
    fun_prop⟩

theorem legZero (p : ℕ) (hq : 0 < q) (a : Circle) :
    boundary1 (∑ j ∈ Finset.range q, of (leg p q a j)) = 0 := by
  let v (j : ℕ) := of (cis (((p:ℝ)*j)/q)*a)
  have eq (j : ℕ) : boundary1 (of (leg p q a j)) = v (j+1) - v j := by
    simp only [boundary1,lift_apply_of,leg,ContinuousMap.coe_mk,arc,v,Nat.cast_succ,
      show ((0:I):ℝ) = 0 from rfl,show ((1:I):ℝ) = 1 from rfl,mul_zero,zero_div,add_zero,
      mul_one,← mul_assoc,← cis_add,mul_add,add_div]
  rw [map_sum]
  simp only [eq]
  rw [Finset.sum_range_sub v]
  simp only [v,mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0),cis_nat,Nat.cast_zero,
    mul_zero,zero_div,cis_zero,sub_self]

theorem sectionLeg (hp : 0 < p) (hq : 0 < q) (a : Circle)
    (aq : (a:ℂ)^q = -1) (j : ℕ) (s : I) :
    rootSection p q (leg p q a j s) = spin p q ((p*j:ℕ):ℝ) (arc p q a s) := by
  have eq : (leg p q a j s : ℂ)^q = -(cis ((p:ℝ)*s):ℂ) := by
    simp only [leg,ContinuousMap.coe_mk,arc,Circle.coe_mul,mul_pow,← Circle.coe_pow,
      turn_div _ hq,aq,show (p:ℝ)*j = ((p*j:ℕ):ℝ) by simp,cis_nat,Circle.coe_one]
    ring
  apply Prod.ext
  · simp [rootSection,leg,spin]
  simp only [rootSection,spin,eq,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),
    cis_nat,Circle.coe_one,one_mul,sub_eq_add_neg,arc]

theorem move (pp : 2 ≤ p) (hq : 0 < q)
    {b : ℝ} {C : Book ↥(shell p q)} (pat : Pattern p q b C)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (hj : ∀ y, (J y).val.val = Z.proj y.val)
    (e : C(↥(shell p q),↥A)) (inj : Function.Injective e)
    (c : Circle) (phase : ∀ y, D.phase (e y) = c * C.phase y ^ n)
    (v : ℝ) (vv : cis v ^ n = c⁻¹) :
    ∃ F : C(I × Circle,Slice Z A h),
      (∀ a, ∃ y, y.val = spin p q v (rootSection p q a) ∧ Z.proj (F (0,a)).val = (e y).val) ∧
      (∀ a, ∃ y, y.val = spin p q v (a,4) ∧ Z.proj (F (1,a)).val = (e y).val) ∧
      Function.Injective (fun a => F (1,a)) := by
  have hp : 0 < p := by omega
  obtain ⟨L,left,right,ok⟩ := slide pp hq
  let u := fun s => spin p q v (L s).val
  have mem (s) : u s ∈ shell p q := by
    refine ⟨?_,?_⟩
    · change ‖(spin p q v (L s).val).2‖ ≤ 4
      rw [spin_norm]
      exact (L s).property.1
    change 1/4 ≤ ‖value p q (spin p q v (L s).val)‖
    rw [spin_value hp hq,norm_mul,Circle.norm_coe,one_mul]
    exact (L s).property.2
  let z (s) : ↥(shell p q) := ⟨u s,mem s⟩
  have cz : Continuous z := by
    have cl := L.continuous.subtype_val
    exact ((continuous_const.mul cl.fst).prodMk (continuous_const.mul cl.snd)).subtype_mk _
  have pg (s) : e (z s) ∈ page D.phase := by
    change D.phase (e (z s)) = 1
    have nz := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (ok s).2)
    rw [phase,pat.phase,show (z s).val = spin p q v (L s).val from rfl,spin_value hp hq,
      direction_mul _ nz,(ok s).1,mul_one,vv,mul_inv_cancel]
  let F : C(I × Circle,Slice Z A h) := ⟨fun s => J.symm ⟨e (z s),pg s⟩,
    J.symm.continuous.comp ((e.continuous.comp cz).subtype_mk _)⟩
  have above (t) : Z.proj (F t).val = (e (z t)).val := by
    rw [← hj]
    exact congrArg (fun y : ↥(page D.phase) => y.val.val) (J.apply_symm_apply _)
  refine ⟨F,fun a => ⟨z (0,a),congrArg (spin p q v) (left a),above _⟩,
    fun a => ⟨z (1,a),congrArg (spin p q v) (right a),above _⟩,?_⟩
  intro a b eq
  have h1 : (z (1,a)).val = (z (1,b)).val := congrArg Subtype.val (inj (Subtype.ext
    ((above _).symm.trans ((congrArg (fun y : Slice Z A h => Z.proj y.val) eq).trans (above _)))))
  change spin p q v (L (1,a)).val = spin p q v (L (1,b)).val at h1
  rw [right,right] at h1
  exact mul_left_cancel (congrArg Prod.fst h1)

theorem slide_strip {Y : Type} [TopologicalSpace Y] {f : C(Y,Y)}
    (B : Bridge f n p q) (hq : 0 < q) (a : Circle) (F : C(I × Circle,Y))
    (u : C(Circle,Y)) (right : ∀ x, F (1,x) = u x)
    (left : ∀ j t, F (0,leg p q a j t) = f^[n*(p*j)] (B.edge t))
    (h : Null u) : ∃ w, boundary2 w = strip B := by
  let g : C(Circle,Y) := ⟨fun x => F (0,x),by fun_prop⟩
  have H : g.Homotopic u := ⟨⟨F,fun _ => rfl,right⟩⟩
  obtain ⟨w,hw⟩ := chain u g H h _ (legZero p hq a)
  refine ⟨w,hw.trans ?_⟩
  rw [map_sum,strip]
  refine Finset.sum_congr rfl ?_
  intro j _
  change of (g.comp (leg p q a j)) = _
  exact congrArg of (ContinuousMap.ext fun t => (left j t).trans (atTime _ _ _ _).symm)

set_option maxHeartbeats 1050000 in
theorem supply (hn : 0 < n) (pp : 2 ≤ p) (hq : 0 < q)
    {b : ℝ} {C : Book ↥(shell p q)} (pat : Pattern p q b C) (inc : Includes C D n)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (hj : ∀ y, (J y).val.val = Z.proj y.val)
    (R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x) :
    ∃ (B : Bridge (forward R) n p q) (r : C(Circle,Slice Z A h)),
      Located (D := D) B ∧ Companion (D := D) B r ∧
      Function.Injective r ∧ (Null r → ∃ w, boundary2 w = strip B) := by
  have hp : 0 < p := by omega
  obtain ⟨e,inj,c,phase,go⟩ := inc
  obtain ⟨a,cont,ok,start,last⟩ := buildArc hp hq
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective c⁻¹
  let v := θ/(2*Real.pi)/n
  have vv : cis v ^ n = c⁻¹ := by
    unfold v
    rw [turn_div _ hn]
    change Circle.exp (θ/(2*Real.pi)*(2*Real.pi)) = _
    rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
    exact hθ
  let u : I → Point := fun t => spin p q v (arc p q a t)
  have eq (t) : value p q (u t) = (cis v:ℂ) := by
    unfold u
    rw [spin_value hp hq,(ok _).2,mul_one]
  have norm (t) : ‖value p q (u t)‖ = 1 := by rw [eq,Circle.norm_coe]
  have mem (t) : u t ∈ shell p q := by
    refine ⟨?_,show 1/4 ≤ ‖value p q (u t)‖ by rw [norm]; norm_num⟩
    change ‖(spin p q v (arc p q a t)).2‖ ≤ 4
    rw [spin_norm]
    exact (ok t).1.1
  let z : I → ↥(shell p q) := fun t => ⟨u t,mem t⟩
  have cz : Continuous z := by
    unfold z
    apply Continuous.subtype_mk
    unfold u spin
    exact (continuous_const.mul cont.fst).prodMk (continuous_const.mul cont.snd)
  have pg (t) : e (z t) ∈ page D.phase := by
    change D.phase (e (z t)) = 1
    rw [phase,pat.phase,show (z t).val = u t from rfl,eq,
      show direction (cis v:ℂ) = cis v from Circle.ext (by
        rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,Complex.ofReal_one,div_one]),vv,mul_inv_cancel]
  let w : Edge (Slice Z A h) := ⟨fun t => J.symm ⟨e (z t),pg t⟩,
    J.symm.continuous.comp ((e.continuous.comp cz).subtype_mk _)⟩
  have above (t) : Z.proj (w t).val = (e (z t)).val := by
    rw [← hj]
    exact congrArg (fun y : ↥(page D.phase) => y.val.val) (J.apply_symm_apply _)
  have push (k : ℕ) (t t' : I) (he : spin p q k (u t) = u t') :
      (forward R)^[n*k] (w t) = w t' := by
    rw [iter R]
    apply J.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [hj,hj,R.above,above t']
    have defn : (⟨Z.proj (w t).val,(w t).property.1⟩ : ↥A) = e (z t) := Subtype.ext (above t)
    rw [defn,AddMonoidHom.id_apply,Int.cast_natCast, Nat.cast_mul,go,
      mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    have hk : C.flow.go (k,z t) = z t' := by
      apply Subtype.ext
      rw [pat.rigid _ (show 1/2 ≤ ‖value p q (u t)‖ by rw [norm]; norm_num)]
      exact he
    rw [hk]
  obtain ⟨H,left,right,hinj⟩ := move pp hq pat J hj e inj c phase v vv
  let r : C(Circle,Slice Z A h) := ⟨fun s => H (1,s),by fun_prop⟩
  have aq : (a:ℂ)^q = -1 := by
    have h0 := (ok 0).2
    rw [start,value,cutoff_one (by norm_num),Complex.ofReal_one,one_mul,zero_pow hp.ne',zero_sub] at h0
    exact neg_eq_iff_eq_neg.mp h0
  have moved (j : ℕ) (t : I) :
      H (0,leg p q a j t) = (forward R)^[n*(p*j)] (w t) := by
    obtain ⟨y,hy,eqy⟩ := left (leg p q a j t)
    rw [sectionLeg hp hq a aq, RudolphHandle4Bridge.commute] at hy
    rw [iter R]
    apply J.injective
    apply Subtype.ext
    apply Subtype.ext
    rw [hj,hj,R.above,eqy]
    have defn : (⟨Z.proj (w t).val,(w t).property.1⟩ : ↥A) = e (z t) := Subtype.ext (above t)
    rw [defn,AddMonoidHom.id_apply,Int.cast_natCast, Nat.cast_mul, go,
      mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
    have hk : C.flow.go (((p*j:ℕ):ℝ),z t) = y := by
      apply Subtype.ext
      rw [pat.rigid _ (show 1/2 ≤ ‖value p q (u t)‖ by rw [norm]; norm_num)]
      exact hy.symm
    rw [hk]
  refine ⟨⟨w,(push p 0 1 ?_).symm,push q 0 0 ?_,fun s => push (p*q) s s ?_⟩,
    r,⟨a,b,v,C,e,pat,inj,go,fun s => ⟨z s,rfl,above s⟩⟩,
    ⟨a,b,v,C,e,pat,inj,go,(fun s => ⟨z s,rfl,above s⟩),right⟩,hinj,
    slide_strip _ hq a H r (fun _ => rfl) moved⟩
  · unfold u
    rw [RudolphHandle4Bridge.commute,start,last]
  · unfold u
    rw [RudolphHandle4Bridge.commute,start]
    have h1 : cis 1 = 1 := by simpa using cis_nat 1
    simp [spin,div_self (by positivity : (q:ℝ) ≠ 0),h1]
  · simp [spin,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),
      mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0),cis_nat]

theorem actual : Actual_Stmt := by
  intro u m K idx pos G X _ A D H Z h x J hj R
  suffices ∀ i, ∃ (B : Bridge (forward R) (G.D.copies i) (G.D.p i) (G.D.q i))
      (r : C(Circle,Slice Z A h)), Located (D := D) B ∧ Companion (D := D) B r ∧
      Function.Injective r ∧ (Null r → ∃ w, boundary2 w = strip B) by
    choose B r hr using this
    exact ⟨B,r,hr,fun _ use => test (G.label.numeric G.D.block) G.nz use⟩
  intro i
  let j := (G.label.number i).val.1
  let L := G.rep (idx j)
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  have pr : profile G.D (G.D.root i) = spine L.ts := by
    rw [G.label.above,G.label.readback]
  have mem : (G.D.copies i,G.D.p i,G.D.q i) ∈ spine L.ts := by
    rw [← pr]
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,rfl⟩
  obtain ⟨t,ht,e⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  simp only [row,Prod.mk.injEq] at e
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp ht
  obtain ⟨C,pat,inc⟩ := H j xs t ys eq
  have hn := num.level i
  have hp : 0 < G.D.p i := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
  have hq := hp.trans (num.size i).2
  rw [← e.1,← e.2.1,← e.2.2]
  exact supply (e.1.symm ▸ hn) (e.2.1.symm ▸ (num.size i).1) (e.2.2.symm ▸ hq) pat inc J hj R

end Frontier.RudolphHandle4Rim
end
