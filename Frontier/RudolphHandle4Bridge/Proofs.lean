module

public import Frontier.RudolphHandle4Bridge.Statements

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

namespace Frontier.RudolphHandle4Bridge

open Complex Frontier.RudolphTrace Frontier.RudolphSmoothProfile
variable {n p q : ℕ}

theorem cis_nat (k : ℕ) : cis (k:ℝ) = 1 := by exact_mod_cast cis_int (k:ℤ)

theorem buildArc : Arc_Stmt := by
  intro p q hp hq
  let a := cis ((1/2)/q)
  have aq : (a:ℂ)^q = -1 := by
    unfold a
    rw [← Circle.coe_pow, turn_div _ hq]
    change (Circle.exp ((1/2)*(2*Real.pi)):ℂ) = -1
    rw [Circle.coe_exp,show 1/2*(2*Real.pi) = Real.pi by ring,exp_pi_mul_I]
  have re : 0 < ((p:ℂ)⁻¹).re := by
    rw [← ofReal_natCast,← ofReal_inv,ofReal_re]
    positivity
  have nz : (p:ℂ)⁻¹ ≠ 0 := by exact inv_ne_zero (by exact_mod_cast hp.ne')
  refine ⟨a,?_,?_,?_,?_⟩
  · refine Continuous.prodMk (by fun_prop) ?_
    apply continuous_iff_continuousAt.mpr
    intro s
    let z : I → ℂ := fun t => 1-(cis ((p:ℝ)*t) : ℂ)
    have zr : 0 ≤ (z s).re := by
      rw [show z s = _ from rfl, sub_re, one_re]
      exact sub_nonneg.mpr ((re_le_norm _).trans (Circle.norm_coe _).le)
    exact (continuousAt_cpow_const_of_re_pos (.inl zr) re).comp
      (show Continuous z by unfold z; fun_prop).continuousAt
  · intro s
    let w := (arc p q a s).2
    have wp : w^p = 1-(cis ((p:ℝ)*s) : ℂ) := cpow_nat_inv_pow _ hp.ne'
    have wn : ‖w‖ ≤ 2 := by
      have h := norm_sub_le (1:ℂ) (cis ((p:ℝ)*s):ℂ)
      rw [← wp, norm_pow, norm_one,Circle.norm_coe] at h
      by_contra! bad
      linarith [le_self_pow₀ (show 1 ≤ ‖w‖ by linarith) hp.ne']
    have eq : value p q (arc p q a s) = 1 := by
      change w^p - (cutoff w : ℂ) * ((cis ((p:ℝ)*s/q)*a:Circle):ℂ)^q = 1
      rw [wp,cutoff_one wn,ofReal_one,one_mul,Circle.coe_mul,mul_pow,aq,
        ← Circle.coe_pow,turn_div _ hq]
      ring
    exact ⟨⟨show ‖w‖ ≤ 4 by linarith,show 1/4 ≤ ‖value p q (arc p q a s)‖ by rw [eq,norm_one]; norm_num⟩,eq⟩
  · simp [arc,cis_zero,zero_cpow nz]
  · simp [arc,cis_nat,spin,zero_cpow nz]

theorem commute (p q : ℕ) (t u : ℝ) (x : Point) :
    spin p q t (spin p q u x) = spin p q u (spin p q t x) := by
  simp only [spin,mul_left_comm]

variable {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}

theorem iter (R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x)
    (k : ℕ) (y : Slice Z A h) : (forward R)^[k] y = R.act k y := by
  induction k with
  | zero =>
    apply (R.act 0).injective
    rw [Nat.cast_zero,← R.mul,add_zero]
    rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,add_comm,R.mul]
    rfl

set_option maxHeartbeats 750000 in
theorem place (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    {b : ℝ} {C : Book ↥(shell p q)} (pat : Pattern p q b C) (inc : Includes C D n)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (hj : ∀ y, (J y).val.val = Z.proj y.val)
    (R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x) :
    ∃ B : Bridge (forward R) n p q, Located (D := D) B := by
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
        rw [direction_val (Circle.coe_ne_zero _),Circle.norm_coe,ofReal_one,div_one]),vv,mul_inv_cancel]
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
  refine ⟨⟨w,(push p 0 1 ?_).symm,push q 0 0 ?_,fun s => push (p*q) s s ?_⟩,
    a,b,v,C,e,pat,inj,go,fun s => ⟨z s,rfl,above s⟩⟩
  · unfold u
    rw [commute,start,last]
  · unfold u
    rw [commute,start]
    have h1 : cis 1 = 1 := by simpa using cis_nat 1
    simp [spin,div_self (by positivity : (q:ℝ) ≠ 0),h1]
  · simp [spin,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),
      mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0),cis_nat]

theorem actual : Actual_Stmt := by
  intro u m K idx pos G X _ A D H Z h x J hj R i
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
  exact place (e.1.symm ▸ hn) (e.2.1.symm ▸ hp) (e.2.2.symm ▸ hq) pat inc J hj R

end Frontier.RudolphHandle4Bridge
end
