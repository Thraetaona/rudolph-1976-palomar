module

public import Frontier.RudolphHandles5Probe.Statements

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
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Probe

open Complex Frontier.RudolphHandles5Branch
variable {p q : ℕ}

theorem slopes : Slope_Stmt := by
  intro p B
  let f (b : ℕ) : ℤ := (B.val+1:ℤ) * b - p * ↑(min b (B.val+1))
  have diff (b : ℕ) : f b - f (b+1) = slope p B b := by
    by_cases h : b ≤ B.val
    · simp only [f,slope,h,ite_true,min_eq_left (show b ≤ B.val+1 by omega),
        min_eq_left (show b+1 ≤ B.val+1 by omega)]
      push_cast
      ring
    simp only [f,slope,h,ite_false,min_eq_right (show B.val+1 ≤ b by omega),
      min_eq_right (show B.val+1 ≤ b+1 by omega)]
    push_cast
    ring
  have last : f p = f 0 := by
    simp only [f,min_eq_right (show B.val+1 ≤ p by omega),min_eq_left (show 0 ≤ B.val + 1 by omega)]
    push_cast
    ring
  refine ⟨fun b => f b,?_⟩
  intro b b' hb
  change f b.val - f b'.val = _
  rw [← diff,hb]
  by_cases h : b.val+1 < p
  · rw [Nat.mod_eq_of_lt h]
  rw [show b.val+1 = p by omega,Nat.mod_self,last]

theorem interp (_hp : 0 < p) (hq : 0 < q) (cop : p.Coprime q)
    (a : Circle) (aq : (a:ℂ)^q = -1) (C : Fin (q-1)) :
    ∃ H : C(Circle,ℝ), (∀ x : Circle, (x:ℂ)^q = -1 → ∃ m : ℤ, H x = m) ∧
      ∀ c : Fin (q-1), H (vertex p q a (c.val+1)) - H (vertex p q a c) =
        if c = C then 1 else 0 := by
  let small := {c : Fin q | c.val ≤ C.val}
  let big := {c : Fin q | C.val < c.val}
  let v (i : Fin q) := vertex p q a i
  have inj : Function.Injective v := fun _ _ h =>
    (rotors hq cop.symm).1 (mul_right_cancel h)
  have dis : Disjoint (v '' small) (v '' big) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    obtain rfl := inj e
    exact not_lt_of_ge (show j.val ≤ C.val from hi) hj
  obtain ⟨H,hl,hr,_⟩ := exists_continuous_zero_one_of_isClosed
    ((Set.toFinite _).image v).isClosed ((Set.toFinite _).image v).isClosed dis
  have get (i : ℕ) (hi : i < q) : H (vertex p q a i) = if i ≤ C.val then 0 else 1 := by
    split
    · next h => exact hl ⟨⟨i,hi⟩,h,rfl⟩
    · next h => exact hr ⟨⟨i,hi⟩,lt_of_not_ge h,rfl⟩
  refine ⟨H,?_,?_⟩
  · intro x hx
    have eq : (x/a)^q = 1 := by
      apply Circle.ext
      rw [div_pow,Circle.coe_div,Circle.coe_pow,Circle.coe_pow,hx,aq,Circle.coe_one]
      norm_num
    obtain ⟨j,hj⟩ := ((rotors hq cop.symm).2 _).mp eq
    rw [show x = vertex p q a j from (div_eq_iff_eq_mul.mp hj.symm),get _ j.isLt]
    split
    · exact ⟨0,by simp⟩
    exact ⟨1,by simp⟩
  intro c
  rw [get _ (by omega),get _ (by omega)]
  by_cases h : c = C
  · simp [h]
  by_cases u : c.val ≤ C.val
  · rw [ite_eq_left (show c.val+1 ≤ C.val by omega),ite_eq_left u,ite_eq_right h,sub_self]
  rw [ite_eq_right (show ¬ c.val+1 ≤ C.val by omega),ite_eq_right u,ite_eq_right h,sub_self]

theorem trcalc (hp : 0 < p) (hq : 0 < q) (a : Circle) (b c : ℕ) (t : I) :
    (track p q a b c t).1 = leg p q a c t ∧
    sheet p q b (track p q a b c t).2 ∧
    cutoff (track p q a b c t).2 = 1 := by
  let u := 1 - (cis ((p:ℝ)*t):ℂ)
  let v := u^((p:ℂ)⁻¹)
  have vp : v^p = u := cpow_nat_inv_pow _ hp.ne'
  have sm : ‖v‖ ≤ 2 := by
    have k := norm_sub_le (1:ℂ) (cis ((p:ℝ)*t):ℂ)
    change ‖u‖ ≤ _ at k
    rw [← vp,norm_pow,norm_one,Circle.norm_coe] at k
    by_contra! bad
    linarith [le_self_pow₀ (show 1 ≤ ‖v‖ by linarith) hp.ne']
  have eq : (track p q a b c t).2 = (rotor p q b:ℂ)*v := by
    simp only [track,spin,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_left₀ _
      (by positivity : (p:ℝ) ≠ 0),cis_add,cis_nat,mul_one]
    rfl
  refine ⟨?_,?_,cutoff_one (by rw [eq,norm_mul,Circle.norm_coe,one_mul];exact sm)⟩
  · simp only [track,spin,Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_left₀ _
      (by positivity : (q:ℝ) ≠ 0),cis_add,cis_nat,one_mul]
    rfl
  rw [eq,sheet,mul_pow,← Circle.coe_pow,rotorPow hp,Circle.coe_one,one_mul,vp]

theorem next (_hp : 0 < p) (_hq : 0 < q) (a : Circle) (b c : ℕ) (t : I) :
    spin p q q (track p q a b c t) = track p q a (b+1) c t := by
  have eq : q*(b+1)+p*c = q+(q*b+p*c) := by ring
  simp only [track,eq,spin,Nat.cast_add,add_div,cis_add,Circle.coe_mul,mul_assoc]

theorem shift (hp : 0 < p) (hq : 0 < q) (cop : p.Coprime q) :
    ∃ T : C(layer p q,layer p q), (∀ x, ‖value p q x.val.val‖ = 1/4 → T x = x) ∧
      ∀ x, 1/2 ≤ ‖value p q x.val.val‖ → (T x).val.val = spin p q q x.val.val := by
  obtain ⟨A,hA⟩ := (flow p q hp hq cop).2 0
  have same (x : layer p q) : direction (value p q (A.flow.go (q,x.val)).val) = 1 := by
    rw [← hA.phase,A.advance,cis_nat,one_mul,hA.phase,x.property]
  refine ⟨⟨fun x => ⟨A.flow.go (q,x.val),same x⟩,by fun_prop⟩,?_,fun x h => hA.rigid x.val h q⟩
  intro x h
  obtain ⟨z,hz⟩ := RudolphPatternChart.onto hp cop (x := x.val.val) (show ‖value p q x.val.val‖ ≤ 1/2 by linarith)
  apply Subtype.ext
  apply Subtype.ext
  refine ((returns p q hp hq _ A hA).2 x.val (z,value p q x.val.val) h hz.symm).2 q |>.trans ?_
  simpa only [roll,mul_zero,cis_zero,one_mul,cis_nat,Circle.coe_one] using hz

set_option maxHeartbeats 1000000 in
theorem probe : Probe_Stmt := by
  intro p q hp hq cop a aq B C
  obtain ⟨H,hi,hc⟩ := interp hp hq cop a aq C
  obtain ⟨f,hf⟩ := slopes B
  obtain ⟨F,hF⟩ := sector hp cop f H hi
  obtain ⟨T,inner,rigid⟩ := shift hp hq cop
  refine ⟨⟨fun x => F x / F (T x),by fun_prop⟩,?_,?_⟩
  · intro x hx
    change F x / F (T x) = 1
    rcases hx with edge|edge
    · have one (x : layer p q) (e : ‖x.val.val.2‖ = 4) : F x = 1 := by
        obtain ⟨i,hi⟩ := hasSheet hp cop x.val.val.2
        rw [hF x i hi,cutoff_zero (by linarith),zero_mul,mul_zero,cis_zero]
      rw [one x edge,one (T x) (by rw [rigid x (edge_body hp edge),spin_norm,edge]),div_one]
    rw [inner x edge,div_self']
  intro b c
  let u : Edge ℝ := ⟨fun t => (slope p B b:ℝ) * H (leg p q a c t),by fun_prop⟩
  refine ⟨u,?_,?_⟩
  · have eq0 : leg p q a c 0 = vertex p q a c := by simp [leg,arc,vertex,rotor,cis_zero]
    have eq1 : leg p q a c 1 = vertex p q a (c.val+1) := by
      simp only [leg,arc,ContinuousMap.coe_mk,vertex,rotor,show ((1:I):ℝ) = 1 from rfl,
        Nat.cast_succ,mul_add,mul_one,add_div,cis_add,mul_assoc]
    simp only [u,ContinuousMap.coe_mk,eq0,eq1,← mul_sub,hc]
    split <;> simp
  intro t y hy
  have big : 1/2 ≤ ‖value p q y.val.val‖ := by
    have vv : value p q (arc p q a t) = 1 := by
      have small : cutoff (arc p q a t).2 = 1 := by
        have k := (trcalc hp hq a 0 0 t).2.2
        simpa [track,spin,cis_zero] using k
      rw [value,small,ofReal_one,one_mul]
      change ((1-(cis ((p:ℝ)*t):ℂ))^((p:ℂ)⁻¹))^p -
        ((cis ((p:ℝ)*t/q)*a:Circle):ℂ)^q = _
      rw [cpow_nat_inv_pow _ hp.ne',Circle.coe_mul,mul_pow,aq,← Circle.coe_pow,turn_div _ hq]
      ring
    rw [hy,track,spin_value hp hq,vv,mul_one,Circle.norm_coe]
    norm_num
  let d : Fin p := ⟨(b.val+1)%p,Nat.mod_lt _ hp⟩
  have he : (T y).val.val = track p q a (b.val+1) c t := by
    rw [rigid y big,hy,next hp hq]
  obtain ⟨l₁,s₁,k₁⟩ := trcalc hp hq a b c t
  obtain ⟨l₂,s₂,k₂⟩ := trcalc hp hq a (b.val+1) c t
  have sm : sheet p q d (T y).val.val.2 := by
    rw [he,sheet,show rotor p q d = rotor p q (b.val+1) from rotor_period hp q _]
    exact s₂
  change F y / F (T y) = cis ((slope p B b:ℝ) * H (leg p q a c t))
  rw [hF y b (by rw [hy];exact s₁),hF (T y) d sm,hy,he,k₁,k₂,l₁,l₂,one_mul,
    ← cis_sub,← sub_mul,← Int.cast_sub,hf _ _ rfl]

end Frontier.RudolphHandles5Probe
end
