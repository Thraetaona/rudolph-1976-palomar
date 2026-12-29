module

public import Frontier.RudolphHandles5Place.Statements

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

namespace Frontier.RudolphHandles5Place

open Frontier.RudolphHandles5Branch Frontier.RudolphHandles5Probe Frontier.RudolphHandles5Rank
open Frontier.RudolphBookSatellite Frontier.RudolphBookTrace Frontier.RudolphSmoothBranch
  Frontier.RudolphBookNest Frontier.RudolphSignedBook Frontier.RudolphBookSum
  Frontier.RudolphSmoothProfile Frontier.RudolphHandle4Bond
open Frontier.RudolphHandles5Socket
open Frontier.RudolphBookBasis Frontier.RudolphSmoothBraids
  Frontier.RudolphContact Frontier.RudolphNestedLead
  Frontier.RudolphDisplacement Frontier.RudolphCableChain Frontier.RudolphSmoothDetour
  Frontier.RudolphNestedLink
open Frontier.RudolphHandles5Nest Frontier.RudolphDiskExterior Frontier.RudolphFilled
open Frontier.RudolphHandles5Cover Frontier.RudolphTrace
open Frontier.RudolphHandles5Layer

theorem spin_add (p q : ℕ) (v u : ℝ) (x : Point) :
    spin p q v (spin p q u x) = spin p q (v+u) x := by
  simp only [spin,add_div,cis_add,Circle.coe_mul,mul_assoc]

/- The longitude and bridge share the original Handle4Mounted construction.
Keep every map through the placement of all other sheets as well. -/
set_option maxHeartbeats 2200000 in
theorem localPlace : Local_Stmt := by
  intro X _ _ A D Z h x n p q hn pp hq b C e pat inc cl J hj R
  have hp : 0 < p := by omega
  obtain ⟨inj,c,phase,go,fills⟩ := inc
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
  have null : Null r := by
    have hh := fills v
    rw [vv,mul_inv_cancel] at hh
    obtain ⟨g,hg,lg⟩ := hh
    let i : C(↥(page D.phase),Slice Z A h) := ⟨J.symm,J.symm.continuous⟩
    have same : r = i.comp g := by
      apply ContinuousMap.ext
      intro xx
      obtain ⟨y,hy,ey⟩ := right xx
      obtain ⟨y',hy',ey'⟩ := lg xx
      have ye : y = y' := Subtype.ext (hy.trans hy'.symm)
      apply J.injective
      change J (H (1,xx)) = J (J.symm (g xx))
      refine Eq.trans ?_ (J.apply_symm_apply (g xx)).symm
      exact Subtype.ext (Subtype.ext ((hj _).trans (ey.trans (congrArg Subtype.val ((congrArg e ye).trans ey'.symm)))))
    rw [same]
    exact pushNull i hg
  refine ⟨⟨w,(push p 0 1 ?_).symm,push q 0 0 ?_,fun s => push (p*q) s s ?_⟩,
    r,⟨a,b,v,C,e,pat,inj,go,fun s => ⟨z s,rfl,above s⟩⟩,
    ⟨a,b,v,C,e,pat,inj,go,(fun s => ⟨z s,rfl,above s⟩),right⟩,hinj,
    null,slide_strip _ hq a H r (fun _ => rfl) moved null,?_⟩
  · unfold u
    rw [RudolphHandle4Bridge.commute,start,last]
  · unfold u
    rw [RudolphHandle4Bridge.commute,start]
    have h1 : cis 1 = 1 := by simpa using cis_nat 1
    simp [spin,div_self (by positivity : (q:ℝ) ≠ 0),h1]
  · simp [spin,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity : (p:ℝ) ≠ 0),
      mul_div_cancel_right₀ _ (by positivity : (q:ℝ) ≠ 0),cis_nat]

  let θ (i : Fin n) := i.val/(n:ℝ) + v
  have good (i : Fin n) : cis (θ i) ^ n = c⁻¹ := by
    unfold θ
    rw [cis_add,mul_pow,turn_div _ hn,cis_nat,one_mul,vv]
  choose ι iι op law using fun i => layerMap hn hp hq pat inj cl phase J (θ i) (good i)
  have sep (i d : Fin n) (y y') (eq : ι i y = ι d y') : i = d := by
    obtain ⟨s,_,es,hs⟩ := law i y
    obtain ⟨r,_,er,hr⟩ := law d y'
    have ee : s = r := inj (es.symm.trans ((congrArg (fun y => (J y).val) eq).trans er))
    have he := hs.symm.trans ((congrArg C.phase ee).trans hr)
    unfold θ at he
    rw [cis_add,cis_add] at he
    exact RudolphBookSlots.distinct hn (mul_right_cancel he)
  refine ⟨a,ι,aq,iι,op,?_,?_,sep⟩
  case refine_2 =>
    intro i y
    obtain ⟨s,_,es,_⟩ := law i y
    exact ⟨s,es.symm⟩
  intro i l d t
  let k := q*l.val+p*d.val
  let y := track p q a l d t
  have exactValue : value p q y = 1 := by
    unfold y RudolphHandles5Probe.track
    rw [spin_value hp hq,(ok _).2,cis_nat,Circle.coe_one,one_mul]
  have memY : y ∈ shell p q := by
    refine ⟨?_,show 1/4 ≤ ‖value p q y‖ by rw [exactValue,norm_one]; norm_num⟩
    change ‖(spin p q k (arc p q a t)).2‖ ≤ 4
    rw [spin_norm]
    exact (ok _).1.1
  let Y : layer p q := ⟨⟨y,memY⟩,by
    change direction (value p q y) = 1
    rw [exactValue]
    exact Circle.ext (by rw [direction_val one_ne_zero,norm_one,Complex.ofReal_one,div_one,Circle.coe_one])⟩
  obtain ⟨s,es,hs,_⟩ := law i Y
  refine ⟨Y,rfl,?_⟩
  change ι i Y = orbit (forward R) w (offset n p q i l d) t
  rw [atTime,iter R]
  apply J.injective
  apply Subtype.ext
  refine hs.trans ?_
  apply Subtype.ext
  rw [hj,R.above]
  have defn : (⟨Z.proj (w t).val,(w t).property.1⟩ : ↥A) = e (z t) := Subtype.ext (above t)
  rw [defn,AddMonoidHom.id_apply,Int.cast_natCast,go]
  apply congrArg (fun a => (e a).val)
  apply Subtype.ext
  rw [pat.rigid _ (show 1/2 ≤ ‖value p q (u t)‖ by rw [norm]; norm_num),es]
  change spin p q (θ i) (spin p q k (arc p q a t)) =
    spin p q ((↑(i.val+n*k):ℝ)/n) (spin p q v (arc p q a t))
  rw [spin_add,spin_add,Nat.cast_add i.val (n*k),Nat.cast_mul n k,add_div,
    mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]
  unfold θ
  rw [add_right_comm]

set_option maxHeartbeats 1200000 in
theorem place : Place_Stmt := by
  intro u m K idx pos G X _ _ A D H Z h x J hj R
  obtain ⟨tag,sites⟩ := H
  have num : Numeric G.D G.S := G.label.numeric G.D.block
  let bits (i : Fin G.N) := {y | tag (J y).val = some (G.label.number i).val}
  have all (i : Fin G.N) :
      ∃ (B : Bridge (forward R) (G.D.copies i) (G.D.p i) (G.D.q i))
        (r : C(Circle,Slice Z A h)), Located (D := D) B ∧ Companion (D := D) B r ∧
        Function.Injective r ∧ Null r ∧ (∃ w, boundary2 w = strip B) ∧ Local B (bits i) := by
    obtain ⟨b,C,e,pat,inc,cl,label⟩ := sites i
    have hp := lt_of_lt_of_le (by decide : 0 < 2) (num.size i).1
    obtain ⟨B,r,loc,comp,inj,nl,bnd,zz,ι,eq,hι,op,tr,inside,sep⟩ :=
      localPlace (num.level i) (num.size i).1 (hp.trans (num.size i).2) pat inc cl J hj R
    refine ⟨B,r,loc,comp,inj,nl,bnd,zz,ι,eq,hι,op,tr,?_,sep⟩
    intro a y
    obtain ⟨v,hv⟩ := inside a y
    exact (congrArg tag hv).symm.trans (label v)
  choose U r info using all
  have lc (i) : Local (U i) (bits i) := (info i).2.2.2.2.2
  have pl : Placed U := by
    intro i a
    obtain ⟨z,ι,hz,iι,op,tr,inset,sep⟩ := lc i
    refine ⟨z,ι a,hz,iι _,op _,tr _,?_⟩
    rintro j d ne b c t ⟨y,hy⟩
    have point : arcAt (U j) d b c t ∈ bits j := by
      obtain ⟨_,ι',_,_,_,track',incl,_⟩ := lc j
      obtain ⟨v,_,ev⟩ := track' d b c t
      rw [← ev]
      exact incl _ _
    rw [← hy] at point
    have ji : i = j := G.label.number.injective (Subtype.ext (Option.some.inj
      ((show tag (J (ι a y)).val = some (G.label.number i).val from inset a y).symm.trans point)))
    subst j
    obtain ⟨v,_,ev⟩ := tr d b c t
    exact ne (by rw [sep a d y v (hy.trans ev.symm)])
  let _ := J.symm.t2Space
  refine ⟨U,r,?_,pl,rank num pl⟩
  intro i
  obtain ⟨a,b,c,d,e,_⟩ := info i
  exact ⟨a,b,c,d,e⟩

end Frontier.RudolphHandles5Place
end
