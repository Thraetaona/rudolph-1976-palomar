module

public import Frontier.RudolphHandle4Mounted.Statements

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

namespace Frontier.RudolphHandle4Mounted

open Frontier.RudolphHandle4Rim Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Bond Frontier.RudolphBookSum
  Frontier.RudolphDiskExterior Frontier.RudolphFilled


open Frontier.RudolphTrace Frontier.RudolphSmoothProfile

theorem install : Install_Stmt := by
  intro n m K idx pos G W A h e a side P _ _ i j L D fit
  have anc : StrongHistory G D := by
    intro k
    have mem (x : Piece W k) : i ⟨k,x⟩ ∈ outer e a := by
      rw [L.cover]
      exact Or.inl ⟨⟨k,x⟩,rfl⟩
    have inj : Function.Injective (fun x : Piece W k => i ⟨k,x⟩) := by
      intro x y e
      exact eq_of_heq (Sigma.mk.inj (L.left e)).2
    apply RudolphHandle4Bond.transfer (h k)
    exact include_of_reads (identity (A k)) (fit.1 k) (i.continuous.comp continuous_sigmaMk) inj mem
  intro d H c k
  obtain ⟨g,ig,eg,mg⟩ := capping c
  apply RudolphHandle4Bond.transfer (anc k)
  refine ⟨g,ig,1,?_,?_⟩
  · intro x
    rw [one_mul,pow_one,(eg x).2]
  · intro t x
    rw [Nat.cast_one,div_one,mg]


variable {X : Type} [TopologicalSpace X] {A : Set X} {D : Book ↥A}
    {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X} {n p q : ℕ}

set_option maxHeartbeats 1050000 in
theorem supply (hn : 0 < n) (pp : 2 ≤ p) (hq : 0 < q)
    {b : ℝ} {C : Book ↥(shell p q)} (pat : Pattern p q b C) (inc : Bond C D n)
    (J : Slice Z A h ≃ₜ ↥(page D.phase)) (hj : ∀ y, (J y).val.val = Z.proj y.val)
    (R : Return D.flow Z h (AddMonoidHom.id ℤ) 1 x) :
    ∃ (B : Bridge (forward R) n p q) (r : C(Circle,Slice Z A h)),
      Located (D := D) B ∧ Companion (D := D) B r ∧
      Function.Injective r ∧ Null r ∧ (∃ w, boundary2 w = strip B) := by
  have hp : 0 < p := by omega
  obtain ⟨e,inj,c,phase,go,fills⟩ := inc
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
    null,slide_strip _ hq a H r (fun _ => rfl) moved null⟩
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
      Function.Injective r ∧ Null r ∧ (∃ w, boundary2 w = strip B) by
    choose B r hr using this
    exact ⟨B,r,hr⟩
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

end Frontier.RudolphHandle4Mounted
end
