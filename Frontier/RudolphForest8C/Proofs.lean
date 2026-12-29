module

public import Frontier.RudolphForest8C.Statements
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section


set_option maxHeartbeats 1700000
set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ComplexConjugate
open Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphSmooth
  Frontier.RudolphBookSatellite Frontier.RudolphBookGlue Frontier.RudolphPatternChart
  Frontier.RudolphPatternFlow Frontier.RudolphBookBasis Frontier.RudolphBookNest
  Frontier.RudolphSmoothBranch Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphSignedBook Frontier.RudolphBookSum Frontier.RudolphBookActual
  Frontier.RudolphBook4Join Frontier.RudolphBook4Graph Frontier.RudolphBook4Induct
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip Frontier.RudolphSplice5Window
  Frontier.RudolphBook4Frame Frontier.RudolphBook4Axes
open scoped ContDiff unitInterval
open Frontier.RudolphSplice5Germ Frontier.RudolphSplice5Shift
open Frontier.RudolphSplice5Unary Frontier.RudolphSplice5Gauge
open Frontier.RudolphCrop7
open Frontier.RudolphSlide7 Frontier.RudolphSingular Frontier.RudolphZHolonomy
  Frontier.RudolphSurface7IWall Frontier.RudolphSurface6KPath Frontier.RudolphCircle
open Frontier.RudolphDiameter7
open Frontier.RudolphBook4Angle Frontier.RudolphBook4Shear Frontier.RudolphBook4Bridge
  Frontier.RudolphBook4Collar Frontier.RudolphBook4Unmarked Frontier.RudolphSplice5Refit
  Frontier.RudolphSplice5Mark Frontier.RudolphSplice5Corridor Frontier.RudolphSplice5Ring
  Frontier.RudolphSplice5Turn Frontier.RudolphRouted7
namespace Frontier.RudolphForest8


theorem posNormal (L : E →L[ℝ] E) (pos : 0 < L.det) (rad : 0 < (L pole).1.re)
    (t : L edge = edge) (u : (L (0,1)).1.re = 0) (v : (L (0,Complex.I)).1.re = 0) :
    0 < (L (0,1)).2.re * (L (0,Complex.I)).2.im - (L (0,1)).2.im * (L (0,Complex.I)).2.re := by
  let b := (basisOneI.prod basisOneI).reindex (finSumFinEquiv (m := 2) (n := 2))
  have b0 : b 0 = pole := by
    rw [show b = _ from rfl,Module.Basis.reindex_apply]
    change basisOneI.prod basisOneI (Sum.inl 0) = _
    apply Prod.ext <;> simp [coe_basisOneI,pole]
  have b1 : b 1 = edge := by
    rw [show b = _ from rfl,Module.Basis.reindex_apply]
    change basisOneI.prod basisOneI (Sum.inl 1) = _
    apply Prod.ext <;> simp [coe_basisOneI,edge]
  have b2 : b 2 = (0,1) := by
    rw [show b = _ from rfl,Module.Basis.reindex_apply]
    change basisOneI.prod basisOneI (Sum.inr 0) = _
    apply Prod.ext <;> simp [coe_basisOneI]
  have b3 : b 3 = (0,Complex.I) := by
    rw [show b = _ from rfl,Module.Basis.reindex_apply]
    change basisOneI.prod basisOneI (Sum.inr 1) = _
    apply Prod.ext <;> simp [coe_basisOneI]
  have r0 (x : E) : b.repr x 0 = x.1.re := by
    unfold b; rw [Module.Basis.repr_reindex_apply]
    change (basisOneI.prod basisOneI).repr x (Sum.inl 0) = _
    rw [Module.Basis.prod_repr_inl,coe_basisOneI_repr]; rfl
  have r1 (x : E) : b.repr x 1 = x.1.im := by
    unfold b; rw [Module.Basis.repr_reindex_apply]
    change (basisOneI.prod basisOneI).repr x (Sum.inl 1) = _
    rw [Module.Basis.prod_repr_inl,coe_basisOneI_repr]; rfl
  have r2 (x : E) : b.repr x 2 = x.2.re := by
    unfold b; rw [Module.Basis.repr_reindex_apply]
    change (basisOneI.prod basisOneI).repr x (Sum.inr 0) = _
    rw [Module.Basis.prod_repr_inr,coe_basisOneI_repr]; rfl
  have r3 (x : E) : b.repr x 3 = x.2.im := by
    unfold b; rw [Module.Basis.repr_reindex_apply]
    change (basisOneI.prod basisOneI).repr x (Sum.inr 1) = _
    rw [Module.Basis.prod_repr_inr,coe_basisOneI_repr]; rfl
  change 0 < L.toLinearMap.det at pos
  rw [← LinearMap.det_toMatrix b,Matrix.det_succ_row _ 0] at pos
  norm_num [Fin.sum_univ_succ,
    LinearMap.toMatrix_apply,b0,b1,b2,b3,r0,t,u,v,show edge.1.re = 0 from rfl] at pos
  rw [Matrix.det_fin_three] at pos
  norm_num [Matrix.submatrix_apply, LinearMap.toMatrix_apply,b1,b2,b3,r1,r2,r3,t,show edge.1.im = 1 from rfl,show edge.2 = 0 from rfl] at pos
  rw [mul_comm (L (0,Complex.I)).2.re] at pos
  exact pos_of_mul_pos_right pos rad.le

theorem split (L : E →L[ℝ] E)
    (pos : 0 < (L (0,1)).2.re * (L (0,Complex.I)).2.im - (L (0,1)).2.im * (L (0,Complex.I)).2.re) :
    ∃ α β : ℂ, ‖β‖ < ‖α‖ ∧ ∀ w : ℂ, (L (0,w)).2 = α*w + β*conj w := by
  let x := (L (0,1)).2
  let y := (L (0,Complex.I)).2
  refine ⟨(x-Complex.I*y)/2,(x+Complex.I*y)/2,?_,?_⟩
  · rw [norm_div,norm_div,div_lt_div_iff_of_pos_right (by norm_num),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),← normSq_eq_norm_sq,← normSq_eq_norm_sq]
    change 0 < x.re*y.im - x.im*y.re at pos
    simp [Complex.normSq_apply]
    linarith
  intro w
  have e : ((0:ℂ),w) = w.re • ((0:ℂ),(1:ℂ)) + w.im • ((0:ℂ),Complex.I) := by
    apply Prod.ext <;> simp [Complex.real_smul]
  rw [e,map_add,map_smul,map_smul]
  change w.re • x + w.im • y = _
  apply Complex.ext <;> simp <;> ring

open Frontier.RudolphAmbientPatch Frontier.RudolphSplice5Choice

theorem pole_mem : pole ∈ Core := ⟨show ‖(1:ℂ)‖ = 1 from norm_one,rfl⟩

def spinLine (r : ℝ) : E := (wheel r,0)

theorem spin_zero : spinLine 0 = pole := by simp [spinLine,wheel,pole]

theorem spin_d : HasDerivAt spinLine edge 0 := by
  simpa [edge,wheel] using! (wheel_deriv 0).prodMk (hasDerivAt_const (0:ℝ) (0:ℂ))

theorem radial {k h} (H : Frame k h) (x : E) :
    fderiv ℝ (radiusSq ∘ ⇑h) pole x = x.1.re * fderiv ℝ (radiusSq ∘ ⇑h) pole pole := by
  let A := fderiv ℝ (radiusSq ∘ ⇑h) pole
  have defn := H.defined pole_mem
  have der : HasFDerivAt (radiusSq ∘ ⇑h) A pole :=
    (((rsmooth.differentiable (by simp)) _).comp pole
      ((H.smooth pole defn).1.differentiableAt one_ne_zero)).hasFDerivAt
  have flat {g : ℝ → E} {v} (z : g 0 = pole) (d : HasDerivAt g v 0)
      (p : ∀ t, (g t).1 ∈ circle1) : A v = 0 := by
    have dd := (show HasFDerivAt (radiusSq ∘ ⇑h) A (g 0) from z.symm ▸ der).comp_hasDerivAt 0 d
    apply dd.unique
    apply (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
    filter_upwards [d.continuousAt.eventually (h.open_source.eventually_mem (z.symm ▸ defn))]
      with t ht
    exact H.round _ ht (p t)
  have tang : A edge = 0 := flat spin_zero spin_d (fun _ => Circle.norm_coe _)
  have nrm : A (0,x.2) = 0 := by
    refine flat (g := fun t => (1,t • x.2)) (by simp [pole]) ?_ (fun _ => pole_mem.1)
    simpa using! (hasDerivAt_const (0:ℝ) (1:ℂ)).prodMk ((hasDerivAt_id' (0:ℝ)).smul_const x.2)
  have e : x = x.1.re • pole + x.1.im • edge + (0,x.2) := by
    apply Prod.ext <;> simp [edge,pole,Complex.real_smul]
  change A x = _
  conv => lhs; rw [e,map_add,map_add,map_smul,map_smul,tang,nrm,smul_zero,add_zero,add_zero]
  rfl

theorem dominates : Change_Stmt := by
  rintro k h e ⟨H,h₀,hp,hr⟩ ⟨E',e₀,ep,er⟩
  let f := (h.trans e.symm).symm
  have C : Change f := reverse (RudolphBook4Frame.change H E')
  have exactCore (z : Circle) : f (z,0) = ((z:ℂ),0) := by
    change h.symm (e (z,0)) = _
    rw [e₀,← h₀,h.left_inv (H.defined (show ((z:ℂ),0) ∈ Core from ⟨Circle.norm_coe z,rfl⟩))]
  have eq : f pole = pole := exactCore 1
  have localEq : ⇑h ∘ ⇑f =ᶠ[𝓝 pole] ⇑e := by
    filter_upwards [f.open_source.eventually_mem (C.defined pole_mem)] with x hx
    exact h.right_inv (show e x ∈ h.target from hx.2)
  let L := fderiv ℝ (⇑f) pole
  have df : HasFDerivAt (⇑f) L pole :=
    ((C.smooth _ (C.defined pole_mem)).1.differentiableAt one_ne_zero).hasFDerivAt
  have dh := ((H.smooth _ (H.defined pole_mem)).1.differentiableAt one_ne_zero)
  have dh' := (show DifferentiableAt ℝ (⇑h) (f pole) from eq.symm ▸ dh)
  have iddet : 0 < L.det := by
    rw [← localEq.fderiv_eq,fderiv_comp _ dh' df.differentiableAt,eq] at ep
    change 0 < LinearMap.det ((fderiv ℝ (⇑h) pole).toLinearMap.comp L.toLinearMap) at ep
    rw [LinearMap.det_comp] at ep
    exact pos_of_mul_pos_right ep hp.le
  have cr (x) : fderiv ℝ (radiusSq ∘ ⇑e) pole x =
      (L x).1.re * fderiv ℝ (radiusSq ∘ ⇑h) pole pole := by
    have d := ((rsmooth.differentiable (by simp)) _).comp (f pole) dh'
    have ls : (radiusSq ∘ ⇑h) ∘ ⇑f =ᶠ[𝓝 pole] radiusSq ∘ ⇑e :=
      localEq.mono fun _ h => congrArg radiusSq h
    rw [← ls.fderiv_eq, fderiv_comp _ d df.differentiableAt,eq]
    exact radial H _
  have lr := cr pole
  change 0 < fderiv ℝ (radiusSq ∘ ⇑e) pole pole at er
  rw [lr] at er
  have z (x : ℂ) : (L (0,x)).1.re = 0 := by
    have a := cr (0,x)
    rw [radial E',show ((0:ℂ),x).1.re = 0 from rfl,zero_mul] at a
    exact (mul_eq_zero.mp a.symm).resolve_right hr.ne'
  have t : L edge = edge := by
    have dt := (show HasFDerivAt (⇑f) L (spinLine 0) from spin_zero.symm ▸ df).comp_hasDerivAt 0 spin_d
    exact dt.unique (spin_d.congr_of_eventuallyEq (Eventually.of_forall fun t => exactCore (Circle.exp t)))
  exact split L (posNormal L iddet (pos_of_mul_pos_left er hr.le) t (z _) (z _))


theorem db {x : E} (hx : x.2 = 0) :
    HasFDerivAt RudolphSplice5Germ.base (ContinuousLinearMap.id ℝ E) x := by
  have dr := Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ))
  have di := Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ))
  have dn : HasFDerivAt (fun p : E => normSq p.2) (0 : E →L[ℝ] ℝ) x := by
    have d := (dr.mul dr).add (di.mul di)
    simpa [hx] using! d
  have d := ((dn.const_sub (1:ℝ)).sqrt (by simp [hx])).smul (hasFDerivAt_fst (𝕜 := ℝ))
  convert! d.prodMk (hasFDerivAt_snd (𝕜 := ℝ)) using 1
  ext z <;> simp [hx]

private theorem radius_derivative (x : E) (h : x ∈ sphere3) : fderiv ℝ radiusSq x x = 2 := by
  let a := fun t : ℝ => t • x
  have da : HasDerivAt a x 1 := by simpa using! (hasDerivAt_id' (1:ℝ)).smul_const x
  have dr := ((rsmooth.differentiable (by simp)) (a 1)).hasFDerivAt.comp_hasDerivAt 1 da
  have d : HasDerivAt (radiusSq ∘ a) 2 1 := by
    have d' : HasDerivAt (fun t : ℝ => t^2) 2 1 := by
      simpa using! (hasDerivAt_id' (1:ℝ)).pow 2
    apply d'.congr_of_eventuallyEq
    filter_upwards with t
    have hx : ‖x.1‖^2 + ‖x.2‖^2 = 1 := by
      simpa only [radiusSq,normSq_eq_norm_sq] using (show radiusSq x = 1 from h)
    simp only [Function.comp_apply,a,radiusSq,Prod.smul_fst,Prod.smul_snd,normSq_eq_norm_sq,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_add,hx,mul_one]
  simpa [a] using dr.unique d

theorem coreLamp : Chart_Stmt := by
  rintro k T K ⟨h,H,read⟩
  have inj : InjOn h Core := by
    intro x hx y hy e
    rw [(H x hx).1,(H y hy).1] at e
    exact Prod.ext (K.injective hx.1 hy.1 e) ((show x.2 = 0 from hx.2).trans
      (show y.2 = 0 from hy.2).symm)
  obtain ⟨e,sub,eh,_,_⟩ := RudolphAmbientPatch.chart rfl core_compact inj
    (fun x hx => ⟨(H x hx).2.2.1.mono fun _ h => h.1,(H x hx).2.1⟩)
  let U := {x : E | ContDiffAt ℝ 1 h x ∧ Function.Injective (fderiv ℝ h x) ∧
    (h x ∈ sphere3 ↔ x.1 ∈ circle1)}
  let f := e.restr U
  have defn : (⇑f) = h := eh
  have dom : Core ⊆ f.source := by
    intro x hx
    obtain ⟨_,i,s,_⟩ := H x hx
    refine ⟨sub hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [s,(s.self_of_nhds.1.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds i)] with y sy iy
    exact ⟨sy.1.of_le (by simp),iy,sy.2⟩
  have facts (x) (hx : x ∈ f.source) : x ∈ U := interior_subset hx.2
  refine ⟨f,⟨⟨dom,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [defn]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.1,(H x hx).1.symm⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨(z,0),⟨hz,rfl⟩,(H (z,0) ⟨hz,rfl⟩).1⟩
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mpr
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mp
  · intro x hx; rw [defn]; exact ⟨(facts _ hx).1,(facts _ hx).2.1⟩
  · intro z
    rw [defn];exact (H ((z:ℂ),0) ⟨Circle.norm_coe z,rfl⟩).1
  · have m := (H pole pole_mem).2.2.2 (by rfl)
    have q := (db (x := pole) rfl).congr_of_eventuallyEq m
    rw [defn,q.fderiv]
    change 0 < LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)
    simp
  · have m := (H pole pole_mem).2.2.2 (by rfl)
    have q := (db (x := pole) rfl).congr_of_eventuallyEq m
    have fixed : h pole = pole := m.eq_of_nhds.trans (by simp [RudolphSplice5Germ.base,pole])
    rw [defn,fderiv_comp _ ((rsmooth.differentiable (by simp)) _) q.differentiableAt,
      q.fderiv,fixed]
    change 0 < fderiv ℝ radiusSq pole pole
    rw [radius_derivative _ (by simp [pole,sphere3,radiusSq])]
    norm_num
  rw [defn]
  exact read

theorem bright {k T} (K : Knot k) (C : Centered k T) : Bright k T := by
  obtain ⟨h,⟨H,g,p,r⟩,t⟩ := coreLamp K C
  exact ⟨h,H,g,p,r,t⟩

private lemma standard_knot : Knot standard := by
  refine ⟨⟨univ,isOpen_univ,subset_univ _,(contDiff_id.prodMk contDiff_const).contDiffOn⟩,
    ?_,fun _ _ _ _ h => congrArg Prod.fst h,?_⟩
  · intro z hz
    simp [standard,sphere3,radiusSq,normSq_eq_norm_sq,show ‖z‖ = 1 from hz]
  · intro z hz
    have nz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from hz]; exact one_ne_zero)
    have H := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)
    unfold tangent
    rw [show fderiv ℝ standard z = _ from H.fderiv]
    exact fun h => (mul_ne_zero Complex.I_ne_zero nz) (congrArg Prod.fst h)

theorem plain : Centered standard initial := by
  refine ⟨RudolphSplice5Germ.base,?_,Eventually.of_forall fun _ _ _ _ => rfl⟩
  intro x hx
  have z : x.2 = 0 := hx.2
  refine ⟨by simp [RudolphSplice5Germ.base,z,standard],?_,?_,fun _ => Filter.EventuallyEq.rfl⟩
  · rw [(db z).fderiv]
    exact Function.injective_id
  have rad : ContDiff ℝ ∞ (fun p : E => 1 - normSq p.2) :=
    contDiff_const.sub (RudolphAmbientPatch.nsmooth.comp contDiff_snd)
  have v := rad.continuous.continuousAt (x := x) |>.eventually
    (lt_mem_nhds (show 0 < 1-normSq x.2 by simp [z]))
  filter_upwards [v] with p hp
  refine ⟨((rad.contDiffAt.sqrt (ne_of_gt hp)).smul contDiffAt_fst).prodMk contDiffAt_snd,?_⟩
  change 0 < 1-normSq p.2 at hp
  change normSq (Real.sqrt (1 - normSq p.2) • p.1) + normSq p.2 = 1 ↔ ‖p.1‖ = 1
  rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hp.le]
  constructor
  · intro e
    have j : ‖p.1‖ ^ 2 = 1 := mul_left_cancel₀ hp.ne' (by rw [mul_one]; linarith)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num : 2 ≠ 0)).mp j
  intro e
  rw [e,one_pow,mul_one,sub_add_cancel]
theorem nil : Nil_Stmt := by
  intro W
  let R := (1/4:ℝ)
  have p : 0 < R := by unfold R; norm_num
  have l : R < 1 := by unfold R; norm_num
  have T := (RudolphBookBasis.base.2 R p l).2.1
  let P := {z : ℂ | normSq z ≤ 1 - R^2}
  have cp : IsCompact P := by
    apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
      (isClosed_le RudolphAmbientPatch.nsmooth.continuous continuous_const)
    intro z hz
    change normSq z ≤ 1-R^2 at hz
    rw [normSq_eq_norm_sq] at hz
    rw [Metric.mem_closedBall,dist_zero_right]
    nlinarith [sq_nonneg R]
  let _ := isCompact_iff_compactSpace.mp cp
  let b := fun z : ℂ => Real.sqrt (1 - normSq z)
  have bound (z : ↥P) : R ≤ b z.val := by
    rw [show R = Real.sqrt (R^2) from (Real.sqrt_sq p.le).symm]
    exact Real.sqrt_le_sqrt (le_sub_comm.mp z.property)
  let j : C(↥P × Circle,E) := ⟨fun x => (x.1.val,b x.1.val • (x.2:ℂ)),by
    unfold b; fun_prop⟩
  have cover : RudolphBookSatellite.outside initial R = range j := by
    rw [RudolphBookBasis.cover l]
    ext x
    constructor
    · rintro ⟨hx,n⟩
      change normSq x.1 + normSq x.2 = 1 at hx
      change R ≤ ‖x.2‖ at n
      rw [normSq_eq_norm_sq (z := x.2)] at hx
      have m : x.1 ∈ P := by change normSq _ ≤ _; nlinarith
      have e : b x.1 = ‖x.2‖ := by
        rw [show b x.1 = Real.sqrt (1 - normSq x.1) from rfl,
          show 1 - normSq x.1 = ‖x.2‖^2 from by linarith,Real.sqrt_sq (norm_nonneg _)]
      exact ⟨(⟨_,m⟩,direction x.2),Prod.ext rfl (by
        change b x.1 • (direction x.2:ℂ) = x.2; rw [e,decompose])⟩
    rintro ⟨⟨z,w⟩,rfl⟩
    have hn := RudolphBook4Collar.norm (p.trans_le (bound z)) w
    refine ⟨?_,(bound z).trans_eq hn.symm⟩
    change normSq z.val + normSq (b z.val • (w:ℂ)) = 1
    rw [normSq_eq_norm_sq (z := b z.val • (w:ℂ)),hn]
    have h : normSq z.val ≤ 1 - R^2 := z.property
    unfold b
    rw [Real.sq_sqrt (by nlinarith [sq_nonneg R])]
    ring
  let i : C(PiecesOf W,E) := ContinuousMap.const _ 0
  have norm (z : Circle) : normSq (Real.sqrt (1 - R^2) • (z:ℂ)) = 1 - R^2 := by
    rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),Circle.norm_coe,mul_one,
      Real.sq_sqrt (by nlinarith)]
  let r : C(Circle,↥P) := ⟨fun z => ⟨_,(norm z).le⟩,by fun_prop⟩
  have out (z w) : j (r z,w) = ray initial (z,w) R := by
    have byy : b (r z).val = R := by
      unfold b
      rw [show normSq (r z).val = 1-R^2 from norm z,sub_sub_cancel,Real.sqrt_sq p.le]
    change ((r z).val,b (r z).val • (w:ℂ)) = (Real.sqrt (1-normSq (R • (w:ℂ))) • (z:ℂ),R • (w:ℂ))
    rw [byy,normSq_eq_norm_sq,RudolphBook4Collar.norm p]
    rfl
  refine ⟨initial,R,T.1,bright standard_knot plain,↥P,inferInstance,inferInstance,i,j,
    Fin.elim0,r,⟨?_,?_,?_,?_,fun z => ⟨r z,out z⟩⟩,(fun k => Fin.elim0 k),out,?_⟩
  · exact fun x => Fin.elim0 x.1
  · rintro ⟨z,w⟩ ⟨y,v⟩ e
    obtain ⟨a,c⟩ := Prod.mk.inj e
    obtain rfl : z = y := Subtype.ext a
    exact Prod.ext rfl (Circle.ext (smul_right_injective ℂ (p.trans_le (bound z)).ne' c))
  · rw [cover]
    ext x
    exact ⟨Or.inr,fun h => h.elim (fun ⟨y,_⟩ => Fin.elim0 y.1) id⟩
  · exact fun k => Fin.elim0 k
  intro Y _ f y a
  let m : ↥P := ⟨0,by change normSq 0 ≤ 1 - R^2; rw [map_zero]; nlinarith⟩
  have sub (t : I) (z : Circle) : (t:ℝ) • (r z).val ∈ P := by
    change normSq _ ≤ _
    rw [normSq_eq_norm_sq,norm_smul_of_nonneg t.property.1,mul_pow,
      ← normSq_eq_norm_sq,show normSq (r z).val = 1-R^2 from norm z]
    exact mul_le_of_le_one_left (by nlinarith) (by nlinarith [t.property.1,t.property.2])
  have hom : (f.comp r).Homotopic (ContinuousMap.const Circle (f m)) := by
    apply ContinuousMap.Homotopic.symm
    exact ⟨{ toFun := fun x => f ⟨_,sub x.1 x.2⟩
             continuous_toFun := by fun_prop
             map_zero_left := fun x => congrArg f (Subtype.ext (by simp [m]))
             map_one_left := fun x => congrArg f (Subtype.ext (by simp)) }⟩
  refine ⟨Fin.elim0,fun k => Fin.elim0 k,?_⟩
  obtain ⟨g,hg⟩ := relation a hom
  have zz : valueAt a (ContinuousMap.const Circle (f m)) = 0 := by
    rw [valueAt,RudolphSurface7BTree.asPaths]
    exact RudolphSurface6CPaths.still (a (f m))
  rw [hg,zz]
  simp [RudolphSurface7DCollect.move]

end Frontier.RudolphForest8
end
