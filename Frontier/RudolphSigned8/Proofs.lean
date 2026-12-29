module

public import Frontier.RudolphSigned8.Statements

@[expose] public section


set_option maxHeartbeats 2000000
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
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
open Frontier.RudolphJacobi8 Frontier.RudolphCone8 Frontier.RudolphForest8
namespace Frontier.RudolphSigned8

theorem bright : Bright_Stmt := by
  rintro k T R ⟨h,H⟩
  have atOne := H (1,0) (by simp [solid])
  have hdet : 0 < (fderiv ℝ h (1,0)).det := atOne.2.2.2.1
  have hrad : 0 < fderiv ℝ (radiusSq ∘ h) ((1:ℂ),0) ((1:ℂ),0) :=
    RudolphCone8.out h atOne.2.2.2.2
  have all (x : E) (hx : x ∈ Core) : h x = k x.1 ∧ Function.Injective (fderiv ℝ h x) ∧
      ∀ᶠ p in 𝓝 x, ContDiffAt ℝ ∞ h p ∧ (h p ∈ sphere3 ↔ p.1 ∈ circle1) := by
    obtain ⟨z,y⟩ := x
    obtain ⟨hz,hy⟩ := hx
    change y = 0 at hy
    subst y
    let u : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
    obtain ⟨a,b,c⟩ := H (u,0) (by simp [solid])
    exact ⟨a.trans (R.2 u),b,c.1⟩
  have inj : InjOn h Core := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨z,w⟩ ⟨hz,hw⟩ eq
    change y = 0 at hy
    change w = 0 at hw
    subst y w
    let a : Circle := ⟨x,by change x ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hx⟩
    let b : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right]; exact hz⟩
    have p : T (a,0) = T (b,0) := (H (a,0) (by simp [solid])).1.symm.trans
      (eq.trans (H (b,0) (by simp [solid])).1)
    exact congrArg put (R.1.1.inj (by simp [solid]) (by simp [solid]) p)
  obtain ⟨e,sub,eh,_,_⟩ := RudolphAmbientPatch.chart rfl core_compact inj
    (fun x hx => ⟨(all x hx).2.2.mono fun _ h => h.1,(all x hx).2.1⟩)
  let U := {x : E | ContDiffAt ℝ 1 h x ∧ Function.Injective (fderiv ℝ h x) ∧
    (h x ∈ sphere3 ↔ x.1 ∈ circle1)}
  let f := e.restr U
  have defn : (⇑f) = h := eh
  have dom : Core ⊆ f.source := by
    intro x hx
    obtain ⟨_,i,s⟩ := all x hx
    refine ⟨sub hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [s,(s.self_of_nhds.1.continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearMap.isOpen_injective.mem_nhds i)] with y sy iy
    exact ⟨sy.1.of_le (by simp),iy,sy.2⟩
  have facts (x) (hx : x ∈ f.source) : x ∈ U := interior_subset hx.2
  refine ⟨f,⟨dom,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [defn]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,hx.1,(all x hx).1.symm⟩
    rintro ⟨z,hz,rfl⟩
    exact ⟨(z,0),⟨hz,rfl⟩,(all (z,0) ⟨hz,rfl⟩).1⟩
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mpr
  · intro x hx; rw [defn]; exact (facts _ hx).2.2.mp
  · intro x hx; rw [defn]; exact ⟨(facts _ hx).1,(facts _ hx).2.1⟩
  · intro z
    rw [defn]
    exact (all (z,0) ⟨Circle.norm_coe _,rfl⟩).1
  · rw [defn]; exact hdet
  · rw [defn]; exact hrad
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4)] with c hc
  intro z y hy
  rw [defn]
  exact (H (z,y) (hy.trans hc.2.le)).1.symm

theorem carry : Carry_Stmt := by
  intro F G frame s T h
  let A : E → E := fun x => if s then x else (conj x.1,x.2)
  let B := reflect s
  have a : ContDiff ℝ ∞ A := by
    cases s
    · exact (conjCLE.contDiff.comp contDiff_fst).prodMk contDiff_snd
    · exact contDiff_id
  have b : ContDiff ℝ ∞ B := by
    cases s
    · exact contDiff_fst.prodMk (conjCLE.contDiff.comp contDiff_snd)
    · exact contDiff_id
  have ax : A ∘ A = id := by ext x <;> cases s <;> simp [A]
  have bx : B ∘ B = id := by ext x <;> cases s <;> simp [B,reflect]
  have ea (x) : A (put x) = put (flip s x) := by
    cases s
    · exact Prod.ext (Circle.coe_inv_eq_conj _).symm rfl
    · rfl
  have ap (p : E) : (A p).1 ∈ circle1 ↔ p.1 ∈ circle1 := by
    cases s <;> simp [A,circle1]
  have bp (p : E) : B p ∈ sphere3 ↔ p ∈ sphere3 := by
    cases s <;> simp [B,reflect,sphere3,radiusSq]
  obtain ⟨e,sub,_,fe,_,info,_⟩ := RudolphAmbientTransport.germ frame.1 1
  obtain ⟨g,hg⟩ := h
  refine ⟨e ∘ B ∘ g ∘ A,?_⟩
  intro x hx
  obtain ⟨eq,inj,good,pos,normal⟩ := hg (flip s x) hx
  let y := put x
  rw [← ea] at eq inj good pos normal
  have mem : B (g (A y)) ∈ e.source := sub (le_of_eq
    ((bp _).mpr (good.self_of_nhds.2.mpr ((ap _).mpr (Circle.norm_coe _)))))
  have sg := good.self_of_nhds.1
  have d := info _ mem
  have z : (e ∘ B ∘ g ∘ A) y = F (1,reflect s (T (flip s x))) := by
    simp only [Function.comp_apply,y,eq,fe]
    rfl
  have q : ContinuousAt (B ∘ g ∘ A) y :=
    b.continuous.continuousAt.comp (sg.continuousAt.comp a.continuous.continuousAt)
  refine ⟨z,?_,?_,?_,?_⟩
  · rw [fderiv_comp (put x) (f := B ∘ g ∘ A) (d.2.1.differentiableAt (by simp))
          ((b.contDiffAt.comp _ (sg.comp _ a.contDiffAt)).differentiableAt (by simp)),
        fderiv_comp (put x) (f := g ∘ A) (b.differentiable (by simp) _)
          ((sg.comp _ a.contDiffAt).differentiableAt (by simp)),
        fderiv_comp (put x) (f := A) (sg.differentiableAt (by simp)) (a.differentiable (by simp) _)]
    exact d.2.2.comp ((left b.contDiffAt (b := B) b.contDiffAt (by rw [bx])).comp
      (inj.comp (left a.contDiffAt (b := A) a.contDiffAt (by rw [ax]))))
  case refine_4 =>
    obtain ⟨c,dc,pc,same⟩ := normal
    refine ⟨c ∘ A, dc.comp _ (a.differentiable (by simp) _),pc,?_⟩
    filter_upwards [a.continuous.continuousAt.eventually same,
      q.eventually (e.open_source.eventually_mem mem)] with p gp mp
    rw [Function.comp_apply,(info _ mp).1]
    have eqB (x) : radiusSq (B x) = radiusSq x := by cases s <;> simp [B,reflect,radiusSq]
    have eqA : normSq (A p).1 = normSq p.1 := by cases s <;> simp [A]
    rw [Function.comp_apply,eqB,Function.comp_apply,gp,eqA]
    rfl
  case refine_3 =>
    have joined : (fderiv ℝ B (g (A y))).det * (fderiv ℝ A y).det = 1 := by
      cases s
      · let f := (ContinuousLinearMap.id ℝ ℂ).prodMap conjCLE.toContinuousLinearMap
        let l := conjCLE.toContinuousLinearMap.prodMap (ContinuousLinearMap.id ℝ ℂ)
        change (fderiv ℝ (⇑f) _).det * (fderiv ℝ (⇑l) _).det = 1
        rw [f.hasFDerivAt.fderiv,l.hasFDerivAt.fderiv]
        let c := conjLIE.toLinearEquiv.toLinearMap
        let i := (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
        change LinearMap.det (i.prodMap c) * LinearMap.det (c.prodMap i) = 1
        rw [LinearMap.det_prodMap,LinearMap.det_prodMap]
        simp [c,i,det_conjLIE]
      · change (fderiv ℝ id _).det * (fderiv ℝ id _).det = 1
        simp [ContinuousLinearMap.det]
    have pp := RudolphJacobi8.motion frame _ ((bp _).mpr
      (good.self_of_nhds.2.mpr ((ap _).mpr (Circle.norm_coe _))))
    unfold Positive at pp pos ⊢
    rw [← fe] at pp
    have ca := sg.comp y a.contDiffAt
    have cb := b.contDiffAt.comp y ca
    rw [fderiv_comp (put x) (f := B ∘ g ∘ A) (d.2.1.differentiableAt (by simp)) (cb.differentiableAt (by simp)),
        fderiv_comp (put x) (f := g ∘ A) (b.differentiable (by simp) _) (ca.differentiableAt (by simp)),
        fderiv_comp (put x) (f := A) (sg.differentiableAt (by simp)) (a.differentiable (by simp) _)]
    have dd (f l : E →L[ℝ] E) : (f.comp l).det = f.det * l.det :=
      LinearMap.det_comp _ _
    rw [dd,dd,dd]
    refine mul_pos pp ?_
    change 0 < (fderiv ℝ B (g (A y))).det *
      ((fderiv ℝ g (A y)).det * (fderiv ℝ A y).det)
    rw [mul_left_comm,joined,mul_one]
    exact pos
  filter_upwards [a.continuous.continuousAt.eventually good,
    q.eventually (e.open_source.eventually_mem mem)] with p gp mp
  have e₁ := info _ mp
  refine ⟨e₁.2.1.comp _ (b.contDiffAt.comp _ (gp.1.comp _ a.contDiffAt)),?_⟩
  change radiusSq (e ((B ∘ g ∘ A) p)) = 1 ↔ _
  rw [e₁.1]
  exact (bp _).trans (gp.2.trans (ap p))

theorem signs : Signs_Stmt := by
  intro k R
  filter_upwards [link k R,RudolphTower8.models _ _ _ R.tower,tower _ _ _ R.tower] with ρ h sm tr
  refine ⟨h,?_⟩
  intro s
  let L := binding R.m R.a R.ts ρ
  let T := model R.a ρ R.ts
  have knot : Knot (sign s L) := by
    cases s
    · exact h.2.2.2.1
    · exact h.2.1
  have iso : Isotopic (sign s L) (sign s k) := by
    apply Relation.EqvGen.symm
    cases s
    · exact h.2.2.2.2.1
    · exact h.2.2.1
  obtain ⟨F,G,mv,car,pr⟩ := RudolphAmbientTransport.disks _ _ knot iso
  obtain ⟨g,hg,_⟩ := pr.2.1
  obtain ⟨v,hv⟩ := RudolphSignedBook.reverse s
  let f := fun x => F (1,reflect s x)
  obtain ⟨u,r,k'⟩ := RudolphSignedBook.move T (1/4) h.2.2.2.2.2.2 s f ⟨v.trans g,fun x => by
    change (g (v x)).val = f x.val
    rw [hg,hv]
    rfl⟩
  refine ⟨_,⟨u,?_⟩,carry mv s sm,⟨r,k'⟩,?_⟩
  · intro z
    have e : reflect s (T (flip s (z,0))) = sign s L z := by
      have center : ∀ x : Circle, T (x,0) = L x := h.2.2.2.2.2.1
      cases s
      · change reflect false (T (z⁻¹,0)) = inverse L z
        rw [center,Circle.coe_inv_eq_conj]
        rfl
      · exact center z
    exact (congrArg (fun x => F (1,x)) e).trans (car _ (Circle.norm_coe _))
  obtain ⟨A,ma,ta⟩ := tr 0
  obtain ⟨B,mb,p⟩ := k'.2 _ _ ma
  rw [show oriented s 0 = 0 by cases s <;> simp [oriented]] at mb
  exact ⟨B,mb,transfer ta (RudolphBookScale.preserve p)⟩

theorem sources : Sources_Stmt := by
  intro n m K idx pos G
  filter_upwards [eventually_all.mpr (fun i => signs (K i) (G.rep i))] with ρ h
  have piece (j : Fin m) : ∃ U, Realizes (occurrence K idx pos j) U ∧ Round U ∧
      let R := G.rep (idx j)
      (∃ g, Transports (model R.a ρ R.ts) U (1/4) (pos j) g) ∧
        ∃ B, Marked U (1/4) 0 B ∧ Traces B R.ts 0 := (h (idx j)).2 (pos j)
  choose W hw using piece
  choose A ha using fun j => (hw j).2.2.2
  exact ⟨W,A,⟨⟨fun i => (h i).1,fun j => ⟨(hw j).1,(hw j).2.2.1⟩⟩,ha⟩,
    fun j => ⟨(hw j).2.1,bright (hw j).1 (hw j).2.1⟩⟩


end Frontier.RudolphSigned8
end
