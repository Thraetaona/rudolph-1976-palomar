module

public import Frontier.RudolphBook4Atoms.Statements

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
open Frontier.RudolphPatternFlow Frontier.RudolphBook4Frame Frontier.RudolphBook4Graph
  Frontier.RudolphBook4Join Frontier.RudolphPatternChart Frontier.RudolphBookBasis
  Frontier.RudolphBookNest Frontier.RudolphSmoothBranch Frontier.RudolphNestedLink
  Frontier.RudolphSignedBook Frontier.RudolphSmoothBraids Frontier.RudolphSmoothProfile
  Frontier.RudolphBookTrace Frontier.RudolphBookScale Frontier.RudolphBook4Axes
open Filter Complex
open scoped ContDiff ComplexConjugate
open Frontier.RudolphBook4Model
open Frontier.RudolphAmbientMove Frontier.RudolphAmbientTransport
namespace Frontier.RudolphBook4Atoms

open Frontier.RudolphAmbient

theorem move : Move_Stmt := by
  rintro m W k l iso ⟨T,R,B,⟨h,H,read⟩,P,top,cp,i,j,L⟩
  obtain ⟨F,G,mv,car⟩ := ambient k l iso
  obtain ⟨e,sub,_,fe,_,info,_⟩ := germ mv.1 1
  let f := atTime F 1
  have sf := (mv.1 1).1
  have sg := (mv.1 1).2
  have sb : sphere3 ⊆ ball4 := fun _ h => le_of_eq h
  have inj : InjOn f sphere3 := (inj sf).mono sb
  have ct : ContinuousOn f sphere3 := fun _ h =>
    (RudolphAmbient.smooth sf (sb h)).continuousAt.continuousWithinAt
  have rt : MapsTo f sphere3 sphere3 := fun _ h => sphere sf h
  have on (x : E) (hx : x ∈ sphere3) :
      f x ∈ RudolphBookSatellite.outside (f ∘ T) R ↔ x ∈ RudolphBookSatellite.outside T R := by
    constructor
    · intro p
      refine ⟨hx,?_⟩
      rintro ⟨v,hv,rfl⟩
      exact p.2 ⟨v,hv,rfl⟩
    intro p
    refine ⟨rt hx,?_⟩
    rintro ⟨v,hv,eq⟩
    exact p.2 ⟨v,hv,inj (B.round (show ‖v.2‖ ≤ R from le_of_lt hv)) hx eq⟩
  have cov : RudolphBookSatellite.outside (f ∘ T) R = f '' RudolphBookSatellite.outside T R := by
    ext x
    constructor
    · intro hx
      have a : f (G (1,x)) = x := undo sg (sb hx.1)
      exact ⟨_,(on _ (sphere sg hx.1)).mp (a.symm ▸ hx),a⟩
    rintro ⟨x,hx,rfl⟩
    exact (on _ hx.1).mpr hx
  have hB : RudolphBookSatellite.Tube (f ∘ T) R :=
    ⟨B.pos,ct.comp B.cont B.round,inj.comp B.inj B.round,rt.comp B.round,
      by rw [cov]; exact B.compact.image_of_continuousOn (ct.mono sdiff_subset)⟩
  have sE : Smooth e := fun x hx => ⟨(info x hx).2.1.of_le (by simp),(info x hx).2.2⟩
  have hf : RudolphBook4Frame.Frame l (h.trans e) := by
    have rel (p : E) (hp : p ∈ (h.trans e).source) :
        h.trans e p ∈ sphere3 ↔ p.1 ∈ circle1 := by
      have eq := (info (h p) hp.2).1
      change radiusSq (e (h p)) = 1 ↔ _
      rw [eq]
      exact ⟨H.sphere _ hp.1,H.round _ hp.1⟩
    refine ⟨fun p hp => ⟨H.defined hp,sub (sb (H.round _ (H.defined hp) hp.1))⟩,?_,
      fun p hp => (rel p hp).mpr,fun p hp => (rel p hp).mp,RudolphBook4Frame.compose H.smooth sE⟩
    change (e ∘ h) '' Core = _
    rw [image_comp,H.center,fe,← image_comp]
    exact (show EqOn (atTime F 1 ∘ k) l circle1 from fun _ h => car _ h).image_eq
  have is : ∀ p, i p ∈ sphere3 := fun p =>
    (show i p ∈ RudolphBookSatellite.outside T R by rw [L.cover]; exact Or.inl (mem_range_self _)).1
  have js : ∀ p, j p ∈ sphere3 := fun p =>
    (show j p ∈ RudolphBookSatellite.outside T R by rw [L.cover]; exact Or.inr (mem_range_self _)).1
  let i' : C(PiecesOf W,E) := ⟨f ∘ i,ct.comp_continuous i.continuous is⟩
  let j' : C(P × Circle,E) := ⟨f ∘ j,ct.comp_continuous j.continuous js⟩
  refine ⟨_,_,hB,⟨_,hf,?_⟩,P,top,cp,i',j',⟨?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [read] with c hc
    intro z y hy
    rw [OpenPartialHomeomorph.trans_apply,fe,← hc _ _ hy]
    rfl
  · exact fun _ _ e => L.left (inj (is _) (is _) e)
  · exact fun _ _ e => L.right (inj (js _) (js _) e)
  · rw [cov,L.cover,image_union,← range_comp,← range_comp]
    rfl
  · intro k x u v eq
    obtain ⟨z,hz,hw⟩ := L.seam k x u v (inj (is _) (js _) eq)
    exact ⟨z,hz,fun w y h => congrArg f (hw w y h)⟩
  intro z
  obtain ⟨u,hu⟩ := L.rim z
  exact ⟨u,fun w => congrArg f (hu w)⟩

theorem one : One_Stmt := by
  intro W k T h
  let i : C(PiecesOf W,E) := ⟨fun x => x.2.val,continuous_sigma_iff.mpr
    (fun _ => continuous_subtype_val)⟩
  let F := fun p : Circle × Circle => (p.1,(1/4:ℂ)*p.2)
  have norm (p : Circle × Circle) : ‖(F p).2‖ = 1/4 := by
    simp only [F,norm_mul,Circle.norm_coe]; norm_num
  have mem (p) : F p ∈ solid (1/4) := (norm p).le
  let j : C(Circle × Circle,E) := ⟨W 0 ∘ F,T.cont.comp_continuous
    (show Continuous F by unfold F; fun_prop) mem⟩
  have in_j (p) : j p ∈ RudolphBookSatellite.outside (W 0) (1/4) := by
    refine ⟨T.round (mem p),?_⟩
    rintro ⟨x,xm,eq⟩
    change ‖x.2‖ < 1/4 at xm
    rw [T.inj xm.le (mem p) eq] at xm
    exact (norm p).not_lt xm
  refine ⟨_,_,T,h,Circle,inferInstance,inferInstance,i,j,⟨?_,?_,?_,?_,?_⟩⟩
  · rintro ⟨p,x⟩ ⟨q,y⟩ e
    obtain rfl := Subsingleton.elim p q
    exact congrArg (Sigma.mk p) (Subtype.ext e)
  · rintro ⟨z,v⟩ ⟨y,w⟩ e
    obtain ⟨a,b⟩ := Prod.mk.inj (T.inj (mem (z,v)) (mem (y,w)) e)
    exact Prod.ext a (Circle.ext (mul_left_cancel₀ (by norm_num : (1/4:ℂ) ≠ 0) b))
  · ext x
    constructor
    · exact fun hx => Or.inl ⟨⟨0,x,hx⟩,rfl⟩
    rintro (⟨⟨p,x⟩,rfl⟩|⟨q,rfl⟩)
    · obtain rfl : p = 0 := Subsingleton.elim _ _
      exact x.property
    · exact in_j q
  · intro p x z v e
    obtain rfl : p = 0 := Subsingleton.elim _ _
    exact ⟨z,e,fun _ _ eq => eq⟩
  intro z
  exact ⟨z,fun w => by change face (W 0) z w = _; simp [face,ray]⟩

theorem nil : Nil_Stmt := by
  intro W
  let R := (1/4:ℝ)
  have p : 0 < R := by unfold R; norm_num
  have l : R < 1 := by unfold R; norm_num
  have T := (RudolphBookBasis.base.2 R p l).2.1
  have h : Independent standard initial :=
    independent ⟨T,RudolphBookBasis.base.1⟩ RudolphBook4Model.base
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
  refine ⟨initial,R,T.1,h,↥P,inferInstance,inferInstance,i,j,⟨?_,?_,?_,?_,?_⟩⟩
  · exact fun x => Fin.elim0 x.1
  · rintro ⟨z,w⟩ ⟨y,v⟩ e
    obtain ⟨a,c⟩ := Prod.mk.inj e
    obtain rfl : z = y := Subtype.ext a
    exact Prod.ext rfl (Circle.ext (smul_right_injective ℂ (p.trans_le (bound z)).ne' c))
  · rw [cover]
    ext x
    exact ⟨Or.inr,fun h => h.elim (fun ⟨y,_⟩ => Fin.elim0 y.1) id⟩
  · exact fun k => Fin.elim0 k
  intro z
  let y := Real.sqrt (1 - R^2) • (z:ℂ)
  have n : normSq y = 1 - R^2 := by
    unfold y
    rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),Circle.norm_coe,mul_one,
      Real.sq_sqrt (by nlinarith)]
  have byy : b y = R := by unfold b; rw [n,sub_sub_cancel,Real.sqrt_sq p.le]
  refine ⟨⟨y,n.le⟩,fun w => ?_⟩
  change (y,b y • (w:ℂ)) = (Real.sqrt (1-normSq (R • (w:ℂ))) • (z:ℂ),R • (w:ℂ))
  rw [byy,normSq_eq_norm_sq,RudolphBook4Collar.norm p]

end Frontier.RudolphBook4Atoms
end
