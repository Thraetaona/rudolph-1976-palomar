module

public import Frontier.RudolphPlaced9.Statements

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
open Frontier.RudolphForest8
namespace Frontier.RudolphPlaced9

open Frontier.RudolphFilled Frontier.RudolphDiskExterior Frontier.RudolphCapPage
  Frontier.RudolphDisk8

open Frontier.RudolphConnector9 (CoreD Hull closed unit origin Domain outsideChart
  horizontal vertical interpolate)
open Frontier.RudolphAffine9 (Planar Linked9)
open scoped OnePoint


theorem flat {m : ℕ} {u : Fin m → ℝ} (inj : Function.Injective u) (v : Fin m → ℝ) :
    ∃ f : C(ℝ,ℝ), ∀ j, ∀ᶠ t in 𝓝 (u j), f t = v j := by
  classical
  have each (j : Fin m) : ∃ g : C(ℝ,ℝ), ∀ i, ∀ᶠ t in 𝓝 (u i), g t = if i = j then 1 else 0 := by
    obtain ⟨p,hp⟩ := RudolphConnector9.interpolate inj (fun i => if i = j then 1 else 0)
    let g : C(ℝ,ℝ) := ⟨fun t => max 0 (min 1 (4*p t-1)),by fun_prop⟩
    refine ⟨g,fun i => ?_⟩
    by_cases eq : i = j
    · rw [show (if i = j then (1:ℝ) else 0) = 1 by simp [eq]]
      filter_upwards [p.continuous.continuousAt.eventually
        (Ioi_mem_nhds (show 1/2 < p (u i) by norm_num [hp,eq]))] with t ht
      change 1/2 < p t at ht
      change max 0 (min 1 (4*p t-1)) = 1
      rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
    rw [show (if i = j then (1:ℝ) else 0) = 0 by simp [eq]]
    filter_upwards [p.continuous.continuousAt.eventually
      (Iio_mem_nhds (show p (u i) < 1/4 by norm_num [hp,eq]))] with t ht
    change p t < 1/4 at ht
    change max 0 (min 1 (4*p t-1)) = 0
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  choose g hg using each
  refine ⟨⟨fun t => ∑ j, g j t * v j,by fun_prop⟩,?_⟩
  intro i
  filter_upwards [eventually_all.mpr (fun j => hg j i)] with t ht
  change ∑ j, g j t * v j = v i
  simp [ht]

theorem together {m : ℕ} {x y : Fin m → ℂ} (ix : Function.Injective x)
    (iy : Function.Injective y) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ a b, h (a+b) = h a + h b) ∧
        Function.Injective (fun j => (h (x j)).re) ∧ Function.Injective (fun j => (h (y j)).re) := by
  let bad := fun (z : Fin m → ℂ) (p : Fin m × Fin m) =>
    ((z p.2).re - (z p.1).re) / ((z p.1).im - (z p.2).im)
  obtain ⟨d,hd⟩ := Infinite.exists_notMem_finset ((Finset.univ.image (bad x)) ∪
    (Finset.univ.image (bad y)))
  let f : C(ℝ,ℝ) := ⟨fun y => d*y,by fun_prop⟩
  have good (z : Fin m → ℂ) (hz : Function.Injective z) (ok : d ∉ Finset.univ.image (bad z)) :
      Function.Injective (fun j => (horizontal f (z j)).re) := by
    intro i j e
    change (z i + (f (z i).im:ℂ)).re = (z j + (f (z j).im:ℂ)).re at e
    simp only [add_re,ofReal_re,f,ContinuousMap.coe_mk] at e
    by_cases g : (z i).im = (z j).im
    · rw [g] at e
      exact hz (Complex.ext (add_right_cancel e) g)
    apply False.elim
    apply ok
    refine Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,?_⟩
    change ((z j).re-(z i).re)/((z i).im-(z j).im) = d
    rw [div_eq_iff (sub_ne_zero.mpr g)]
    linarith
  refine ⟨horizontal f,?_,good x ix (fun h => hd (Finset.mem_union.mpr (.inl h))),
    good y iy (fun h => hd (Finset.mem_union.mpr (.inr h)))⟩
  intro a b
  change (a+b) + (f (a+b).im : ℂ) = (a + (f a.im : ℂ)) + (b + (f b.im : ℂ))
  simp only [f,ContinuousMap.coe_mk,add_im,mul_add,ofReal_add]
  abel

def site {m : ℕ} (j : Fin m) : ℂ := ⟨j.val,j.val⟩

theorem align {m : ℕ} {x : Fin m → ℂ} (ix : Function.Injective (fun j => (x j).re)) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ j, Translate h (x j) (site j) := by
  have inj : Function.Injective (fun j : Fin m => (j.val:ℝ)) := by
    intro i j e
    exact Fin.ext (Nat.cast_injective e)
  obtain ⟨f,hf⟩ := flat ix (fun j => (j.val:ℝ) - (x j).im)
  obtain ⟨g,hg⟩ := flat inj (fun j => (j.val:ℝ) - (x j).re)
  refine ⟨(vertical f).trans (horizontal g),fun j => ?_⟩
  have a : Tendsto (fun t : ℂ => (x j+t).re) (𝓝 0) (𝓝 (x j).re) := by
    simpa using (show Continuous (fun t : ℂ => (x j+t).re) by fun_prop).tendsto 0
  have b : Tendsto (fun t : ℂ => (j.val:ℝ)+t.im) (𝓝 0) (𝓝 (j.val:ℝ)) := by
    simpa using (show Continuous (fun t : ℂ => (j.val:ℝ)+t.im) by fun_prop).tendsto 0
  filter_upwards [a.eventually (hf j),b.eventually (hg j)] with t h k
  change f (x j+t).re = (j.val:ℝ) - (x j).im at h
  change g ((j.val:ℝ)+t.im) = (j.val:ℝ) - (x j).re at k
  let v := x j+t + (f (x j+t).re:ℂ)*Complex.I
  have vi : v.im = (j.val:ℝ)+t.im := by unfold v; rw [h]; simp; ring
  change v + (g v.im : ℂ) = site j + t
  rw [vi,k]
  apply Complex.ext
  · simp [site,v]; ring
  simp [vi,site]

theorem place : Place_Stmt := by
  intro m x y ix iy
  obtain ⟨L,add,ax,ay⟩ := together ix iy
  obtain ⟨f,hf⟩ := align (x := L ∘ x) ax
  obtain ⟨g,hg⟩ := align (x := L ∘ y) ay
  have L0 : L 0 = 0 := by
    have e := add 0 0
    rw [zero_add] at e
    exact add_left_cancel ((add_zero (L 0)).trans e) |>.symm
  have ct : Tendsto L (𝓝 0) (𝓝 0) := by simpa [L0] using L.continuous.tendsto 0
  refine ⟨(L.trans f).trans (L.trans g).symm,fun j => ?_⟩
  filter_upwards [ct.eventually (hf j),ct.eventually (hg j)] with t h k
  change (L.trans g).symm (f (L (x j+t))) = y j+t
  apply (L.trans g).symm_apply_eq.mpr
  rw [Homeomorph.trans_apply,add,add]
  exact h.trans k.symm

theorem sphere : Sphere_Stmt := by
  rintro P Y _ _ _ _ m l r ⟨f,F,form⟩ b i g ii ig rim only y iy
  have cp : CompactSpace ↥disk2 := by
    rw [← isCompact_iff_compactSpace]
    have eq : disk2 = Metric.closedBall (0:ℂ) 1 := by ext; simp [disk2]
    rw [eq]
    exact isCompact_closedBall _ _
  obtain ⟨v,iv,_,vr,vm⟩ := outsideChart b
  let S := range i ∪ range g
  let L : C(P,↥S) := ⟨fun x => ⟨i x,Or.inl ⟨x,rfl⟩⟩,by fun_prop⟩
  let R : C(↥disk2,↥S) := ⟨fun x => ⟨g x,Or.inr ⟨x,rfl⟩⟩,by fun_prop⟩
  have ri (z) : L (r (RudolphCapPage.orient b z)) = R (unit z) := Subtype.ext (rim z)
  have cov (x : ↥S) : (∃ t, x = L t) ∨ ∃ z, x = R z := by
    rcases x.property with ⟨t,h⟩|⟨t,h⟩
    · exact Or.inl ⟨t,Subtype.ext h.symm⟩
    exact Or.inr ⟨t,Subtype.ext h.symm⟩
  have left : Function.Injective L := fun _ _ e => ii (congrArg Subtype.val e)
  have right : Function.Injective R := fun _ _ e => ig (congrArg Subtype.val e)
  let u : C(P,OnePoint ℂ) := ⟨_,OnePoint.continuous_coe.comp F.cont⟩
  obtain ⟨A,al,ar⟩ := paste L R L.continuous R.continuous left right cov u v (by
    intro x w e
    have hw := only x w (congrArg Subtype.val e)
    let z : Circle := ⟨w.val,by
      change w.val ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere,dist_zero_right]
      exact hw⟩
    have eq : x = r (RudolphCapPage.orient b z) := left (e.trans (ri z).symm)
    rw [eq]
    exact (congrArg OnePoint.some (F.edge _)).trans (vr z).symm)
  choose d hd using F.fill
  let D (j) : C(↥disk2,OnePoint ℂ) := ⟨_,OnePoint.continuous_coe.comp (d j).continuous⟩
  let O : Hull ↥S m → OnePoint ℂ := Sum.elim (⇑A) (fun p => D p.1 (closed p.2))
  let I₀ : Hull P m → Hull ↥S m := Sum.map L id
  let J : CoreD → Hull ↥S m := fun z => .inl (R (closed z))
  have oi (x) : O (I₀ x) = ↑(f x) := by
    rcases x with x|⟨k,z⟩
    · exact al x
    exact congrArg OnePoint.some ((hd k).1 z)
  have oj (z) : O (J z) = v (closed z) := ar _
  have all (x : Hull ↥S m) : (∃ u, x = I₀ u) ∨ ∃ z, x = J z := by
    rcases x with x|x
    · rcases cov x with ⟨x,rfl⟩|⟨w,rfl⟩
      · exact Or.inl ⟨.inl x,rfl⟩
      have hw : ‖w.val‖ ≤ 1 := w.property
      rcases hw.eq_or_lt with hw|hw
      · let z : Circle := ⟨w.val,by
          change w.val ∈ Metric.sphere (0:ℂ) 1
          rw [Metric.mem_sphere,dist_zero_right]
          exact hw⟩
        exact Or.inl ⟨.inl (r (RudolphCapPage.orient b z)),congrArg Sum.inl (ri z).symm⟩
      exact Or.inr ⟨⟨_,hw⟩,rfl⟩
    exact Or.inl ⟨.inr x,rfl⟩
  have cross (x z) : O (I₀ x) ≠ O (J z) := by
    intro e
    rw [oi,oj] at e
    exact ((vm _).mp ⟨z,rfl⟩) ⟨f x,F.mem x,e⟩
  have bij : Function.Bijective O := by
    constructor
    · intro x w e
      rcases all x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases all w with ⟨w,rfl⟩|⟨w,rfl⟩
      · rw [oi,oi,OnePoint.coe_eq_coe] at e
        exact congrArg I₀ (F.inj e)
      · exact (cross _ _ e).elim
      · exact (cross _ _ e.symm).elim
      rw [oj,oj] at e
      exact congrArg J (Subtype.ext (congrArg (fun a : ↥disk2 => a.val) (iv e)))
    intro z
    by_cases good : ∃ a : ℂ, ‖a‖ ≤ 1 ∧ (↑a : OnePoint ℂ) = z
    · obtain ⟨a,ha,rfl⟩ := good
      obtain ⟨x,hx⟩ := F.onto a ha
      exact ⟨I₀ x,by rw [oi,hx]⟩
    obtain ⟨x,hx⟩ := (vm z).mpr good
    exact ⟨J x,(oj x).trans hx⟩
  let o : CoreD := ⟨0,by simp⟩
  let points (t : Fin m) := f (.inr (t,o))
  have ip : Function.Injective points := fun _ _ e => (Prod.mk.inj (Sum.inr.inj (F.inj e))).1
  obtain ⟨h,ht⟩ := place ip iy
  let H := h.onePointCongr
  have hy (j) : H (D j origin) = ↑(y j) := by
    have hv : D j origin = ↑(points j) := oi (.inr (j,o))
    rw [hv]
    have et : h (points j + 0) = y j + 0 := (ht j).self_of_nhds
    rw [add_zero,add_zero] at et
    exact congrArg OnePoint.some et
  let N : C(OnePoint ℂ,OnePoint ℂ) := ⟨H,H.continuous⟩
  refine ⟨N.comp A,fun j => N.comp (D j),?_,?_,hy,?_⟩
  · have eq : Sum.elim (⇑(N.comp A)) (fun p : Fin m × CoreD => N.comp (D p.1) (closed p.2)) =
        H ∘ O := by ext x; cases x <;> rfl
    rw [eq]
    exact H.bijective.comp bij
  · intro j z
    exact ⟨L (l j z),rfl,congrArg N ((al _).trans
      (congrArg OnePoint.some ((hd j).2 z).symm))⟩
  intro j
  obtain ⟨a,b',nz,law⟩ := form j
  refine ⟨b',nz,?_⟩
  have ea : points j = a := by
    change f (.inr (j,o)) = a
    rw [(law o (by simp [o])).1]
    simp [o]
  have ct : Tendsto (fun z : CoreD => b'*z.val) (𝓝 o) (𝓝 0) := by
    simpa [o] using (show Continuous (fun z : CoreD => b'*z.val) by fun_prop).tendsto o
  have hl : ∀ᶠ z in 𝓝 o, ‖z.val‖ < 1/2 := by
    exact (show Continuous (fun z : CoreD => ‖z.val‖) by fun_prop).continuousAt.eventually
      (Iio_mem_nhds (show ‖o.val‖ < 1/2 by simp [o]))
  filter_upwards [ct.eventually (ht j),hl] with z hz hsmall
  have he : D j (closed z) = ↑(f (.inr (j,z))) := oi (.inr (j,z))
  change H (D j (closed z)) = _
  rw [he,(law z hsmall.le).1,← ea]
  exact congrArg OnePoint.some hz

theorem pin : Pin_Stmt := by
  intro m W d e a ρ s P _ _ i j A Q B tube ha lt L fit linked H law cap Y _ J
  let _ : T2Space Y := J.isEmbedding.t2Space
  let pr (y : Y) := (J y).val.val.val
  have ipr : Function.Injective pr := fun _ _ he => J.injective
    (Subtype.ext (Subtype.ext (Subtype.ext he)))
  obtain ⟨l,f,roots,coord,pinned⟩ := RudolphDisk8.pin L fit (RudolphConnector9.forgetLink (RudolphAffine9.forget linked)) H law J
  refine ⟨l,f,roots,coord,pinned,?_⟩
  obtain ⟨l',r,U,b,rs,_,_,tight,pic⟩ := linked
  have eq : l = l' := by
    funext k
    apply ContinuousMap.ext
    intro z
    obtain ⟨x,hx,ix⟩ := roots k z 1
    obtain ⟨y,hy,iy⟩ := rs k z 1
    have ex : x = y := Subtype.ext (hx.trans hy.symm)
    subst y
    exact (Prod.mk.inj (L.right (ix.symm.trans iy))).1
  subst l'
  let g : C(↥disk2,Y) := ⟨fun z => J.symm (H (Quot.mk _ (.inr z))),J.symm.continuous.comp
    (H.continuous.comp (continuous_quot_mk.comp continuous_inr))⟩
  have cf (x) : pr (f x) = j (x,1) := coord x
  have cg (z) : pr (g z) = e (z.val,(a:ℂ)) := by
    simp only [pr,g,ContinuousMap.coe_mk,J.apply_symm_apply]
    simpa [B.flow.start,cis_zero,RudolphCapPage.orient] using cap z 0
  have src (z : ↥disk2) : (z.val,(a:ℂ)) ∈ e.source := by
    apply tube.band
    exact ⟨z.property,by rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,
      Real.norm_of_nonneg ha.le]; exact lt.le⟩
  have injf : Function.Injective f := fun x y he =>
    (Prod.mk.inj (L.right ((cf x).symm.trans ((congrArg pr he).trans (cf y))))).1
  have injg : Function.Injective g := fun x y he =>
    Subtype.ext (Prod.mk.inj (e.injOn (src x) (src y)
      ((cg x).symm.trans ((congrArg pr he).trans (cg y))))).1
  have domain : Domain j e a pr = range f ∪ range g := by
    ext y
    constructor
    · rintro (⟨x,hx⟩|⟨z,hz⟩)
      · exact Or.inl ⟨x,ipr ((cf _).trans hx.symm)⟩
      exact Or.inr ⟨z,ipr ((cg _).trans hz.symm)⟩
    rintro (⟨x,rfl⟩|⟨z,rfl⟩)
    · exact Or.inl ⟨x,cf x⟩
    exact Or.inr ⟨z,cg z⟩
  change Globe (Domain j e a pr) _
  rw [domain]
  refine sphere (b := b) pic f g injf injg ?_ ?_
  · intro z
    apply ipr
    rw [cf,cg]
    change j (U (1,RudolphCapPage.orient b z),1) = e (z,(a:ℂ))
    simpa [ringAt,RudolphCapPage.orient,Complex.real_smul] using tight z 1
  intro x z eq
  apply (tube.sphere _ (src z)).mp
  have mem : j (x,1) ∈ outer e a := by rw [L.cover]; exact Or.inr (mem_range_self _)
  rw [← cg,← eq,cf]
  exact mem.1

end Frontier.RudolphPlaced9
end
