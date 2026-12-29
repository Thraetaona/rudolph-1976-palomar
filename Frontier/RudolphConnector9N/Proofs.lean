module

public import Frontier.RudolphConnector9N.Statements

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
namespace Frontier.RudolphConnector9


open Frontier.RudolphCapPage
open scoped OnePoint

theorem remap : Remap_Stmt := by
  intro S _ m A D h ne y iy
  let a : CoreD := ⟨0,by simp⟩
  have finite (j) : ∃ z : ℂ, (↑z : OnePoint ℂ) = D j origin := by
    have h' := ne j
    cases e : D j origin with
    | infty => exact (h' e).elim
    | coe z => exact ⟨z,rfl⟩
  choose x hx using finite
  have ix : Function.Injective x := by
    intro j k eq
    have e : D j origin = D k origin := by rw [← hx,← hx,eq]
    have he := @h.1 (.inr (j,a)) (.inr (k,a)) e
    exact (Prod.mk.inj (Sum.inr.inj he)).1
  obtain ⟨g,hg⟩ := placePoints ix iy
  refine ⟨g.onePointCongr,rfl,fun j => ?_⟩
  rw [← hx]
  exact congrArg OnePoint.some (hg j)

theorem sphere : Sphere_Stmt := by
  rintro P Y _ _ _ _ m l r ⟨f,F⟩ b i g ii ig rim only y iy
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
  obtain ⟨H,_,hy⟩ := remap A D bij (fun j => OnePoint.coe_ne_infty (d j origin)) y iy
  let N : C(OnePoint ℂ,OnePoint ℂ) := ⟨H,H.continuous⟩
  refine ⟨N.comp A,fun j => N.comp (D j),?_,?_,hy⟩
  · have eq : Sum.elim (⇑(N.comp A)) (fun p : Fin m × CoreD => N.comp (D p.1) (closed p.2)) =
        H ∘ O := by ext x; cases x <;> rfl
    rw [eq]
    exact H.bijective.comp bij
  intro j z
  exact ⟨L (l j z),rfl,congrArg N ((al _).trans
    (congrArg OnePoint.some ((hd j).2 z).symm))⟩

end Frontier.RudolphConnector9
end
