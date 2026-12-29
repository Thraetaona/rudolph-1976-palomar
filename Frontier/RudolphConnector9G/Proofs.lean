module

public import Frontier.RudolphConnector9G.Statements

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


theorem exhaust : Exhaust_Stmt := by
  intro p q W X Y P Q S K _ _ _ _ i j f g t incl J l L R D roots α β δ il ir a b c assigned x
  have cover : J (x,1) ∈ (X ∪ Y) ∪ range t := by
    rw [D.cover]
    exact Or.inr (mem_range_self _)
  have edge (k) (u : Piece W k) (e : incl ⟨k,u⟩ = J (x,1)) :
      (∃ y, x = α y) ∨ (∃ y, x = β y) ∨ ∃ y, x = δ y := by
    obtain ⟨z,hz,_⟩ := D.seam k u x 1 e
    obtain ⟨v,hv,eq⟩ := roots k z 1
    have eqv : v = u := Subtype.ext (hv.trans hz.symm)
    subst v
    have xe : x = l k z := (Prod.mk.inj (D.right (e.symm.trans eq))).1
    rw [xe]
    exact (assigned k z).imp_right Or.inl
  rw [L.cover,R.cover] at cover
  rcases cover with (((⟨⟨k,u⟩,h⟩|⟨⟨y,w⟩,h⟩)|(⟨⟨k,u⟩,h⟩|⟨⟨y,w⟩,h⟩))|⟨⟨y,w⟩,h⟩)
  · exact edge _ u ((il k u).trans h)
  · exact Or.inl ⟨y,(Prod.mk.inj (D.right ((a y w).trans h).symm)).1⟩
  · exact edge _ u ((ir k u).trans h)
  · exact Or.inr (Or.inl ⟨y,(Prod.mk.inj (D.right ((b y w).trans h).symm)).1⟩)
  exact Or.inr (Or.inr ⟨y,(Prod.mk.inj (D.right ((c y w).trans h).symm)).1⟩)

theorem fork : Fork_Stmt := by
  rintro P Q S _ _ _ _ _ _ p q l a m b ⟨f,H⟩ ⟨g,J⟩ r T U F G c e hr sm wt wu L B
    i j k z h ii ij ik ih im jm ia jb kh zh all
  let R := Real.sqrt (1-r^2)
  have hp : 0 < R := Real.sqrt_pos.mpr (by nlinarith)
  have he : R^2 = 1-r^2 := Real.sq_sqrt (by nlinarith)
  let _ := (strip (η := 1/4/2) (show 1-r^2 < 1 by nlinarith)).1
  let sigma : C(Middle r,ℂ) := ⟨_,continuous_subtype_val⟩
  have no (x y) : i x ≠ j y := by
    intro eq
    have hx := im x
    have hy := jm y
    rw [eq,L.1.1.image] at hx
    rw [B.1.1.image] at hy
    have h₁ : 1/4/2 ≤ 1*(h (j y)).1.im := hx.2
    have h₂ : 1/4/2 ≤ -1*(h (j y)).1.im := hy.2
    linarith
  obtain ⟨ia',ca,ra⟩ := region H hr sm L.2.1.1
  obtain ⟨ib',cb,rb⟩ := region J hr sm B.2.1.1
  have sep (x y) : draw r c f x ≠ draw r e g y := by
    intro ee
    have l := ((ra _).mp ⟨x,ee⟩).2
    have t := ((rb _).mp ⟨y,rfl⟩).2
    linarith
  have x₁ (x) (y : Middle r) :
      place i (Fin.castAdd q) x = Sum.inl (k y) ↔ draw r c f x = sigma y :=
    overlap H hr sm L (Fin.castAdd q) ii ih im ia y.val y.property.1
      (by rw [one_mul]; exact y.property.2.2) (k y) (kh y) x
  have x₂ (x) (y : Middle r) :
      place j (Fin.natAdd p) x = Sum.inl (k y) ↔ draw r e g x = sigma y :=
    overlap J hr sm B (Fin.natAdd p) ij ih jm jb y.val y.property.1
      (by rw [neg_one_mul]; exact neg_le.mp y.property.2.1) (k y) (kh y) x
  obtain ⟨d,id',cd,d₁,d₂,d₃,onto⟩ :=
    pasteThree (c := sigma) ii ij ik no all ia' ib' Subtype.val_injective ca cb sep x₁ x₂
  have image (y) : y ∈ range d ↔ normSq y ≤ 1-r^2 := by
    rw [onto]
    constructor
    · rintro (h|h|⟨x,rfl⟩)
      · exact ((ra _).mp h).1
      · exact ((rb _).mp h).1
      exact x.property.1
    intro hy
    rcases le_total (1/4/2) y.im with up|up
    · exact Or.inl ((ra _).mpr ⟨hy,by rw [one_mul]; exact up⟩)
    right
    rcases le_total y.im (-(1/4/2)) with low|low
    · exact Or.inl ((rb _).mpr ⟨hy,by rw [neg_one_mul]; linarith⟩)
    exact Or.inr ⟨⟨y,hy,low,up⟩,rfl⟩
  have rim (v) : d (.inl (z v)) = edgePoint r v := by
    let u := edgePoint r v
    have n := edge_norm hr sm v
    have level : u.im = R*(v:ℂ).im := by simp [u,edgePoint,R]
    rcases le_total (1/4/2) u.im with top|top
    · have sign : 0 ≤ (v:ℂ).im := nonneg_of_mul_nonneg_right
        (by rw [← level]; linarith) hp
      have high : 1/4/2 ≤ 1*u.im := by rw [one_mul]; exact top
      have eq : z v = i (a v) := ih (by
        rw [zh,ia,(L.1.2 v 1).1 high]
        simp [ray,joint,sign])
      rw [eq]
      change d (place i (Fin.castAdd q) (.inl (a v))) = _
      rw [d₁,draw,H.edge]
      exact (L.2.1.2 u n).1 high
    rcases le_total u.im (-(1/4/2)) with bot|bot
    · have sign : ¬ 0 ≤ (v:ℂ).im := fun h => by linarith [mul_nonneg hp.le h]
      have low : 1/4/2 ≤ -1*u.im := by linarith
      have eq : z v = j (b v) := ih (by
        rw [zh,jb,(B.1.2 v 1).1 low]
        simp [ray,joint,sign])
      rw [eq]
      change d (place j (Fin.natAdd p) (.inl (b v))) = _
      rw [d₂,draw,J.edge]
      exact (B.2.1.2 u n).1 low
    let y : Middle r := ⟨u,n.le,bot,top⟩
    have eq : z v = k y := by
      apply ih
      rw [zh,kh]
      have init := RudolphSplice5Window.radial hr sm v 1
      have low : (ray initial (v,1) r).1 = u := congrArg Prod.fst init
      have std : ray (joint T U) (v,1) r = ray initial (v,1) r := by
        unfold ray joint
        split
        · exact wt _ (tip_norm (v,1) hr.le).le (Or.inl (by
            change 1*(ray initial (v,1) r).1.im ≤ 1/4
            rw [low]
            linarith))
        exact wu _ (tip_norm (v,1) hr.le).le (Or.inl (by
          change -1*(ray initial (v,1) r).1.im ≤ 1/4
          rw [low]
          linarith))
      exact std.trans init
    rw [eq]
    exact d₃ y
  let D (x) := R⁻¹ • d x
  have rescale : Function.Injective D := fun x y eq =>
    id' (smul_right_injective ℂ (inv_ne_zero hp.ne') eq)
  have cont : Continuous (fun x => D (.inl x)) :=
    (show Continuous (fun _ : S => R⁻¹) from continuous_const).smul cd
  refine ⟨D,rescale,?_,?_,cont,?_,?_⟩
  · intro x
    apply (scales hp _).1.mp
    unfold D
    rw [he,smul_inv_smul₀ hp.ne']
    exact (image _).mp ⟨x,rfl⟩
  · intro y hy
    have mem := (scales hp y).1.mpr hy
    rw [he] at mem
    obtain ⟨x,hx⟩ := (image _).mpr mem
    exact ⟨x,by unfold D; rw [hx,inv_smul_smul₀ hp.ne']⟩
  · intro v
    unfold D
    rw [rim]
    exact inv_smul_smul₀ hp.ne' _
  intro u
  induction u using Fin.addCases with
  | left t =>
    obtain ⟨v,hv,h₀⟩ := H.fill t
    have cv := L.2.1.1.cont
    refine ⟨⟨fun x => R⁻¹ • c (R • v x),by fun_prop⟩,?_,?_⟩
    · intro w
      change R⁻¹ • c (R • v (closed w)) = R⁻¹ • d (place i (Fin.castAdd q) (.inr (t,w)))
      rw [d₁,hv]
      rfl
    intro w
    rw [Fin.append_left]
    change R⁻¹ • c (R • v (unit w)) = R⁻¹ • d (place i (Fin.castAdd q) (.inl (l t w)))
    rw [d₁,h₀]
    rfl
  | right t =>
    obtain ⟨v,hv,h₀⟩ := J.fill t
    have cv := B.2.1.1.cont
    refine ⟨⟨fun x => R⁻¹ • e (R • v x),by fun_prop⟩,?_,?_⟩
    · intro w
      change R⁻¹ • e (R • v (closed w)) = R⁻¹ • d (place j (Fin.natAdd p) (.inr (t,w)))
      rw [d₂,hv]
      rfl
    intro w
    rw [Fin.append_right]
    change R⁻¹ • e (R • v (unit w)) = R⁻¹ • d (place j (Fin.natAdd p) (.inl (m t w)))
    rw [d₂,h₀]
    rfl

end Frontier.RudolphConnector9
end
