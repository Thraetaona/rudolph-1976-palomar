module

public import Frontier.RudolphConnector9B.Statements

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

theorem band : Band_Stmt := by
  let U : C(Ann,ℂ) := ⟨fun x => ((1+(x.1:ℝ))/2) • (x.2:ℂ),by fun_prop⟩
  have hn (x : Ann) : ‖U x‖ = (1+(x.1:ℝ))/2 := by
    change ‖((1+(x.1:ℝ))/2) • (x.2:ℂ)‖ = _
    rw [norm_smul_of_nonneg (by linarith [x.1.property.1] : 0 ≤ (1+(x.1:ℝ))/2),
      Circle.norm_coe,mul_one]
  refine ⟨U,?_,fun z => ?_,fun z => ?_,hn,?_⟩
  · rintro ⟨t,z⟩ ⟨s,w⟩ h
    have ht := congrArg (fun z : ℂ => ‖z‖) h
    rw [hn,hn] at ht
    have e : t = s := Subtype.ext (by dsimp at ht; linarith)
    subst s
    exact Prod.ext rfl (Circle.ext (smul_right_injective ℂ
      (show (1+(t:ℝ))/2 ≠ 0 by linarith [t.property.1]) h))
  · change ((1+((0:I):ℝ))/2) • (z:ℂ) = _
    simp
  · change ((1+((1:I):ℝ))/2) • (z:ℂ) = _
    norm_num
  intro v lo hi
  let t : I := ⟨2*‖v‖-1,by constructor <;> linarith⟩
  refine ⟨(t,direction v),?_⟩
  change ((1+(t:ℝ))/2) • (direction v:ℂ) = _
  rw [show (1+(t:ℝ))/2 = ‖v‖ by dsimp [t]; ring,decompose]

theorem collar : Collar_Stmt := by
  rintro m P S _ _ _ _ l r ⟨f,F⟩ i j ii ij cov eq
  obtain ⟨U,iu,lo,hi,norm,sur⟩ := band
  let d := (1/2 : ℝ)
  have dp : 0 < d := by norm_num [d]
  let A : C(P,ℂ) := ⟨fun x => d • f (.inl x),(show Continuous (fun _ : P => d) from continuous_const).smul F.cont⟩
  obtain ⟨G,a,b⟩ := paste i j i.continuous j.continuous ii ij cov A U (by
    rintro x ⟨t,z⟩ h
    obtain ⟨rfl,rfl⟩ := (eq x t z).mp h
    change d • f (.inl (r z)) = _
    rw [F.edge,lo])
  let g : Hull S m → ℂ := Sum.elim (⇑G) (fun x => d • f (.inr x))
  let I₀ : Hull P m → Hull S m := Sum.map i id
  let J : Ann → Hull S m := fun x => .inl (j x)
  have old (x) : g (I₀ x) = d • f x := by
    cases x with
    | inl x => exact a x
    | inr x => rfl
  have new (x) : g (J x) = U x := b x
  have small (x) : ‖d • f x‖ ≤ d := by
    rw [norm_smul_of_nonneg dp.le]
    exact mul_le_of_le_one_right dp.le (F.mem _)
  have cross (x y) (e : g (I₀ x) = g (J y)) : I₀ x = J y := by
    obtain ⟨t,z⟩ := y
    rw [old,new] at e
    have k := small x
    rw [e,norm] at k
    have zt : t = 0 := Subtype.ext (by dsimp [d] at k; change (t:ℝ) = 0; linarith [t.property.1])
    subst t
    rw [lo] at e
    have xe := F.inj (show f x = f (.inl (r z)) from
      (smul_right_injective ℂ dp.ne' e).trans (F.edge z).symm)
    subst x
    exact congrArg Sum.inl ((eq _ _ _).mpr ⟨rfl,rfl⟩)
  have all (x : Hull S m) : (∃ y, x = I₀ y) ∨ ∃ y, x = J y := by
    rcases x with x|x
    · rcases cov x with ⟨y,rfl⟩|⟨y,rfl⟩
      · exact Or.inl ⟨.inl y,rfl⟩
      exact Or.inr ⟨y,rfl⟩
    exact Or.inl ⟨.inr x,rfl⟩
  refine ⟨g,?_,?_,?_,G.continuous,fun z => (b (1,z)).trans (hi z),?_⟩
  · intro x y e
    rcases all x with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rcases all y with ⟨y,rfl⟩|⟨y,rfl⟩
    · rw [old,old] at e
      exact congrArg I₀ (F.inj (smul_right_injective ℂ dp.ne' e))
    · exact cross _ _ e
    · exact (cross _ _ e.symm).symm
    rw [new,new] at e
    exact congrArg J (iu e)
  · intro x
    rcases all x with ⟨x,rfl⟩|⟨x,rfl⟩
    · rw [old]
      exact (small x).trans (by norm_num [d])
    rw [new,norm]
    linarith [x.1.property.2]
  · intro z hz
    rcases le_total ‖z‖ d with m|m
    · have hn : ‖d⁻¹ • z‖ ≤ 1 := by
        rw [norm_smul_of_nonneg (inv_pos.mpr dp).le,inv_mul_le_iff₀ dp,mul_one]
        exact m
      obtain ⟨x,hx⟩ := F.onto _ hn
      exact ⟨I₀ x,by rw [old,hx,smul_inv_smul₀ dp.ne']⟩
    obtain ⟨x,hx⟩ := sur z m hz
    exact ⟨J x,(new x).trans hx⟩
  intro k
  obtain ⟨v,c,e⟩ := F.fill k
  refine ⟨⟨fun x => d • v x,by fun_prop⟩,
    fun z => congrArg (d • ·) (c z),fun z => ?_⟩
  exact (congrArg (d • ·) (e z)).trans (a (l k z)).symm

theorem fusion : Fusion_Stmt := by
  intro m W T R e a P S _ _ _ _ i j l r L rim plan j' q B F inj f g hf hg cov
  have left : Function.Injective f := fun x y h =>
    (Prod.mk.inj (L.right ((hf x 1).symm.trans (by rw [h,hf])))).1
  have right : Function.Injective g := fun x y h =>
    (Prod.mk.inj (B.inj ((hg x 1).symm.trans (by rw [h,hg])))).1
  refine collar plan f g left right ?_ ?_
  · intro x
    rcases cov x with ⟨y,h⟩|⟨y,h⟩
    · exact Or.inl ⟨y,(Prod.mk.inj (inj ((h 1).trans (hf y 1).symm))).1⟩
    exact Or.inr ⟨y,(Prod.mk.inj (inj ((h 1).trans (hg y 1).symm))).1⟩
  intro x t z
  have start : f (r z) = g (0,z) := (Prod.mk.inj (inj
    ((hf _ 1).trans ((rim _ _).trans ((B.start _ _).symm.trans (hg _ _).symm))))).1
  constructor
  · intro h
    have ht : t = 0 := (B.endcap t z 1).mp (by
      rw [← hg,← h,hf,L.cover]
      exact Or.inr (mem_range_self _))
    subst t
    exact ⟨rfl,left (h.trans start.symm)⟩
  rintro ⟨rfl,rfl⟩
  exact start

end Frontier.RudolphConnector9
end
