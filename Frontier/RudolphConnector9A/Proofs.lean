module

public import Frontier.RudolphConnector9A.Statements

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

theorem scales : Radial_Stmt := by
  intro R hp z
  rw [normSq_eq_norm_sq,norm_smul_of_nonneg hp.le,mul_pow,
    mul_le_iff_le_one_right (sq_pos_of_pos hp),mul_eq_left₀ (sq_pos_of_pos hp).ne']
  exact ⟨by constructor <;> intro h <;> nlinarith [norm_nonneg z],
    by constructor <;> intro h <;> nlinarith [norm_nonneg z]⟩

theorem forgetGrove {m : ℕ} {W : Fin m → Chart} {k} (b : Grove9 W k) : Grove W k := by
  obtain ⟨T,R,t,h,P,top,cp,i,j,l,r,L,roots,rim,ord,_⟩ := b
  exact ⟨T,R,t,h,P,top,cp,i,j,l,r,L,roots,rim,ord⟩

theorem single : Planar (fun _ : Fin 1 => ContinuousMap.id Circle) (ContinuousMap.id Circle) := by
  let f : Hull Circle 1 → ℂ := Sum.elim (fun x => x) (fun x => x.2.val)
  refine ⟨f,?_,?_,?_,continuous_subtype_val,fun _ => rfl,
    fun _ => ⟨⟨_,continuous_subtype_val⟩,fun _ => rfl,fun _ => rfl⟩⟩
  · have no (x : Circle) (v : CoreD) : (x:ℂ) ≠ v.val := by
      intro e
      have t := Circle.norm_coe x
      rw [e] at t
      exact v.property.ne t
    rintro (x|⟨i,x⟩) (y|⟨j,y⟩) e
    · exact congrArg Sum.inl (Circle.ext e)
    · exact (no x y e).elim
    · exact (no y x e.symm).elim
    exact congrArg Sum.inr (Prod.ext (Subsingleton.elim i j) (Subtype.ext e))
  · rintro (x|⟨i,x⟩)
    · exact (Circle.norm_coe x).le
    exact x.property.le
  intro z hz
  rcases hz.eq_or_lt with h|h
  · exact ⟨.inl ⟨z,by simpa [Submonoid.unitSphere,Metric.mem_sphere] using h⟩,rfl⟩
  exact ⟨.inr (0,⟨z,h⟩),rfl⟩

theorem empty {R : ℝ} (p : 0 < R) (l : R < 1) :
    let X := {z : ℂ | normSq z ≤ 1 - R^2}
    ∀ {r : C(Circle,↥X)}, (∀ z, (r z).val = Real.sqrt (1-R^2) • (z:ℂ)) →
      Planar (m := 0) Fin.elim0 r := by
  intro X r hr
  let a := Real.sqrt (1-R^2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by nlinarith)
  have ae : a^2 = 1-R^2 := Real.sq_sqrt (by nlinarith)
  let f : Hull ↥X 0 → ℂ := Sum.elim (fun x => a⁻¹ • x.val) (fun u => Fin.elim0 u.1)
  refine ⟨f,?_,?_,?_,(show Continuous (fun x : ↥X => a⁻¹ • x.val) by fun_prop),?_,fun i => Fin.elim0 i⟩
  · rintro (x|⟨i,_⟩) (y|⟨j,_⟩) e
    · exact congrArg Sum.inl (Subtype.ext (smul_right_injective ℂ (inv_ne_zero ha.ne') e))
    · exact Fin.elim0 j
    · exact Fin.elim0 i
    exact Fin.elim0 i
  · rintro (x|⟨i,_⟩)
    · apply (scales ha _).1.mp
      change normSq (a • (a⁻¹ • x.val)) ≤ _
      rw [smul_inv_smul₀ ha.ne',ae]
      exact x.property
    exact Fin.elim0 i
  · intro z hz
    have m := (scales ha z).1.mpr hz
    rw [ae] at m
    exact ⟨.inl ⟨a • z,m⟩,inv_smul_smul₀ ha.ne' z⟩
  intro z
  change a⁻¹ • (r z).val = _
  rw [hr]
  exact inv_smul_smul₀ ha.ne' _

theorem move : Move_Stmt := by
  rintro M m W k l iso ⟨T,R,t,h,P,top,cp,i,j,L,r,B,roots,rim,ord,plan⟩
  obtain ⟨f,ct,inj,cov,t',h'⟩ := M iso t h
  have a (x) : i x ∈ outside T R := by rw [B.cover]; exact Or.inl (mem_range_self _)
  have b (x) : j x ∈ outside T R := by rw [B.cover]; exact Or.inr (mem_range_self _)
  let i' : C(PiecesOf W,E) := ⟨f ∘ i,ct.comp_continuous i.continuous a⟩
  let j' : C(P × Circle,E) := ⟨f ∘ j,ct.comp_continuous j.continuous b⟩
  have edge (z w) : j' (r z,w) = ray (f ∘ T) (z,w) R := congrArg f (rim z w)
  refine ⟨_,_,t',h',P,top,cp,i',j',L,r,⟨fun _ _ e => B.left (inj (a _) (a _) e),
    fun _ _ e => B.right (inj (b _) (b _) e),?_,?_,fun z => ⟨r z,edge z⟩⟩,?_,edge,ord,plan⟩
  · rw [cov,B.cover,image_union,← range_comp,← range_comp]; rfl
  · intro u x y v eq
    obtain ⟨z,hz,rest⟩ := B.seam u x y v (inj (a _) (b _) eq)
    exact ⟨z,hz,fun w p e => congrArg f (rest w p e)⟩
  intro u z w
  obtain ⟨x,hx,hj⟩ := roots u z w
  exact ⟨x,hx,congrArg f hj⟩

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
  refine ⟨_,_,T,h,Circle,inferInstance,inferInstance,i,j,fun _ => ContinuousMap.id _,ContinuousMap.id _,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,single⟩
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
  · intro z
    exact ⟨z,fun w => by change face (W 0) z w = _; simp [face,ray]⟩

  · intro k z w
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact ⟨⟨_,in_j (z,w)⟩,rfl,rfl⟩
  · intro z w
    change face (W 0) z w = _
    simp [face,ray]
  intro Y _ g y a
  exact ⟨fun _ => valueAt a g,fun _ => reflFree _,by simp [List.ofFn_succ]⟩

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
  refine ⟨initial,R,T.1,bright RudolphClassical7Binary.standard_knot plain,↥P,inferInstance,inferInstance,i,j,
    Fin.elim0,r,⟨?_,?_,?_,?_,fun z => ⟨r z,out z⟩⟩,(fun k => Fin.elim0 k),out,?_,empty p l (fun _ => rfl)⟩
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

end Frontier.RudolphConnector9
end
