module

public import Frontier.RudolphAffine9.Statements

@[expose] public section

set_option maxHeartbeats 2400000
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
open Frontier.RudolphConnector9 (Picture CoreD Hull closed unit scales band RimMap
  place draw region overlap pasteThree Middle exhaust fitExact port pushExact)
namespace Frontier.RudolphAffine9
theorem single : Planar (fun _ : Fin 1 => ContinuousMap.id Circle) (ContinuousMap.id Circle) := by
  let f : Hull Circle 1 → ℂ := Sum.elim (fun x => x) (fun x => x.2.val)
  have fig : Picture (fun _ : Fin 1 => ContinuousMap.id Circle) (ContinuousMap.id Circle) f := by
    refine ⟨?_,?_,?_,continuous_subtype_val,fun _ => rfl,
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
  refine ⟨f,fig,?_⟩
  intro j
  refine ⟨0,1,one_ne_zero,?_⟩
  intro z hz
  change z.val = 0 + 1*z.val ∧ ‖z.val‖ ≤ 3/4
  exact ⟨by ring,by linarith⟩

theorem empty {R : ℝ} (p : 0 < R) (l : R < 1) :
    let X := {z : ℂ | normSq z ≤ 1 - R^2}
    ∀ {r : C(Circle,↥X)}, (∀ z, (r z).val = Real.sqrt (1-R^2) • (z:ℂ)) →
      Planar (m := 0) Fin.elim0 r := by
  intro X r hr
  obtain ⟨f,h⟩ := RudolphConnector9.empty p l hr
  exact ⟨f,h,fun j => Fin.elim0 j⟩

abbrev Move_Law : Prop :=
  Mobility → ∀ {m : ℕ} (W : Fin m → Chart) {k l}, Isotopic k l → Grove9 W k → Grove9 W l

abbrev One_Law : Prop :=
  ∀ (W : Fin 1 → Chart) {k}, Tube (W 0) (1/4) → Bright k (W 0) → Grove9 W k

abbrev Nil_Law : Prop := ∀ W : Fin 0 → Chart, Grove9 W standard
theorem move : Move_Law := by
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

theorem one : One_Law := by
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

theorem nil : Nil_Law := by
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


abbrev Collar_Law : Prop :=
  ∀ {m : ℕ} {P S : Type} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace S] [T2Space S] {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Planar l r → ∀ (i : C(P,S)) (j : C(Ann,S)),
    Function.Injective i → Function.Injective j →
    (∀ x, (∃ y, x = i y) ∨ ∃ z, x = j z) →
    (∀ x t z, i x = j (t,z) ↔ t = 0 ∧ x = r z) →
    Planar (fun k => i.comp (l k)) ⟨fun z => j (1,z),by fun_prop⟩

abbrev Fusion_Law : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {T R} {e a} {P S : Type}
    [TopologicalSpace P] [CompactSpace P] [TopologicalSpace S] [T2Space S]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Built W T R P i j → (∀ z w, j (r z,w) = ray T (z,w) R) → Planar l r →
    ∀ {j' q}, Bridge T R e a j' q → ∀ {F : C(S × Circle,E)}, Function.Injective F →
    ∀ {f : C(P,S)} {g : C(Ann,S)},
      (∀ x w, F (f x,w) = j (x,w)) → (∀ x w, F (g x,w) = j' (x,w)) →
      (∀ x, (∃ y, ∀ w, F (x,w) = j (y,w)) ∨ ∃ y, ∀ w, F (x,w) = j' (y,w)) →
      Planar (fun k => f.comp (l k)) ⟨fun z => g (1,z),by fun_prop⟩

theorem collar : Collar_Law := by
  rintro m P S _ _ _ _ l r ⟨f,F,flat⟩ i j ii ij cov eq
  obtain ⟨U,iu,lo,hi,norm,sur⟩ := RudolphConnector9.band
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
  have good : Protected g := by
    intro t
    obtain ⟨a,b,hb,formula⟩ := flat t
    refine ⟨(d:ℂ)*a,(d:ℂ)*b,mul_ne_zero (Complex.ofReal_ne_zero.mpr dp.ne') hb,?_⟩
    intro z hz
    change d • f (.inr (t,z)) = _ ∧ ‖d • f (.inr (t,z))‖ ≤ _
    refine ⟨?_,(small _).trans (by norm_num [d])⟩
    rw [(formula z hz).1,Complex.real_smul]
    ring
  refine ⟨g,⟨?_,?_,?_,G.continuous,fun z => (b (1,z)).trans (hi z),?_⟩,good⟩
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

theorem fusion : Fusion_Law := by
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


abbrev Fork_Law : Prop :=
  ∀ {P Q S : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace S]
    [CompactSpace P] [CompactSpace Q] [T2Space S]
    {p q : ℕ} {l : Fin p → C(Circle,P)} {a : C(Circle,P)}
    {m : Fin q → C(Circle,Q)} {b : C(Circle,Q)}, Planar l a → Planar m b →
    ∀ {r : ℝ} {T U : Chart} {F G c e}, 0 < r → r < 1/2 →
    Window 1 (1/4) r T → Window (-1) (1/4) r U →
    RimMap 1 (1/4) (1/4/2) r T F c → RimMap (-1) (1/4) (1/4/2) r U G e →
    ∀ {i : C(P,S)} {j : C(Q,S)} {k : C(Middle r,S)} {z : C(Circle,S)} {h : S → E},
    Function.Injective i → Function.Injective j → Function.Injective k → Function.Injective h →
    (∀ x, h (i x) ∈ F '' outside T r) → (∀ y, h (j y) ∈ G '' outside U r) →
    (∀ v, h (i (a v)) = F (ray T (v,1) r)) → (∀ v, h (j (b v)) = G (ray U (v,1) r)) →
    (∀ x, h (k x) = leaf x.val 1) → (∀ v, h (z v) = ray (joint T U) (v,1) r) →
    (∀ x, (∃ y, x = i y) ∨ (∃ y, x = j y) ∨ ∃ y, x = k y) →
    Planar (Fin.append (fun x => i.comp (l x)) (fun x => j.comp (m x))) z

theorem fork : Fork_Law := by
  rintro P Q S _ _ _ _ _ _ p q l a m b ⟨f₀,H₀,flat₁⟩ ⟨g₀,J₀,flat₂⟩ r T U F G c e hr lt wt wu L B
    i j k z h ii ij ik ih im jm ia jb kh zh all
  have sm : r < 1 := by linarith
  let f := RudolphSafe9.shift 1 ∘ f₀
  let g := RudolphSafe9.shift (-1) ∘ g₀
  obtain ⟨H,left⟩ := RudolphSafe9.guard (by norm_num) hr lt L.2.1.1 H₀
  obtain ⟨J,right⟩ := RudolphSafe9.guard (by norm_num) hr lt B.2.1.1 J₀
  change Picture l a f at H
  change Picture m b g at J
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
  have good : Protected D := by
    intro u
    induction u using Fin.addCases with
    | left t =>
      obtain ⟨u,v,hv,eq⟩ := flat₁ t
      refine ⟨RudolphSafe9.pole 1 + (1/8:ℂ)*u,(1/8:ℂ)*v,mul_ne_zero (by norm_num) hv,?_⟩
      intro w hw
      have out := left (.inr (t,w)) (eq w hw).2
      change R⁻¹ • d (place i (Fin.castAdd q) (.inr (t,w))) = _ ∧
        ‖R⁻¹ • d (place i (Fin.castAdd q) (.inr (t,w)))‖ ≤ _
      rw [d₁]
      refine ⟨out.1.trans ?_,out.2⟩
      rw [(eq w hw).1,Complex.real_smul]
      push_cast
      ring
    | right t =>
      obtain ⟨u,v,hv,eq⟩ := flat₂ t
      refine ⟨RudolphSafe9.pole (-1) + (1/8:ℂ)*u,(1/8:ℂ)*v,mul_ne_zero (by norm_num) hv,?_⟩
      intro w hw
      have out := right (.inr (t,w)) (eq w hw).2
      change R⁻¹ • d (place j (Fin.natAdd p) (.inr (t,w))) = _ ∧
        ‖R⁻¹ • d (place j (Fin.natAdd p) (.inr (t,w)))‖ ≤ _
      rw [d₂]
      refine ⟨out.1.trans ?_,out.2⟩
      rw [(eq w hw).1,Complex.real_smul]
      push_cast
      ring
  refine ⟨D,⟨rescale,?_,?_,cont,?_,?_⟩,good⟩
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


abbrev Merge_Law : Prop :=
  ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {x y z}, Splice x y z →
    Fitted9 (W ∘ Fin.castAdd q) 1 x → Fitted9 (W ∘ Fin.natAdd p) (-1) y →
    ∃ T r, Tube T r ∧ Centered z T ∧ Tree9 W T r

abbrev Mark_Law : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e R}, RudolphSplice5Ring.Ring k e R →
    ∀ {a}, 0 < a → a < R → ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
    {i : C(PiecesOf W,E)} {j : C(P × Circle,E)} {l : Fin m → C(Circle,P)} {r : C(Circle,P)},
    Tracked W e a i j l r → Planar l r → ∀ {s : ℝ}, s^2 = 1 →
      ∃ β, Turn s β ∧ Tree9 W (twist (fun x => e (x.1,x.2)) β) a

abbrev Corridor_Law : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {k e R}, RudolphSplice5Ring.Ring k e R → Lamp k e →
    Grove9 W k → ∀ {s : ℝ}, s^2 = 1 → ∀ᶠ a in 𝓝[>] (0:ℝ),
      0 < a ∧ a < R ∧ ∃ β, Turn s β ∧ Tree9 W (twist (fun x => e (x.1,x.2)) β) a

abbrev Refit_Law : Prop :=
  ∀ {m : ℕ} {W : Fin m → Chart} {s k}, s^2 = 1 → FreeSide s k →
    Grove9 W k → Fitted9 W s k

abbrev Pair_Law : Prop :=
  Mobility → ∀ {p q : ℕ} {W : Fin (p+q) → Chart} {x y z}, Splice x y z →
    Grove9 (W ∘ Fin.castAdd q) x → Grove9 (W ∘ Fin.natAdd p) y → Grove9 W z

theorem plant {m : ℕ} {W : Fin m → Chart} {T R} (tr : Tree9 W T R)
    (f : E → E) (ct : ContinuousOn f (outside T R)) (inj : InjOn f (outside T R)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P)
      (i : C(PiecesOf W,E)) (j : C(P × Circle,E)) (l : Fin m → C(Circle,P)) (r : C(Circle,P)),
      Deck W (f '' outside T R) i j ∧ Roots W i j l ∧ (∀ z w, j (r z,w) = f (ray T (z,w) R)) ∧ Ordered l r ∧ Planar l r := by
  obtain ⟨P,top,cp,i,j,ls,r,L,roots,rim,ord,pic⟩ := tr
  have a (x) : i x ∈ outside T R := by rw [L.cover]; exact Or.inl (mem_range_self _)
  have b (x) : j x ∈ outside T R := by rw [L.cover]; exact Or.inr (mem_range_self _)
  let i' : C(PiecesOf W,E) := ⟨f ∘ i,ct.comp_continuous i.continuous a⟩
  let j' : C(P × Circle,E) := ⟨f ∘ j,ct.comp_continuous j.continuous b⟩
  refine ⟨P,top,cp,i',j',ls,r,⟨fun _ _ e => L.left (inj (a _) (a _) e),
    fun _ _ e => L.right (inj (b _) (b _) e),?_,?_⟩,?_,(fun z w => congrArg f (rim z w)),ord,pic⟩
  · rw [L.cover,image_union,← range_comp,← range_comp]; rfl
  · intro k x u v h
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (inj (a _) (b _) h)
    exact ⟨z,hz,fun w y e => congrArg f (eq w y e)⟩
  intro k z w
  obtain ⟨x,hx,h⟩ := roots k z w
  exact ⟨x,hx,congrArg f h⟩

theorem merge : Merge_Law := by
  intro p q W x y z S a b
  obtain ⟨r,⟨hr,le⟩,⟨T,hT,wT,gT,lT⟩,⟨U,hU,wU,gU,lU⟩⟩ :=
    ((show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 (1/2) from Ioo_mem_nhdsGT
      (by norm_num)).and (a.and b)).exists
  have sm : r < 1 := by linarith
  have ht : (0:ℝ) < 1/4 := by norm_num
  have ha : 1-r^2 < 1 := by nlinarith
  have hV := (spherical ht sm hT hU wT wU).1
  obtain ⟨f,g,c₁,c₂,hf,hg,gl⟩ := fitExact hT hU le wT wU
  let _ := (strip (η := 1/4/2) ha).1
  obtain ⟨P,_,_,i,j,l,r₁,hj,roots₁,u,o,p₁⟩ := plant lT f gl.left.1 gl.left.2
  obtain ⟨Q,_,_,i',j',l',r₂,hj',roots₂,v,o',p₂⟩ := plant lU g gl.right.1 gl.right.2
  have rj := fun z => (show Carries j (fun w => f (ray T (z,w) r)) from ⟨r₁ z,u z⟩)
  have rj' := fun z => (show Carries j' (fun w => g (ray U (z,w) r)) from ⟨r₂ z,v z⟩)
  obtain ⟨_,cp,i₀,J,hJ,carry,sameL,sameR⟩ := combine (W := W) hj hj' gl.separate
  have ports (v : Circle → E) : Port T r f v ∨ Port U r g v → Carries J v := by
    rintro (⟨z,hz⟩|⟨z,hz⟩)
    · exact carry _ (Or.inl ((funext hz : (fun w => f (ray T (z,w) r)) = v) ▸ rj z))
    exact carry _ (Or.inr ((funext hz : (fun w => g (ray U (z,w) r)) = v) ▸ rj' z))
  obtain ⟨D,cp',H,dh,go⟩ := attach hJ gl.middle (fun y w e => ports _ (gl.hit _ _ e))
  have built : Built W (joint T U) r ↥D i₀ H :=
    ⟨dh.left,dh.right,gl.cover.trans dh.cover,dh.seam,fun z => go _ ((gl.rim z).imp_left (ports _))⟩
  obtain ⟨α,hα⟩ := index (i := j) dh.right (fun t => go _ (Or.inl
    (carry _ (Or.inl ⟨t,fun _ => rfl⟩))))
  obtain ⟨β,hβ⟩ := index (i := j') dh.right (fun t => go _ (Or.inl
    (carry _ (Or.inr ⟨t,fun _ => rfl⟩))))
  choose d hd using built.rim
  have dc : Continuous (fun t => (d t,(1:Circle))) :=
    (H.continuous.isClosedEmbedding dh.right).isEmbedding.continuous_iff.mpr (by
      rw [show (⇑H ∘ fun t => (d t, (1:Circle))) = (fun t => ray (joint T U) (t,1) r)
        from funext fun t => hd t 1]
      exact (peripheral hV 1).1)
  let R : C(Circle,↥D) := ⟨d,dc.fst⟩
  let L₁ := fun k => α.comp (l k)
  let L₂ := fun k => β.comp (l' k)
  have roots : Roots W i₀ H (Fin.append L₁ L₂) := by
    intro k z w
    induction k using Fin.addCases with
    | left x =>
      obtain ⟨t,et,eq⟩ := roots₁ x z w
      refine ⟨t,et,?_⟩
      rw [Fin.append_left,sameL,eq]
      exact (hα _ _).symm
    | right x =>
      obtain ⟨t,et,eq⟩ := roots₂ x z w
      refine ⟨t,et,?_⟩
      rw [Fin.append_right,sameR,eq]
      exact (hβ _ _).symm
  obtain ⟨δ,hδ⟩ := index (i := middle (1/4/2) (1-r^2)) dh.right
    (fun x => go _ (Or.inr ⟨x,fun _ => rfl⟩))
  have assigned (k : Fin (p+q)) (z) :
      (∃ x, Fin.append L₁ L₂ k z = α x) ∨ ∃ y, Fin.append L₁ L₂ k z = β y := by
    induction k using Fin.addCases with
    | left x => rw [Fin.append_left]; exact Or.inl ⟨l x z,rfl⟩
    | right y => rw [Fin.append_right]; exact Or.inr ⟨l' y z,rfl⟩
  have all := exhaust (W := W) hj hj' dh roots α β δ sameL sameR hα hβ hδ assigned
  have ai : Function.Injective α := fun x y e =>
    (Prod.mk.inj (hj.right ((hα x 1).symm.trans (by rw [e,hα])))).1
  have bi : Function.Injective β := fun x y e =>
    (Prod.mk.inj (hj'.right ((hβ x 1).symm.trans (by rw [e,hβ])))).1
  have di : Function.Injective δ := fun x y e =>
    (Prod.mk.inj (gl.middle ((hδ x 1).symm.trans (by rw [e,hδ])))).1
  have plan : Planar (Fin.append L₁ L₂) R := by
    refine fork (h := fun s => H (s,1)) (z := R) p₁ p₂ hr le wT wU hf hg ai bi di
      (fun _ _ e => (Prod.mk.inj (dh.right e)).1) ?_ ?_
      (fun z => (hα _ _).trans (u z 1)) (fun z => (hβ _ _).trans (v z 1))
      (fun x => hδ x 1) (fun z => hd z 1) all
    · intro x
      rw [hα,hj.cover]
      exact Or.inr (mem_range_self _)
    intro y
    rw [hβ,hj'.cover]
    exact Or.inr (mem_range_self _)
  refine ⟨_,_,hV,RudolphSplice5Germ.join S gT gU,↥D,inferInstance,cp',i₀,H,
      Fin.append L₁ L₂,R,built,roots,hd,?_,plan⟩
  intro Y _ F y a
  let w : Circle := 1
  have mem (v) (hv : Carries H v) : v w ∈ ring H w := by
    obtain ⟨d,hd⟩ := hv
    exact ⟨d,hd w⟩
  have sub : Within (1/4/2) (1-r^2) w (ring H w) := by
    intro v hv
    exact mem _ (go (leaf v) (Or.inr ⟨⟨v,hv⟩,fun _ => rfl⟩))
  have l (z) : f (ray T (z,w) r) ∈ ring H w :=
    mem _ (go _ (Or.inl (carry _ (Or.inl (rj z)))))
  have m (z) : g (ray U (z,w) r) ∈ ring H w :=
    mem _ (go _ (Or.inl (carry _ (Or.inr (rj' z)))))
  have n (z) : ray (joint T U) (z,w) r ∈ ring H w :=
    mem (fun w => ray (joint T U) (z,w) r) (built.rim z)
  let L : C(Circle,↥(ring H w)) :=
    ⟨_,(gl.left.1.comp_continuous (peripheral hT w).1 (peripheral hT w).2).subtype_mk l⟩
  let M : C(Circle,↥(ring H w)) :=
    ⟨_,(gl.right.1.comp_continuous (peripheral hU w).1 (peripheral hU w).2).subtype_mk m⟩
  let N : C(Circle,↥(ring H w)) := ⟨_,(peripheral hV w).1.subtype_mk n⟩
  have calculation : ProductLaw L M N := RudolphDiameter7.splice (by norm_num) (by norm_num)
    sm hT hU wT wU hf.1 hg.1 sub (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨h,_,cancel⟩ := back dh.right
  obtain ⟨b,c,hb,hc,eq⟩ := calculation (F.comp h) a
  have a₁ : (F.comp h).comp L = (F.comp α).comp r₁ := ContinuousMap.ext fun t =>
    congrArg F (cancel (L t) _ ((hα _ _).trans (u t 1)))
  have a₂ : (F.comp h).comp M = (F.comp β).comp r₂ := ContinuousMap.ext fun t =>
    congrArg F (cancel (M t) _ ((hβ _ _).trans (v t 1)))
  have a₃ : (F.comp h).comp N = F.comp R := ContinuousMap.ext fun t =>
    congrArg F (cancel (N t) _ (hd t 1))
  rw [a₁] at hb
  rw [a₂] at hc
  rw [a₃] at eq
  obtain ⟨u₁,h₁,e₁⟩ := absorb o _ a hb
  obtain ⟨u₂,h₂,e₂⟩ := absorb o' _ a hc
  refine ⟨Fin.append u₁ u₂,?_,by rw [eq,e₁,e₂,appended]⟩
  intro k
  induction k using Fin.addCases with
  | left x => rw [Fin.append_left,Fin.append_left]; exact h₁ x
  | right x => rw [Fin.append_right,Fin.append_right]; exact h₂ x

open Frontier.RudolphDiskExterior Frontier.RudolphCapPage

theorem mark : Mark_Law := by
  rintro m W k e R T a ha lt P _ _ i j l r ⟨L,roots,ord,q,hom,hf⟩ pic s hs
  have inj : Fiberwise q := by
    intro z x y eq
    have h := (hf z x).symm.trans ((congrArg (fun v => j (r z,v)) eq).trans (hf z y))
    exact (Prod.mk.inj (ring_inj₅ T ha lt.le ha lt.le h).2).2
  obtain ⟨b,β,D,t,ds,sur,done⟩ := adjust hs q inj
  have beta : β 1 = 1 := by
    obtain ⟨B,hB,H⟩ := t
    apply Circle.ext
    rw [← hB]
    exact ((H _ (Circle.norm_coe 1)).2 (by simp)).self_of_nhds
  let f : C(Circle,Circle) := ⟨orient b,by cases b;exact continuous_id;exact continuous_inv⟩
  have d : f.Homotopic (row q) := by
    refine ⟨{ toFun := fun x => f (D (x.1,1,x.2)).2
              continuous_toFun := by fun_prop
              map_zero_left := fun z => by rw [ds.1]
              map_one_left := ?_ }⟩
    intro z
    rw [done,beta,one_mul]
    exact twice b _
  have hb : b = false := sense b f (fun _ => rfl) (hom.trans d.symm)
  subst b
  obtain ⟨h,he,_⟩ := extend₅ T ha lt D ds
  obtain ⟨i',j',L',roots',hj⟩ := relocateRoots L roots h
  obtain ⟨tb,ec⟩ := RudolphSplice5Ring.tube T ha lt.le
  have edge (z w) : j' (r z,w) = ray (twist (fun x => e (x.1,x.2)) β) (z,w) a := by
    obtain ⟨x,hx⟩ := sur z w
    change q (z,x) = w at hx
    let y : ↥(outer e a) := ⟨_,(in_outer T ha lt.le (z,x)).mpr le_rfl⟩
    have eq : y.val = j (r z,w) := (hf z x).symm.trans (congrArg (fun v => j (r z,v)) hx)
    rw [← hj _ _ eq,he y (z,x) rfl]
    change ringAt e a (D (1,z,x)) = _
    rw [done,hx]
    simp only [RudolphCapPage.orient,Bool.false_eq_true,ite_false,twist,ray,ringAt,Circle.coe_mul,mul_smul_comm]
  exact ⟨β,t,P,inferInstance,inferInstance,i',j',l,r,
    ⟨L'.left,L'.right,((twist_tube tb β).2.trans ec).trans L'.cover,L'.seam,
      fun z => ⟨r z,edge z⟩⟩,roots',edge,ord,pic⟩


theorem corridorTree : Corridor_Law := by
  rintro m W k e R E' lamp ⟨T,R₀,B,A,P,top,cp,i,j,l,r,L,roots,rim,ord,pic⟩ s hs
  filter_upwards [extendRight E' lamp B A,Ioo_mem_nhdsGT E'.pos] with a h ha
  obtain ⟨j',q,J,qpos,v,vpos,vrow⟩ := h
  have hit (y : Ann) (v : Circle) (hy : j' (y,v) ∈ RudolphBookSatellite.outside T R₀) :
      ∃ x : P, ∀ w, j' (y,w) = j (x,w) := by
    obtain ⟨t,z⟩ := y
    obtain rfl := (J.endcap _ _ _).mp hy
    obtain ⟨x,hx⟩ := L.rim z
    exact ⟨x,fun w => (J.start z w).trans (hx w).symm⟩
  have compat : RudolphBook4Join.Compatible j j' := by
    intro x y u v h
    obtain ⟨x',eq⟩ := hit y v (by rw [← h,L.cover]; exact Or.inr (mem_range_self _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.right (h.trans (eq v)))
    exact ⟨rfl,fun w => (eq w).symm⟩
  obtain ⟨S,cs,F,inj,cov,first,old,new⟩ := fuse j j' L.right J.inj compat
  have parts : Parts W e a ↥S i F := by
    refine ⟨L.left,inj,?_,?_⟩
    · rw [J.cover,L.cover,cov,union_assoc]
    intro k x p v h
    obtain ⟨u,hu⟩ : ∃ u, ∀ w, F (p,w) = j (u,w) := by
      rcases new p with a|⟨y,hy⟩
      · exact a
      obtain ⟨x',eq⟩ := hit y v (by rw [← hy,← h,L.cover]; exact Or.inl (mem_range_self _))
      exact ⟨x',fun w => (hy w).trans (eq w)⟩
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (h.trans (hu v))
    exact ⟨z,hz,fun w y h => (eq w y h).trans (hu w).symm⟩

  obtain ⟨f,hf⟩ := index (i := j) inj first
  obtain ⟨g,hg⟩ := index (i := j') inj old
  let r' : C(Circle,↥S) := ⟨fun z => g (1,z),by fun_prop⟩
  have hom : (f.comp r).Homotopic r' := by
    refine ⟨{ toFun := g
              continuous_toFun := g.continuous
              map_zero_left := ?_
              map_one_left := fun _ => rfl }⟩
    intro z
    exact (Prod.mk.inj (inj ((hg (0,z) 1).trans ((J.start z 1).trans
      (((rim z 1).symm).trans (hf _ _).symm))))).1
  have ordered : Ordered (fun k => f.comp (l k)) r' := carry (P := P) (Q := ↥S) l r ord f r' hom
  have roots' : Roots W i F (fun k => f.comp (l k)) := by
    intro k z w
    obtain ⟨x,xv,ij⟩ := roots k z w
    exact ⟨x,xv,ij.trans (hf _ _).symm⟩
  have hj : Along e a F r' q := by
    intro w z
    obtain ⟨u,hu⟩ := J.along w z
    exact ⟨u,(hg _ _).trans hu⟩
  obtain ⟨i',j'',tr⟩ := shear E' ha.1 ha.2 parts roots' ordered hj J.base.1 J.base.2
    qpos v vpos (fun w => (hg _ _).trans (vrow w))
  exact ⟨ha.1,ha.2,mark E' ha.1 ha.2 tr (fusion L rim pic J inj hf hg new) hs⟩

open Frontier.RudolphSplice5Germ

private theorem prep {k : Loop} {s : ℝ} (free : FreeSide s k) (f : Bare s k) :
    ∃ e : Local, Lamp k e ∧ Centered k (fun x => e (x.1,x.2)) ∧
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ x ∈ solid a,
        (s*(x.1:ℂ).im ≤ 1/2 ∧ e (x.1,x.2) = initial x) ∨
        (1/4 < s*(initial x).1.im ∧ 1/4 < s*(e (x.1,x.2)).1.im) := by
  obtain ⟨h,H⟩ := f
  have q : Centered k (fun x => h (x.1,x.2)) :=
    ⟨h,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,
      fun e => (H p hp).2.2.2 (by rw [e,mul_zero]; norm_num)⟩,
      Eventually.of_forall fun _ _ _ _ => rfl⟩
  obtain ⟨e,m,read⟩ := coreLamp free.1 q
  refine ⟨e,m,⟨h,fun p hp => ⟨(H p hp).1,(H p hp).2.1,(H p hp).2.2.1,fun d => (H p hp).2.2.2 (by rw [d,mul_zero]; norm_num)⟩,?_⟩,?_⟩
  · filter_upwards [read] with a ha
    exact fun z y hy => (ha z y hy).symm
  let U := {x : E | (s*x.1.im ≤ 1/2 ∧ h x = RudolphSplice5Germ.base x) ∨
    (1/4 < s*(RudolphSplice5Germ.base x).1.im ∧ 1/4 < s*(h x).1.im)}
  have sub : Core ⊆ interior U := by
    intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    rcases le_or_gt (s*p.1.im) (3/8) with l|l
    · have bound : s*p.1.im < 1/2 := by linarith
      have c : ContinuousAt (fun y : E => s*y.1.im) p := by fun_prop
      filter_upwards [(H p hp).2.2.2 l,c.eventually (gt_mem_nhds bound)] with y hy ne
      exact Or.inl ⟨le_of_lt ne,hy⟩
    have ep : (RudolphSplice5Germ.base p).1.im = p.1.im :=
      by simp [RudolphSplice5Germ.base,show p.2 = 0 from hp.2]
    have high : 1/4 < s*(h p).1.im := by
      rw [(H p hp).1]
      obtain ⟨low,high⟩ := free.2 p.1 hp.1
      rcases le_or_gt (s*p.1.im) (1/2) with j|j
      · rw [low j]; change 1/4 < s*p.1.im; linarith
      linarith [high j]
    have c : ContinuousAt (fun x : E => s*(RudolphSplice5Germ.base x).1.im) p :=
      by unfold RudolphSplice5Germ.base; fun_prop
    have d : ContinuousAt (fun x : E => s*(h x).1.im) p := continuousAt_const.mul
      (continuous_im.continuousAt.comp (H p hp).2.2.1.self_of_nhds.1.continuousAt.fst)
    have b : 1/4 < s*(RudolphSplice5Germ.base p).1.im := by rw [ep]; linarith
    filter_upwards [c.eventually (lt_mem_nhds b),d.eventually (lt_mem_nhds high)] with y hb hd
    exact Or.inr ⟨hb,hd⟩
  filter_upwards [thin isOpen_interior sub,read] with a l eq
  intro x hx
  have z := interior_subset (l x.1 (Circle.norm_coe _) x.2 hx)
  rw [← eq _ _ hx]
  exact z

theorem refit : Refit_Law := by
  intro m W s k hs free book
  have bare := RudolphSplice5Derivative.bare s hs k free
  obtain ⟨e,H,K,P⟩ := prep free bare
  obtain ⟨r,T⟩ := (RudolphSplice5Ring.ring H.1).exists
  filter_upwards [corridorTree T H book hs,P] with a j ctl
  obtain ⟨ha,lt,β,hβ,signed⟩ := j

  refine ⟨_,(twist_tube (RudolphSplice5Ring.tube T ha lt.le).1 β).1,?_,twist_centered K hβ,signed⟩
  intro x hx hit
  let y : Point := (x.1,(β x.1:ℂ)*x.2)
  have ny : ‖y.2‖ = ‖x.2‖ := by simp [y]
  have ym : y ∈ solid a := ny.le.trans hx
  have eq : (initial y).1 = (initial x).1 := by
    unfold initial RudolphLongitude.chart
    rw [normSq_eq_norm_sq,ny,normSq_eq_norm_sq]
  rcases ctl y ym with ⟨b,l⟩|⟨i,j⟩
  · obtain ⟨f,hf,g⟩ := hβ
    have one : (β x.1:ℂ) = 1 :=
      (hf x.1).symm.trans ((g x.1 (Circle.norm_coe _)).2 b).self_of_nhds
    exact l.trans (congrArg initial (show y = x by simp [y,one]))
  rcases hit with p|p
  · rw [eq] at i
    exact (i.not_ge p).elim
  exact (j.not_ge p).elim


theorem pair : Pair_Law := by
  intro mob p q W a b c Sp L R
  obtain ⟨x,y,z,l,r,e,u,v,sp⟩ := slack Sp
  obtain ⟨T,R,t,g,q⟩ := merge (W := W) sp (refit (by norm_num) u (move mob _ l L))
    (refit (by norm_num) v (move mob _ r R))
  exact move mob W (.symm _ _ e) ⟨T,R,t,bright sp.result g,q⟩

theorem branches (mob : Mobility) {m : ℕ} {W : Fin m → Chart} {Y : Fin m → Loop}
    (r : ∀ j, Tube (W j) (1/4) ∧ Bright (Y j) (W j))
    {xs : List Loop} {k : Loop} (s : HasSum xs k) :
    ∀ (p : ℕ) (j : Fin p → Fin m), xs = List.ofFn (Y ∘ j) → Grove9 (W ∘ j) k := by
  induction s with
  | nil k _ iso =>
    intro p j e
    have n : p = 0 := by simpa using congrArg List.length e.symm
    subst p
    exact move mob _ iso (nil _)
  | one a k _ _ iso =>
    intro p j e
    have n : p = 1 := by simpa using congrArg List.length e.symm
    subst p
    have g : a = Y (j 0) := by simpa [List.ofFn_succ] using e
    subst a
    exact move mob _ iso (one _ (r _).1 (r _).2)
  | @join xs ys a d c k _ _ sp _ iso il ir =>
    intro p j e
    have n : p = xs.length + ys.length := by simpa using congrArg List.length e.symm
    subst p
    let x : Fin xs.length → Fin m := j ∘ Fin.castAdd ys.length
    let y : Fin ys.length → Fin m := j ∘ Fin.natAdd xs.length
    have split : xs ++ ys = List.ofFn (Y ∘ x) ++ List.ofFn (Y ∘ y) := by
      rw [List.ofFn_add] at e
      exact e
    obtain ⟨ex,ey⟩ := List.append_inj split (by simp)
    exact move mob _ iso (pair (W := W ∘ j) mob sp (il _ x ex) (ir _ y ey))

theorem assemble : Assemble_Stmt := by
  intro M m W Y r k h
  exact branches M r h m id rfl



open Frontier.RudolphCollar8 Frontier.RudolphDiskExterior Frontier.RudolphMeridianLog
theorem forget : Forget_Stmt := by
  rintro m W e a s P _ i j ⟨l,r,U,b,roots,ord,hom,tight,f,pic,_⟩
  exact ⟨l,r,U,b,roots,ord,hom,tight,f,pic⟩

theorem layout : Layout_Stmt := by
  rintro m W k ⟨T,R,B,BT,P,top,cp,i,j,l,g,L,roots,rim,order,pic⟩ ready d e r D E
  filter_upwards [bridge D E B (RudolphForest8.forget BT),Ioo_mem_nhdsGT E.pos] with a h ha
  obtain ⟨j',q,J⟩ := h
  have hit (y : Ann) (v : Circle) (hy : j' (y,v) ∈ RudolphBookSatellite.outside T R) :
      ∃ x : P, ∀ w, j' (y,w) = j (x,w) := by
    obtain ⟨t,z⟩ := y
    obtain rfl := (J.endcap _ _ _).mp hy
    obtain ⟨x,hx⟩ := L.rim z
    exact ⟨x,fun w => (J.start z w).trans (hx w).symm⟩
  have compat : RudolphBook4Join.Compatible j j' := by
    intro x y u v h
    obtain ⟨x',eq⟩ := hit y v (by rw [← h,L.cover]; exact Or.inr (mem_range_self _))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (L.right (h.trans (eq v)))
    exact ⟨rfl,fun w => (eq w).symm⟩
  obtain ⟨S,cs,F,inj,cov,prev,old,new⟩ := fuse j j' L.right J.inj compat
  have parts : Parts W e a ↥S i F := by
    refine ⟨L.left,inj,?_,?_⟩
    · rw [J.cover,L.cover,cov,union_assoc]
    intro k x p v h
    obtain ⟨u,hu⟩ : ∃ u, ∀ w, F (p,w) = j (u,w) := by
      rcases new p with a|⟨y,hy⟩
      · exact a
      obtain ⟨x',eq⟩ := hit y v (by rw [← hy,← h,L.cover]; exact Or.inl (mem_range_self _))
      exact ⟨x',fun w => (hy w).trans (eq w)⟩
    obtain ⟨z,hz,eq⟩ := L.seam k x u v (h.trans (hu v))
    exact ⟨z,hz,fun w y h => (eq w y h).trans (hu w).symm⟩
  obtain ⟨U,hU⟩ := RudolphForest8.index (i := j') inj old
  obtain ⟨V,hV⟩ := RudolphForest8.index (i := j) inj prev
  have hj : Along e a F (fun z => U (1,z)) q := by
    intro w z
    obtain ⟨v,hv⟩ := J.along w z
    exact ⟨v,(hU _ _).trans hv⟩
  let leaves := fun k => V.comp (l k)
  have rs : Roots W i F leaves := by
    intro k z w
    obtain ⟨x,hx,eq⟩ := roots k z w
    exact ⟨x,hx,eq.trans (hV _ w).symm⟩
  obtain ⟨_,_,b,L',rs',meter⟩ := shearRoots E ha.1 ha.2 parts hj J.base.1 J.base.2 rs
  obtain ⟨s,i',j'',H,rs'',tight⟩ := markRoots E ha.1 ha.2 (RudolphZeroSurgery.slopes _ _ D _ _ E _ ha.1 ha.2)
    ready L' rs' meter
  refine ⟨ha.1,ha.2,s,S,cs,i',j'',H,leaves,V.comp g,U,b,rs'',?_,?_,tight,fusion L rim pic J inj hV hU new⟩
  · intro Y _ f y paths
    exact order (f.comp V) paths
  intro z
  have he : F (U (0,z),1) = F (V (g z),1) := by
    rw [hU,hV,J.start,rim]
  exact (Prod.mk.inj (inj he)).1

end Frontier.RudolphAffine9
end
