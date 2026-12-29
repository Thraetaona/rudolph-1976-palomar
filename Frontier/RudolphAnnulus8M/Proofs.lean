module

public import Frontier.RudolphAnnulus8M.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000
noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift Frontier.RudolphClassical7Join Frontier.RudolphClassical7Shrink
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion
  Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust
  Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
open Frontier.RudolphClassical7Surgery Frontier.RudolphClassical7Binary Frontier.RudolphClassical7Monoid
  Frontier.RudolphClassical7Wide Frontier.RudolphClassical7Widen
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I Frontier.RudolphAnnulus8J Frontier.RudolphAnnulus8K Frontier.RudolphAnnulus8L
namespace Frontier.RudolphAnnulus8M

variable {k l a b : Loop} {r t : ℝ} {z : ℂ} {A : Film}

theorem orient_transfer (x : EqOn a b circle1) (s : SmoothNear circle1 a) (d : SmoothNear circle1 b)
    (o : Oriented b k) : Oriented a k := by
  refine ⟨x.image_eq.trans o.1,?_⟩
  intro z h w j e
  have v := same_tangent _ _ z h ((localD s h).self_of_nhds.differentiableAt (by simp))
    ((localD d h).self_of_nhds.differentiableAt (by simp)) (Eventually.of_forall fun _ u => x u)
  rw [v]
  exact o.2 _ h _ j ((x h).symm.trans e)

theorem known (h : Knot k) : Oriented k k :=
  angleAgree h h (fun _ _ => rfl)

theorem face {f : Film} (s : ∀ p ∈ Cylinder, ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ f x) (h : t ∈ J) :
    SmoothNear circle1 (fun z => (f (t,z)).2) := by
  apply ofLocal
  intro z j
  have d : ContDiff ℝ ∞ (fun y : ℂ => (t,y)) := contDiff_const.prodMk contDiff_id
  filter_upwards [d.continuous.continuousAt.eventually (s _ ⟨h,j⟩)] with w e
  exact (e.comp _ d.contDiffAt).snd

theorem start : (0:ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
theorem stop : (1:ℝ) ∈ J := ⟨zero_le_one,le_rfl⟩

theorem roll : Roll_Stmt := by
  intro k l A H r q
  have d := roll_nbr H q
  have out : EqOn (rolled r A) (fun z => (A (1,z)).2) circle1 := by
    intro z h
    have m : pullOut r z = (1,z) := by
      rw [pullOut,dc h,show ‖z‖ = 1 from h,← in1 r,inverseIn q,in1]
    change clockIn r (A (pullOut r z)).1 • (A (pullOut r z)).2 = _
    rw [m,H.outer z h,in1,one_smul]
  have inn : EqOn (zoom r⁻¹ (rolled r A)) (fun z => (A (0,z)).2) circle1 := by
    intro z h
    have m : pullOut r (r • z) = (0,z) := by
      have g := (shells q).1 (0,z) ⟨start,h⟩
      simpa [pushIn,clockIn] using g
    rw [zoom,inv_inv]
    change r⁻¹ • (clockIn r (A (pullOut r (r • z))).1 • (A (pullOut r (r • z))).2) = _
    rw [m,H.inner z h,in0,inv_smul_smul₀ q.1.ne']
  have o : Oriented (rolled r A) k :=
    orient_transfer out (ofLocal fun _ h => localD d (outer q h)) (face H.smooth stop) H.endOriented
  have i : Oriented (zoom r⁻¹ (rolled r A)) l := by
    refine orient_transfer inn (ofLocal ?_) (face H.smooth start) H.beginOriented
    intro z h
    exact (zoomD (inv_ne_zero q.1.ne') d (rank q H) (z := z)
      (by rw [inv_inv];exact up q h)).1
  refine ⟨⟨q,d,?_,rank q H,?_,?_,o.1,i.1⟩,o,i⟩
  · intro x h y j g
    have p := roll_value H q (outMem q h)
    have v := roll_value H q (outMem q j)
    rw [(shells q).2.1 _ h,g] at p
    rw [(shells q).2.1 _ j] at v
    have m := congrArg (pushIn r) (H.inj (outMem q h) (outMem q j) (p.symm.trans v))
    rwa [(shells q).2.1 _ h,(shells q).2.1 _ j] at m
  · intro z h m
    have u := outMem q h
    have t : 0 < (pullOut r z).1 := div_pos (sub_pos.mpr m) (sub_pos.mpr q.2)
    have v := (cin q (phasetime H u)).2.1.mp (H.lower _ u t)
    rw [roll_rad H q h]
    nlinarith [q.1]
  intro z h m
  have u := outMem q h
  have t : (pullOut r z).1 < 1 := (div_lt_one (sub_pos.mpr q.2)).mpr (by linarith)
  have v := (cin q (phasetime H u)).2.2.mp (H.upper _ u t)
  rw [roll_rad H q h]
  nlinarith [posIn q (phasetime H u)]

theorem unroll : Unroll_Stmt := by
  intro k l r a K L H
  have q := H.1.range
  have s : ∀ p ∈ Cylinder, ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ (unrolled r a) y :=
    fun _ h => send_smooth L H.1 h
  have e {p} (j : p ∈ Cylinder) :
      pointIn r (unrolled r a p) = a (pushIn r p) :=
    (shells q).2.2.2 _ (pos L H.1 (inMem q j))
  have g (z) (h : z ∈ circle1) : unrolled r a (0,z) = (0,l z) := by
    have m : pushIn r (0,z) = r • z := by change clockIn r 0 • z = _;rw [in0]
    have b := (shells q).2.2.1 _ start _ (L.round h)
    rw [unrolled,Function.comp_apply,Function.comp_apply,m,H.2.2 _ h]
    simpa [pointIn,clockIn] using b
  have f (z) (h : z ∈ circle1) : unrolled r a (1,z) = (1,k z) := by
    have m : pushIn r (1,z) = z := by change clockIn r 1 • z = _;rw [in1,one_smul]
    have b := (shells q).2.2.1 _ stop _ (K.round h)
    rw [unrolled,Function.comp_apply,Function.comp_apply,m,H.2.1 h]
    simpa [pointIn,clockIn] using b
  refine ⟨s,?_,rankCylinder K L H.1,?_,fun z h => congrArg Prod.fst (g z h),
    fun z h => congrArg Prod.fst (f z h),?_,?_,?_,?_⟩
  · intro p j v d b
    have u := congrArg (pointIn r) b
    rw [e j,e d] at u
    have w := congrArg (pullOut r) (H.1.inj (inMem q j) (inMem q d) u)
    rwa [(shells q).1 _ j,(shells q).1 _ d] at w
  · intro p j
    let x := a (pushIn r p)
    have u : 0 < radiusSq x := pos L H.1 (inMem q j)
    change radiusSq ((Real.sqrt (radiusSq x))⁻¹ • x) = 1
    rw [scaleRad,inv_pow,Real.sq_sqrt u.le,inv_mul_cancel₀ u.ne']
  · intro p j t
    have d : r < ‖pushIn r p‖ := by rw [psi q j];exact (cin q j.1).2.1.mp t
    have v := H.1.lower _ (inMem q j) d
    have u : r < Real.sqrt (radiusSq (a (pushIn r p))) :=
      (Real.lt_sqrt q.1.le).mpr v
    exact div_pos (sub_pos.mpr u) (sub_pos.mpr q.2)
  · intro p j t
    have d : ‖pushIn r p‖ < 1 := by rw [psi q j];exact (cin q j.1).2.2.mp t
    have v := H.1.upper _ (inMem q j) d
    have u : Real.sqrt (radiusSq (a (pushIn r p))) < 1 := (Real.sqrt_lt'
      zero_lt_one).mpr (by simpa using v)
    exact (div_lt_one (sub_pos.mpr q.2)).mpr (by simp only [Function.comp_apply];linarith)
  · exact orient_transfer (fun _ h => congrArg Prod.snd (g _ h)) (face s start) L.smooth (known L)
  exact orient_transfer (fun _ h => congrArg Prod.snd (f _ h)) (face s stop) K.smooth (known K)

theorem product : Product_Stmt := by
  intro k l K L
  constructor
  · rintro ⟨A,H⟩
    obtain ⟨m,n,e⟩ := roll H (r := 1/2) (by constructor <;> norm_num)
    exact (Frontier.RudolphAnnulus8J.equality K L).mp ⟨_,_,m,n,e⟩
  intro e
  obtain ⟨r,a,h⟩ := (concord K L).mpr e
  exact ⟨_,unroll K L h⟩

theorem ray : Ray_Stmt := by
  intro k l c L P
  rw [product P.1 L,← Frontier.RudolphAnnulus8J.equality P.1 L]
  exact Frontier.RudolphAnnulus8J.difference L P

theorem compare : Compare_Stmt := ⟨product,bridge⟩

end Frontier.RudolphAnnulus8M
end
