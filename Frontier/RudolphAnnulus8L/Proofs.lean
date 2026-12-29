module

public import Frontier.RudolphAnnulus8L.Statements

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
open Frontier.RudolphAnnulus8A Frontier.RudolphAnnulus8B Frontier.RudolphAnnulus8C Frontier.RudolphAnnulus8D Frontier.RudolphAnnulus8E Frontier.RudolphAnnulus8F Frontier.RudolphAnnulus8G Frontier.RudolphAnnulus8H Frontier.RudolphAnnulus8I Frontier.RudolphAnnulus8J Frontier.RudolphAnnulus8K
namespace Frontier.RudolphAnnulus8L

variable {r t : ℝ} {z : ℂ} {k l a : Loop} {A : Film}

theorem phasetime (H : Movie k l A) {p} (j : p ∈ Cylinder) : (A p).1 ∈ J := by
  obtain ⟨t,z⟩ := p
  constructor
  · rcases lt_or_eq_of_le j.1.1 with b|b
    · exact (H.lower _ j b).le
    change (0:ℝ) = t at b
    subst t
    exact (H.inner _ j.2).ge
  rcases lt_or_eq_of_le j.1.2 with b|b
  · exact (H.upper _ j b).le
  change t = 1 at b
  subst t
  exact (H.outer _ j.2).le

theorem roll_nbr (H : Movie k l A) (q : r ∈ Ioo (0:ℝ) 1) :
    SmoothNear (annulus r) (rolled r A) := by
  apply ofLocal
  intro y h
  have d := nzA q.1 h
  filter_upwards [eventually_ne_nhds d,
    (pullSmooth r d).continuousAt.eventually (H.smooth _ (outMem q h))] with x n j
  exact (enter r).contDiffAt.comp x (j.comp x (pullSmooth r n))

theorem roll_value (H : Movie k l A) (q : r ∈ Ioo (0:ℝ) 1) {p} (j : p ∈ Cylinder) :
    pointOut r (rolled r A (pushIn r p)) = A p := by
  rw [rolled,Function.comp_apply,Function.comp_apply,(shells q).1 _ j]
  exact (shells q).2.2.1 _ (phasetime H j) _ (H.round _ j)

theorem roll_rad (H : Movie k l A) (q : r ∈ Ioo (0:ℝ) 1) (h : z ∈ annulus r) :
    radiusSq (rolled r A z) = (clockIn r (A (pullOut r z)).1)^2 := by
  exact pointRad _ _ (H.round _ (outMem q h))

theorem uniqueRing {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℝ × ℝ → X} {p : ℝ × ℝ} (j : p.1 ∈ J)
    (d : DifferentiableAt ℝ f p) (e : DifferentiableAt ℝ g p)
    (h : ∀ y, y.1 ∈ J → f y = g y) : fderiv ℝ f p = fderiv ℝ g p := by
  let W := J ×ˢ (univ : Set ℝ)
  have u : UniqueDiffOn ℝ W := by
    have c : Convex ℝ W := by
      intro x hx y hy a b ha hb h
      refine ⟨?_,mem_univ _⟩
      change a*x.1+b*y.1 ∈ J
      exact convex_Icc (0:ℝ) 1 (x := x.1) (y := y.1) hx.1 hy.1 ha hb h
    apply uniqueDiffOn_convex c
    simp only [W,J,interior_prod_eq,interior_Icc,interior_univ]
    exact ⟨(1/2,0),⟨by norm_num,by norm_num⟩,mem_univ _⟩
  have hp : p ∈ W := ⟨j,mem_univ _⟩
  have v : f =ᶠ[𝓝[W] p] g := by
    filter_upwards [self_mem_nhdsWithin] with y m
    exact h _ m.1
  rw [← d.fderivWithin (u _ hp),← e.fderivWithin (u _ hp)]
  exact v.fderivWithin_eq_of_mem hp

theorem rank : Rank_Stmt := by
  intro r A k l q H y h
  let t := clockOut r ‖y‖
  let z := dir y
  have j : t ∈ J := cout q h
  have d : z ∈ circle1 := dmem (nzA q.1 h)
  let p : ℝ × ℝ := (t,0)
  have m : localMap r z p = y := by
    rw [localMap,Function.comp_apply,show coordinates z p = (t,z) from coordsZero _ _]
    exact (shells q).2.1 _ h
  let L := localMap r z
  have l : ContDiff ℝ ∞ L := (pushSmooth r).comp (coordsD z)
  have s : DifferentiableAt ℝ (rolled r A) (L p) := by
    rw [show L p = y from m]
    exact (localD (roll_nbr H q) h).self_of_nhds.differentiableAt (by simp)
  have u : 0 < radiusSq (rolled r A (L p)) := by
    rw [show L p = y from m,roll_rad H q h]
    exact sq_pos_of_pos (posIn q (phasetime H (outMem q h)))
  have R := (leave r u).differentiableAt (by simp)
  have V : DifferentiableAt ℝ (A ∘ coordinates z) p :=
    ((H.smooth _ (arcMem d (show p.1 ∈ J from j))).self_of_nhds.comp p
      (coordsD z).contDiffAt).differentiableAt (by simp)
  have eq := uniqueRing (g := pointOut r ∘ rolled r A ∘ L) (show p.1 ∈ J from j) V (R.comp p (s.comp p (l.differentiable (by simp) p)))
    (fun y b => (roll_value H q (arcMem d b)).symm)
  have i : Function.Injective (fderiv ℝ (A ∘ coordinates z) p) := H.rank _ j _ d
  rw [eq,fderiv_comp p (f := rolled r A ∘ L) R (s.comp p (l.differentiable (by simp) p)),
    fderiv_comp p s (l.differentiable (by simp) p)] at i
  have sur : Function.Surjective (fderiv ℝ L p) := (bijective q d (show p.1 ∈ J from j)).2.2
  rw [← show L p = y from m]
  intro x w e
  obtain ⟨a,rfl⟩ := sur x
  obtain ⟨b,rfl⟩ := sur w
  apply congrArg (fderiv ℝ L p)
  exact i (congrArg (fderiv ℝ (pointOut r) (rolled r A (L p))) e)

theorem send_smooth (L : Knot l) (H : Band k l r a) {p} (j : p ∈ Cylinder) :
    ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ (unrolled r a) x := by
  have s := localD H.smooth (inMem H.range j)
  have c := (pushSmooth r).continuous.continuousAt (x := p)
  have m := rsmooth.continuous.continuousAt.comp (s.self_of_nhds.continuousAt.comp c)
  filter_upwards [c.eventually s,m.eventually (lt_mem_nhds (pos L H (inMem H.range j)))] with y v w
  exact (leave r w).comp y (v.comp y (pushSmooth r).contDiffAt)

theorem release (q : r ∈ Ioo (0:ℝ) 1) {x : E} (p : 0 < radiusSq x) :
    Function.Injective (fderiv ℝ (pointOut r) x) := by
  have e : pointIn r ∘ pointOut r =ᶠ[𝓝 x] id :=
    (rsmooth.continuous.continuousAt.eventually (lt_mem_nhds p)).mono fun _ h => (shells q).2.2.2 _ h
  have d := fderiv_comp x ((enter r).differentiable (by simp) _) ((leave r p).differentiableAt (by simp))
  rw [e.fderiv_eq,fderiv_id] at d
  exact Function.LeftInverse.injective (g := fderiv ℝ (pointIn r) (pointOut r x))
    (fun v => DFunLike.congr_fun d.symm v)

theorem rankCylinder : Cylinder_Stmt := by
  intro r a k l _ L H t j z h
  let p : ℝ × ℝ := (t,0)
  have m : localMap r z p ∈ annulus r := inMem H.range (arcMem h j)
  have u := pos L H m
  have l : ContDiff ℝ ∞ (localMap r z) := (pushSmooth r).comp (coordsD z)
  have d := (localD H.smooth m).self_of_nhds.differentiableAt (by simp)
  have f := l.differentiable (by simp) p
  change Function.Injective (fderiv ℝ (pointOut r ∘ (a ∘ localMap r z)) p)
  rw [fderiv_comp p (f := a ∘ localMap r z) ((leave r u).differentiableAt (by simp)) (d.comp p f),
    fderiv_comp p d f]
  exact (release H.range u).comp ((H.immersion _ m).comp (bijective H.range h (show p.1 ∈ J from j)).2.1)

end Frontier.RudolphAnnulus8L
end
