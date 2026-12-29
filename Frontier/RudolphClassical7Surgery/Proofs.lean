module

public import Frontier.RudolphClassical7Surgery.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Set Complex Filter Topology
open scoped ContDiff ComplexConjugate
open Frontier.RudolphSmooth Frontier.RudolphAmbientPatch Frontier.RudolphAmbientMove
  Frontier.RudolphAmbientSum Frontier.RudolphAmbientBoost Frontier.RudolphSplice5Body
  Frontier.RudolphSplice5Choice Frontier.RudolphSplice5Coordinates Frontier.RudolphSplice5Derivative
  Frontier.RudolphSplice5Shift
open Frontier.RudolphZZNeat Frontier.RudolphClassical6Shell Frontier.RudolphClassical7Motion Frontier.RudolphClassical7Rim Frontier.RudolphClassical7Adjust Frontier.RudolphClassical7Dome Frontier.RudolphClassical7Vertical Frontier.RudolphClassical7Fold Frontier.RudolphClassical7Piece
open Frontier.RudolphClassical7Null Frontier.RudolphClassical7Group Frontier.RudolphClassical7Conclusion
  Frontier.RudolphClassical6Values Frontier.RudolphClassical6Types Frontier.RudolphAmbientOriented
namespace Frontier.RudolphClassical7Surgery


variable {a b c d e : Loop} {z : ℂ}

theorem seam (S : Splice a b c) (D : Ready a d) (F : Ready c e)
    (h : z ∈ disk2) (p : z.im = 0) : piece 1 d =ᶠ[𝓝 z] piece (-1) e := by
  apply (matchWall D (by norm_num) z h p).trans
  apply Filter.EventuallyEq.trans _ (matchWall F (by norm_num) z h p).symm
  filter_upwards with w
  split
  · next r => rw [wall,wall,(S.upper _ (topcircle r) r.le).2]
  rfl

theorem agree (S : Splice a b c) (D : Ready a d) (F : Ready c e)
    (h : z ∈ disk2) :
    (0 ≤ z.im → joint d e =ᶠ[𝓝 z] piece 1 d) ∧
    (z.im ≤ 0 → joint d e =ᶠ[𝓝 z] piece (-1) e) := by
  rcases lt_trichotomy z.im 0 with l|l|l
  · refine ⟨fun t => (l.not_ge t).elim, fun _ => ?_⟩
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds l)] with w p
    exact ite_eq_right p.not_ge
  · have g : joint d e =ᶠ[𝓝 z] piece 1 d := by
      filter_upwards [seam S D F h l] with w j
      simp [joint,j]
    exact ⟨fun _ => g,fun _ => g.trans (seam S D F h l)⟩
  refine ⟨fun _ => ?_,fun t => (l.not_ge t).elim⟩
  filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds l)] with w p
  exact ite_eq_left p.le

theorem plus (h : z ∈ disk2) (p : 0 ≤ z.im) : z ∈ halfDisk 1 := ⟨h, by simpa using p⟩
theorem minus (h : z ∈ disk2) (p : z.im ≤ 0) : z ∈ halfDisk (-1) := ⟨h, by simpa using p⟩

theorem rim (S : Splice a b c) (D : Ready a d) (F : Ready c e) :
    EqOn (joint d e) b circle1 := by
  intro z hz
  have h : z ∈ disk2 := le_of_eq hz
  rcases le_or_gt 0 z.im with p|p
  · obtain ⟨_,m,l⟩ := halves (by norm_num) z (plus h p)
    have t := m.mpr (.inr hz)
    have q : (takeIn 1 z).im ≤ 0 := by rw [l hz]; exact neg_nonpos.mpr (Real.sqrt_nonneg _)
    rw [((agree S D F h).1 p).self_of_nhds,piece,D.2.2.1 t,(S.lower _ t q).1,
      (S.upper _ hz p).1]
    exact (Frontier.RudolphClassical7Fold.inverse (by norm_num)).2 z
  have l : takeIn (-1) z = z := by
    apply Complex.ext <;> simp [takeIn,physical hz,abs_of_neg p]
    ring
  rw [((agree S D F h).2 p.le).self_of_nhds,piece,l,F.2.2.1 hz,(S.lower _ hz p.le).2]
  have q := S.right.round hz
  have j := (roofBound (show b z ∈ ball4 from le_of_eq q)).2.2.mp q
  rw [abs_of_neg (S.below _ hz p)] at j
  apply Prod.ext
  · apply Complex.ext
    · rfl
    change -1*(roofE (b z) - (b z).1.im)/2 = (b z).1.im
    linarith
  rfl

theorem injective (S : Splice a b c) (D : Ready a d) (F : Ready c e) :
    InjOn (joint d e) disk2 := by
  have A := shape D (s := 1) (by norm_num)
  have B := shape F (s := -1) (by norm_num)
  have I {x y : ℂ} (a : x ∈ disk2) (b : y ∈ disk2) (l : 0 ≤ x.im) (r : 0 ≤ y.im)
      (e : joint d e x = joint d e y) : x = y :=
    A.1 (plus a l) (plus b r) ((((agree S D F a).1 l).self_of_nhds.symm.trans e).trans
      ((agree S D F b).1 r).self_of_nhds)
  have X {x y : ℂ} (a : x ∈ disk2) (b : y ∈ disk2) (l : 0 ≤ x.im) (r : y.im ≤ 0)
      (g : joint d e x = joint d e y) : x = y := by
    apply I a b l _ g
    have h := (A.2 x (plus a l)).2.1
    have u := (B.2 y (minus b r)).2
    have eq := g
    rw [((agree S D F a).1 l).self_of_nhds,((agree S D F b).2 r).self_of_nhds] at eq
    rw [eq] at h
    exact (u.2.1 (by linarith [u.1])).ge
  intro x a y b g
  rcases le_total 0 x.im with l|l <;> rcases le_total 0 y.im with r|r
  · exact I a b l r g
  · exact X a b l r g
  · exact (X b a r l g.symm).symm
  rw [((agree S D F a).2 l).self_of_nhds,((agree S D F b).2 r).self_of_nhds] at g
  exact B.1 (minus a l) (minus b r) g

theorem surgery : Surgery_Stmt := by
  intro a b c d e S D F
  have R (z) (h : z ∈ disk2) :
      (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (joint d e) w) ∧
      Function.Injective (fderiv ℝ (joint d e) z) ∧
      joint d e z ∈ ball4 ∧ (joint d e z ∈ sphere3 ↔ z ∈ circle1) := by
    have T {k f s} (G : Ready k f) (p : s^2 = 1) (u : z ∈ halfDisk s)
        (g : joint d e =ᶠ[𝓝 z] piece s f) :
        (∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ (joint d e) w) ∧
        Function.Injective (fderiv ℝ (joint d e) z) ∧
        joint d e z ∈ ball4 ∧ (joint d e z ∈ sphere3 ↔ z ∈ circle1) := by
      have j := (shape G p).2 _ u
      obtain ⟨o,r⟩ := Frontier.RudolphClassical7Piece.rank G p _ u
      rw [g.fderiv_eq,g.self_of_nhds]
      refine ⟨?_,r,j.1,j.2.2.2⟩
      filter_upwards [o,eventually_eventually_nhds.mpr g] with w l q
      exact l.congr_of_eventuallyEq q
    rcases le_total 0 z.im with l|l
    · exact T D (by norm_num) (plus h l) ((agree S D F h).1 l)
    exact T F (by norm_num) (minus h l) ((agree S D F h).2 l)
  let V := {w | ContDiffAt ℝ ∞ (joint d e) w}
  exact ⟨⟨interior V,isOpen_interior,fun _ h => mem_interior_iff_mem_nhds.mpr (R _ h).1,
    fun _ h => (show ContDiffAt ℝ ∞ (joint d e) _ from interior_subset h).contDiffWithinAt⟩,
    injective S D F,fun _ h => (R _ h).2.1,fun _ h => (R _ h).2.2.1,
    fun _ h => (R _ h).2.2.2,(rim S D F).image_eq⟩

theorem position (S : Splice a b c) (A : FreeSide 1 a) (B : FreeSide (-1) b) :
    Slack a ∧ Slack c := by
  have H (w) (h : w ∈ circle1) (l : |w.im| ≤ 1/2) : a w = standard w ∧ b w = standard w := by
    obtain ⟨x,y⟩ := abs_le.mp l
    exact ⟨(A.2 _ h).1 (by linarith),(B.2 _ h).1 (by linarith)⟩
  constructor
  · refine ⟨S.left,fun w h => ⟨fun l => (H _ h l).1,S.above w h,?_⟩⟩
    intro r
    rw [(S.lower w h r.le).1]
    exact r
  refine ⟨S.result,fun w h => ⟨?_,?_,?_⟩⟩
  · intro l
    rcases le_total 0 w.im with x|x
    · exact (S.upper _ h x).2.trans (H _ h l).1
    exact (S.lower _ h x).2.trans (H _ h l).2
  · intro l
    rw [(S.upper _ h l.le).2]
    exact S.above _ h l
  intro l
  rw [(S.lower _ h l.le).2]
  exact S.below _ h l

theorem move {x y} (K : Knot x) (i : Isotopic x y) (s : ∃ d, Disk x d) : ∃ f, Disk y f := by
  obtain ⟨_,_,_,_,p⟩ := Frontier.RudolphAmbientTransport.disks x y K i
  obtain ⟨d,D⟩ := s
  exact ⟨_,(p.2.2.2 d D).2.2.1⟩

theorem deletion : Deletion_Stmt := by
  intro a b c S d e D F
  obtain ⟨x,y,z,u,v,w,X,Y,T⟩ := slack S
  obtain ⟨A,C⟩ := position T X Y
  obtain ⟨_,d'⟩ := move S.left u ⟨d,D⟩
  obtain ⟨_,e'⟩ := move S.result w ⟨e,F⟩
  obtain ⟨g,h⟩ := verticalize A d'
  obtain ⟨j,l⟩ := verticalize C e'
  exact move T.right (.symm _ _ v) ⟨joint g j,surgery T ⟨A,h⟩ ⟨C,l⟩⟩

theorem classes : Laws_Stmt := Frontier.RudolphClassical7Conclusion.compare.1.mp deletion

theorem equal : Equality_Stmt := by
  intro a b c S
  have h := inverse_laws.2.1 _ S.right
  rw [inverse_laws.1] at h
  rw [criterion _ S.result,← classes.zero _ S.result,classes.join _ _ _ S,
    classes.negative _ h,← sub_eq_add_neg,sub_eq_zero]

theorem bridge : Bridge_Stmt := Frontier.RudolphClassical7Conclusion.compare.2 deletion

end Frontier.RudolphClassical7Surgery
end

