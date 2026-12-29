module

public import Frontier.RudolphSplice5Window.Statements

@[expose] public section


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
open Frontier.RudolphSplice5Symmetry Frontier.RudolphSplice5Sides Frontier.RudolphSplice5Union Frontier.RudolphSplice5Dock Frontier.RudolphSplice5Clip Frontier.RudolphSplice5Half Frontier.RudolphSplice5Strip
namespace Frontier.RudolphSplice5Window

theorem edge_norm {r : ℝ} (p : 0 < r) (h : r < 1) (z : Circle) :
    normSq (edgePoint r z) = 1-r^2 := by
  unfold edgePoint
  rw [normSq_eq_norm_sq,norm_smul_of_nonneg (Real.sqrt_nonneg _),Circle.norm_coe,mul_one,
    Real.sq_sqrt (by nlinarith)]

theorem radial {r : ℝ} (p : 0 < r) (hr : r < 1) (z w : Circle) :
    ray initial (z,w) r = leaf (edgePoint r z) w := by
  have e := tip_norm (z,w) p.le
  change ‖r • (w:ℂ)‖ = r at e
  change (Real.sqrt (1-normSq (r • (w:ℂ))) • (z:ℂ),r • (w:ℂ)) = _
  have h : normSq (edgePoint r z) = Real.sqrt (1-r^2)^2 := by
    rw [normSq_eq_norm_sq,edgePoint,norm_smul_of_nonneg (Real.sqrt_nonneg _),
      Circle.norm_coe,mul_one]
  rw [normSq_eq_norm_sq,e,leaf,h,Real.sq_sqrt (by nlinarith),sub_sub_cancel,Real.sqrt_sq p.le]
  rfl

theorem flat : Flat_Stmt := by
  intro s t r T p h H
  constructor
  · intro x hx le
    have law : x ∈ outside T r ↔ x ∈ outside initial r := by
      constructor
      · intro a
        refine ⟨hx,?_⟩
        rintro ⟨y,k,rfl⟩
        exact a.2 ⟨y,k,H y (show ‖y.2‖ < r from k).le (Or.inl le)⟩
      intro a
      refine ⟨hx,?_⟩
      rintro ⟨y,k,rfl⟩
      exact a.2 ⟨y,k,(H y (show ‖y.2‖ < r from k).le (Or.inr le)).symm⟩
    rw [law,RudolphBookBasis.cover h]
    change x ∈ sphere3 ∧ r ≤ ‖x.2‖ ↔ _
    have sn : normSq x.1 + normSq x.2 = 1 := hx
    rw [normSq_eq_norm_sq (z := x.2)] at sn
    constructor
    · intro a; nlinarith [a.2]
    intro a; exact ⟨hx,by nlinarith [norm_nonneg x.2]⟩
  intro u m le
  let z := direction u
  have eq : edgePoint r z = u := by
    unfold edgePoint
    rw [← m,normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
    exact decompose _
  refine ⟨z,fun w => ?_⟩
  have x := (radial p h z w).trans (congrArg (fun v => leaf v w) eq)
  have l : s*(ray initial (z,w) r).1.im ≤ t := by rw [x]; exact le
  exact (H _ (tip_norm (z,w) p.le).le (Or.inl l)).trans x

theorem sign {s t r : ℝ} {T} (p : 0 < t) (h : r < 1)
    (H : Window s t r T) {x : Point} (hx : x ∈ solid r) :
    (0 ≤ s*(T x).1.im ↔ 0 ≤ s*(x.1:ℂ).im) ∧
    (s*(T x).1.im ≤ 0 ↔ s*(x.1:ℂ).im ≤ 0) := by
  have q := Real.sqrt_pos.mpr (RudolphBookBasis.bound (lt_of_le_of_lt hx h : ‖x.2‖ < 1))
  have law : s*(initial x).1.im = Real.sqrt (1-normSq x.2)*(s*(x.1:ℂ).im) := by
    simp only [initial,RudolphLongitude.chart,smul_im,smul_eq_mul,mul_left_comm]
  by_cases e : s*(initial x).1.im ≤ t ∨ s*(T x).1.im ≤ t
  · rw [H _ hx e,law,mul_nonneg_iff_of_pos_left q]
    exact ⟨Iff.rfl,by constructor <;> intro h₁ <;> nlinarith⟩
  push Not at e
  have u := p.trans e.1
  rw [law,mul_pos_iff_of_pos_left q] at u
  exact ⟨iff_of_true (p.trans e.2).le u.le,iff_of_false (p.trans e.2).not_ge u.not_ge⟩

theorem spherical : Spherical_Stmt := by
  intro t r T U pt hr a b A B
  let V := joint T U
  have same (x : Point) (m : x ∈ solid r) (h : (x.1:ℂ).im = 0) : T x = U x := by
    have e : (initial x).1.im = 0 := by simp [initial,RudolphLongitude.chart,h]
    exact (A _ m (Or.inl (by rw [e,mul_zero]; exact pt.le))).trans
      (B _ m (Or.inl (by rw [e,mul_zero]; exact pt.le))).symm
  have up (x : Point) (h : 0 ≤ (x.1:ℂ).im) : V x = T x := by simp [V,joint,h]
  have down (x : Point) (m : x ∈ solid r) (h : (x.1:ℂ).im ≤ 0) : V x = U x := by
    rcases lt_or_eq_of_le h with l|l
    · simp [V,joint,l.not_ge]
    exact (up x l.ge).trans (same x m l)
  have st (x : Point) (m : x ∈ solid r) :
      (0 ≤ (T x).1.im ↔ 0 ≤ (x.1:ℂ).im) ∧ ((T x).1.im ≤ 0 ↔ (x.1:ℂ).im ≤ 0) :=
    by simpa using sign pt hr A m
  have su (x : Point) (m : x ∈ solid r) :
      (0 ≤ (U x).1.im ↔ 0 ≤ (x.1:ℂ).im) ∧ ((U x).1.im ≤ 0 ↔ (x.1:ℂ).im ≤ 0) :=
    by simpa [and_comm] using sign pt hr B m
  have sv (x : Point) (m : x ∈ solid r) :
      (0 ≤ (V x).1.im ↔ 0 ≤ (x.1:ℂ).im) ∧ ((V x).1.im ≤ 0 ↔ (x.1:ℂ).im ≤ 0) := by
    rcases le_total 0 (x.1:ℂ).im with l|l
    · rw [up x l]; exact st _ m
    rw [down x m l]; exact su _ m
  have upper (x : E) (h : 0 ≤ x.1.im) : x ∈ outside V r ↔ x ∈ outside T r := by
    constructor
    · intro y
      refine ⟨y.1,?_⟩
      rintro ⟨u,l,rfl⟩
      exact y.2 ⟨u,l,up u ((st u (show ‖u.2‖ < r from l).le).1.mp h)⟩
    intro y
    refine ⟨y.1,?_⟩
    rintro ⟨u,l,rfl⟩
    exact y.2 ⟨u,l,(up u ((sv u (show ‖u.2‖ < r from l).le).1.mp h)).symm⟩
  have lower (x : E) (h : x.1.im ≤ 0) : x ∈ outside V r ↔ x ∈ outside U r := by
    constructor
    · intro y
      refine ⟨y.1,?_⟩
      rintro ⟨u,l,rfl⟩
      have m : u ∈ solid r := (show ‖u.2‖ < r from l).le
      exact y.2 ⟨u,l,down u m ((su u m).2.mp h)⟩
    intro y
    refine ⟨y.1,?_⟩
    rintro ⟨u,l,rfl⟩
    have m : u ∈ solid r := (show ‖u.2‖ < r from l).le
    exact y.2 ⟨u,l,(down u m ((sv u m).2.mp h)).symm⟩
  refine ⟨⟨a.pos,?_,?_,?_,?_⟩,upper,lower,?_⟩
  · let X := {x : Point | 0 ≤ (x.1:ℂ).im}
    let Y := {x : Point | (x.1:ℂ).im ≤ 0}
    have c : IsClosed (solid r) := isClosed_le continuous_snd.norm continuous_const
    have i : ContinuousOn V (solid r ∩ X) := (a.cont.mono inter_subset_left).congr
      (fun x hx => up x hx.2)
    have j : ContinuousOn V (solid r ∩ Y) := (b.cont.mono inter_subset_left).congr
      (fun x hx => down x hx.1 hx.2)
    exact (i.union_of_isClosed j (c.inter (isClosed_le continuous_const (by fun_prop)))
      (c.inter (isClosed_le (by fun_prop) continuous_const))).mono fun x hx =>
        (le_total 0 (x.1:ℂ).im).imp (fun p => ⟨hx,p⟩) (fun p => ⟨hx,p⟩)
  · intro x hx y hy e
    change V x = V y at e
    rcases le_total 0 (V x).1.im with l|l
    · exact a.inj hx hy ((up x ((sv _ hx).1.mp l)).symm.trans
        (e.trans (up y ((sv _ hy).1.mp (e ▸ l)))))
    exact b.inj hx hy ((down x hx ((sv _ hx).2.mp l)).symm.trans
      (e.trans (down y hy ((sv _ hy).2.mp (e ▸ l)))))
  · intro x hx
    change V x ∈ sphere3
    rcases le_total 0 (x.1:ℂ).im with l|l
    · rw [up x l]; exact a.round hx
    rw [down x hx l]; exact b.round hx
  · have e : outside V r = (outside T r ∩ {x | 0 ≤ x.1.im}) ∪
        (outside U r ∩ {x | x.1.im ≤ 0}) := by
      ext x
      constructor
      · intro hx
        exact (le_total 0 x.1.im).imp (fun h => ⟨(upper _ h).mp hx,h⟩)
          (fun h => ⟨(lower _ h).mp hx,h⟩)
      rintro (⟨k,l⟩|⟨k,l⟩)
      · exact (upper _ l).mpr k
      exact (lower _ l).mpr k
    rw [show joint T U = V from rfl,e]
    exact (a.compact.inter_right (isClosed_le continuous_const (by fun_prop))).union
      (b.compact.inter_right (isClosed_le (by fun_prop) continuous_const))
  intro z
  let u := edgePoint r z
  have mem (w : Circle) : (z,r • (w:ℂ)) ∈ solid r := (tip_norm (z,w) a.pos.le).le
  have first (w) : (ray initial (z,w) r).1.im = u.im :=
    congrArg (fun x : E => x.1.im) (radial a.pos hr z w)
  have angle : u.im = Real.sqrt (1-r^2)*(z:ℂ).im := by simp [u,edgePoint]
  have nn := Real.sqrt_nonneg (1-r^2)
  by_cases high : t < u.im
  · have ge : 0 ≤ (z:ℂ).im := le_of_not_gt fun l =>
      (pt.trans high).not_ge (angle.trans_le (mul_nonpos_of_nonneg_of_nonpos nn l.le))
    left
    intro w
    refine ⟨up _ ge,le_of_not_gt fun lt => ?_⟩
    have e := A _ (mem w) (Or.inr (by rw [one_mul]; exact lt.le))
    have c : ray T (z,w) r = ray initial (z,w) r := e
    rw [c,first] at lt
    exact high.not_ge lt.le
  by_cases low : u.im < -t
  · have le : (z:ℂ).im ≤ 0 := le_of_not_gt fun l =>
      (low.trans (neg_neg_of_pos pt)).not_ge ((mul_nonneg nn l.le).trans_eq angle.symm)
    right; left
    intro w
    refine ⟨down _ (mem w) le,le_of_not_gt fun lt => ?_⟩
    have e := B _ (mem w) (Or.inr (by rw [neg_one_mul]; exact neg_le.mp lt.le))
    have c : ray U (z,w) r = ray initial (z,w) r := e
    rw [c,first] at lt
    exact low.not_ge lt.le
  right; right
  refine ⟨u,edge_norm a.pos hr z,le_of_not_gt low,le_of_not_gt high,?_⟩
  intro w
  refine Eq.trans ?_ (radial a.pos hr z w)
  rcases le_total 0 (z:ℂ).im with l|l
  · exact (up _ l).trans (A _ (mem w) (Or.inl (by rw [one_mul]; exact (first w).trans_le (le_of_not_gt high))))
  exact (down _ (mem w) l).trans (B _ (mem w) (Or.inl (by rw [neg_one_mul]; exact neg_le.mpr ((le_of_not_gt low).trans_eq (first w).symm))))

end Frontier.RudolphSplice5Window
end
