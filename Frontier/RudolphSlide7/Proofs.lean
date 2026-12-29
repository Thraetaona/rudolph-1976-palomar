module

public import Frontier.RudolphSlide7.Statements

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
namespace Frontier.RudolphSlide7

theorem segment : Arc_Stmt := by
  rintro η A a b ⟨ha,al,ah⟩ ⟨hb,bl,bh⟩ t
  have p := t.property.1
  have q := sub_nonneg.mpr t.property.2
  refine ⟨?_,?_,?_⟩
  · rw [normSq_eq_norm_sq] at ha hb ⊢
    have tri := norm_add_le ((1-t.val) • a) (t.val • b)
    rw [norm_smul_of_nonneg q,norm_smul_of_nonneg p] at tri
    apply le_trans (b := max ‖a‖ ‖b‖ ^ 2)
    · apply pow_le_pow_left₀ (norm_nonneg _) (tri.trans _)
      rcases le_total ‖a‖ ‖b‖ with h|h
      · rw [max_eq_right h]; nlinarith
      rw [max_eq_left h]; nlinarith
    rcases le_total ‖a‖ ‖b‖ with h|h
    · rw [max_eq_right h]; exact hb
    rw [max_eq_left h]; exact ha
  · simp only [arc,add_im,smul_im,smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left al q,mul_le_mul_of_nonneg_left bl p]
  simp only [arc,add_im,smul_im,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left ah q,mul_le_mul_of_nonneg_left bh p]

theorem slide : Slide_Stmt := by
  intro s t η r T F hs pos lt sm tube win data w S inside l hl
  have sr := tube.pos
  have th := pos.trans lt
  have nz : 0 < Real.sqrt (1-r^2) := Real.sqrt_pos.mpr (by nlinarith)
  have scale (z : Circle) : s*(edgePoint r z).im = Real.sqrt (1-r^2)*(s*(z:ℂ).im) := by
    simp only [edgePoint,smul_im,smul_eq_mul,mul_left_comm]
  have std (z : Circle) (a : s*(edgePoint r z).im ≤ t) :
      ray T (z,w) r = leaf (edgePoint r z) w := by
    have e := radial sr sm z w
    have b : s*(ray initial (z,w) r).1.im ≤ t := by rw [e]; exact a
    exact (win _ (tip_norm (z,w) sr.le).le (Or.inl b)).trans e
  have rayc : Continuous (fun z => ray T (z,w) r) :=
    tube.cont.comp_continuous (show Continuous (fun z : Circle => (z,r • (w:ℂ))) from continuous_id.prodMk continuous_const)
      (fun z => (tip_norm (z,w) sr.le).le)
  have eq (z : Circle) (e : s*(z:ℂ).im = 0) :
      ray T (z,w) r = leaf ((edgePoint r z).re : ℂ) w := by
    have a : s*(edgePoint r z).im = 0 := by rw [scale,e,mul_zero]
    rw [std z (a.le.trans th.le)]
    have ne : s ≠ 0 := by intro h; subst s; norm_num at hs
    exact congrArg (fun v => leaf v w) (Complex.ext rfl (by rw [ofReal_im]; exact (mul_eq_zero.mp a).resolve_left ne))
  have dc : Continuous (leveled s r T w) := by
    unfold leveled
    exact rayc.if_le (by unfold leaf edgePoint; fun_prop)
      continuous_const (by fun_prop) (fun z e => eq z e.symm)
  have both (z : Circle) : (l z).val = leveled s r T w z ∨
      ∃ a ∈ Strip η (1-r^2), ∃ b ∈ Strip η (1-r^2),
        (l z).val = leaf a w ∧ leveled s r T w z = leaf b w := by
    rw [hl z]
    rcases le_total η (s*(edgePoint r z).im) with hi|lo
    · have g : 0 ≤ s*(z:ℂ).im := by
        rw [scale] at hi
        exact ((mul_pos_iff_of_pos_left nz).mp (pos.trans_le hi)).le
      exact Or.inl (by rw [leveled,ite_eq_left g];exact (data.2 z w).1 hi)
    obtain ⟨v,m,gv,ev⟩ := (data.2 z w).2 lo
    have sg : s = 1 ∨ s = -1 := sq_eq_one_iff.mp hs
    have mv : v ∈ Strip η (1-r^2) := by
      refine ⟨m,?_⟩
      rcases sg with rfl|rfl <;> constructor <;> linarith
    refine Or.inr ⟨v,mv,?_⟩
    have bd := edge_norm sr sm z
    by_cases h : 0 ≤ s*(z:ℂ).im
    · refine ⟨edgePoint r z,⟨bd.le,?_⟩,ev,?_⟩
      · have u : 0 ≤ s*(edgePoint r z).im := by rw [scale]; exact mul_nonneg nz.le h
        rcases sg with rfl|rfl <;> constructor <;> linarith
      rw [leveled,ite_eq_left h,std z (lo.trans lt.le)]
    refine ⟨((edgePoint r z).re:ℂ),⟨?_,?_⟩,ev,ite_eq_right h⟩
    · rw [normSq_ofReal,← bd,normSq_apply]
      nlinarith [sq_nonneg (edgePoint r z).im]
    simp only [ofReal_im];exact ⟨by linarith,pos.le⟩
  have hq (z) : leveled s r T w z ∈ S := by
    rcases both z with e|⟨a,_,b,mb,_,e⟩
    · rw [← e]; exact (l z).property
    rw [e]; exact inside b mb
  let q : C(Circle,↥S) := ⟨fun z => ⟨leveled s r T w z,hq z⟩,dc.subtype_mk hq⟩
  let mid (x : I × Circle) := arc (l x.2).val.1 (q x.2).val.1 x.1
  let H (x : I × Circle) : E := (mid x,
    (l x.2).val.2 + ((leaf (mid x) w).2 - (leaf (l x.2).val.1 w).2))
  have good (x : I × Circle) : H x ∈ S ∧ (x.1 = 1 → H x = (q x.2).val) := by
    have go (z) : (q z).val = leveled s r T w z := rfl
    rcases both x.2 with e|⟨a,ma,b,mb,u,v⟩
    · have d : (q x.2).val = (l x.2).val := (go _).trans e.symm
      have fixed : H x = (l x.2).val := by
        have m : mid x = (l x.2).val.1 := by
          unfold mid arc
          rw [d,← add_smul,sub_add_cancel,one_smul]
        simp [H,m]
      exact ⟨fixed.symm ▸ (l x.2).property,fun _ => fixed.trans d.symm⟩
    have d := (go _).trans v
    have form : H x = leaf (arc a b x.1) w := by
      simp only [H,mid,u,d,leaf,add_sub_cancel]
    refine ⟨form.symm ▸ inside _ (segment ma mb x.1),?_⟩
    intro one
    rw [form,one,d]
    simp [arc]
  have cH : Continuous H := by
    unfold H mid arc leaf
    fun_prop
  refine ⟨q,⟨{ toFun := fun x => ⟨H x,(good x).1⟩
               continuous_toFun := cH.subtype_mk (fun x => (good x).1)
               map_zero_left := ?_
               map_one_left := fun z => Subtype.ext ((good (1,z)).2 rfl) }⟩,fun z => rfl⟩
  intro z
  apply Subtype.ext
  change H (0,z) = (l z).val
  simp [H,mid,arc]

end Frontier.RudolphSlide7
end
