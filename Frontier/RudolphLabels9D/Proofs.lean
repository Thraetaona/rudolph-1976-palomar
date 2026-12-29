module

public import Frontier.RudolphLabels9D.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
open Set Topology Filter
open scoped Classical OnePoint unitInterval
open Frontier.RudolphPhase Frontier.RudolphPatternChart Frontier.RudolphSingular
  Frontier.RudolphTiles8Sphere Frontier.RudolphTiles8Lift Frontier.RudolphTiles8Pair
  Frontier.RudolphStar8 Frontier.RudolphFold8 Frontier.RudolphMesh8 Frontier.RudolphBridge8
  Frontier.RudolphCount8 Frontier.RudolphCaps5Glue
namespace Frontier.RudolphLabels9

variable {Z ι : Type} [TopologicalSpace Z] {f : C(Z,R)}
    {d e : Tri R} {h : C(R,Δ2)} {A B : Equiv.Perm ι} {p n : ι → Tri Z}
    {r : ℝ}

theorem regularAway (H : Atlas d e h) {y : R} (ord : y ∈ ordinary)
    (a : y = d (h y)) (b : y = e (h y)) : regular (h y) := by
  have notMark (c : Mark) : h y ≠ h (pointAt c) := by
    intro eq
    have n : y ≠ pointAt c := by
      cases c
      · exact ord.2.1
      · exact ord.2.2
      exact ord.1
    apply n
    rcases H.fold.2.2.1 (pointAt c) with t|t
    · exact a.trans ((congrArg d eq).trans t.symm)
    exact b.trans ((congrArg e eq).trans t.symm)
  have x : 0 ≤ X (h y) := (h y).val.1.property.1
  have u : X (h y) ≤ 1 := (h y).val.1.property.2
  have l : 0 ≤ Y (h y) := (h y).val.2.property.1
  have v : Y (h y) ≤ X (h y) := (h y).property
  change 0 < X (h y) ∧ Y (h y) < 1 ∧ X (h y) < Y (h y) + 1
  refine ⟨?_,?_,?_⟩
  · by_contra! t
    apply notMark .zero
    rw [pointAt,H.zero]
    exact deltaExt (show X (h y) = 0 by linarith) (show Y (h y) = 0 by linarith)
  · by_contra! t
    apply notMark .pole
    rw [pointAt,H.pole]
    exact deltaExt (show X (h y) = 1 by linarith) (show Y (h y) = 1 by linarith)
  by_contra! t
  apply notMark .one
  rw [pointAt,H.one]
  exact deltaExt (show X (h y) = 1 by linarith) (show Y (h y) = 0 by linarith)

theorem atInj (c : Mark) : Function.Injective (atMark c) := by
  intro x y he
  cases c with
  | zero => exact he
  | one => exact add_left_cancel (show 1+x = 1+y from he)
  | pole => exact inv_injective (show x⁻¹ = y⁻¹ from he)

theorem rayPoint (a : ℂ) (ha : a ≠ 0) (m : ℕ) (hm : 0 < m)
    (U : Set Core) (hU : U ∈ 𝓝 zero) :
    ∃ (z : Core) (r : ℝ), z ∈ U ∧ z ≠ zero ∧ 0 < r ∧ r < 1 ∧ a * z.val^m = (r:ℂ) := by
  obtain ⟨δ,hδ,inc⟩ := Metric.mem_nhds_iff.mp hU
  have pa : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have pm : 0 < min δ 1 := lt_min hδ one_pos
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (zero_lt_one : (0:ℝ) < 1)
    (show 0 < (min δ 1)^m * ‖a‖ by positivity))
  have he := lt_min_iff.mp hr'
  let z := ((r:ℂ)/a)^((m:ℂ)⁻¹)
  have pow : z^m = (r:ℂ)/a := Complex.cpow_nat_inv_pow _ hm.ne'
  have hz : ‖z‖ < min δ 1 := by
    by_contra! h
    have k := pow_le_pow_left₀ pm.le h m
    rw [← norm_pow,pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at k
    exact (not_lt.mpr k) ((div_lt_iff₀ pa).mpr he.2)
  let w : Core := ⟨z,(lt_min_iff.mp hz).2⟩
  have eq : a * w.val^m = (r:ℂ) := by
    change a * z^m = _
    rw [pow,mul_div_cancel₀ _ ha]
  refine ⟨w,r,inc ?_,?_,hr,he.1,eq⟩
  · change dist z (0:ℂ) < δ
    rw [dist_zero_right]
    exact (lt_min_iff.mp hz).1
  intro e
  rw [e,show zero.val = 0 from rfl,zero_pow hm.ne',mul_zero] at eq
  exact hr.ne (by exact_mod_cast eq)

theorem incidence : Incident_Stmt := by
  intro Z ι _ _ _ f d e h p c g H fp hg G
  obtain ⟨fc,m,a,ε,hm,ha,hε,law⟩ := G
  let S := incident p h c (g zero)
  let U := {z : Core | ‖z.val‖ < ε}
  have Uo : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have U0 : zero ∈ U := by simpa [U,zero]
  let ev (i : ι) (z : Core) := p i (h (f (g z)))
  have ec (i) : Continuous (ev i) := (p i).continuous.comp
    (h.continuous.comp (f.continuous.comp hg.continuous))
  have es (i) : i ∈ S ↔ ev i zero = g zero := by simp [S,incident,ev,fc]
  let V := {z : Core | z ∈ U ∧ ∀ i, (ev i z = g z → i ∈ S) ∧ (i ∈ S → ev i z ∈ g '' U)}
  have nb : V ∈ 𝓝 zero := by
    refine inter_mem (Uo.mem_nhds U0) (Filter.eventually_all.mpr ?_)
    intro i
    by_cases hi : i ∈ S
    · have gU := hg.isOpenMap U Uo
      have u : ev i zero ∈ g '' U := ⟨zero,U0,((es i).mp hi).symm⟩
      filter_upwards [((gU.preimage (ec i)).mem_nhds u)] with z hz
      exact ⟨fun _ => hi,fun _ => hz⟩
    have v : ev i zero ≠ g zero := fun t => hi ((es i).mpr t)
    filter_upwards [(isOpen_ne_fun (ec i) hg.continuous).mem_nhds v] with z hz
    exact ⟨fun eq => (hz eq).elim,fun t => (hi t).elim⟩
  obtain ⟨q,r,hq,nq,hr,hr',eq⟩ := rayPoint a ha m hm V nb
  let y := around c r 0
  have fq : f (g q) = y := by rw [law q nq hq.1,eq];exact (posRay c r).symm
  have top : y = d (h y) := by
    unfold y;rw [posRay];apply H.above;cases c <;> simp [atMark,Complex.inv_im]
  have bot : y = e (h y) := by
    unfold y;rw [posRay];apply H.below;cases c <;> simp [atMark,Complex.inv_im]
  have ord : y ∈ ordinary := arcOrd hr hr' c _
  have reg := regularAway H ord top bot
  obtain ⟨i,hi,_⟩ := fp.2 _ reg _ (fq.trans top)
  refine ⟨⟨i,(hq.2 i).1 (by unfold ev; rw [fq]; exact hi)⟩,?_⟩
  have chooseZ (i : ι) : ∃ w : Core, i ∈ S →
      ‖w.val‖ < ε ∧ a * w.val^m = (r:ℂ) ∧ g w = p i (h y) := by
    by_cases hs : i ∈ S
    · obtain ⟨w,hw,ew⟩ := (hq.2 i).2 hs
      unfold ev at ew
      rw [fq] at ew
      have fy : f (g w) = y := by rw [ew,fp.1];exact top.symm
      have nw : w ≠ zero := by
        intro t
        rw [t,fc] at fy
        rw [← fy] at ord
        cases c with
        | zero => exact ord.1 rfl
        | one => exact ord.2.1 rfl
        | pole => exact ord.2.2 rfl
      rw [law w nw hw,show y = _ from posRay c r] at fy
      exact ⟨w,fun _ => ⟨hw,atInj c (OnePoint.coe_injective fy),ew⟩⟩
    exact ⟨zero,fun ht => (hs ht).elim⟩
  choose z hz using chooseZ
  refine ⟨r,m,a,ε,z,hr,hr',hm,ha,law,?_,hz⟩
  intro i hi j hj e
  apply separate fp reg
  exact (hz i hi).2.2.symm.trans
    ((congrArg g (Subtype.ext e)).trans (hz j hj).2.2)

end Frontier.RudolphLabels9
end
