module

public import Frontier.RudolphPorts10.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
noncomputable section
open Set Topology Frontier.RudolphCaps5Glue Frontier.RudolphPhase
  Frontier.RudolphTiles8Sphere Frontier.RudolphBridge8 Frontier.RudolphLabels9
open scoped Classical OnePoint
open Frontier.RudolphPower9 Frontier.RudolphConnector9 Frontier.RudolphSew10
namespace Frontier.RudolphPorts10
theorem mapped {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace T]
    [T2Space T] [CompactSpace S]
    (i : C(T,R)) (inj : Function.Injective i) (f : C(S,T))
    (op : IsOpenMap f) (finite : ∀ y, (f ⁻¹' {y}).Finite)
    (reg : ∀ x, i (f x) ∈ ordinary → ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn f U) :
    Local (i.comp f) := by
  constructor
  · intro y
    by_cases m : y ∈ range i
    · obtain ⟨x,rfl⟩ := m
      exact (finite x).subset (fun _ h => inj h)
    exact (finite_empty.subset (fun x h => (m ⟨f x,h⟩).elim))
  · intro U o
    have e : range (i.comp f) \ i.comp f '' U = i '' (range f \ f '' U) := by
      ext y
      constructor
      · rintro ⟨⟨x,rfl⟩,no⟩
        refine ⟨f x,⟨mem_range_self _,?_⟩,rfl⟩
        rintro ⟨z,hz,eq⟩
        exact no ⟨z,hz,congrArg i eq⟩
      rintro ⟨_,⟨⟨x,rfl⟩,no⟩,rfl⟩
      refine ⟨⟨x,rfl⟩,?_⟩
      rintro ⟨z,hz,eq⟩
      exact no ⟨z,hz,inj eq⟩
    rw [e]
    have cl : IsClosed (range f) := (isCompact_range f.continuous).isClosed
    exact i.continuous.isClosedMap _ (cl.sdiff (op _ o))
  intro x m
  obtain ⟨V,o,h,s⟩ := reg x m
  exact ⟨V,o,h,fun _ a _ b e => s a b (inj e)⟩

theorem ports : Ports_Stmt := by
  intro n hn a ha
  let _ := compact
  obtain ⟨onto,op,fin,reg,_,_,_⟩ := power hn
  have lo (z : Disc) : low a n z = ↑(1+a*z.val^n) := rfl
  have hi (z : Disc) : high a n z = poleAt (a*z.val^n) := rfl
  have hz (z : Disc) (h : z.val = 0) : high a n z = ∞ := by
    rw [hi,h,zero_pow hn.ne',mul_zero,pole.2.2.1]
  have hz₀ := hz (includeCore zero) rfl
  have nz : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have closed (y : ℂ) (m : ‖y‖ ≤ ‖a‖) : ∃ z : Disc, a*z.val^n = y := by
    obtain ⟨z,h⟩ := onto ⟨y/a,by rw [norm_div]; exact (div_le_one nz).mpr m⟩
    exact ⟨z,by rw [show z.val^n = y/a from congrArg Subtype.val h,mul_div_cancel₀ _ ha]⟩
  have bb (z : Disc) : ‖a*z.val^n‖ ≤ ‖a‖ := by
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right nz.le (pow_le_one₀ (norm_nonneg _) z.property)
  have less (z : Core) : ‖a*z.val^n‖ < ‖a‖ := by
    rw [norm_mul,norm_pow]
    exact mul_lt_of_lt_one_right nz (pow_lt_one₀ (norm_nonneg _) z.property hn.ne')
  have fromHi {z : Disc} {x : ℂ} (e : high a n z = ↑x) : x = (a*z.val^n)⁻¹ ∧ a*z.val^n ≠ 0 := by
    rw [hi] at e
    by_cases m : a*z.val^n = 0
    · rw [m,pole.2.2.1] at e
      cases e
    rw [pole.2.2.2 _ m] at e
    exact ⟨OnePoint.coe_injective e.symm,m⟩
  refine ⟨?_,?_,?_,?_,⟨_,hz₀⟩,?_,?_,?_,?_⟩
  · let i : C(Disc,R) := ⟨fun z => ↑(1+a*z.val),OnePoint.continuous_coe.comp (by fun_prop)⟩
    refine mapped i (fun x y e => Subtype.ext (mul_left_cancel₀ ha
      (add_left_cancel (OnePoint.coe_injective e)))) (raise n) op fin ?_
    intro z m
    apply reg
    intro e
    apply m.2.1
    change low a n z = _
    rw [lo,e,zero_pow hn.ne',mul_zero,add_zero]
  · let i : C(Disc,R) := ⟨fun z => poleAt (a*z.val),pole.1.comp (by fun_prop)⟩
    refine mapped i (fun x y e => Subtype.ext (mul_left_cancel₀ ha (pole.2.1 e)))
      (raise n) op fin ?_
    exact fun z m => reg z (fun e => m.2.2 (hz z e))
  · refine ⟨?_,n,a,1,hn,ha,one_pos,fun _ _ _ => rfl⟩
    change (↑(1+a*(0:ℂ)^n) : R) = ↑(1:ℂ)
    rw [zero_pow hn.ne',mul_zero,add_zero]
  · refine ⟨hz₀,n,a,1,hn,ha,one_pos,?_⟩
    intro z ne _
    exact pole.2.2.2 _ (mul_ne_zero ha (pow_ne_zero n (fun e => ne (Subtype.ext e))))
  · rintro ⟨z,e⟩
    rw [lo] at e
    cases e
  · intro x
    constructor
    · rintro ⟨z,e⟩
      rw [lo] at e
      rw [← OnePoint.coe_injective e,add_sub_cancel_left]
      exact bb z
    intro h
    obtain ⟨z,e⟩ := closed _ h
    exact ⟨z,by rw [lo,e,add_sub_cancel]⟩
  · intro x
    constructor
    · rintro ⟨z,e⟩
      obtain ⟨rfl,g⟩ := fromHi e
      rw [norm_inv]
      exact (inv_le_inv₀ nz (norm_pos_iff.mpr g)).mpr (bb z)
    intro h
    have hx : 0 < ‖x‖ := lt_of_lt_of_le (inv_pos.mpr nz) h
    have hy : ‖x⁻¹‖ ≤ ‖a‖ := by
      rw [norm_inv,inv_le_comm₀ hx nz]
      exact h
    obtain ⟨z,e⟩ := closed _ hy
    exact ⟨z,by rw [hi,e,pole.2.2.2 _ (inv_ne_zero (norm_pos_iff.mp hx)),inv_inv]⟩
  intro z x
  constructor
  · intro e
    rw [lo] at e
    rw [← OnePoint.coe_injective e,add_sub_cancel_left]
    exact less z
  intro e
  obtain ⟨rfl,g⟩ := fromHi e
  rw [norm_inv]
  exact (inv_lt_inv₀ nz (norm_pos_iff.mpr g)).mpr (less z)
end Frontier.RudolphPorts10
end
