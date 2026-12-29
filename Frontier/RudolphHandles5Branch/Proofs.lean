module

public import Frontier.RudolphHandles5Branch.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

noncomputable section
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphPageH1 Frontier.RudolphSingular Frontier.RudolphHandlePeriods
  Frontier.RudolphPhase Frontier.RudolphFlight Frontier.RudolphMonodromy
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookGlue
  Frontier.RudolphBookScale Frontier.RudolphBookActual Frontier.RudolphSeamPaths
  Frontier.RudolphHandle4Grid Frontier.RudolphHandle4Bridge
  Frontier.RudolphHandle4Cycles Frontier.RudolphHandle4Tests
  Frontier.RudolphHandle4Radial Frontier.RudolphHandle4Rim
  Frontier.RudolphCircle FreeAddCommGroup
open Set Filter Topology
open scoped unitInterval Classical

namespace Frontier.RudolphHandles5Branch

open Complex
variable {p q : ℕ}

theorem rotorPow (hp : 0 < p) (q b : ℕ) : rotor p q b ^ p = 1 := by
  rw [rotor,turn_div _ hp,show (q:ℝ)*b = ((q*b:ℕ):ℝ) by simp,cis_nat]

theorem rotorMod (hp : 0 < p) (q b : ℕ) :
    rotor p q b = cis (((q*b % p : ℕ):ℝ)/p) := by
  have eq : ((q*b%p:ℕ):ℝ) / p + ((q*b/p:ℕ):ℝ) = (q:ℝ)*b/p := by
    have s : ((q*b%p:ℕ):ℝ) + (p:ℝ) * ((q*b/p:ℕ):ℝ) = (q:ℝ)*b := by
      exact_mod_cast Nat.mod_add_div (q*b) p
    field_simp
    linarith
  rw [rotor,← eq,cis_add,cis_nat,mul_one]

theorem rotor_period (hp : 0 < p) (q b : ℕ) : rotor p q (b%p) = rotor p q b := by
  rw [rotorMod hp,rotorMod hp,Nat.mul_mod_mod]

theorem rotors : Rotor_Stmt := by
  intro p q hp cop
  let s : Fin p → Fin p := fun i => ⟨q*i.val%p,Nat.mod_lt _ hp⟩
  have inj : Function.Injective s := by
    intro i j h
    have m : q*i.val ≡ q*j.val [MOD p] := congrArg Fin.val h
    exact Fin.ext ((m.cancel_left_of_coprime cop.gcd_eq_one).eq_of_lt_of_lt i.isLt j.isLt)
  have form (i : Fin p) : rotor p q i = cis ((s i).val/(p:ℝ)) := rotorMod hp q i
  constructor
  · intro i j h
    change rotor p q i = rotor p q j at h
    rw [form,form] at h
    exact inj (RudolphBookSlots.distinct hp h)
  intro z
  constructor
  · intro hz
    obtain ⟨j,hj⟩ := RudolphBookSlots.root hp hz
    obtain ⟨i,rfl⟩ := (Finite.injective_iff_surjective.mp inj) j
    exact ⟨i,(form i).trans hj⟩
  rintro ⟨i,rfl⟩
  exact rotorPow hp q i

theorem hasSheet (hp : 0 < p) (cop : p.Coprime q) (w : ℂ) :
    ∃ b : Fin p, sheet p q b w := by
  by_cases h : w = 0
  · exact ⟨⟨0,hp⟩,by simp [sheet,h,zero_pow hp.ne',zero_cpow
      (inv_ne_zero (by exact_mod_cast hp.ne' : (p:ℂ) ≠ 0))]⟩
  let u := (w^p)^((p:ℂ)⁻¹)
  have eq : u^p = w^p := cpow_nat_inv_pow _ hp.ne'
  have nz := pow_ne_zero p h
  have nu : u ≠ 0 := fun hu => nz (eq.symm.trans (by rw [hu,zero_pow hp.ne']))
  have ee : (w/u)^p = 1 := by rw [div_pow,eq,div_self nz]
  have norm : ‖w/u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hp.ne').mp
    rw [← norm_pow,ee,norm_one,one_pow]
  let z : Circle := ⟨w/u,by change w/u ∈ Metric.sphere (0:ℂ) 1; rw [Metric.mem_sphere,dist_zero_right,norm]⟩
  have root : z^p = 1 := Circle.ext (by rw [Circle.coe_pow,Circle.coe_one]; exact ee)
  obtain ⟨b,hb⟩ := ((rotors hp cop).2 z).mp root
  exact ⟨b,by rw [sheet,hb]; exact (div_mul_cancel₀ _ nu).symm⟩

theorem slit (x : layer p q) (hp : 0 < p)
    (h : x.val.val.2 ^ p ∉ slitPlane) :
    cutoff x.val.val.2 = 1 ∧ (x.val.val.1:ℂ)^q = -1 := by
  let w := x.val.val.2
  let z := (x.val.val.1:ℂ)^q
  let r := ‖value p q x.val.val‖
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) x.val.property.2
  have real : w^p - (cutoff w:ℂ) * z = (r:ℂ) := by
    have k := congrArg (fun a : Circle => (a:ℂ)) x.property
    change (direction (value p q x.val.val):ℂ) = (1:Circle) at k
    rw [direction_val (norm_pos_iff.mp hr),Circle.coe_one,div_eq_one_iff_eq
      (ofReal_ne_zero.mpr hr.ne')] at k
    exact k
  rw [mem_slitPlane_iff] at h
  push Not at h
  have re : (w^p).re - cutoff w * z.re = r := by
    simpa only [sub_re,re_ofReal_mul,ofReal_re] using congrArg re real
  have im : (w^p).im - cutoff w * z.im = 0 := by
    simpa only [sub_im,im_ofReal_mul,ofReal_im] using congrArg im real
  have nn : 0 ≤ cutoff w := le_max_left _ _
  have neg : cutoff w * z.re < 0 := by linarith [h.1]
  have pos : 0 < cutoff w := lt_of_le_of_ne nn (fun he => by rw [← he,zero_mul] at neg; exact (lt_irrefl _ neg))
  have zero : z.im = 0 := (mul_eq_zero.mp (show cutoff w * z.im = 0 by linarith [h.2])).resolve_left pos.ne'
  have zn : ‖z‖ = 1 := by unfold z; rw [norm_pow,Circle.norm_coe,one_pow]
  have ze : z = -1 := by
    have ez : (z.re:ℂ) = z := by apply Complex.ext <;> simp [zero]
    rw [← ez,norm_real,Real.norm_eq_abs,abs_of_neg (neg_of_mul_neg_right neg nn)] at zn
    rw [← ez,show z.re = -1 by linarith]
    simp
  have clo : cutoff w ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have ww : w^p = ((r - cutoff w : ℝ):ℂ) := by
    rw [ze,mul_neg_one] at real
    push_cast
    linear_combination real
  have small : ‖w‖ ≤ 2 := by
    have now : ‖w‖^p ≤ 1 := by
      rw [← norm_pow,ww,norm_real,Real.norm_eq_abs,abs_le]
      have nh : (w^p).re ≤ 0 := h.1
      rw [ww,ofReal_re] at nh
      constructor <;> linarith
    by_contra! bad
    linarith [le_self_pow₀ (show 1 ≤ ‖w‖ by linarith) hp.ne']
  exact ⟨cutoff_one small,ze⟩

theorem sector : Sector_Stmt := by
  intro p q hp cop f H hi
  choose b hb using fun x : layer p q => hasSheet hp cop x.val.val.2
  let g (j : Fin p) (x : layer p q) := cis ((f j : ℝ) * (cutoff x.val.val.2 * H x.val.val.1))
  let F (x : layer p q) := g (b x) x
  have eq (x : layer p q) (j : Fin p) (h : sheet p q j x.val.val.2) : F x = g j x := by
    by_cases h0 : x.val.val.2 = 0
    · have hs := slit x hp (by rw [h0,zero_pow hp.ne'];simp [mem_slitPlane_iff])
      obtain ⟨m,hm⟩ := hi _ hs.2
      have all (l) : g l x = 1 := by
        unfold g
        rw [hs.1,one_mul,hm,← Int.cast_mul,cis_int]
      exact (all _).trans (all _).symm
    have h1 := hb x
    have hn : ((x.val.val.2 ^ p)^((p:ℂ)⁻¹)) ≠ 0 := fun he => h0 (by
      rw [sheet,he,mul_zero] at h; exact h)
    have same := (rotors hp cop).1 (a₁ := b x) (a₂ := j)
      (Circle.ext (mul_right_cancel₀ hn (Eq.trans (Eq.symm h1) h)))
    unfold F
    rw [same]
  refine ⟨⟨F,?_⟩,eq⟩
  have cont (j) : Continuous (g j) := by unfold g cutoff; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro x U hU
  have good : ∀ᶠ y in 𝓝 x, ∀ j : Fin p, sheet p q j y.val.val.2 → g j y ∈ U := by
    apply eventually_all.mpr
    intro j
    by_cases he : F x = g j x
    · have hu : U ∈ 𝓝 (g j x) := he ▸ hU
      filter_upwards [(cont j).continuousAt.preimage_mem_nhds hu] with y hy
      exact fun _ => hy
    have hs : x.val.val.2 ^ p ∈ slitPlane := by
      by_contra bad
      obtain ⟨k,v⟩ := slit x hp bad
      obtain ⟨m,hm⟩ := hi _ v
      apply he
      simp only [F,g,k,one_mul,hm,← Int.cast_mul,cis_int]
    have u : ContinuousAt (fun y : layer p q => y.val.val.2) x := by fun_prop
    have v := (u.pow p).cpow (continuousAt_const (y := (p:ℂ)⁻¹)) hs
    have ne : ¬sheet p q j x.val.val.2 := fun a => he (eq _ _ a)
    have neq := (u.sub ((continuousAt_const (y := (rotor p q j:ℂ))).mul v)).eventually_ne (sub_ne_zero.mpr ne)
    filter_upwards [neq] with y hy
    exact fun h => False.elim (hy (sub_eq_zero.mpr h))
  exact Filter.mem_map.mpr (good.mono (fun y hy => hy _ (hb y)))

end Frontier.RudolphHandles5Branch
end
