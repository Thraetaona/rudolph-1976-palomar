module

public import Frontier.Neon07LensCobordism.Statements
public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import all Mathlib.LinearAlgebra.Matrix.Rank
import all Mathlib.LinearAlgebra.Dimension.Basic
import all Mathlib.LinearAlgebra.Dimension.Finrank
import all Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import all Mathlib.Algebra.MonoidAlgebra.Basic
import all Mathlib.Data.Finsupp.Defs
import all Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1600000

noncomputable section

namespace Frontier.Neon07LensCobordism

open AlgebraicTopology Frontier.Review07LensCobordism
open scoped Manifold

namespace Pillar1
open Complex Real Finset BigOperators
/-! ## Part 1: Exact Discrete Fourier Transform of `saw` and `defect` -/

def zmodFinEquiv (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := (i.val : ZMod n)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

def sawMod (n : ℕ) [NeZero n] (a : ZMod n) : ℚ :=
  saw n a.val

lemma saw_eq_sawMod {n : ℕ} [NeZero n] (a : ℕ) : saw n a = sawMod n (a : ZMod n) := by
  simp only [saw, sawMod, ZMod.val_natCast, Nat.mod_mod]

lemma sawMod_zero (n : ℕ) [NeZero n] : sawMod n 0 = 0 := by
  simp [sawMod, saw]

lemma sawMod_ne_zero {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    sawMod n a = (a.val : ℚ) / n - 1 / 2 := by
  have hpos : 0 < a.val := ZMod.val_pos.mpr ha
  have hlt : a.val < n := a.val_lt
  simp [sawMod, saw, Nat.mod_eq_of_lt hlt, hpos.ne']

lemma sawMod_neg {n : ℕ} [NeZero n] (a : ZMod n) : sawMod n (-a) = -sawMod n a := by
  by_cases ha : a = 0
  · simp [ha, sawMod_zero]
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  rw [sawMod_ne_zero ha, sawMod_ne_zero hna]
  have hval : (-a).val + a.val = n := by
    have h1 : (-a).val = (n - a.val) % n := ZMod.neg_val' a
    have hpos : 0 < a.val := ZMod.val_pos.mpr ha
    have hlt : a.val < n := a.val_lt
    rw [h1, Nat.mod_eq_of_lt (by omega)]
    omega
  have hq : ((-a).val : ℚ) + a.val = n := by exact_mod_cast hval
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  linarith

lemma sum_sawMod (n : ℕ) [NeZero n] : ∑ a : ZMod n, sawMod n a = 0 := by
  have h1 : ∑ a : ZMod n, sawMod n (-a) = ∑ a : ZMod n, sawMod n a :=
    Fintype.sum_equiv (Equiv.neg (ZMod n)) _ _ fun _ => rfl
  have h2 : ∑ a : ZMod n, sawMod n (-a) = -∑ a : ZMod n, sawMod n a := by
    simp only [sawMod_neg, Finset.sum_neg_distrib]
  linarith

lemma defect_zero (n q : ℕ) : defect n q 0 = 0 := by
  simp [defect, saw]

lemma defect_succ_sub (n q k : ℕ) :
    defect n q (k + 1) - defect n q k = -2 * (saw n (q * k) + saw n (q * (k + 1))) := by
  unfold defect
  rw [Finset.sum_range_succ]
  ring

lemma defect_period {n q : ℕ} [NeZero n] (hcop : Nat.Coprime n q) :
    defect n q n = 0 := by
  unfold defect
  have h0 : saw n (q * n) = 0 := by
    simp [saw, Nat.mul_mod_left]
  rw [h0, mul_zero, sub_zero]
  have hsum : ∑ j ∈ Finset.range n, saw n (q * j) = 0 := by
    have h1 : ∑ j ∈ Finset.range n, saw n (q * j) = ∑ x : ZMod n, sawMod n ((q : ZMod n) * x) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => saw n (q * j))]
      refine Fintype.sum_equiv (zmodFinEquiv n) _ _ fun i => ?_
      rw [saw_eq_sawMod]
      push_cast
      rfl
    rw [h1]
    have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop.symm
    let e : ZMod n ≃ ZMod n := hu.unit.mulLeft
    have h2 : ∑ x : ZMod n, sawMod n ((q : ZMod n) * x) = ∑ x : ZMod n, sawMod n x :=
      Fintype.sum_equiv e _ _ fun x => by
        change sawMod n ((q : ZMod n) * x) = sawMod n ((hu.unit : ZMod n) * x)
        rw [hu.unit_spec]
    rw [h2, sum_sawMod]
  rw [hsum, mul_zero]


lemma Rdef_zero (n q : ℕ) [NeZero n] : Rdef n q 0 = 0 := by
  simp [Rdef, defect_zero]

lemma Rdef_mul_nat {n q : ℕ} [NeZero n] (hcop : Nat.Coprime n q) (k : ℕ) (hk : k < n) :
    Rdef n q ((q : ZMod n) * (k : ZMod n)) = defect n q k := by
  unfold Rdef
  have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop.symm
  have hinv : (q : ZMod n)⁻¹ * (q : ZMod n) = 1 := ZMod.inv_mul_of_unit _ hu
  rw [← mul_assoc, hinv, one_mul, ZMod.val_natCast_of_lt hk]

lemma Rdef_step {n q : ℕ} [NeZero n] (hcop : Nat.Coprime n q) (a : ZMod n) :
    Rdef n q (a + (q : ZMod n)) - Rdef n q a =
      -2 * (sawMod n a + sawMod n (a + (q : ZMod n))) := by
  have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop.symm
  have hinv : (q : ZMod n)⁻¹ * (q : ZMod n) = 1 := ZMod.inv_mul_of_unit _ hu
  have hmul : (q : ZMod n) * ((q : ZMod n)⁻¹ * a) = a := by
    rw [← mul_assoc, mul_comm (q : ZMod n), hinv, one_mul]
  let k := ((q : ZMod n)⁻¹ * a).val
  have hklt : k < n := ZMod.val_lt _
  have hka : (q : ZMod n) * (k : ZMod n) = a := by
    dsimp [k]; rw [ZMod.natCast_zmod_val, hmul]
  have hnext : (q : ZMod n)⁻¹ * (a + (q : ZMod n)) = ((k + 1 : ℕ) : ZMod n) := by
    rw [mul_add, hinv]
    dsimp [k]
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hs1 : saw n (q * k) = sawMod n a := by
    rw [saw_eq_sawMod]; push_cast; rw [hka]
  have hs2 : saw n (q * (k + 1)) = sawMod n (a + (q : ZMod n)) := by
    rw [saw_eq_sawMod]; push_cast; rw [mul_add, mul_one, hka]
  by_cases hlast : k + 1 < n
  · unfold Rdef
    rw [hnext, ZMod.val_natCast_of_lt hlast]
    change defect n q (k + 1) - defect n q k = _
    rw [defect_succ_sub, hs1, hs2]
  · have hkeq : k + 1 = n := by omega
    unfold Rdef
    rw [hnext, hkeq, ZMod.natCast_self, ZMod.val_zero, defect_zero]
    have h0 : (0 : ℚ) = defect n q (k + 1) := by rw [hkeq, defect_period hcop]
    rw [h0]
    change defect n q (k + 1) - defect n q k = _
    rw [defect_succ_sub, hs1, hs2]


lemma zeta_add (n : ℕ) (a b : ℤ) : zeta n (a + b) = zeta n a * zeta n b := by
  unfold zeta
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma zeta_neg (n : ℕ) (a : ℤ) : zeta n (-a) = (zeta n a)⁻¹ := by
  unfold zeta
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma zeta_zero (n : ℕ) : zeta n 0 = 1 := by
  simp [zeta]

lemma zeta_mul_nat (n : ℕ) (k : ℤ) (m : ℕ) : zeta n (k * m) = (zeta n k) ^ m := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma zeta_zmod_eq {n : ℕ} [NeZero n] {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n)) :
    zeta n a = zeta n b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨c, hc⟩ := h
  have hba : b = a + c * n := by linarith
  rw [hba, zeta_add]
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h1 : zeta n (c * n) = 1 := by
    unfold zeta
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((c * n : ℤ) : ℂ) / (n : ℂ) =
        (c : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I c
  rw [h1, mul_one]

lemma zeta_eq_one_of_zmod_eq_zero {n : ℕ} [NeZero n] {a : ℤ} (h : (a : ZMod n) = 0) :
    zeta n a = 1 := by
  rw [← zeta_zero n]
  exact zeta_zmod_eq (by simpa using h)

lemma zeta_ne_one_of_zmod_ne_zero {n : ℕ} [NeZero n] {r : ZMod n} (hr : r ≠ 0) :
    zeta n r.val ≠ 1 := by
  unfold zeta
  rw [ne_eq, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
  have hcancel : ((r.val : ℤ) : ℂ) / (n : ℂ) = (k : ℂ) := by
    have hmul : (2 * (Real.pi : ℂ) * Complex.I) * (((r.val : ℤ) : ℂ) / (n : ℂ)) =
        (2 * (Real.pi : ℂ) * Complex.I) * (k : ℂ) := by
      calc _ = 2 * Real.pi * Complex.I * ((r.val : ℤ) : ℂ) / (n : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
        _ = _ := by ring
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 hpi) hI) hmul
  have hq : (r.val : ℂ) = (k : ℂ) * (n : ℂ) := by
    rw [div_eq_iff hn] at hcancel
    simpa using hcancel
  have hz : (r.val : ℤ) = k * (n : ℤ) := by
    exact_mod_cast hq
  have hpos : 0 < r.val := ZMod.val_pos.mpr hr
  have hlt : r.val < n := r.val_lt
  have hkn : (n : ℤ) ∣ (r.val : ℤ) := ⟨k, by linarith⟩
  have hdiv : n ∣ r.val := Int.ofNat_dvd.mp hkn
  exact Nat.not_dvd_of_pos_of_lt hpos hlt hdiv

/-- Trigonometric identity: (e^{2iθ} + 1) / (e^{2iθ} - 1) = -i * cot θ. -/
lemma exp_two_I_ratio (θ : ℝ) (hsin : Real.sin θ ≠ 0) :
    (Complex.exp (2 * Complex.I * (θ : ℂ)) + 1) / (Complex.exp (2 * Complex.I * (θ : ℂ)) - 1) =
      -Complex.I * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) := by
  have he : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hnum : Complex.exp (2 * Complex.I * (θ : ℂ)) + 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * (2 * (Real.cos θ : ℂ)) := by
    rw [he]
    calc _ = Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) := by
            rw [mul_add, h1]
      _ = _ := by
        congr 1
        rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
  have hden : Complex.exp (2 * Complex.I * (θ : ℂ)) - 1 =
      Complex.exp ((θ : ℂ) * Complex.I) * (2 * Complex.I * (Real.sin θ : ℂ)) := by
    rw [he]
    calc _ = Complex.exp ((θ : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-(θ : ℂ) * Complex.I)) := by
            rw [mul_sub, h1]
      _ = _ := by
        congr 1
        rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_mul_I]
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_neg, Real.sin_neg]
        push_cast; ring
  rw [hnum, hden, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  have hsC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  push_cast
  field_simp [hsC, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

lemma sin_pi_div_ne_zero {n : ℕ} [NeZero n] {r : ZMod n} (hr : r ≠ 0) :
    Real.sin (Real.pi * (r.val : ℝ) / n) ≠ 0 := by
  have hpos : 0 < r.val := ZMod.val_pos.mpr hr
  have hlt : r.val < n := r.val_lt
  have h1 : 0 < Real.pi * (r.val : ℝ) / n := by
    have : (0 : ℝ) < r.val := by exact_mod_cast hpos
    have : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
    positivity
  have h2 : Real.pi * (r.val : ℝ) / n < Real.pi := by
    rw [div_lt_iff₀ (by exact_mod_cast NeZero.pos n : (0 : ℝ) < n)]
    have : (r.val : ℝ) < n := by exact_mod_cast hlt
    nlinarith [Real.pi_pos]
  exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'

/-- Exact DFT of `sawMod` at any nonzero frequency `r : ZMod n`. -/
lemma dft_sawMod {n : ℕ} [NeZero n] {r : ZMod n} (hr : r ≠ 0) :
    (∑ a : ZMod n, zeta n (r.val * a.val) * (sawMod n a : ℂ)) =
      (zeta n r.val + 1) / (2 * (zeta n r.val - 1)) := by
  set z : ℂ := zeta n r.val
  have hz1 : z ≠ 1 := zeta_ne_one_of_zmod_ne_zero hr
  have hzn : z ^ n = 1 := by
    dsimp [z]
    rw [← zeta_mul_nat]
    exact zeta_eq_one_of_zmod_eq_zero (by simp)
  have hgeom : ∑ j ∈ Finset.range n, z ^ j = 0 := by
    have h := geom_sum_mul z n
    rw [hzn, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz1)
  have hsum_eq : (∑ a : ZMod n, zeta n (r.val * a.val) * (sawMod n a : ℂ)) =
      ∑ j ∈ Finset.range n, z ^ j * (saw n j : ℂ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => z ^ j * (saw n j : ℂ))]
    refine Fintype.sum_equiv (zmodFinEquiv n).symm _ _ fun a => ?_
    change zeta n (r.val * a.val) * (sawMod n a : ℂ) = z ^ a.val * (saw n a.val : ℂ)
    rw [saw_eq_sawMod, ZMod.natCast_zmod_val]
    congr 1
    dsimp [z]
    rw [← zeta_mul_nat]
  rw [hsum_eq]
  have hsub : (z - 1) * (∑ j ∈ Finset.range n, z ^ j * (saw n j : ℂ)) = (z + 1) / 2 := by
    have hsplit : ∑ j ∈ Finset.range n, z ^ j * (saw n j : ℂ) =
        (∑ j ∈ Finset.range n, ((j : ℂ) / n) * z ^ j) -
        (1 / 2 : ℂ) * (∑ j ∈ Finset.range n, z ^ j) + (1 / 2 : ℂ) := by
      have h0 : ∑ j ∈ Finset.range n, z ^ j * (saw n j : ℂ) =
          ∑ j ∈ Finset.range n, (if j = 0 then (0 : ℂ) else z ^ j * ((j : ℂ) / n - 1 / 2)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjlt : j < n := Finset.mem_range.mp hj
        by_cases hj0 : j = 0
        · simp [hj0, saw]
        · simp [hj0, saw, Nat.mod_eq_of_lt hjlt]
      rw [h0]
      have hdiff : ∀ j ∈ Finset.range n,
          (if j = 0 then (0 : ℂ) else z ^ j * ((j : ℂ) / n - 1 / 2)) =
          ((j : ℂ) / n) * z ^ j - (1 / 2 : ℂ) * z ^ j + (if j = 0 then (1 / 2 : ℂ) else 0) := by
        intro j _
        by_cases hj0 : j = 0
        · simp [hj0]
        · simp [hj0]; ring
      rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      have h0mem : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr (NeZero.pos n)
      simp [h0mem]
    rw [hsplit, hgeom, mul_zero, sub_zero]
    have hlin : (z - 1) * (∑ j ∈ Finset.range n, (j : ℂ) * z ^ j) = (n : ℂ) := by
      have hstep : ∀ k : ℕ, (z - 1) * (∑ j ∈ Finset.range k, (j : ℂ) * z ^ j) =
          (k : ℂ) * z ^ k - z * ∑ j ∈ Finset.range k, z ^ j := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, pow_succ]
          push_cast; ring
      rw [hstep n, hzn, mul_one, hgeom, mul_zero, sub_zero]
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have hlin' : (z - 1) * (∑ j ∈ Finset.range n, ((j : ℂ) / n) * z ^ j) = 1 := by
      have hfactor : ∑ j ∈ Finset.range n, ((j : ℂ) / n) * z ^ j =
          (1 / (n : ℂ)) * ∑ j ∈ Finset.range n, (j : ℂ) * z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfactor, mul_left_comm, hlin]
      field_simp
    rw [mul_add, hlin']
    ring
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [eq_div_iff (mul_ne_zero two_ne_zero hne)]
  linear_combination 2 * hsub

/-- Exact DFT of `Rdef n q` at any nonzero frequency `r : ZMod n`. -/
theorem dft_Rdef {n q : ℕ} [NeZero n] (hcop : Nat.Coprime n q) {r : ZMod n} (hr : r ≠ 0) :
    (∑ a : ZMod n, zeta n (r.val * a.val) * (Rdef n q a : ℂ)) =
      -((Real.cos (Real.pi * r.val / n) / Real.sin (Real.pi * r.val / n) *
        (Real.cos (Real.pi * ((q : ZMod n) * r).val / n) /
          Real.sin (Real.pi * ((q : ZMod n) * r).val / n)) : ℝ) : ℂ) := by
  have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop.symm
  have hqr : (q : ZMod n) * r ≠ 0 := fun h => hr (by
    have := congrArg ((q : ZMod n)⁻¹ * ·) h
    rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul, mul_zero] at this)
  set z : ℂ := zeta n r.val
  set zq : ℂ := zeta n ((q : ZMod n) * r).val
  have hzq_eq : zq = zeta n (r.val * (q : ZMod n).val) := by
    apply zeta_zmod_eq
    push_cast
    simp [mul_comm]
  have hshift : ∀ f : ZMod n → ℂ,
      (∑ a : ZMod n, zeta n (r.val * a.val) * f (a + (q : ZMod n))) =
        zq⁻¹ * (∑ a : ZMod n, zeta n (r.val * a.val) * f a) := by
    intro f
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (q : ZMod n)) _ _ fun a => ?_
    change zeta n (r.val * a.val) * f (a + (q : ZMod n)) =
      zq⁻¹ * (zeta n (r.val * (a + (q : ZMod n)).val) * f (a + (q : ZMod n)))
    rw [← mul_assoc]
    congr 1
    rw [hzq_eq, ← zeta_neg, ← zeta_add]
    apply zeta_zmod_eq
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  have hdiff : (zq⁻¹ - 1) * (∑ a : ZMod n, zeta n (r.val * a.val) * (Rdef n q a : ℂ)) =
      -2 * (1 + zq⁻¹) * (∑ a : ZMod n, zeta n (r.val * a.val) * (sawMod n a : ℂ)) := by
    have h1 : ∑ a : ZMod n, zeta n (r.val * a.val) * ((Rdef n q (a + (q : ZMod n)) - Rdef n q a : ℚ) : ℂ) =
        ∑ a : ZMod n, zeta n (r.val * a.val) * ((-2 * (sawMod n a + sawMod n (a + (q : ZMod n))) : ℚ) : ℂ) := by
      refine Finset.sum_congr rfl fun a _ => by rw [Rdef_step hcop a]
    have hL : ∑ a : ZMod n, zeta n (r.val * a.val) * ((Rdef n q (a + (q : ZMod n)) - Rdef n q a : ℚ) : ℂ) =
        (zq⁻¹ - 1) * (∑ a : ZMod n, zeta n (r.val * a.val) * (Rdef n q a : ℂ)) := by
      simp only [Rat.cast_sub, mul_sub, Finset.sum_sub_distrib]
      rw [hshift (fun a => (Rdef n q a : ℂ))]
      ring
    have hR : ∑ a : ZMod n, zeta n (r.val * a.val) * ((-2 * (sawMod n a + sawMod n (a + (q : ZMod n))) : ℚ) : ℂ) =
        -2 * (1 + zq⁻¹) * (∑ a : ZMod n, zeta n (r.val * a.val) * (sawMod n a : ℂ)) := by
      simp only [Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, Rat.cast_add]
      have : ∑ a : ZMod n, zeta n (r.val * a.val) *
          (-2 * ((sawMod n a : ℂ) + (sawMod n (a + (q : ZMod n)) : ℂ))) =
          -2 * ((∑ a : ZMod n, zeta n (r.val * a.val) * (sawMod n a : ℂ)) +
            (∑ a : ZMod n, zeta n (r.val * a.val) * (sawMod n (a + (q : ZMod n)) : ℂ))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [this, hshift (fun a => (sawMod n a : ℂ))]
      ring
    rw [← hL, ← hR, h1]
  have hz1 : z ≠ 1 := zeta_ne_one_of_zmod_ne_zero hr
  have hzq1 : zq ≠ 1 := zeta_ne_one_of_zmod_ne_zero hqr
  have hzq0 : zq ≠ 0 := Complex.exp_ne_zero _
  have hzqi1 : zq⁻¹ - 1 ≠ 0 := by
    intro h
    have : zq⁻¹ = 1 := sub_eq_zero.mp h
    exact hzq1 (inv_eq_one.mp this)
  have hratio : (∑ a : ZMod n, zeta n (r.val * a.val) * (Rdef n q a : ℂ)) =
      ((zq + 1) / (zq - 1)) * ((z + 1) / (z - 1)) := by
    rw [dft_sawMod hr] at hdiff
    change (zq⁻¹ - 1) * _ = -2 * (1 + zq⁻¹) * ((z + 1) / (2 * (z - 1))) at hdiff
    apply mul_left_cancel₀ hzqi1
    rw [hdiff]
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzq1' : zq - 1 ≠ 0 := sub_ne_zero.mpr hzq1
    field_simp [hz1', hzq1', hzq0]
    ring
  rw [hratio]
  have htrig1 : (z + 1) / (z - 1) =
      -Complex.I * ((Real.cos (Real.pi * r.val / n) / Real.sin (Real.pi * r.val / n) : ℝ) : ℂ) := by
    have hz_eq : z = Complex.exp (2 * Complex.I * ((Real.pi * r.val / n : ℝ) : ℂ)) := by
      dsimp [z, zeta]; congr 1; push_cast; ring
    rw [hz_eq]
    exact exp_two_I_ratio _ (sin_pi_div_ne_zero hr)
  have htrig2 : (zq + 1) / (zq - 1) =
      -Complex.I * ((Real.cos (Real.pi * ((q : ZMod n) * r).val / n) /
        Real.sin (Real.pi * ((q : ZMod n) * r).val / n) : ℝ) : ℂ) := by
    have hzq_eq' : zq = Complex.exp (2 * Complex.I *
        ((Real.pi * ((q : ZMod n) * r).val / n : ℝ) : ℂ)) := by
      dsimp [zq, zeta]; congr 1; push_cast; ring
    rw [hzq_eq']
    exact exp_two_I_ratio _ (sin_pi_div_ne_zero hqr)
  rw [htrig1, htrig2]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-! ## Part 2: Subgroup Fourier projection & Gaussian-integer single-prime family -/

def cotF (m : ℕ) (t : ℤ) (u : ℝ) : ℝ :=
  (1 / (m : ℝ)) * (Real.cos (Real.pi * ((t : ℝ) + u) / m) /
    Real.sin (Real.pi * ((t : ℝ) + u) / m))

/-- Centered residue of an integer modulo an odd modulus m: in [-(m-1)/2, (m-1)/2]. -/
def centerMod (m : ℕ) (a : ℤ) : ℤ :=
  let r := a.emod m
  if 2 * r ≤ m then r else r - m

lemma intCast_emod_zmod (m : ℕ) (a : ℤ) : ((a.emod m : ℤ) : ZMod m) = (a : ZMod m) := by
  have h := Int.emod_add_mul_ediv a (m : ℤ)
  have hcast := congrArg (fun x : ℤ => (x : ZMod m)) h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
    add_zero] at hcast
  exact hcast

lemma centerMod_modEq {m : ℕ} (a : ℤ) : ((centerMod m a : ℤ) : ZMod m) = (a : ZMod m) := by
  unfold centerMod
  dsimp only
  split_ifs
  · exact intCast_emod_zmod m a
  · rw [Int.cast_sub, intCast_emod_zmod, Int.cast_natCast, ZMod.natCast_self, sub_zero]

lemma centerMod_bounds {m : ℕ} (hm : 0 < m) (hodd : Odd m) (a : ℤ) :
    -(m / 2 : ℤ) ≤ centerMod m a ∧ centerMod m a ≤ (m / 2 : ℤ) := by
  unfold centerMod
  dsimp only
  have hm0 : (m : ℤ) ≠ 0 := by omega
  have hr0 : 0 ≤ a.emod m := Int.emod_nonneg a hm0
  have hr1 : a.emod m < m := Int.emod_lt_of_pos a (by omega)
  obtain ⟨k, hk⟩ := hodd
  split_ifs with h <;> omega

lemma centerMod_eq_zero_iff {m : ℕ} (a : ℤ) :
    centerMod m a = 0 ↔ (a : ZMod m) = 0 := by
  constructor
  · intro h
    rw [← centerMod_modEq a, h, Int.cast_zero]
  · intro h
    have hd : (m : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a m).mp h
    have he : a.emod m = 0 := Int.emod_eq_zero_of_dvd hd
    unfold centerMod
    simp [he]

lemma cot_periodic_int (θ : ℝ) (k : ℤ) :
    Real.cos (θ + k * Real.pi) / Real.sin (θ + k * Real.pi) =
      Real.cos θ / Real.sin θ := by
  rw [Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
  have hne : ((-1 : ℝ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  exact mul_div_mul_left _ _ hne

lemma int_eq_of_dvd_of_abs_lt {m : ℕ} {x : ℤ} (h : (m : ℤ) ∣ x)
    (hlo : -(m : ℤ) < x) (hhi : x < m) : x = 0 := by
  obtain ⟨k, rfl⟩ := h
  have hk0 : k = 0 := by
    by_contra hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · have : k ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ k := by omega
      nlinarith
  simp [hk0]

/-- Subgroup Fourier projection: average over `a : ZMod m` of `Rdef (m^2) q (m * a)` equals
`- ∑ t ∈ Icc (-m/2) (m/2), cotF m t (x/m) * cotF m (centerMod m (q * t)) (y/m)`. -/
theorem subgroup_fourier_eq {m q : ℕ} [NeZero m] (hodd : Odd m) (hcop : Nat.Coprime m q)
    (x y : ℤ) (hx : (x : ZMod m) ≠ 0) (hxy : ((q : ℤ) * x : ZMod (m * m)) = (y : ZMod (m * m))) :
    ((1 / (m : ℂ)) * ∑ a : ZMod m, zeta m (x * a.val) * (Rdef (m * m) q (m * a.val : ℕ) : ℂ)) =
      -((∑ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ),
          cotF m t ((x : ℝ) / m) * cotF m (centerMod m (q * t)) ((y : ℝ) / m) : ℝ) : ℂ) := by
  have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
  have hcop2 : Nat.Coprime (m * m) q := hcop.mul_left hcop
  have hm_pos : 0 < m := NeZero.pos m
  have hinj : Set.InjOn (fun t : ℤ => (t : ZMod m))
      (Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ) : Set ℤ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    simp only [Finset.mem_coe, Finset.mem_Icc] at ht₁ ht₂
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨h, hh⟩ := hodd
    have hsub0 : t₂ - t₁ = 0 := int_eq_of_dvd_of_abs_lt heq (by omega) (by omega)
    omega
  have hortho : ∀ b : ZMod (m * m),
      (∑ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ), zeta (m * m) ((x + m * t) * b.val)) =
        if m ∣ b.val then (m : ℂ) * zeta m (x * (b.val / m : ℕ)) else 0 := by
    intro b
    have hfac : ∀ t : ℤ, zeta (m * m) ((x + m * t) * b.val) =
        zeta (m * m) (x * b.val) * zeta m (t * b.val) := by
      intro t
      have h1 : (x + m * t) * (b.val : ℤ) = x * b.val + (m * t) * b.val := by ring
      rw [h1, zeta_add]
      congr 1
      unfold zeta
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
      congr 1
      push_cast
      field_simp [hmC]
    simp_rw [hfac, ← Finset.mul_sum]
    have hsum_zmod : (∑ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ), zeta m (t * b.val)) =
        ∑ u : ZMod m, zeta m (u.val * b.val) := by
      refine Finset.sum_nbij (fun t => (t : ZMod m)) (fun _ _ => Finset.mem_univ _) hinj ?_ ?_
      · intro u _
        refine ⟨centerMod m u.val, ?_, ?_⟩
        · exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (centerMod_bounds hm_pos hodd _))
        · change ((centerMod m u.val : ℤ) : ZMod m) = u
          rw [centerMod_modEq, Int.cast_natCast, ZMod.natCast_zmod_val]
      · intro t _
        apply zeta_zmod_eq
        push_cast
        simp
    rw [hsum_zmod]
    by_cases hd : m ∣ b.val
    · simp only [hd, ↓reduceIte]
      have hone : ∀ u : ZMod m, zeta m (u.val * b.val) = 1 := by
        intro u
        apply zeta_eq_one_of_zmod_eq_zero
        push_cast
        rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd, mul_zero]
      simp_rw [hone, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      obtain ⟨c, hc⟩ := hd
      have hdiv : b.val / m = c := by rw [hc, Nat.mul_div_cancel_left c hm_pos]
      rw [hdiv, hc, mul_comm]
      congr 1
      unfold zeta
      have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
      congr 1
      push_cast
      field_simp [hmC]
    · simp only [hd, ↓reduceIte]
      have hne0 : (b.val : ZMod m) ≠ 0 := by
        rwa [ne_eq, ZMod.natCast_eq_zero_iff]
      have hz1 : zeta m (b.val : ZMod m).val ≠ 1 := zeta_ne_one_of_zmod_ne_zero hne0
      have hsum0 : ∑ u : ZMod m, zeta m (u.val * b.val) = 0 := by
        have heq : ∀ u : ZMod m, zeta m (u.val * b.val) = (zeta m (b.val : ZMod m).val) ^ u.val := by
          intro u
          rw [← zeta_mul_nat]
          apply zeta_zmod_eq
          push_cast
          simp [mul_comm]
        simp_rw [heq]
        rw [show (∑ u : ZMod m, zeta m (b.val : ZMod m).val ^ u.val) =
            ∑ j ∈ Finset.range m, zeta m (b.val : ZMod m).val ^ j by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Fintype.sum_equiv (zmodFinEquiv m).symm _ _ fun u => rfl]
        have hpow : zeta m (b.val : ZMod m).val ^ m = 1 := by
          rw [← zeta_mul_nat]
          exact zeta_eq_one_of_zmod_eq_zero (by simp)
        have h := geom_sum_mul (zeta m (b.val : ZMod m).val) m
        rw [hpow, sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hz1)
      rw [hsum0, mul_zero]
  have hdouble :
      (∑ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ),
        ∑ b : ZMod (m * m), zeta (m * m) ((x + m * t) * b.val) * (Rdef (m * m) q b : ℂ)) =
      (m : ℂ) * ∑ a : ZMod m, zeta m (x * a.val) * (Rdef (m * m) q (m * a.val : ℕ) : ℂ) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hortho, ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_nbij (fun b => (b.val / m : ZMod m))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro b₁ hb₁ b₂ hb₂ heq
      have hd₁ : m ∣ b₁.val := (Finset.mem_filter.mp hb₁).2
      have hd₂ : m ∣ b₂.val := (Finset.mem_filter.mp hb₂).2
      have h1 : b₁.val / m < m := Nat.div_lt_of_lt_mul b₁.val_lt
      have h2 : b₂.val / m < m := Nat.div_lt_of_lt_mul b₂.val_lt
      have hval : b₁.val / m = b₂.val / m := by
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at this
      have hbval : b₁.val = b₂.val := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hval]
      exact ZMod.val_injective (m * m) hbval
    · intro a _
      refine ⟨((m * a.val : ℕ) : ZMod (m * m)), ?_, ?_⟩
      · have hlt : m * a.val < m * m := Nat.mul_lt_mul_of_pos_left a.val_lt hm_pos
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          ZMod.val_natCast_of_lt hlt]
        exact dvd_mul_right m a.val
      · have hlt : m * a.val < m * m := Nat.mul_lt_mul_of_pos_left a.val_lt hm_pos
        change (((((m * a.val : ℕ) : ZMod (m * m)).val / m : ℕ) : ZMod m)) = a
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel_left _ hm_pos, ZMod.natCast_zmod_val]
    · intro b hb
      have hd : m ∣ b.val := (Finset.mem_filter.mp hb).2
      have hlt : b.val / m < m := Nat.div_lt_of_lt_mul b.val_lt
      rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hd, ZMod.natCast_zmod_val]
      ring
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hmain : (1 / (m : ℂ)) * ∑ a : ZMod m, zeta m (x * a.val) * (Rdef (m * m) q (m * a.val : ℕ) : ℂ) =
      (1 / ((m : ℂ) * (m : ℂ))) *
        ∑ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ),
          ∑ b : ZMod (m * m), zeta (m * m) ((x + m * t) * b.val) * (Rdef (m * m) q b : ℂ) := by
    rw [hdouble]
    field_simp [hmC]
  rw [hmain]
  have hterm : ∀ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ),
      (∑ b : ZMod (m * m), zeta (m * m) ((x + m * t) * b.val) * (Rdef (m * m) q b : ℂ)) =
        -((m : ℂ) * (m : ℂ)) *
          ((cotF m t ((x : ℝ) / m) * cotF m (centerMod m (q * t)) ((y : ℝ) / m) : ℝ) : ℂ) := by
    intro t _
    let r : ZMod (m * m) := (x + m * t : ℤ)
    have hr : r ≠ 0 := by
      intro h0
      have hd : ((m * m : ℕ) : ℤ) ∣ x + m * t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hdm : (m : ℤ) ∣ x + m * t := (dvd_mul_right (m : ℤ) (m : ℤ)).trans (by simpa using hd)
      have hdx : (m : ℤ) ∣ x := (Int.dvd_add_left (dvd_mul_right (m : ℤ) t)).mp hdm
      exact hx ((ZMod.intCast_zmod_eq_zero_iff_dvd x m).mpr hdx)
    have hsum_r : (∑ b : ZMod (m * m), zeta (m * m) ((x + m * t) * b.val) * (Rdef (m * m) q b : ℂ)) =
        ∑ b : ZMod (m * m), zeta (m * m) (r.val * b.val) * (Rdef (m * m) q b : ℂ) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      apply zeta_zmod_eq
      push_cast
      simp [r]
    rw [hsum_r, dft_Rdef hcop2 hr]
    have hcot1 : Real.cos (Real.pi * r.val / (m * m : ℕ)) / Real.sin (Real.pi * r.val / (m * m : ℕ)) =
        (m : ℝ) * cotF m t ((x : ℝ) / m) := by
      have hdiv : ((m * m : ℕ) : ℤ) ∣ (r.val : ℤ) - (x + m * t) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simp [r]
      obtain ⟨k, hk⟩ := hdiv
      have harg : Real.pi * (r.val : ℝ) / ((m * m : ℕ) : ℝ) =
          Real.pi * ((t : ℝ) + (x : ℝ) / m) / m + (k : ℤ) * Real.pi := by
        have hreq : (r.val : ℝ) = (x : ℝ) + (m : ℝ) * t + (k : ℝ) * ((m : ℝ) * m) := by
          have hk' : (r.val : ℤ) = x + m * t + k * ((m : ℤ) * m) := by
            have hk'' : (r.val : ℤ) - (x + m * t) = ((m : ℤ) * m) * k := by simpa [Nat.cast_mul] using hk
            linarith
          exact_mod_cast hk'
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
        rw [hreq]
        push_cast
        field_simp [hmR]
        ring
      rw [harg, cot_periodic_int]
      unfold cotF
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
      field_simp [hmR]
    have hcot2 : Real.cos (Real.pi * ((q : ZMod (m * m)) * r).val / (m * m : ℕ)) /
        Real.sin (Real.pi * ((q : ZMod (m * m)) * r).val / (m * m : ℕ)) =
        (m : ℝ) * cotF m (centerMod m (q * t)) ((y : ℝ) / m) := by
      have hcongr : (((q : ZMod (m * m)) * r).val : ZMod (m * m)) =
          ((y + m * centerMod m (q * t) : ℤ) : ZMod (m * m)) := by
        rw [ZMod.natCast_zmod_val]
        have h1 : (q : ZMod (m * m)) * r =
            ((q : ℤ) * x : ZMod (m * m)) + (m : ZMod (m * m)) * ((q * t : ℤ) : ZMod (m * m)) := by
          dsimp [r]; push_cast; ring
        rw [h1, hxy]
        have hcm : (m : ℤ) ∣ centerMod m (q * t) - (q : ℤ) * t := by
          rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
          exact (centerMod_modEq (q * t)).symm
        obtain ⟨c, hc⟩ := hcm
        have h2 : (m : ℤ) * centerMod m (q * t) = (m : ℤ) * ((q : ℤ) * t) + c * ((m : ℤ) * m) := by
          have : centerMod m (q * t) = (q : ℤ) * t + m * c := by linarith
          rw [this]; ring
        have h3 : (((m : ℤ) * centerMod m (q * t) : ℤ) : ZMod (m * m)) =
            (((m : ℤ) * ((q : ℤ) * t) : ℤ) : ZMod (m * m)) := by
          rw [h2]; push_cast
          have : ((m : ZMod (m * m)) * (m : ZMod (m * m))) = 0 := by
            rw [← Nat.cast_mul, ZMod.natCast_self]
          rw [this, mul_zero, add_zero]
        push_cast at h3 ⊢
        rw [h3]
      have hdiv : ((m * m : ℕ) : ℤ) ∣
          (((q : ZMod (m * m)) * r).val : ℤ) - (y + m * centerMod m (q * t)) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simpa using hcongr.symm
      obtain ⟨k, hk⟩ := hdiv
      have harg : Real.pi * (((q : ZMod (m * m)) * r).val : ℝ) / ((m * m : ℕ) : ℝ) =
          Real.pi * ((centerMod m (q * t) : ℝ) + (y : ℝ) / m) / m + (k : ℤ) * Real.pi := by
        have hreq : (((q : ZMod (m * m)) * r).val : ℝ) =
            (y : ℝ) + (m : ℝ) * (centerMod m (q * t) : ℝ) + (k : ℝ) * ((m : ℝ) * m) := by
          have hk' : (((q : ZMod (m * m)) * r).val : ℤ) =
              y + m * centerMod m (q * t) + k * ((m : ℤ) * m) := by
            have hk'' : (((q : ZMod (m * m)) * r).val : ℤ) - (y + m * centerMod m (q * t)) =
                ((m : ℤ) * m) * k := by simpa [Nat.cast_mul] using hk
            linarith
          exact_mod_cast hk'
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
        rw [hreq]
        push_cast
        field_simp [hmR]
        ring
      rw [harg, cot_periodic_int]
      unfold cotF
      have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
      field_simp [hmR]
    rw [hcot1, hcot2]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  push_cast
  field_simp [hmC]

/-! ## Part 3: Analytic bounds on main term & tail -/

lemma cotF_zero_lower {m : ℕ} (hm : 5 ≤ m) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - 5 / ((m : ℝ) ^ 2)) / (Real.pi * u) ≤ cotF m 0 u := by
  unfold cotF
  simp only [Int.cast_zero, zero_add]
  set z : ℝ := Real.pi * u / m
  have hmR : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hz_pos : 0 < z := by positivity
  have hz_lt_pi2 : z < Real.pi / 2 := by
    dsimp [z]
    rw [div_lt_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz_pos (by linarith [Real.pi_pos])
  have hsin_le : Real.sin z ≤ z := Real.sin_le hz_pos.le
  have hcos_ge : 1 - z ^ 2 / 2 ≤ Real.cos z := Real.one_sub_sq_div_two_le_cos
  have hpi2 : Real.pi ^ 2 < 10 := by
    have := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have hz2 : z ^ 2 / 2 ≤ 5 / (m : ℝ) ^ 2 := by
    dsimp [z]
    rw [div_pow, mul_pow, div_div]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hpu : Real.pi ^ 2 * u ^ 2 ≤ 10 := by nlinarith [sq_nonneg u]
    nlinarith [sq_nonneg (m : ℝ)]
  have hcos_num : 1 - 5 / (m : ℝ) ^ 2 ≤ Real.cos z := by linarith
  have hcos_nonneg : 0 ≤ 1 - 5 / (m : ℝ) ^ 2 := by
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hcos_pos : 0 ≤ Real.cos z := le_trans hcos_nonneg hcos_num
  calc (1 - 5 / (m : ℝ) ^ 2) / (Real.pi * u)
      = (1 / (m : ℝ)) * ((1 - 5 / (m : ℝ) ^ 2) / z) := by
          dsimp [z]; field_simp [hm_pos.ne', Real.pi_ne_zero, hu0.ne']
    _ ≤ (1 / (m : ℝ)) * (Real.cos z / Real.sin z) := by
          gcongr

lemma abs_cotF_le {m : ℕ} (hodd : Odd m) {t : ℤ} (ht0 : t ≠ 0)
    (htlo : -(m / 2 : ℤ) ≤ t) (hthi : t ≤ (m / 2 : ℤ))
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    |cotF m t u| ≤ 1 / (2 * ((|t| : ℝ) - u)) := by
  unfold cotF
  obtain ⟨k, hk⟩ := hodd
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ht_ge1 : (1 : ℝ) ≤ |(t : ℝ)| := by
    have : (1 : ℤ) ≤ |t| := Int.one_le_abs ht0
    exact_mod_cast this
  have hden_pos : 0 < (|(t : ℝ)| - u) := by linarith
  have hsin_ge : 2 * (|(t : ℝ)| - u) / m ≤ |Real.sin (Real.pi * ((t : ℝ) + u) / m)| := by
    by_cases hpos : 0 < t
    · have h1 : (t : ℝ) = |(t : ℝ)| := by
        rw [abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < t)]
      set θ := Real.pi * ((t : ℝ) + u) / m
      by_cases hhalf : θ ≤ Real.pi / 2
      · have hθ0 : 0 ≤ θ := by
          have : (0 : ℝ) < t := by exact_mod_cast hpos
          positivity
        have hchord := Real.mul_le_sin hθ0 hhalf
        have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
        rw [abs_of_nonneg hsin_nonneg]
        have hsimp : 2 / Real.pi * θ = 2 * ((t : ℝ) + u) / m := by
          dsimp [θ]; field_simp [Real.pi_ne_zero]
        rw [hsimp] at hchord
        have hcmp : 2 * (|(t : ℝ)| - u) / m ≤ 2 * ((t : ℝ) + u) / m := by
          rw [← h1]; gcongr; linarith
        exact hcmp.trans hchord
      · push Not at hhalf
        have hθ_lt_pi : θ < Real.pi := by
          dsimp [θ]
          rw [div_lt_iff₀ hm_pos]
          have htle : (t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show t ≤ k by omega)
          have hmeq : (m : ℝ) = 2 * k + 1 := by exact_mod_cast hk
          nlinarith [Real.pi_pos]
        have hsym : Real.sin θ = Real.sin (Real.pi - θ) := (Real.sin_pi_sub θ).symm
        have hrem0 : 0 ≤ Real.pi - θ := by linarith
        have hrem2 : Real.pi - θ ≤ Real.pi / 2 := by linarith
        have hchord := Real.mul_le_sin hrem0 hrem2
        have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) hθ_lt_pi.le
        rw [abs_of_nonneg hsin_nonneg, hsym]
        have hsimp : 2 / Real.pi * (Real.pi - θ) = 2 * ((m : ℝ) - (t : ℝ) - u) / m := by
          dsimp [θ]; field_simp [Real.pi_ne_zero, hm_pos.ne']; ring
        rw [hsimp] at hchord
        have htle : 2 * (t : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * t ≤ m by omega)
        have hcmp : 2 * (|(t : ℝ)| - u) / m ≤ 2 * ((m : ℝ) - (t : ℝ) - u) / m := by
          rw [← h1]; gcongr; linarith
        exact hcmp.trans hchord
    · have hneg : t < 0 := lt_of_le_of_ne (not_lt.mp hpos) ht0
      have h1 : -(t : ℝ) = |(t : ℝ)| := by
        rw [abs_of_neg (by exact_mod_cast hneg : (t : ℝ) < 0)]
      set θ := Real.pi * (-(t : ℝ) - u) / m
      have hθ0 : 0 ≤ θ := by
        have : 0 < -(t : ℝ) - u := by linarith
        positivity
      have hθ2 : θ ≤ Real.pi / 2 := by
        dsimp [θ]
        rw [div_le_iff₀ hm_pos]
        have htle : -(t : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show -t ≤ k by omega)
        have hmeq : (m : ℝ) = 2 * k + 1 := by exact_mod_cast hk
        nlinarith [Real.pi_pos]
      have hchord := Real.mul_le_sin hθ0 hθ2
      have hsin_eq : |Real.sin (Real.pi * ((t : ℝ) + u) / m)| = Real.sin θ := by
        have hneg_arg : Real.pi * ((t : ℝ) + u) / m = -θ := by dsimp [θ]; ring
        rw [hneg_arg, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]))]
      rw [hsin_eq]
      have hsimp : 2 / Real.pi * θ = 2 * (|(t : ℝ)| - u) / m := by
        dsimp [θ]; rw [h1]; field_simp [Real.pi_ne_zero]
      rwa [hsimp] at hchord
  have hsin_pos : 0 < |Real.sin (Real.pi * ((t : ℝ) + u) / m)| :=
    lt_of_lt_of_le (by positivity) hsin_ge
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / m), abs_div]
  have hcos_le : |Real.cos (Real.pi * ((t : ℝ) + u) / m)| ≤ 1 := Real.abs_cos_le_one _
  calc (1 / (m : ℝ)) * (|Real.cos _| / |Real.sin _|)
      ≤ (1 / (m : ℝ)) * (1 / (2 * (|(t : ℝ)| - u) / m)) := by
          gcongr
    _ = 1 / (2 * (|(t : ℝ)| - u)) := by
          field_simp [hm_pos.ne', hden_pos.ne']

/-- Dyadic harmonic bound: ∑_{k=1}^{2^d - 1} 1/k ≤ d. -/
lemma harmonic_dyadic_bound (d : ℕ) :
    (∑ k ∈ Finset.Ico (1 : ℕ) (2 ^ d : ℕ), (1 : ℝ) / (k : ℝ)) ≤ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : Finset.Ico (1 : ℕ) (2 ^ (d + 1) : ℕ) =
        Finset.Ico (1 : ℕ) (2 ^ d : ℕ) ∪ Finset.Ico (2 ^ d : ℕ) (2 ^ (d + 1) : ℕ) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have h2 : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ d)
      omega
    have hdisj : Disjoint (Finset.Ico (1 : ℕ) (2 ^ d : ℕ)) (Finset.Ico (2 ^ d : ℕ) (2 ^ (d + 1) : ℕ)) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_Ico] at h1 h2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (∑ k ∈ Finset.Ico (2 ^ d : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (k : ℝ)) ≤ 1 := by
      have hle : ∀ k ∈ Finset.Ico (2 ^ d : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (k : ℝ) ≤ 1 / (2 ^ d : ℝ) := by
        intro k hk
        have h1 : (2 ^ d : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
        gcongr
      calc (∑ k ∈ Finset.Ico (2 ^ d : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (k : ℝ))
          ≤ ∑ _k ∈ Finset.Ico (2 ^ d : ℕ) (2 ^ (d + 1) : ℕ), (1 : ℝ) / (2 ^ d : ℝ) :=
            Finset.sum_le_sum hle
        _ = ((Finset.Ico (2 ^ d : ℕ) (2 ^ (d + 1) : ℕ)).card : ℝ) * (1 / (2 ^ d : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := by
            rw [Nat.card_Ico, pow_succ, show 2 ^ d * 2 - 2 ^ d = 2 ^ d by omega]
            push_cast
            field_simp [pow_ne_zero d (two_ne_zero : (2 : ℝ) ≠ 0)]
    push_cast
    linarith

lemma sum_abs_cotF_nonzero {m d : ℕ} (hodd : Odd m) (hmd : m ≤ 2 ^ d)
    {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (∑ t ∈ (Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ)).erase 0, |cotF m t u|) ≤
      1 / (1 - u) + d := by
  have hle_each : ∀ t ∈ (Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ)).erase 0,
      |cotF m t u| ≤ 1 / (2 * ((|t| : ℝ) - u)) := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hmem := Finset.mem_Icc.mp (Finset.mem_erase.mp ht).2
    exact abs_cotF_le hodd ht0 hmem.1 hmem.2 hu0 hu1
  calc (∑ t ∈ (Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ)).erase 0, |cotF m t u|)
      ≤ ∑ t ∈ (Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ)).erase 0, 1 / (2 * ((|t| : ℝ) - u)) :=
        Finset.sum_le_sum hle_each
    _ = ∑ k ∈ Finset.Icc 1 (m / 2), 1 / ((k : ℝ) - u) := by
        have hpair : (Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ)).erase 0 =
            (Finset.Icc 1 (m / 2)).image (fun k : ℕ => (k : ℤ)) ∪
            (Finset.Icc 1 (m / 2)).image (fun k : ℕ => -(k : ℤ)) := by
          ext t
          simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
          constructor
          · rintro ⟨ht0, hlo, hhi⟩
            by_cases hp : 0 < t
            · left; refine ⟨t.toNat, ⟨by omega, by omega⟩, by omega⟩
            · right; refine ⟨(-t).toNat, ⟨by omega, by omega⟩, by omega⟩
          · rintro (⟨k, ⟨h1, h2⟩, rfl⟩ | ⟨k, ⟨h1, h2⟩, rfl⟩) <;> omega
        have hdisj : Disjoint ((Finset.Icc 1 (m / 2)).image (fun k : ℕ => (k : ℤ)))
            ((Finset.Icc 1 (m / 2)).image (fun k : ℕ => -(k : ℤ))) := by
          rw [Finset.disjoint_left]
          intro t h1 h2
          rcases Finset.mem_image.mp h1 with ⟨k₁, hk₁, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨k₂, hk₂, heq⟩
          simp only [Finset.mem_Icc] at hk₁ hk₂
          omega
        have hinj1 : Set.InjOn (fun k : ℕ => (k : ℤ)) (Finset.Icc 1 (m / 2) : Set ℕ) :=
          fun _ _ _ _ h => Int.ofNat.inj h
        have hinj2 : Set.InjOn (fun k : ℕ => -(k : ℤ)) (Finset.Icc 1 (m / 2) : Set ℕ) :=
          fun _ _ _ _ h => Int.ofNat.inj (neg_inj.mp h)
        rw [hpair, Finset.sum_union hdisj,
          Finset.sum_image (f := fun x : ℤ => (1 : ℝ) / (2 * (|(x : ℝ)| - u))) hinj1,
          Finset.sum_image (f := fun x : ℤ => (1 : ℝ) / (2 * (|(x : ℝ)| - u))) hinj2,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hku : (k : ℝ) - u ≠ 0 := by linarith
        have hkabs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
        simp only [Int.cast_natCast, Int.cast_neg, abs_neg, hkabs]
        field_simp [hku]
        ring
    _ ≤ 1 / (1 - u) + d := by
        by_cases hm2 : m / 2 = 0
        · rw [hm2]
          simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty]
          have : 0 < 1 - u := by linarith
          positivity
        · have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (m / 2) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          rw [← Finset.add_sum_erase _ _ h1mem]
          simp only [Nat.cast_one]
          have htail : (∑ k ∈ (Finset.Icc 1 (m / 2)).erase 1, 1 / ((k : ℝ) - u)) ≤ d := by
            have hle1 : ∀ k ∈ (Finset.Icc 1 (m / 2)).erase 1,
                1 / ((k : ℝ) - u) ≤ 1 / ((k - 1 : ℕ) : ℝ) := by
              intro k hk
              have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
              have hklo := (Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2).1
              have hk2 : 2 ≤ k := by omega
              have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
              rw [hcast]
              have hpos : 0 < (k : ℝ) - 1 := by
                have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
                linarith
              gcongr
            calc (∑ k ∈ (Finset.Icc 1 (m / 2)).erase 1, 1 / ((k : ℝ) - u))
                ≤ ∑ k ∈ (Finset.Icc 1 (m / 2)).erase 1, 1 / ((k - 1 : ℕ) : ℝ) :=
                  Finset.sum_le_sum hle1
              _ ≤ ∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ d : ℕ), (1 : ℝ) / (j : ℝ) := by
                  have hsub : ((Finset.Icc 1 (m / 2)).erase 1).image (fun k => k - 1) ⊆
                      Finset.Ico (1 : ℕ) (2 ^ d : ℕ) := by
                    intro j hj
                    rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
                    have hk1 := (Finset.mem_erase.mp hk).1
                    have hk2 := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
                    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
                  have hinj : Set.InjOn (fun k : ℕ => k - 1) ((Finset.Icc 1 (m / 2)).erase 1 : Set ℕ) := by
                    intro a ha b hb hab
                    dsimp only at hab
                    have ha1 := (Finset.mem_Icc.mp (Finset.mem_erase.mp ha).2).1
                    have hb1 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hb).2).1
                    omega
                  rw [← Finset.sum_image (f := fun j : ℕ => (1 : ℝ) / (j : ℝ)) hinj]
                  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
              _ ≤ d := harmonic_dyadic_bound d
          linarith

/-- Quantitative lower bound (1) on max_{a < m} |Rdef (m^2) q (m * a)|. -/
theorem quantitative_defect_bound {m q d : ℕ} [NeZero m] (hm : 9 ≤ m) (hodd : Odd m)
    (hmd : m ≤ 2 ^ d) (hq2 : (q : ZMod m) ^ 2 = -1)
    (x y : ℤ) (hxy : ((q : ℤ) * x : ZMod (m * m)) = (y : ZMod (m * m)))
    (hc0 : 0 < (x : ℝ) / m) (hc1 : (x : ℝ) / m < 1)
    (hs0 : 0 < (y : ℝ) / m) (hs1 : (y : ℝ) / m < 1)
    (B : ℚ)
    (hB : (B : ℝ) < (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (10 * ((x : ℝ) / m) * ((y : ℝ) / m)) -
      (1 / (1 - (x : ℝ) / m) + 1 / (1 - (y : ℝ) / m) + 2 * d) /
        (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) :
    ∃ t : ℕ, m ∣ t ∧ t < m * m ∧ B < |defect (m * m) q t| := by
  have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
  have hm_pos : 0 < m := NeZero.pos m
  have hmR : (9 : ℝ) ≤ m := by exact_mod_cast hm
  have hcop : Nat.Coprime m q := by
    have hu : IsUnit (q : ZMod m) := isUnit_iff_exists_inv.mpr ⟨-(q : ZMod m), by
      rw [mul_neg, ← sq, hq2, neg_neg]⟩
    exact ((ZMod.isUnit_iff_coprime q m).mp hu).symm
  have hx : (x : ZMod m) ≠ 0 := by
    intro h0
    have hd : (m : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x m).mp h0
    obtain ⟨k, hk⟩ := hd
    have h1 : (x : ℝ) / m = k := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      rw [hk]; push_cast; field_simp [hm0]
    rw [h1] at hc0 hc1
    have : (0 : ℤ) < k := by exact_mod_cast hc0
    have : k < 1 := by exact_mod_cast hc1
    omega
  set c : ℝ := (x : ℝ) / m
  set s : ℝ := (y : ℝ) / m
  let S := (Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ)).erase 0
  let φ : ℤ → ℤ := fun t => centerMod m (q * t)
  have hφ_mem : ∀ t ∈ S, φ t ∈ S := by
    intro t ht
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have htm := Finset.mem_Icc.mp (Finset.mem_erase.mp ht).2
    have htz : (t : ZMod m) ≠ 0 := by
      intro h0
      have hd : (m : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t m).mp h0
      obtain ⟨r, hr⟩ := hodd
      exact ht0 (int_eq_of_dvd_of_abs_lt hd (by omega) (by omega))
    have hqt : ((q * t : ℤ) : ZMod m) ≠ 0 := by
      intro h0
      push_cast at h0
      have hmul := congrArg (-(q : ZMod m) * ·) h0
      rw [mul_zero, neg_mul, ← mul_assoc, ← sq, hq2, neg_one_mul, neg_neg] at hmul
      exact htz hmul
    exact Finset.mem_erase.mpr ⟨fun h0 => hqt ((centerMod_eq_zero_iff _).mp h0),
      Finset.mem_Icc.mpr (centerMod_bounds hm_pos hodd _)⟩
  have hφ_inj : Set.InjOn φ (S : Set ℤ) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ((q * t₁ : ℤ) : ZMod m) = ((q * t₂ : ℤ) : ZMod m) := by
      rw [← centerMod_modEq ((q : ℤ) * t₁), ← centerMod_modEq ((q : ℤ) * t₂)]
      exact congrArg (fun z : ℤ => (z : ZMod m)) heq
    push_cast at h1
    have h2 : (t₁ : ZMod m) = (t₂ : ZMod m) := by
      have := congrArg (-(q : ZMod m) * ·) h1
      simpa only [neg_mul, ← mul_assoc, ← sq, hq2, neg_one_mul, neg_neg, one_mul] using this
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
    have hm₁ := Finset.mem_Icc.mp (Finset.mem_erase.mp ht₁).2
    have hm₂ := Finset.mem_Icc.mp (Finset.mem_erase.mp ht₂).2
    obtain ⟨r, hr⟩ := hodd
    have hsub0 : t₂ - t₁ = 0 := int_eq_of_dvd_of_abs_lt h2 (by omega) (by omega)
    omega
  have hlarge : ∀ t ∈ S, Real.sqrt ((m : ℝ) / 2) ≤ |(t : ℝ)| ∨ Real.sqrt ((m : ℝ) / 2) ≤ |(φ t : ℝ)| := by
    intro t ht
    have hsum_mod : ((t ^ 2 + (φ t) ^ 2 : ℤ) : ZMod m) = 0 := by
      push_cast
      rw [centerMod_modEq]
      push_cast
      rw [mul_pow, hq2]
      ring
    have hd : (m : ℤ) ∣ t ^ 2 + (φ t) ^ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hsum_mod
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    have hpos : 0 < t ^ 2 + (φ t) ^ 2 := by positivity
    have hge : (m : ℤ) ≤ t ^ 2 + (φ t) ^ 2 := Int.le_of_dvd hpos hd
    have hgeR : (m : ℝ) ≤ (t : ℝ) ^ 2 + (φ t : ℝ) ^ 2 := by exact_mod_cast hge
    by_cases h1 : (m : ℝ) / 2 ≤ (t : ℝ) ^ 2
    · left
      calc Real.sqrt ((m : ℝ) / 2) ≤ Real.sqrt ((t : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = |(t : ℝ)| := Real.sqrt_sq_eq_abs _
    · right
      have h2 : (m : ℝ) / 2 ≤ (φ t : ℝ) ^ 2 := by linarith
      calc Real.sqrt ((m : ℝ) / 2) ≤ Real.sqrt ((φ t : ℝ) ^ 2) := Real.sqrt_le_sqrt h2
        _ = |(φ t : ℝ)| := Real.sqrt_sq_eq_abs _
  have hsqrt_gt1 : 1 < Real.sqrt ((m : ℝ) / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have htail : (∑ t ∈ S, |cotF m t c * cotF m (φ t) s|) ≤
      (1 / (1 - c) + 1 / (1 - s) + 2 * d) / (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) := by
    have hterm_le : ∀ t ∈ S, |cotF m t c * cotF m (φ t) s| ≤
        (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) * (|cotF m (φ t) s| + |cotF m t c|) := by
      intro t ht
      rw [abs_mul]
      rcases hlarge t ht with hbig | hbig
      · have hle := abs_cotF_le hodd (Finset.mem_erase.mp ht).1
          (Finset.mem_Icc.mp (Finset.mem_erase.mp ht).2).1
          (Finset.mem_Icc.mp (Finset.mem_erase.mp ht).2).2 hc0 hc1
        have hden : 2 * (Real.sqrt ((m : ℝ) / 2) - 1) ≤ 2 * (|(t : ℝ)| - c) := by linarith
        have h1 : |cotF m t c| ≤ 1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) :=
          hle.trans (one_div_le_one_div_of_le (by linarith) hden)
        calc |cotF m t c| * |cotF m (φ t) s|
            ≤ (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) * |cotF m (φ t) s| := by gcongr
          _ ≤ (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) * (|cotF m (φ t) s| + |cotF m t c|) := by
              have : 0 ≤ 1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) := by
                apply div_nonneg (by norm_num); linarith
              nlinarith [abs_nonneg (cotF m t c)]
      · have hφt := hφ_mem t ht
        have hle := abs_cotF_le hodd (Finset.mem_erase.mp hφt).1
          (Finset.mem_Icc.mp (Finset.mem_erase.mp hφt).2).1
          (Finset.mem_Icc.mp (Finset.mem_erase.mp hφt).2).2 hs0 hs1
        have hden : 2 * (Real.sqrt ((m : ℝ) / 2) - 1) ≤ 2 * (|(φ t : ℝ)| - s) := by linarith
        have h1 : |cotF m (φ t) s| ≤ 1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) :=
          hle.trans (one_div_le_one_div_of_le (by linarith) hden)
        calc |cotF m t c| * |cotF m (φ t) s|
            ≤ |cotF m t c| * (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) := by gcongr
          _ ≤ (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) * (|cotF m (φ t) s| + |cotF m t c|) := by
              have : 0 ≤ 1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) := by
                apply div_nonneg (by norm_num); linarith
              nlinarith [abs_nonneg (cotF m (φ t) s)]
    have hsum_φ : (∑ t ∈ S, |cotF m (φ t) s|) ≤ 1 / (1 - s) + d := by
      have hsub : S.image φ ⊆ S := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
        exact hφ_mem t ht
      rw [← Finset.sum_image (f := fun v : ℤ => |cotF m v s|) hφ_inj]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _).trans
        (sum_abs_cotF_nonzero hodd hmd hs0 hs1)
    have hsum_id : (∑ t ∈ S, |cotF m t c|) ≤ 1 / (1 - c) + d :=
      sum_abs_cotF_nonzero hodd hmd hc0 hc1
    calc (∑ t ∈ S, |cotF m t c * cotF m (φ t) s|)
        ≤ ∑ t ∈ S, (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) * (|cotF m (φ t) s| + |cotF m t c|) :=
          Finset.sum_le_sum hterm_le
      _ = (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) *
            ((∑ t ∈ S, |cotF m (φ t) s|) + (∑ t ∈ S, |cotF m t c|)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1))) * ((1 / (1 - s) + d) + (1 / (1 - c) + d)) := by
          have : 0 ≤ 1 / (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) := by
            apply div_nonneg (by norm_num); linarith
          gcongr
      _ = (1 / (1 - c) + 1 / (1 - s) + 2 * d) / (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) := by ring
  have hmain0 : (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (10 * c * s) ≤ cotF m 0 c * cotF m 0 s := by
    have h1 := cotF_zero_lower (by omega : 5 ≤ m) hc0 hc1
    have h2 := cotF_zero_lower (by omega : 5 ≤ m) hs0 hs1
    have hnum_nonneg : 0 ≤ 1 - 5 / (m : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
    have hpi2 : Real.pi ^ 2 < 10 := by have := Real.pi_lt_d2; nlinarith [Real.pi_pos]
    calc (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (10 * c * s)
        ≤ (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (Real.pi ^ 2 * c * s) := by
          gcongr
      _ = ((1 - 5 / (m : ℝ) ^ 2) / (Real.pi * c)) * ((1 - 5 / (m : ℝ) ^ 2) / (Real.pi * s)) := by
          ring
      _ ≤ cotF m 0 c * cotF m 0 s := by
          apply mul_le_mul h1 h2 (by positivity)
            (by linarith [show (0 : ℝ) ≤ (1 - 5 / (m : ℝ) ^ 2) / (Real.pi * c) by positivity])
  have h0mem : (0 : ℤ) ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hF_lower : (B : ℝ) < |∑ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ),
      cotF m t c * cotF m (φ t) s| := by
    rw [← Finset.add_sum_erase _ _ h0mem]
    have hφ0 : φ 0 = 0 := by
      dsimp [φ]; rw [mul_zero]; exact (centerMod_eq_zero_iff 0).mpr (by simp)
    rw [hφ0]
    have habs_tail : |∑ t ∈ S, cotF m t c * cotF m (φ t) s| ≤
        ∑ t ∈ S, |cotF m t c * cotF m (φ t) s| := Finset.abs_sum_le_sum_abs _ _
    have htri : cotF m 0 c * cotF m 0 s - |∑ t ∈ S, cotF m t c * cotF m (φ t) s| ≤
        |cotF m 0 c * cotF m 0 s + ∑ t ∈ S, cotF m t c * cotF m (φ t) s| := by
      have h1 := abs_sub_abs_le_abs_sub (cotF m 0 c * cotF m 0 s) (-(∑ t ∈ S, cotF m t c * cotF m (φ t) s))
      rw [sub_neg_eq_add, abs_neg] at h1
      linarith [le_abs_self (cotF m 0 c * cotF m 0 s)]
    linarith
  have hf_eq := subgroup_fourier_eq hodd hcop x y hx hxy
  have hnorm_eq : ‖(1 / (m : ℂ)) * ∑ a : ZMod m, zeta m (x * a.val) * (Rdef (m * m) q (m * a.val : ℕ) : ℂ)‖ =
      |∑ t ∈ Finset.Icc (-(m / 2 : ℤ)) (m / 2 : ℤ), cotF m t c * cotF m (φ t) s| := by
    rw [hf_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_le : ‖(1 / (m : ℂ)) * ∑ a : ZMod m, zeta m (x * a.val) * (Rdef (m * m) q (m * a.val : ℕ) : ℂ)‖ ≤
      (1 / (m : ℝ)) * ∑ a : ZMod m, |(Rdef (m * m) q (m * a.val : ℕ) : ℝ)| := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    gcongr
    calc ‖∑ a : ZMod m, zeta m (x * a.val) * (Rdef (m * m) q (m * a.val : ℕ) : ℂ)‖
        ≤ ∑ a : ZMod m, ‖zeta m (x * a.val) * (Rdef (m * m) q (m * a.val : ℕ) : ℂ)‖ :=
          norm_sum_le _ _
      _ = ∑ a : ZMod m, |(Rdef (m * m) q (m * a.val : ℕ) : ℝ)| := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [norm_mul]
          have hz1 : ‖zeta m (x * a.val)‖ = 1 := by
            unfold zeta
            rw [show 2 * (Real.pi : ℂ) * Complex.I * ((x * a.val : ℤ) : ℂ) / (m : ℂ) =
                ((2 * Real.pi * (x * a.val : ℤ) / m : ℝ) : ℂ) * Complex.I by push_cast; ring]
            exact Complex.norm_exp_ofReal_mul_I _
          rw [hz1, one_mul, show (Rdef (m * m) q (m * a.val : ℕ) : ℂ) =
              ((Rdef (m * m) q (m * a.val : ℕ) : ℝ) : ℂ) by simp,
            Complex.norm_real, Real.norm_eq_abs]
  have hex : ∃ a : ZMod m, (B : ℝ) < |(Rdef (m * m) q (m * a.val : ℕ) : ℝ)| := by
    by_contra! hall
    have hsum_le : (1 / (m : ℝ)) * ∑ a : ZMod m, |(Rdef (m * m) q (m * a.val : ℕ) : ℝ)| ≤ (B : ℝ) := by
      calc (1 / (m : ℝ)) * ∑ a : ZMod m, |(Rdef (m * m) q (m * a.val : ℕ) : ℝ)|
          ≤ (1 / (m : ℝ)) * ∑ _a : ZMod m, (B : ℝ) := by
            gcongr; exact hall _
        _ = (B : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            field_simp [show (m : ℝ) ≠ 0 by positivity]
    linarith
  obtain ⟨a, ha⟩ := hex
  let u : ZMod (m * m) := (q : ZMod (m * m))⁻¹ * ((m * a.val : ℕ) : ZMod (m * m))
  refine ⟨u.val, ?_, u.val_lt, ?_⟩
  · have hm_dvd : m ∣ u.val := by
      have h0 : (u.val : ZMod m) = 0 := by
        let f := ZMod.castHom (dvd_mul_right m m) (ZMod m)
        have hcast : f u = 0 := by
          change f ((q : ZMod (m * m))⁻¹ * ((m * a.val : ℕ) : ZMod (m * m))) = 0
          rw [map_mul, map_natCast, Nat.cast_mul, ZMod.natCast_self, zero_mul, mul_zero]
        have hcast2 : f u = (u.val : ZMod m) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val u]
          exact map_natCast f u.val
        exact hcast2.symm.trans hcast
      exact (ZMod.natCast_eq_zero_iff u.val m).mp h0
    exact hm_dvd
  · have hdef : Rdef (m * m) q (m * a.val : ℕ) = defect (m * m) q u.val := rfl
    rw [hdef] at ha
    exact_mod_cast ha

/-! ## Part 4: Gaussian-integer construction & circle density at ANY prime p ≡ 1 mod 4 -/

lemma exists_sq_add_sq_of_prime_mod_four (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = p := by
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have ha : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0, zero_pow two_ne_zero, zero_add] at hab
    have hprime := hp.out
    have hd : b ∣ p := ⟨b, by linarith⟩
    rcases hprime.eq_one_or_self_of_dvd b hd with rfl | rfl
    · simp at hab; exact hprime.ne_one hab.symm
    · have := hprime.two_le; nlinarith
  have hb : 0 < b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0, zero_pow two_ne_zero, add_zero] at hab
    have hprime := hp.out
    have hd : a ∣ p := ⟨a, by linarith⟩
    rcases hprime.eq_one_or_self_of_dvd a hd with rfl | rfl
    · simp at hab; exact hprime.ne_one hab.symm
    · have := hprime.two_le; nlinarith
  exact ⟨a, b, ha, hb, hab⟩

/-- Recursive pair `(Re (a + b i)^k, Im (a + b i)^k)`. -/
def gPair (a b : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 =>
    let p := gPair a b k
    (a * p.1 - b * p.2, a * p.2 + b * p.1)

abbrev gRe (a b : ℤ) (k : ℕ) : ℤ := (gPair a b k).1
abbrev gIm (a b : ℤ) (k : ℕ) : ℤ := (gPair a b k).2

lemma gRe_gIm_complex (a b : ℤ) (k : ℕ) :
    ((gRe a b k : ℂ) + Complex.I * (gIm a b k : ℂ)) = ((a : ℂ) + Complex.I * (b : ℂ)) ^ k := by
  induction k with
  | zero => simp [gRe, gIm, gPair]
  | succ k ih =>
    rw [pow_succ', ← ih]
    simp only [gRe, gIm, gPair, Int.cast_sub, Int.cast_add, Int.cast_mul]
    ring_nf
    simp [Complex.I_sq]
    ring

lemma gRe_sq_add_gIm_sq (a b : ℤ) (k : ℕ) :
    (gRe a b k) ^ 2 + (gIm a b k) ^ 2 = (a ^ 2 + b ^ 2) ^ k := by
  induction k with
  | zero => simp [gRe, gIm, gPair]
  | succ k ih =>
    dsimp only [gRe, gIm] at ih ⊢
    simp only [gPair]
    rw [pow_succ (a ^ 2 + b ^ 2) k, ← ih]
    ring

lemma gRe_gIm_not_dvd_and_no_root {p a b : ℕ} [hp : Fact p.Prime] (h4 : p % 4 = 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a ^ 2 + b ^ 2 = p) :
    (∀ k : ℕ, ¬ ((p : ℤ) ∣ gRe a b k) ∧ ¬ ((p : ℤ) ∣ gIm a b k) ∨ k = 0) ∧
    (∀ k : ℕ, 0 < k → (((a : ℂ) + Complex.I * b) / ((a : ℂ) - Complex.I * b)) ^ k ≠ 1) := by
  have ha_lt : a < p := by nlinarith [hp.out.two_le]
  have hb_lt : b < p := by nlinarith [hp.out.two_le]
  have ha0 : (a : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt ha ha_lt
  have hb0 : (b : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hb hb_lt
  have h20 : (2 : ZMod p) ≠ 0 := by
    rw [ne_eq, show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by rfl, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  let u : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
  have hu2 : u ^ 2 = -1 := by
    have habZ : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      have : ((a ^ 2 + b ^ 2 : ℕ) : ZMod p) = 0 := by rw [hab, ZMod.natCast_self]
      simpa using this
    dsimp [u]
    rw [mul_pow, inv_pow]
    have hb2 : (b : ZMod p) ^ 2 ≠ 0 := pow_ne_zero 2 hb0
    field_simp [hb2]
    linear_combination habZ
  have huu : u * u + 1 = 0 := by
    rw [← sq, hu2, neg_add_cancel]
  have hphi : ∀ k : ℕ, (gRe a b k : ZMod p) + u * (gIm a b k : ZMod p) = ((2 : ZMod p) * a) ^ k := by
    intro k
    induction k with
    | zero => simp [gRe, gIm, gPair]
    | succ k ih =>
      simp only [gRe, gIm, gPair, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      have h1 : (a : ZMod p) + u * (b : ZMod p) = 2 * (a : ZMod p) := by
        dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one]; ring
      calc ((a : ZMod p) * (gRe a b k : ZMod p) - (b : ZMod p) * (gIm a b k : ZMod p)) +
            u * ((a : ZMod p) * (gIm a b k : ZMod p) + (b : ZMod p) * (gRe a b k : ZMod p))
          = ((a : ZMod p) + u * (b : ZMod p)) * ((gRe a b k : ZMod p) + u * (gIm a b k : ZMod p)) := by
            linear_combination -(b : ZMod p) * (gIm a b k : ZMod p) * huu
        _ = (2 * (a : ZMod p)) ^ (k + 1) := by rw [h1, ih, pow_succ']
  have hphi_neg : ∀ k : ℕ, (gRe a b k : ZMod p) - u * (gIm a b k : ZMod p) = if k = 0 then 1 else 0 := by
    intro k
    induction k with
    | zero => simp [gRe, gIm, gPair]
    | succ k _ =>
      simp only [gRe, gIm, gPair, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        Nat.succ_ne_zero, ↓reduceIte]
      have h1 : (a : ZMod p) - u * (b : ZMod p) = 0 := by
        dsimp [u]; rw [mul_assoc, inv_mul_cancel₀ hb0, mul_one, sub_self]
      calc ((a : ZMod p) * (gRe a b k : ZMod p) - (b : ZMod p) * (gIm a b k : ZMod p)) -
            u * ((a : ZMod p) * (gIm a b k : ZMod p) + (b : ZMod p) * (gRe a b k : ZMod p))
          = ((a : ZMod p) - u * (b : ZMod p)) * ((gRe a b k : ZMod p) - u * (gIm a b k : ZMod p)) := by
            linear_combination -(b : ZMod p) * (gIm a b k : ZMod p) * huu
        _ = 0 := by rw [h1, zero_mul]
  constructor
  · intro k
    by_cases hk0 : k = 0
    · right; exact hk0
    · left
      have hne : (gRe a b k : ZMod p) + u * (gIm a b k : ZMod p) ≠ 0 := by
        rw [hphi]
        exact pow_ne_zero k (mul_ne_zero h20 ha0)
      have hsq : (gRe a b k : ZMod p) ^ 2 + (gIm a b k : ZMod p) ^ 2 = 0 := by
        have h1 := gRe_sq_add_gIm_sq a b k
        have h2 : (((gRe a b k) ^ 2 + (gIm a b k) ^ 2 : ℤ) : ZMod p) = 0 := by
          rw [h1]
          have : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) = (p : ℤ) := by exact_mod_cast hab
          rw [this, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_pow hk0]
        simpa using h2
      constructor
      · intro hdx
        have hx0 : (gRe a b k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdx
        rw [hx0, zero_pow two_ne_zero, zero_add] at hsq
        have hy0 : (gIm a b k : ZMod p) = 0 := sq_eq_zero_iff.mp hsq
        rw [hx0, hy0, mul_zero, add_zero] at hne
        exact hne rfl
      · intro hdy
        have hy0 : (gIm a b k : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdy
        rw [hy0, zero_pow two_ne_zero, add_zero] at hsq
        have hx0 : (gRe a b k : ZMod p) = 0 := sq_eq_zero_iff.mp hsq
        rw [hx0, hy0, mul_zero, add_zero] at hne
        exact hne rfl
  · intro k hk heq
    have hden : ((a : ℂ) - Complex.I * b) ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
      exact ha.ne' this
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero k hden)] at heq
    have hpow_eq : ((a : ℂ) + Complex.I * b) ^ k = (gRe a b k : ℂ) + Complex.I * (gIm a b k : ℂ) := by
      simpa using (gRe_gIm_complex (a : ℤ) (b : ℤ) k).symm
    have hconj : ((a : ℂ) - Complex.I * b) ^ k = (gRe a b k : ℂ) - Complex.I * (gIm a b k : ℂ) := by
      have h1 := congrArg (starRingEnd ℂ) hpow_eq
      simp only [map_pow, map_add, map_mul, Complex.conj_I, map_natCast, map_intCast] at h1
      simpa [sub_eq_add_neg, mul_comm] using h1
    rw [hpow_eq, hconj] at heq
    have him := congrArg Complex.im heq
    simp only [Complex.add_im, Complex.sub_im, Complex.intCast_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, zero_mul, one_mul, zero_add,
      zero_sub] at him
    have hy0 : gIm a b k = 0 := by
      have : (gIm a b k : ℝ) = 0 := by linarith
      exact_mod_cast this
    have h1 := hphi k
    have h2 := hphi_neg k
    rw [hy0, Int.cast_zero, mul_zero, add_zero] at h1
    simp only [hy0, Int.cast_zero, mul_zero, sub_zero, hk.ne', ↓reduceIte] at h2
    rw [h2] at h1
    exact pow_ne_zero k (mul_ne_zero h20 ha0) h1.symm

lemma circle_powers_hit_arc {z : ℂ} (hnorm : ‖z‖ = 1) (hno : ∀ k : ℕ, 0 < k → z ^ k ≠ 1)
    (M : ℕ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∃ e : ℕ, M < e ∧ η / 2 < (z ^ e).im ∧ (z ^ e).im < η ∧ (1 / 2 : ℝ) < (z ^ e).re := by
  set δ : ℝ := η / 40
  have hδ0 : 0 < δ := by positivity
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere 0 1
  obtain ⟨F, _, hFsub⟩ := hcomp.elim_nhds_subcover (fun w => Metric.ball w (δ / 2))
    (fun w _ => Metric.ball_mem_nhds w (by positivity))
  have hmem : ∀ n : ℕ, z ^ (n * (M + 1)) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro n
    simp [norm_pow, hnorm]
  have hpick : ∀ n : ℕ, ∃ w ∈ F, z ^ (n * (M + 1)) ∈ Metric.ball w (δ / 2) := by
    intro n
    have h1 := hFsub (hmem n)
    simp only [Set.mem_iUnion, exists_prop] at h1
    exact h1
  choose f hf_mem hf_ball using hpick
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun n : Fin (F.card + 1) => (⟨f n.val, hf_mem n.val⟩ : {w // w ∈ F}))
    (by simp)
  have hf_eq : f i.val = f j.val := congrArg Subtype.val hfeq
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm hf_eq.symm (by omega)
  let d : ℕ := (j.val - i.val) * (M + 1)
  have hd_gt : M < d := by
    have : 1 ≤ j.val - i.val := by omega
    dsimp [d]; nlinarith
  have hd_pos : 0 < d := by omega
  have hclose : ‖z ^ d - 1‖ < δ := by
    have hdist : ‖z ^ (j.val * (M + 1)) - z ^ (i.val * (M + 1))‖ < δ := by
      have h1 : dist (z ^ (j.val * (M + 1))) (f j.val) < δ / 2 := hf_ball j.val
      have h2 : dist (z ^ (i.val * (M + 1))) (f i.val) < δ / 2 := hf_ball i.val
      rw [hf_eq] at h2
      have h3 := dist_triangle_right (z ^ (j.val * (M + 1))) (z ^ (i.val * (M + 1))) (f j.val)
      rw [dist_eq_norm] at h3
      linarith
    have hfac : z ^ (j.val * (M + 1)) - z ^ (i.val * (M + 1)) =
        z ^ (i.val * (M + 1)) * (z ^ d - 1) := by
      rw [mul_sub, mul_one, ← pow_add]
      congr 2
      dsimp [d]
      have hsub : i.val * (M + 1) + (j.val - i.val) * (M + 1) = (i.val + (j.val - i.val)) * (M + 1) := by ring
      rw [hsub, Nat.add_sub_of_le hlt.le]
    rw [hfac, norm_mul, norm_pow, hnorm, one_pow, one_mul] at hdist
    exact hdist
  set w : ℂ := z ^ d
  have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [norm_pow, hnorm, one_pow]
  have hw_ne1 : w ≠ 1 := hno d hd_pos
  have hw_exp : w = Complex.exp ((Complex.arg w : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    exact h.symm
  set θ : ℝ := Complex.arg w
  have hθ_ne0 : θ ≠ 0 := by
    intro h0
    apply hw_ne1
    rw [hw_exp, h0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hθ_range : -Real.pi < θ := Complex.neg_pi_lt_arg w
  have hθ_range2 : θ ≤ Real.pi := Complex.arg_le_pi w
  have hw_re : w.re = Real.cos θ := by
    rw [hw_exp]; exact Complex.exp_ofReal_mul_I_re θ
  have hw_im : w.im = Real.sin θ := by
    rw [hw_exp]; exact Complex.exp_ofReal_mul_I_im θ
  have hcos_close : 1 - δ < Real.cos θ := by
    have h1 : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa using Complex.abs_re_le_norm (w - 1)
    rw [hw_re] at h1
    have h2 := (abs_le.mp h1).1
    linarith
  have hsin_close : |Real.sin θ| < δ := by
    have h1 : |w.im| ≤ ‖w - 1‖ := by
      simpa using Complex.abs_im_le_norm (w - 1)
    rw [hw_im] at h1
    linarith
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
  have hθ_small_abs : |θ| < Real.pi / 2 := by
    by_contra hbig
    push Not at hbig
    have hcos_nonpos : Real.cos θ ≤ 0 := by
      rcases le_or_gt 0 θ with h0 | h0
      · rw [abs_of_nonneg h0] at hbig
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hbig (by linarith [Real.pi_pos])
      · rw [abs_of_neg h0] at hbig
        rw [← Real.cos_neg]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hbig (by linarith [Real.pi_pos])
    linarith
  have hθ_bound : |θ| < 2 * δ := by
    have hchord : 2 / Real.pi * |θ| ≤ |Real.sin θ| := Real.mul_abs_le_abs_sin hθ_small_abs.le
    have hchord2 : 2 * |θ| ≤ Real.pi * |Real.sin θ| := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at hchord
      linarith
    have hpi : Real.pi < 4 := Real.pi_lt_four
    nlinarith [Real.pi_pos, abs_nonneg (Real.sin θ)]
  have htarget_exists : ∃ k : ℕ, 0 < k ∧
      ∃ φ : ℝ, (0.8 * η < φ ∧ φ < 0.9 * η) ∧ (z ^ (k * d)) = Complex.exp ((φ : ℂ) * Complex.I) := by
    by_cases hθ_pos : 0 < θ
    · have hθ_lt : θ < 0.05 * η := by
        rw [abs_of_pos hθ_pos] at hθ_bound
        dsimp [δ] at hθ_bound; linarith
      let k : ℕ := Nat.ceil (0.82 * η / θ)
      have hk_ge : 0.82 * η / θ ≤ (k : ℝ) := Nat.le_ceil _
      have hk_lt : (k : ℝ) < 0.82 * η / θ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hk_pos : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        rw [this, Nat.cast_zero] at hk_ge
        have : 0 < 0.82 * η / θ := by positivity
        linarith
      refine ⟨k, hk_pos, (k : ℝ) * θ, ⟨?_, ?_⟩, ?_⟩
      · have h1 : 0.82 * η ≤ (k : ℝ) * θ := (div_le_iff₀ hθ_pos).mp hk_ge
        linarith
      · have h2 : (k : ℝ) * θ < 0.82 * η + θ := by
          have := (mul_lt_mul_iff_left₀ hθ_pos).mpr hk_lt
          rwa [add_mul, one_mul, div_mul_cancel₀ _ hθ_pos.ne'] at this
        linarith
      · rw [mul_comm, pow_mul, show z ^ d = w from rfl, hw_exp, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
    · have hθ_neg : θ < 0 := lt_of_le_of_ne (not_lt.mp hθ_pos) hθ_ne0
      set α : ℝ := -θ
      have hα_pos : 0 < α := by linarith
      have hα_lt : α < 0.05 * η := by
        rw [abs_of_neg hθ_neg] at hθ_bound
        dsimp [δ] at hθ_bound; linarith
      let k : ℕ := Nat.floor ((2 * Real.pi - 0.82 * η) / α)
      have hnum_pos : 0 < 2 * Real.pi - 0.82 * η := by linarith [Real.pi_gt_three]
      have hk_le : (k : ℝ) ≤ (2 * Real.pi - 0.82 * η) / α := Nat.floor_le (by positivity)
      have hk_gt : (2 * Real.pi - 0.82 * η) / α - 1 < (k : ℝ) := by
        have := Nat.lt_floor_add_one ((2 * Real.pi - 0.82 * η) / α)
        dsimp [k]; linarith
      have hk_pos : 0 < k := by
        by_contra h0
        have : k = 0 := by omega
        rw [this, Nat.cast_zero] at hk_gt
        have h1 : 2 * Real.pi - 0.82 * η < α := by
          exact (div_lt_one hα_pos).mp (by linarith)
        linarith [Real.pi_gt_three]
      refine ⟨k, hk_pos, 2 * Real.pi - (k : ℝ) * α, ⟨?_, ?_⟩, ?_⟩
      · have h1 : (k : ℝ) * α ≤ 2 * Real.pi - 0.82 * η := (le_div_iff₀ hα_pos).mp hk_le
        linarith
      · have h2 : 2 * Real.pi - 0.82 * η - α < (k : ℝ) * α := by
          have := (mul_lt_mul_iff_left₀ hα_pos).mpr hk_gt
          rwa [sub_mul, one_mul, div_mul_cancel₀ _ hα_pos.ne'] at this
        linarith
      · rw [mul_comm, pow_mul, show z ^ d = w from rfl, hw_exp, ← Complex.exp_nat_mul]
        have harg : ((2 * Real.pi - (k : ℝ) * α : ℝ) : ℂ) * Complex.I =
            (k : ℂ) * ((θ : ℂ) * Complex.I) + 2 * Real.pi * Complex.I := by
          dsimp [α]; push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨k, hk_pos, φ, ⟨hφ1, hφ2⟩, hzkd⟩ := htarget_exists
  refine ⟨k * d, by nlinarith, ?_, ?_, ?_⟩
  · rw [hzkd, Complex.exp_ofReal_mul_I_im]
    have hφ_pos : 0 < φ := by linarith
    have hφ_lt_pi2 : φ < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hchord := Real.mul_le_sin hφ_pos.le hφ_lt_pi2.le
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have h1 : η / 2 < 2 / Real.pi * φ := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ Real.pi_pos]
      nlinarith
    linarith
  · rw [hzkd, Complex.exp_ofReal_mul_I_im]
    have hsin : Real.sin φ ≤ φ := Real.sin_le (by linarith)
    linarith
  · rw [hzkd, Complex.exp_ofReal_mul_I_re]
    have hcos := Real.one_sub_sq_div_two_le_cos (x := φ)
    nlinarith

lemma four_pow_mul_two_le_five_pow (e : ℕ) (he : 4 ≤ e) : 4 ^ e * 2 ≤ 5 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ, pow_succ]
    omega

lemma sq_le_two_pow (e : ℕ) (he : 4 ≤ e) : e * e ≤ 2 ^ e := by
  induction e, he using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have hk3 : 2 * k + 1 ≤ k * k := by nlinarith
    nlinarith

def gaussianQ (p a b e : ℕ) : ℕ :=
  ((gIm a b (2 * e) : ZMod (p ^ e * p ^ e)) * (gRe a b (2 * e) : ZMod (p ^ e * p ^ e))⁻¹).val

/-- Main analytic theorem: for every prime p ≡ 1 mod 4, the Gaussian-integer family
has q_e² = -1 mod p^{2e} and UNBOUNDED restricted defects on multiples of p^e. -/
theorem single_prime_unbounded (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 1) :
    ∃ q : ℕ → ℕ,
      (∀ e : ℕ, 0 < e → ((q e : ZMod (p ^ e * p ^ e)) ^ 2 = -1)) ∧
      (∀ (L : ℕ) (B : ℚ), ∃ e > L, largeAt p q e B) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_sq_add_sq_of_prime_mod_four p h4
  obtain ⟨hndvd, hnoroot⟩ := gRe_gIm_not_dvd_and_no_root (p := p) h4 ha hb hab
  have hunit_re : ∀ e : ℕ, 0 < e → IsUnit (gRe a b (2 * e) : ZMod (p ^ e * p ^ e)) := by
    intro e he
    let m := p ^ e
    have : NeZero (m * m) := ⟨mul_ne_zero (pow_ne_zero e hp.out.ne_zero) (pow_ne_zero e hp.out.ne_zero)⟩
    have hx_ndvd : ¬ ((p : ℤ) ∣ gRe a b (2 * e)) := ((hndvd (2 * e)).resolve_right (by omega)).1
    have hcop_x : Nat.Coprime (gRe a b (2 * e)).natAbs (m * m) := by
      have hp_ndvd : ¬ p ∣ (gRe a b (2 * e)).natAbs := fun hd =>
        hx_ndvd (Int.natCast_dvd.mpr hd)
      have hcop1 : Nat.Coprime p (gRe a b (2 * e)).natAbs := hp.out.coprime_iff_not_dvd.mpr hp_ndvd
      exact ((hcop1.pow_left e).mul_left (hcop1.pow_left e)).symm
    have hcop_z : IsCoprime (gRe a b (2 * e)) ((m * m : ℕ) : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      exact hcop_x
    obtain ⟨u, v, huv⟩ := hcop_z
    refine isUnit_iff_exists_inv.mpr ⟨(u : ZMod (m * m)), ?_⟩
    have hcast := congrArg (fun z : ℤ => (z : ZMod (m * m))) huv
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Int.cast_one] at hcast
    simpa [mul_comm] using hcast
  have hq2_all : ∀ e : ℕ, 0 < e → ((gaussianQ p a b e : ZMod (p ^ e * p ^ e)) ^ 2 = -1) := by
    intro e he
    let m := p ^ e
    have : NeZero (m * m) := ⟨mul_ne_zero (pow_ne_zero e hp.out.ne_zero) (pow_ne_zero e hp.out.ne_zero)⟩
    have hunit := hunit_re e he
    have hq_cast : (gaussianQ p a b e : ZMod (m * m)) =
        (gIm a b (2 * e) : ZMod (m * m)) * (gRe a b (2 * e) : ZMod (m * m))⁻¹ := by
      unfold gaussianQ
      exact ZMod.natCast_zmod_val _
    rw [hq_cast, mul_pow]
    have hsq_eq : (gRe a b (2 * e) : ZMod (m * m)) ^ 2 + (gIm a b (2 * e) : ZMod (m * m)) ^ 2 = 0 := by
      have h1 := gRe_sq_add_gIm_sq a b (2 * e)
      have h2 : (((gRe a b (2 * e)) ^ 2 + (gIm a b (2 * e)) ^ 2 : ℤ) : ZMod (m * m)) = 0 := by
        rw [h1]
        have : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) = (p : ℤ) := by exact_mod_cast hab
        rw [this, two_mul, pow_add]
        push_cast
        rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.natCast_self]
      simpa using h2
    have hinv : (gRe a b (2 * e) : ZMod (m * m)) ^ 2 * ((gRe a b (2 * e) : ZMod (m * m))⁻¹) ^ 2 = 1 := by
      have h1 : (gRe a b (2 * e) : ZMod (m * m)) * (gRe a b (2 * e) : ZMod (m * m))⁻¹ = 1 :=
        ZMod.mul_inv_of_unit _ hunit
      calc (gRe a b (2 * e) : ZMod (m * m)) ^ 2 * ((gRe a b (2 * e) : ZMod (m * m))⁻¹) ^ 2
          = ((gRe a b (2 * e) : ZMod (m * m)) * (gRe a b (2 * e) : ZMod (m * m))⁻¹) ^ 2 := by ring
        _ = 1 := by rw [h1, one_pow]
    have hneg : (gIm a b (2 * e) : ZMod (m * m)) ^ 2 = -((gRe a b (2 * e) : ZMod (m * m)) ^ 2) :=
      eq_neg_of_add_eq_zero_right hsq_eq
    rw [hneg, neg_mul, hinv]
  refine ⟨gaussianQ p a b, hq2_all, ?_⟩
  intro L B
  set B0 : ℝ := max (B : ℝ) 0 + 3
  have hB0 : 3 ≤ B0 := by dsimp [B0]; linarith [le_max_right (B : ℝ) 0]
  set η : ℝ := 1 / (20 * B0)
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 / 4 := by
    dsimp [η]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    omega
  let Ctail : ℝ := 16 / η ^ 2 + 4
  let Klog : ℕ := Nat.log 2 p + 1
  have hp_le : p ≤ 2 ^ Klog := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  obtain ⟨E1, hE1⟩ := exists_nat_gt (Ctail + 2 * (Klog : ℝ) + 10)
  let E0 : ℕ := max (max L 2) (E1 + 4)
  set z : ℂ := ((a : ℂ) + Complex.I * b) / ((a : ℂ) - Complex.I * b)
  have hz_norm : ‖z‖ = 1 := by
    dsimp [z]
    rw [norm_div]
    have hden_ne : ‖(a : ℂ) - Complex.I * b‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      intro h0
      have := congrArg Complex.re h0
      simp at this
      exact ha.ne' this
    have heq : ‖(a : ℂ) + Complex.I * b‖ = ‖(a : ℂ) - Complex.I * b‖ := by
      have hconj : starRingEnd ℂ ((a : ℂ) + Complex.I * b) = (a : ℂ) - Complex.I * b := by
        simp [sub_eq_add_neg, mul_comm]
      rw [← hconj, Complex.norm_conj]
    rw [heq, div_self hden_ne]
  obtain ⟨e, he_gt, him_lo, him_hi, hre_lo⟩ :=
    circle_powers_hit_arc hz_norm hnoroot E0 hη0 hη1
  have he_pos : 0 < e := by omega
  set m : ℕ := p ^ e
  have : NeZero m := ⟨pow_ne_zero e hp.out.ne_zero⟩
  have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
  set c : ℝ := (gRe a b (2 * e) : ℝ) / (m : ℝ)
  set s : ℝ := (gIm a b (2 * e) : ℝ) / (m : ℝ)
  have hze : z ^ e = (c : ℂ) + Complex.I * (s : ℂ) := by
    have hz1 : z = ((a : ℂ) + Complex.I * b) ^ 2 / (p : ℂ) := by
      dsimp [z]
      have hprod : ((a : ℂ) + Complex.I * b) * ((a : ℂ) - Complex.I * b) = (p : ℂ) := by
        have h1 : ((a : ℂ) + Complex.I * b) * ((a : ℂ) - Complex.I * b) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
          ring_nf; simp [Complex.I_sq]
        rw [h1]; exact_mod_cast hab
      have hden : ((a : ℂ) - Complex.I * b) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; exact ha.ne' this
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
      field_simp [hden, hpC]
      linear_combination ((a : ℂ) + Complex.I * b) * hprod.symm
    have hge : ((a : ℂ) + Complex.I * b) ^ (2 * e) =
        (gRe a b (2 * e) : ℂ) + Complex.I * (gIm a b (2 * e) : ℂ) := by
      simpa using (gRe_gIm_complex (a : ℤ) (b : ℤ) (2 * e)).symm
    rw [hz1, div_pow, ← pow_mul, hge]
    dsimp [c, s, m]
    push_cast
    have hpC : (p : ℂ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp.out.ne_zero)
    field_simp [hpC]
  have hm_ge : 9 ≤ m := by
    have h1 : 5 ^ 2 ≤ p ^ e := le_trans (Nat.pow_le_pow_left hp5 2)
      (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ e))
    dsimp [m]; omega
  have hodd_m : Odd m := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
  have hmd : m ≤ 2 ^ (e * Klog) := by
    dsimp [m]
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hp_le e
  have hc_eq : (z ^ e).re = c := by rw [hze]; simp
  have hs_eq : (z ^ e).im = s := by rw [hze]; simp
  rw [hc_eq] at hre_lo
  rw [hs_eq] at him_lo him_hi
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s, m]
    have h1 := gRe_sq_add_gIm_sq a b (2 * e)
    have h2 : ((gRe a b (2 * e) : ℝ) ^ 2 + (gIm a b (2 * e) : ℝ) ^ 2) = ((p : ℝ) ^ e) ^ 2 := by
      have habR : (a : ℝ) ^ 2 + (b : ℝ) ^ 2 = p := by exact_mod_cast hab
      have h1R : (gRe a b (2 * e) : ℝ) ^ 2 + (gIm a b (2 * e) : ℝ) ^ 2 =
          ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) ^ (2 * e) := by exact_mod_cast h1
      rw [h1R, habR, mul_comm 2 e, pow_mul]
    have hm0 : (p : ℝ) ^ e ≠ 0 := pow_ne_zero e (by exact_mod_cast hp.out.ne_zero)
    rw [div_pow, div_pow, ← add_div, h2]
    push_cast
    exact div_self (pow_ne_zero 2 hm0)
  have hc0 : 0 < c := by linarith
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hc1 : c < 1 := by nlinarith
  have h1mc : η ^ 2 / 8 ≤ 1 - c := by
    have h2 : (1 - c) * (1 + c) = s ^ 2 := by nlinarith
    nlinarith
  have h1ms : 1 / 2 ≤ 1 - s := by linarith
  have hq2_m2 := hq2_all e he_pos
  have hq2_m : (gaussianQ p a b e : ZMod m) ^ 2 = -1 := by
    have := congrArg (ZMod.castHom (dvd_mul_right m m) (ZMod m)) hq2_m2
    simpa using this
  have hxy_m2 : ((gaussianQ p a b e : ℤ) * gRe a b (2 * e) : ZMod (m * m)) =
      (gIm a b (2 * e) : ZMod (m * m)) := by
    have hunit := hunit_re e he_pos
    push_cast
    have hq_cast : (gaussianQ p a b e : ZMod (m * m)) =
        (gIm a b (2 * e) : ZMod (m * m)) * (gRe a b (2 * e) : ZMod (m * m))⁻¹ := by
      unfold gaussianQ; exact ZMod.natCast_zmod_val _
    rw [hq_cast, mul_assoc, ZMod.inv_mul_of_unit _ hunit, mul_one]
  have hmain_big : (B : ℝ) + 1 < (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (10 * c * s) := by
    have hmR : (9 : ℝ) ≤ m := by exact_mod_cast hm_ge
    have hfac : (1 / 2 : ℝ) ≤ (1 - 5 / (m : ℝ) ^ 2) ^ 2 := by
      have h5 : 5 / (m : ℝ) ^ 2 ≤ 5 / 81 := by gcongr; nlinarith
      nlinarith
    have hcs_lt : c * s < η := by nlinarith
    have h2 : (1 / 2 : ℝ) / (10 * η) < (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (10 * c * s) := by
      calc (1 / 2 : ℝ) / (10 * η) < (1 / 2 : ℝ) / (10 * c * s) := by
            gcongr; nlinarith
        _ ≤ (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (10 * c * s) := by gcongr
    have hval : (1 / 2 : ℝ) / (10 * η) = B0 := by
      dsimp [η]; field_simp [show B0 ≠ 0 by linarith]; ring
    have hB_le : (B : ℝ) + 1 < B0 := by dsimp [B0]; linarith [le_max_left (B : ℝ) 0]
    linarith
  have htail_small : (1 / (1 - c) + 1 / (1 - s) + 2 * ((e * Klog : ℕ) : ℝ)) /
      (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) < 1 := by
    have hsqrt_big : (2 : ℝ) ^ e ≤ Real.sqrt ((m : ℝ) / 2) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have h4 : (4 : ℝ) ^ e * 2 ≤ (5 : ℝ) ^ e := by
        exact_mod_cast four_pow_mul_two_le_five_pow e (by omega)
      have h5p : (5 : ℝ) ^ e ≤ (m : ℝ) := by
        dsimp [m]
        exact_mod_cast Nat.pow_le_pow_left hp5 e
      have h24 : ((2 : ℝ) ^ e) ^ 2 = (4 : ℝ) ^ e := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h24]
      linarith
    have h2e_big : (E1 : ℝ) * (e : ℝ) ≤ (2 : ℝ) ^ e := by
      have hsq : e * e ≤ 2 ^ e := sq_le_two_pow e (by omega)
      have he_ge : E1 ≤ e := by omega
      exact_mod_cast le_trans (Nat.mul_le_mul_right e he_ge) hsq
    have h1mc_le : 1 / (1 - c) ≤ 8 / η ^ 2 := by
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have h1ms_le : 1 / (1 - s) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hnum_le : 1 / (1 - c) + 1 / (1 - s) + 2 * ((e * Klog : ℕ) : ℝ) < (E1 : ℝ) * (e : ℝ) := by
      have he1 : (1 : ℝ) ≤ e := by exact_mod_cast he_pos
      push_cast
      have h816 : 8 / η ^ 2 ≤ 16 / η ^ 2 := by gcongr; norm_num
      have hC : 1 / (1 - c) + 1 / (1 - s) ≤ Ctail := by dsimp [Ctail]; linarith
      have hC0 : 0 ≤ Ctail := by dsimp [Ctail]; positivity
      have hstep1 : 1 / (1 - c) + 1 / (1 - s) + 2 * ((e : ℝ) * (Klog : ℝ)) ≤
          (Ctail + 2 * (Klog : ℝ)) * (e : ℝ) := by nlinarith
      nlinarith [hE1]
    have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ e := by
      have : 4 ≤ 2 ^ e := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ e))
      exact_mod_cast this
    have hden_pos : 0 < 2 * (Real.sqrt ((m : ℝ) / 2) - 1) := by linarith
    rw [div_lt_one hden_pos]
    linarith
  obtain ⟨t, ht_dvd, ht_lt, ht_big⟩ := quantitative_defect_bound hm_ge hodd_m hmd hq2_m
    (gRe a b (2 * e)) (gIm a b (2 * e)) hxy_m2 hc0 hc1 hs0 hs1 B (by linarith)
  exact ⟨e, by omega, t, ht_dvd, ht_lt, ht_big⟩

/-- Unconditional single-prime infinite sequence discharging `Review07LensCobordism.sequence`! -/
theorem single_prime_sequence (p : ℕ) [hp : Fact p.Prime] (h4 : p % 4 = 1) :
    ∃ (q : ℕ → ℕ) (f : ℕ → ℕ),
      (∀ e : ℕ, 0 < e → ((q e : ZMod (p ^ e * p ^ e)) ^ 2 = -1)) ∧
      StrictMono f ∧
      ∀ j : ℕ, largeAt p q (f j) ((j : ℚ) + 1 + ∑ i ∈ Finset.range j, cost p q (f i)) := by
  obtain ⟨q, hq2, hunb⟩ := single_prime_unbounded p h4
  obtain ⟨f, hmono, hlarge⟩ := Frontier.Review07LensCobordism.sequence p q hunb
  exact ⟨q, f, hq2, hmono, hlarge⟩
end Pillar1

namespace Pillar2
open CategoryTheory Limits AlgebraicTopology Convexity
open scoped Simplicial unitInterval Topology
open CategoryTheory Limits AlgebraicTopology Convexity Frontier.Review07LensCobordism
open scoped Simplicial unitInterval Topology

/-! ## Part 1: Explicit Hurewicz homomorphism, naturality, and Hurewicz isomorphism -/

section Hurewicz

abbrev sChains (W : Type) [TopologicalSpace W] : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of W)).chainComplex (ModuleCat.of ℤ ℤ)

abbrev sSimplex (W : Type) [TopologicalSpace W] (n : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌

def simplex0 {W : Type} [TopologicalSpace W] (x : W) : sSimplex W 0 :=
  (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋0⦌)).symm (ContinuousMap.const _ x)

def simplex1 {W : Type} [TopologicalSpace W] {x y : W} (p : Path x y) : sSimplex W 1 :=
  (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).symm
    ⟨fun s => p (StdSimplex.homeomorphI s),
      p.continuous.comp StdSimplex.homeomorphI.continuous⟩

def simplex2 {W : Type} [TopologicalSpace W] (f : C(StdSimplex ℝ (Fin 3), W)) : sSimplex W 2 :=
  (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋2⦌)).symm f

lemma toSSet_δ_apply {W : Type} [TopologicalSpace W] {n : ℕ} (i : Fin (n + 2))
    (x1 : sSimplex W (n + 1)) (s : StdSimplex ℝ (Fin (n + 1))) :
    (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋n⦌) ((TopCat.toSSet.obj (TopCat.of W)).δ i x1)) s =
      (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋n + 1⦌) x1) (StdSimplex.map (SimplexCategory.δ i) s) :=
  rfl

lemma toSSet_map_apply {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W] (f : C(Y, W))
    {n : ℕ} (x1 : sSimplex Y n) (s : StdSimplex ℝ (Fin (n + 1))) :
    (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋n⦌) ((TopCat.toSSet.map (TopCat.ofHom f)).app _ x1)) s =
      f ((TopCat.toSSetObjEquiv (TopCat.of Y) (.op ⦋n⦌) x1) s) :=
  rfl

lemma map_δ0_fin1 (s : StdSimplex ℝ (Fin 1)) :
    (StdSimplex.map (SimplexCategory.δ (0 : Fin 2)) s).weights 1 = 1 := by
  have hs : s = StdSimplex.single 0 := Subsingleton.elim _ _
  rw [hs, StdSimplex.map_single]
  have : SimplexCategory.δ (0 : Fin 2) 0 = 1 := rfl
  simp [this]

lemma map_δ1_fin1 (s : StdSimplex ℝ (Fin 1)) :
    (StdSimplex.map (SimplexCategory.δ (1 : Fin 2)) s).weights 1 = 0 := by
  have hs : s = StdSimplex.single 0 := Subsingleton.elim _ _
  rw [hs, StdSimplex.map_single]
  have : SimplexCategory.δ (1 : Fin 2) 0 = 0 := rfl
  simp [this]

lemma δ0_simplex1 {W : Type} [TopologicalSpace W] {x y : W} (p : Path x y) :
    (TopCat.toSSet.obj (TopCat.of W)).δ 0 (simplex1 p) = simplex0 y := by
  apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋0⦌)).injective
  ext s
  rw [toSSet_δ_apply]
  simp only [simplex1, simplex0, Equiv.apply_symm_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply]
  have harg : StdSimplex.homeomorphI (StdSimplex.map (SimplexCategory.δ (0 : Fin 2)) s) = 1 :=
    Subtype.ext (map_δ0_fin1 s)
  rw [harg, p.target]

lemma δ1_simplex1 {W : Type} [TopologicalSpace W] {x y : W} (p : Path x y) :
    (TopCat.toSSet.obj (TopCat.of W)).δ 1 (simplex1 p) = simplex0 x := by
  apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋0⦌)).injective
  ext s
  rw [toSSet_δ_apply]
  simp only [simplex1, simplex0, Equiv.apply_symm_apply, ContinuousMap.coe_mk,
    ContinuousMap.const_apply]
  have harg : StdSimplex.homeomorphI (StdSimplex.map (SimplexCategory.δ (1 : Fin 2)) s) = 0 :=
    Subtype.ext (map_δ1_fin1 s)
  rw [harg, p.source]

lemma ι_simplex1_d {W : Type} [TopologicalSpace W] {x y : W} (p : Path x y) :
    (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex (simplex1 p) ≫ (sChains W).d 1 0 =
      (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex (simplex0 y) -
      (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex (simplex0 x) := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    δ0_simplex1, δ1_simplex1, sub_eq_add_neg]

lemma ι_simplex1_d_loop {W : Type} [TopologicalSpace W] {w : W} (p : Path w w) :
    (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex (simplex1 p) ≫ (sChains W).d 1 0 = 0 := by
  rw [ι_simplex1_d, sub_self]

def op1 {W : Type} [TopologicalSpace W] (x1 : sSimplex W 1) :
    ModuleCat.of ℤ ℤ ⟶ (sChains W).opcycles 1 :=
  (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ (sChains W).pOpcycles 1

lemma op1_simplex2 {W : Type} [TopologicalSpace W] (τ : sSimplex W 2) :
    op1 ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ) =
      op1 ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ) +
      op1 ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ) := by
  have h0 : (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex τ ≫ (sChains W).d 2 1 ≫
      (sChains W).pOpcycles 1 = 0 := by
    rw [(sChains W).d_pOpcycles 2 1, Limits.comp_zero]
  rw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_three] at h0
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, one_zsmul, Preadditive.add_comp,
    Preadditive.neg_comp] at h0
  dsimp only [op1]
  rw [← add_zero (_ ≫ (sChains W).pOpcycles 1), ← h0]
  abel

lemma map_fin2_weights (f : Fin 2 → Fin 3) (s : StdSimplex ℝ (Fin 2)) (j : Fin 3) :
    (StdSimplex.map f s).weights j = ∑ i : Fin 2, if f i = j then s.weights i else 0 := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp)]
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, eq_comm]

lemma map_δ0_fin2 (s : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) s).weights 0 = 0 ∧
    (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) s).weights 1 = s.weights 0 ∧
    (StdSimplex.map (SimplexCategory.δ (0 : Fin 3)) s).weights 2 = s.weights 1 := by
  have h0 : SimplexCategory.δ (0 : Fin 3) 0 = 1 := rfl
  have h1 : SimplexCategory.δ (0 : Fin 3) 1 = 2 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [map_fin2_weights, Fin.sum_univ_two] <;> simp [h0, h1]

lemma map_δ1_fin2 (s : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) s).weights 0 = s.weights 0 ∧
    (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) s).weights 1 = 0 ∧
    (StdSimplex.map (SimplexCategory.δ (1 : Fin 3)) s).weights 2 = s.weights 1 := by
  have h0 : SimplexCategory.δ (1 : Fin 3) 0 = 0 := rfl
  have h1 : SimplexCategory.δ (1 : Fin 3) 1 = 2 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [map_fin2_weights, Fin.sum_univ_two] <;> simp [h0, h1]

lemma map_δ2_fin2 (s : StdSimplex ℝ (Fin 2)) :
    (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) s).weights 0 = s.weights 0 ∧
    (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) s).weights 1 = s.weights 1 ∧
    (StdSimplex.map (SimplexCategory.δ (2 : Fin 3)) s).weights 2 = 0 := by
  have h0 : SimplexCategory.δ (2 : Fin 3) 0 = 0 := rfl
  have h1 : SimplexCategory.δ (2 : Fin 3) 1 = 1 := rfl
  refine ⟨?_, ?_, ?_⟩ <;> rw [map_fin2_weights, Fin.sum_univ_two] <;> simp [h0, h1]

lemma op1_simplex1_refl {W : Type} [TopologicalSpace W] (x : W) :
    op1 (simplex1 (Path.refl x)) = 0 := by
  let τ : sSimplex W 2 := simplex2 (ContinuousMap.const _ x)
  have h := op1_simplex2 τ
  have hδ : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of W)).δ i τ = simplex1 (Path.refl x) := by
    intro i
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s
    rw [toSSet_δ_apply]
    simp [τ, simplex2, simplex1]
  rw [hδ 0, hδ 1, hδ 2] at h
  have hsub := congrArg (· - op1 (simplex1 (Path.refl x))) h
  simpa using hsub.symm

lemma op1_simplex1_trans {W : Type} [TopologicalSpace W] {x y z : W}
    (p : Path x y) (q : Path y z) :
    op1 (simplex1 (p.trans q)) = op1 (simplex1 p) + op1 (simplex1 q) := by
  have hmem : ∀ s : StdSimplex ℝ (Fin 3), (s.weights 1 + 2 * s.weights 2) / 2 ∈ I := by
    intro s
    have h0 := s.weights_nonneg 0
    have h1 := s.weights_nonneg 1
    have h2 := s.weights_nonneg 2
    have hsum := s.total_of_fintype
    rw [Fin.sum_univ_three] at hsum
    exact ⟨by linarith, by linarith⟩
  let φ : C(StdSimplex ℝ (Fin 3), I) :=
    ⟨fun s => ⟨(s.weights 1 + 2 * s.weights 2) / 2, hmem s⟩,
      Continuous.subtype_mk
        (((StdSimplex.continuous_weights_apply (R := ℝ) (1 : Fin 3)).add
          (continuous_const.mul (StdSimplex.continuous_weights_apply (R := ℝ) (2 : Fin 3)))).div_const 2) _⟩
  let τ : sSimplex W 2 := simplex2 ⟨fun s => (p.trans q) (φ s), (p.trans q).continuous.comp φ.continuous⟩
  have hδ2 : (TopCat.toSSet.obj (TopCat.of W)).δ 2 τ = simplex1 p := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s
    rw [toSSet_δ_apply]
    change (p.trans q) (φ (StdSimplex.map (SimplexCategory.δ 2) s)) = p (StdSimplex.homeomorphI s)
    obtain ⟨_, h1, h2⟩ := map_δ2_fin2 s
    have hval : (φ (StdSimplex.map (SimplexCategory.δ 2) s) : ℝ) = s.weights 1 / 2 := by
      change ((StdSimplex.map (SimplexCategory.δ 2) s).weights 1 +
          2 * (StdSimplex.map (SimplexCategory.δ 2) s).weights 2) / 2 = s.weights 1 / 2
      rw [h1, h2]; ring
    have hle : (φ (StdSimplex.map (SimplexCategory.δ 2) s) : ℝ) ≤ 1 / 2 := by
      rw [hval]; linarith [s.weights_apply_le_one 1]
    rw [Path.trans_apply]
    simp only [hle, ↓reduceDIte]
    congr 1; apply Subtype.ext; change 2 * (φ (StdSimplex.map (SimplexCategory.δ 2) s) : ℝ) = s.weights 1
    rw [hval]; ring
  have hδ0 : (TopCat.toSSet.obj (TopCat.of W)).δ 0 τ = simplex1 q := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s
    rw [toSSet_δ_apply]
    change (p.trans q) (φ (StdSimplex.map (SimplexCategory.δ 0) s)) = q (StdSimplex.homeomorphI s)
    obtain ⟨_, h1, h2⟩ := map_δ0_fin2 s
    have hsum := s.total_fin_two
    have hval : (φ (StdSimplex.map (SimplexCategory.δ 0) s) : ℝ) = (1 + s.weights 1) / 2 := by
      change ((StdSimplex.map (SimplexCategory.δ 0) s).weights 1 +
          2 * (StdSimplex.map (SimplexCategory.δ 0) s).weights 2) / 2 = (1 + s.weights 1) / 2
      rw [h1, h2]; linarith
    rw [Path.trans_apply]
    split_ifs with hle
    · have hs1 : s.weights 1 = 0 := by linarith [s.weights_nonneg 1]
      have harg1 : ∀ h, (⟨2 * (φ (StdSimplex.map (SimplexCategory.δ 0) s) : ℝ), h⟩ : I) = 1 :=
        fun _ => Subtype.ext (by change 2 * (φ (StdSimplex.map (SimplexCategory.δ 0) s) : ℝ) = 1; linarith)
      have harg0 : StdSimplex.homeomorphI s = 0 := Subtype.ext hs1
      rw [harg1, harg0, p.target, q.source]
    · congr 1; apply Subtype.ext
      change 2 * (φ (StdSimplex.map (SimplexCategory.δ 0) s) : ℝ) - 1 = s.weights 1
      rw [hval]; ring
  have hδ1 : (TopCat.toSSet.obj (TopCat.of W)).δ 1 τ = simplex1 (p.trans q) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s
    rw [toSSet_δ_apply]
    change (p.trans q) (φ (StdSimplex.map (SimplexCategory.δ 1) s)) =
      (p.trans q) (StdSimplex.homeomorphI s)
    obtain ⟨_, h1, h2⟩ := map_δ1_fin2 s
    congr 1; apply Subtype.ext
    change ((StdSimplex.map (SimplexCategory.δ 1) s).weights 1 +
        2 * (StdSimplex.map (SimplexCategory.δ 1) s).weights 2) / 2 = s.weights 1
    rw [h1, h2]; ring
  have h := op1_simplex2 τ
  rw [hδ0, hδ1, hδ2] at h
  exact h

lemma op1_simplex1_homotopic {W : Type} [TopologicalSpace W] {x y : W}
    {p q : Path x y} (hpq : Path.Homotopic p q) :
    op1 (simplex1 p) = op1 (simplex1 q) := by
  obtain ⟨F⟩ := hpq
  have hmem12 : ∀ s : StdSimplex ℝ (Fin 3), s.weights 1 + s.weights 2 ∈ I := by
    intro s
    have h0 := s.weights_nonneg 0; have h1 := s.weights_nonneg 1; have h2 := s.weights_nonneg 2
    have hsum := s.total_of_fintype; rw [Fin.sum_univ_three] at hsum
    exact ⟨by linarith, by linarith⟩
  let diag : Path x y :=
    { toFun := fun t => F (t, t)
      continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_id)
      source' := F.source 0
      target' := F.target 1 }
  let w2 : C(StdSimplex ℝ (Fin 3), I) :=
    ⟨fun s => ⟨s.weights 2, s.weights_nonneg 2, s.weights_apply_le_one 2⟩,
      Continuous.subtype_mk (StdSimplex.continuous_weights_apply (R := ℝ) (2 : Fin 3)) _⟩
  let w12 : C(StdSimplex ℝ (Fin 3), I) :=
    ⟨fun s => ⟨s.weights 1 + s.weights 2, hmem12 s⟩,
      Continuous.subtype_mk
        ((StdSimplex.continuous_weights_apply (R := ℝ) (1 : Fin 3)).add
          (StdSimplex.continuous_weights_apply (R := ℝ) (2 : Fin 3))) _⟩
  let τ₁ : sSimplex W 2 := simplex2
    ⟨fun s => F (w2 s, w12 s), F.continuous.comp (w2.continuous.prodMk w12.continuous)⟩
  let τ₂ : sSimplex W 2 := simplex2
    ⟨fun s => F (w12 s, w2 s), F.continuous.comp (w12.continuous.prodMk w2.continuous)⟩
  have hτ₁_2 : (TopCat.toSSet.obj (TopCat.of W)).δ 2 τ₁ = simplex1 p := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s; rw [toSSet_δ_apply]
    change F (w2 (StdSimplex.map (SimplexCategory.δ 2) s),
      w12 (StdSimplex.map (SimplexCategory.δ 2) s)) = p (StdSimplex.homeomorphI s)
    obtain ⟨_, h1, h2⟩ := map_δ2_fin2 s
    have ha : w2 (StdSimplex.map (SimplexCategory.δ 2) s) = 0 := Subtype.ext h2
    have hb : w12 (StdSimplex.map (SimplexCategory.δ 2) s) = StdSimplex.homeomorphI s :=
      Subtype.ext (by change (StdSimplex.map (SimplexCategory.δ 2) s).weights 1 +
        (StdSimplex.map (SimplexCategory.δ 2) s).weights 2 = s.weights 1; rw [h1, h2, add_zero])
    rw [ha, hb]; exact F.apply_zero _
  have hτ₁_1 : (TopCat.toSSet.obj (TopCat.of W)).δ 1 τ₁ = simplex1 diag := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s; rw [toSSet_δ_apply]
    change F (w2 (StdSimplex.map (SimplexCategory.δ 1) s),
      w12 (StdSimplex.map (SimplexCategory.δ 1) s)) =
      F (StdSimplex.homeomorphI s, StdSimplex.homeomorphI s)
    obtain ⟨_, h1, h2⟩ := map_δ1_fin2 s
    have ha : w2 (StdSimplex.map (SimplexCategory.δ 1) s) = StdSimplex.homeomorphI s := Subtype.ext h2
    have hb : w12 (StdSimplex.map (SimplexCategory.δ 1) s) = StdSimplex.homeomorphI s :=
      Subtype.ext (by change (StdSimplex.map (SimplexCategory.δ 1) s).weights 1 +
        (StdSimplex.map (SimplexCategory.δ 1) s).weights 2 = s.weights 1; rw [h1, h2, zero_add])
    rw [ha, hb]
  have hτ₁_0 : (TopCat.toSSet.obj (TopCat.of W)).δ 0 τ₁ = simplex1 (Path.refl y) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s; rw [toSSet_δ_apply]
    change F (w2 (StdSimplex.map (SimplexCategory.δ 0) s),
      w12 (StdSimplex.map (SimplexCategory.δ 0) s)) = y
    obtain ⟨_, h1, h2⟩ := map_δ0_fin2 s
    have hsum := s.total_fin_two
    have hb : w12 (StdSimplex.map (SimplexCategory.δ 0) s) = 1 :=
      Subtype.ext (by change (StdSimplex.map (SimplexCategory.δ 0) s).weights 1 +
        (StdSimplex.map (SimplexCategory.δ 0) s).weights 2 = 1; rw [h1, h2, hsum])
    rw [hb]; exact F.target _
  have hτ₂_2 : (TopCat.toSSet.obj (TopCat.of W)).δ 2 τ₂ = simplex1 (Path.refl x) := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s; rw [toSSet_δ_apply]
    change F (w12 (StdSimplex.map (SimplexCategory.δ 2) s),
      w2 (StdSimplex.map (SimplexCategory.δ 2) s)) = x
    obtain ⟨_, _, h2⟩ := map_δ2_fin2 s
    have hb : w2 (StdSimplex.map (SimplexCategory.δ 2) s) = 0 := Subtype.ext h2
    rw [hb]; exact F.source _
  have hτ₂_1 : (TopCat.toSSet.obj (TopCat.of W)).δ 1 τ₂ = simplex1 diag := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s; rw [toSSet_δ_apply]
    change F (w12 (StdSimplex.map (SimplexCategory.δ 1) s),
      w2 (StdSimplex.map (SimplexCategory.δ 1) s)) =
      F (StdSimplex.homeomorphI s, StdSimplex.homeomorphI s)
    obtain ⟨_, h1, h2⟩ := map_δ1_fin2 s
    have ha : w2 (StdSimplex.map (SimplexCategory.δ 1) s) = StdSimplex.homeomorphI s := Subtype.ext h2
    have hb : w12 (StdSimplex.map (SimplexCategory.δ 1) s) = StdSimplex.homeomorphI s :=
      Subtype.ext (by change (StdSimplex.map (SimplexCategory.δ 1) s).weights 1 +
        (StdSimplex.map (SimplexCategory.δ 1) s).weights 2 = s.weights 1; rw [h1, h2, zero_add])
    rw [ha, hb]
  have hτ₂_0 : (TopCat.toSSet.obj (TopCat.of W)).δ 0 τ₂ = simplex1 q := by
    apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
    ext s; rw [toSSet_δ_apply]
    change F (w12 (StdSimplex.map (SimplexCategory.δ 0) s),
      w2 (StdSimplex.map (SimplexCategory.δ 0) s)) = q (StdSimplex.homeomorphI s)
    obtain ⟨_, h1, h2⟩ := map_δ0_fin2 s
    have hsum := s.total_fin_two
    have ha : w12 (StdSimplex.map (SimplexCategory.δ 0) s) = 1 :=
      Subtype.ext (by change (StdSimplex.map (SimplexCategory.δ 0) s).weights 1 +
        (StdSimplex.map (SimplexCategory.δ 0) s).weights 2 = 1; rw [h1, h2, hsum])
    have hb : w2 (StdSimplex.map (SimplexCategory.δ 0) s) = StdSimplex.homeomorphI s := Subtype.ext h2
    rw [ha, hb]; exact F.apply_one _
  have e1 := op1_simplex2 τ₁
  rw [hτ₁_0, hτ₁_1, hτ₁_2, op1_simplex1_refl, add_zero] at e1
  have e2 := op1_simplex2 τ₂
  rw [hτ₂_0, hτ₂_1, hτ₂_2, op1_simplex1_refl, zero_add] at e2
  exact e1.symm.trans e2

lemma op1_simplex1_symm {W : Type} [TopologicalSpace W] {x y : W} (p : Path x y) :
    op1 (simplex1 p.symm) = -op1 (simplex1 p) := by
  have hts : Path.Homotopic (p.trans p.symm) (Path.refl x) :=
    Path.Homotopic.Quotient.eq.mp (by
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.mk_refl])
  have h0 : op1 (simplex1 (p.trans p.symm)) = 0 := by
    rw [op1_simplex1_homotopic hts, op1_simplex1_refl]
  rw [op1_simplex1_trans] at h0
  exact eq_neg_of_add_eq_zero_right h0

lemma down_next_1 : (ComplexShape.down ℕ).next 1 = 0 :=
  (ComplexShape.down ℕ).next_eq' rfl

lemma down_prev_1 : (ComplexShape.down ℕ).prev 1 = 2 :=
  (ComplexShape.down ℕ).prev_eq' rfl

def hurHomLoop {W : Type} [TopologicalSpace W] {w : W} (p : Path w w) :
    ModuleCat.of ℤ ℤ ⟶ (sChains W).homology 1 :=
  (sChains W).liftCycles ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex (simplex1 p)) 0
    down_next_1 (ι_simplex1_d_loop p) ≫ (sChains W).homologyπ 1

lemma hurHomLoop_comp_homologyι {W : Type} [TopologicalSpace W] {w : W} (p : Path w w) :
    hurHomLoop p ≫ (sChains W).homologyι 1 = op1 (simplex1 p) := by
  rw [hurHomLoop, Category.assoc, (sChains W).homology_π_ι, ← Category.assoc,
    (sChains W).liftCycles_i]
  rfl

lemma hurHomLoop_homotopic {W : Type} [TopologicalSpace W] {w : W} {p q : Path w w}
    (hpq : Path.Homotopic p q) : hurHomLoop p = hurHomLoop q := by
  rw [← cancel_mono ((sChains W).homologyι 1), hurHomLoop_comp_homologyι, hurHomLoop_comp_homologyι]
  exact op1_simplex1_homotopic hpq

lemma hurHomLoop_trans {W : Type} [TopologicalSpace W] {w : W} (p q : Path w w) :
    hurHomLoop (p.trans q) = hurHomLoop p + hurHomLoop q := by
  rw [← cancel_mono ((sChains W).homologyι 1), Preadditive.add_comp,
    hurHomLoop_comp_homologyι, hurHomLoop_comp_homologyι, hurHomLoop_comp_homologyι]
  exact op1_simplex1_trans p q

lemma hurHomLoop_refl {W : Type} [TopologicalSpace W] (w : W) :
    hurHomLoop (Path.refl w) = 0 := by
  rw [← cancel_mono ((sChains W).homologyι 1), hurHomLoop_comp_homologyι, Limits.zero_comp]
  exact op1_simplex1_refl w

/-- Explicit integral Hurewicz homomorphism system `hur : Hur`. -/
def hur : Hur := fun W _ w =>
  { toFun := fun γ =>
      Multiplicative.ofAdd (Quotient.liftOn γ.toPath
        (fun p => (hurHomLoop p).hom (1 : ℤ))
        (fun _ _ h => congrArg (fun f : ModuleCat.of ℤ ℤ ⟶ (sChains W).homology 1 => f.hom (1 : ℤ))
          (hurHomLoop_homotopic h)))
    map_one' := by
      change Multiplicative.ofAdd ((hurHomLoop (Path.refl w)).hom (1 : ℤ)) = 1
      rw [hurHomLoop_refl]; rfl
    map_mul' := fun γ₁ γ₂ => by
      rcases γ₁ with ⟨γ₁⟩; rcases γ₂ with ⟨γ₂⟩; refine Quotient.inductionOn₂ γ₁ γ₂ ?_
      intro p₁ p₂
      change Multiplicative.ofAdd ((hurHomLoop (p₂.trans p₁)).hom (1 : ℤ)) =
        Multiplicative.ofAdd ((hurHomLoop p₁).hom (1 : ℤ)) *
        Multiplicative.ofAdd ((hurHomLoop p₂).hom (1 : ℤ))
      rw [hurHomLoop_trans, ← ofAdd_add]
      congr 1
      change (hurHomLoop p₂).hom 1 + (hurHomLoop p₁).hom 1 =
        (hurHomLoop p₁).hom 1 + (hurHomLoop p₂).hom 1
      exact add_comm _ _ }

lemma hur_apply_mk {W : Type} [TopologicalSpace W] {w : W} (p : Path w w) :
    hur W w (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      Multiplicative.ofAdd ((hurHomLoop p).hom (1 : ℤ)) :=
  rfl

lemma hur_naturality {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    (f : C(Y, W)) (y : Y) (γ : FundamentalGroup Y y) :
    hur W (f y) (FundamentalGroup.map f y γ) =
      Multiplicative.ofAdd (induced f (Multiplicative.toAdd (hur Y y γ))) := by
  rcases γ with ⟨γ⟩; refine Quotient.inductionOn γ ?_
  intro p
  change hur W (f y) (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map f.continuous))) =
    Multiplicative.ofAdd (induced f ((hurHomLoop p).hom (1 : ℤ)))
  rw [hur_apply_mk]
  congr 1
  have heq : hurHomLoop (p.map f.continuous) =
      hurHomLoop p ≫ HomologicalComplex.homologyMap
        (SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) 1 := by
    rw [← cancel_mono ((sChains W).homologyι 1), Category.assoc,
      hurHomLoop_comp_homologyι, HomologicalComplex.homologyι_naturality,
      ← Category.assoc, hurHomLoop_comp_homologyι]
    dsimp only [op1]
    rw [Category.assoc, HomologicalComplex.p_opcyclesMap, ← Category.assoc,
      SSet.ι_chainComplexMap_f]
    congr 2
  exact congrArg (fun m : ModuleCat.of ℤ ℤ ⟶ (sChains W).homology 1 => m.hom (1 : ℤ)) heq

lemma hur_naturality_eq {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W]
    (f : C(Y, W)) (y : Y) (γ : FundamentalGroup Y y) :
    hur W (f y) (FundamentalGroup.mapOfEq f rfl γ) =
      Multiplicative.ofAdd (induced f (Multiplicative.toAdd (hur Y y γ))) := by
  have heq : FundamentalGroup.mapOfEq f rfl γ = FundamentalGroup.map f y γ := by
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]; rfl
  rw [heq]
  exact hur_naturality f y γ

lemma hur_conj_path {W : Type} [TopologicalSpace W] {w₀ w₁ : W} (β : Path w₀ w₁)
    (γ : FundamentalGroup W w₀) :
    hur W w₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath β γ) = hur W w₀ γ := by
  rcases γ with ⟨γ⟩; refine Quotient.inductionOn γ ?_
  intro p
  have hpath : FundamentalGroup.fundamentalGroupMulEquivOfPath β
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (β.symm.trans (p.trans β))) := by
    simp only [FundamentalGroup.fundamentalGroupMulEquivOfPath, Iso.conj_apply]
    ext; change Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.mk β).symm
      (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk p)
        (Path.Homotopic.Quotient.mk β)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
  change hur W w₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath β
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
    hur W w₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
  rw [hpath, hur_apply_mk, hur_apply_mk]
  congr 1
  have heq : hurHomLoop (β.symm.trans (p.trans β)) = hurHomLoop p := by
    rw [← cancel_mono ((sChains W).homologyι 1), hurHomLoop_comp_homologyι,
      hurHomLoop_comp_homologyι, op1_simplex1_trans, op1_simplex1_trans, op1_simplex1_symm]
    abel
  exact congrArg (fun m : ModuleCat.of ℤ ℤ ⟶ (sChains W).homology 1 => m.hom (1 : ℤ)) heq

/-! ### Inverse map and Hurewicz isomorphism for path-connected spaces -/

def v0 {W : Type} [TopologicalSpace W] (x1 : sSimplex W 1) : W :=
  (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌) x1) (StdSimplex.single 0)

def v1 {W : Type} [TopologicalSpace W] (x1 : sSimplex W 1) : W :=
  (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌) x1) (StdSimplex.single 1)

def pathOfSimplex1 {W : Type} [TopologicalSpace W] (x1 : sSimplex W 1) : Path (v0 x1) (v1 x1) where
  toFun t := (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌) x1) (StdSimplex.homeomorphI.symm t)
  continuous_toFun :=
    (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌) x1).continuous.comp
      StdSimplex.homeomorphI.symm.continuous
  source' := by simp [v0, StdSimplex.homeomorphI_symm_zero]
  target' := by simp [v1, StdSimplex.homeomorphI_symm_one]

lemma simplex1_pathOfSimplex1 {W : Type} [TopologicalSpace W] (x1 : sSimplex W 1) :
    simplex1 (pathOfSimplex1 x1) = x1 := by
  apply (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌)).injective
  ext s
  change (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌) x1)
    (StdSimplex.homeomorphI.symm (StdSimplex.homeomorphI s)) =
    (TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋1⦌) x1) s
  rw [Homeomorph.symm_apply_apply]

lemma pathOfSimplex1_simplex1 {W : Type} [TopologicalSpace W] {x y : W} (p : Path x y) :
    ∀ t : I, pathOfSimplex1 (simplex1 p) t = p t := by
  intro t
  change p (StdSimplex.homeomorphI (StdSimplex.homeomorphI.symm t)) = p t
  rw [Homeomorph.apply_symm_apply]

lemma convex_paths_homotopic {n : ℕ} {a b : StdSimplex ℝ (Fin n)} (p q : Path a b) :
    Path.Homotopic p q := by
  refine ⟨{
    toFun := fun st =>
      { weights := Finsupp.equivFunOnFinite.symm fun i =>
          (1 - (st.1 : ℝ)) * (p st.2).weights i + (st.1 : ℝ) * (q st.2).weights i
        nonneg := fun i => by
          have hs0 : 0 ≤ (st.1 : ℝ) := st.1.2.1
          have hs1 : (st.1 : ℝ) ≤ 1 := st.1.2.2
          simpa using add_nonneg (mul_nonneg (by linarith) ((p st.2).weights_nonneg i))
            (mul_nonneg hs0 ((q st.2).weights_nonneg i))
        total := by
          rw [Finsupp.sum_fintype _ _ (by simp)]
          have hval : ∀ i, (Finsupp.equivFunOnFinite.symm fun i =>
              (1 - (st.1 : ℝ)) * (p st.2).weights i + (st.1 : ℝ) * (q st.2).weights i) i =
              (1 - (st.1 : ℝ)) * (p st.2).weights i + (st.1 : ℝ) * (q st.2).weights i := fun _ => rfl
          simp only [hval, Finset.sum_add_distrib, ← Finset.mul_sum, (p st.2).total_of_fintype,
            (q st.2).total_of_fintype, mul_one]
          ring }
    continuous_toFun := by
      rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous_iff]
      refine continuous_pi fun i => ?_
      have hp : Continuous (fun st : I × I => (p st.2).weights i) :=
        (StdSimplex.continuous_weights_apply (R := ℝ) i).comp (p.continuous.comp continuous_snd)
      have hq : Continuous (fun st : I × I => (q st.2).weights i) :=
        (StdSimplex.continuous_weights_apply (R := ℝ) i).comp (q.continuous.comp continuous_snd)
      have hs : Continuous (fun st : I × I => (st.1 : ℝ)) :=
        continuous_subtype_val.comp continuous_fst
      exact ((continuous_const.sub hs).mul hp).add (hs.mul hq)
    map_zero_left := fun t => by apply StdSimplex.ext; ext i; simp
    map_one_left := fun t => by apply StdSimplex.ext; ext i; simp
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · apply StdSimplex.ext; ext i; simp [p.source, q.source]; ring
      · apply StdSimplex.ext; ext i; simp [p.target, q.target]; ring }⟩

lemma loop_cast_eq {W : Type} [TopologicalSpace W] {w a b a' b' : W}
    (η : ∀ x : W, Path w x) (p : Path a b) (ha : a' = a) (hb : b' = b) :
    Path.Homotopic.Quotient.mk (((η a').trans (p.cast ha hb)).trans (η b').symm) =
    Path.Homotopic.Quotient.mk (((η a).trans p).trans (η b).symm) := by
  subst ha; subst hb; rfl

lemma loop_triangle_eq {W : Type} [TopologicalSpace W] {w a b c : W}
    (η : ∀ x : W, Path w x) (p1 : Path a b) (p2 : Path b c) (p3 : Path a c)
    (htri : Path.Homotopic (p1.trans p2) p3) :
    Path.Homotopic.Quotient.mk (((η a).trans p3).trans (η c).symm) =
    (Path.Homotopic.Quotient.mk (((η a).trans p1).trans (η b).symm)).trans
    (Path.Homotopic.Quotient.mk (((η b).trans p2).trans (η c).symm)) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  have htriQ : Path.Homotopic.Quotient.mk p3 =
      (Path.Homotopic.Quotient.mk p1).trans (Path.Homotopic.Quotient.mk p2) := by
    rw [← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr htri.symm
  rw [htriQ]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  congr 1
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk p1),
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (η b)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- Full Hurewicz isomorphism `Group.Abelianization (π₁(W, w)) ≃* Multiplicative (H₁ W)`
for every path-connected space `W`. -/
def hurewiczEquiv (W : Type) [TopologicalSpace W] [PathConnectedSpace W] (w : W) :
    Group.Abelianization (FundamentalGroup W w) ≃* Multiplicative (H₁ W) := by
  classical
  let fwd : Group.Abelianization (FundamentalGroup W w) →* Multiplicative (H₁ W) :=
    Group.Abelianization.lift (hur W w)
  let η : ∀ x : W, Path w x := fun x =>
    if h : x = w then h ▸ Path.refl w
    else Classical.choice (PathConnectedSpace.joined w x)
  have hηw : η w = Path.refl w := by simp [η]
  let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (Additive (Group.Abelianization (FundamentalGroup W w)))
  let loopOf1 (x1 : sSimplex W 1) : Path w w :=
    ((η (v0 x1)).trans (pathOfSimplex1 x1)).trans (η (v1 x1)).symm
  let Φ_gen (x1 : sSimplex W 1) : M :=
    Additive.ofMul (Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf1 x1))))
  let Φ : (sChains W).X 1 ⟶ M :=
    Sigma.desc fun x1 : sSimplex W 1 => ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ M (Φ_gen x1))
  have hΦ_apply : ∀ x1 : sSimplex W 1,
      ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ Φ).hom (1 : ℤ) = Φ_gen x1 := by
    intro x1
    change (Sigma.ι (fun _ : sSimplex W 1 => ModuleCat.of ℤ ℤ) x1 ≫ Φ).hom 1 = Φ_gen x1
    simp [Φ]
  have hΦ_d2 : (sChains W).d 2 1 ≫ Φ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro τ
    rw [Limits.comp_zero, ← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
      Fin.val_two, even_two, Even.neg_pow, one_pow, one_zsmul, Preadditive.add_comp,
      Preadditive.neg_comp]
    ext1
    apply LinearMap.ext_ring
    change ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ) ≫ Φ).hom 1 +
      -((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ) ≫ Φ).hom 1 +
      ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ) ≫ Φ).hom 1 = 0
    rw [hΦ_apply, hΦ_apply, hΦ_apply]
    let fτ : C(StdSimplex ℝ (Fin 3), W) := TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋2⦌) τ
    let e2_std : Path (StdSimplex.single (0 : Fin 3) : StdSimplex ℝ (Fin 3)) (StdSimplex.single 1) :=
      { toFun := fun t => StdSimplex.map (SimplexCategory.δ 2) (StdSimplex.homeomorphI.symm t)
        continuous_toFun := (StdSimplex.continuous_map (R := ℝ) _).comp StdSimplex.homeomorphI.symm.continuous
        source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]; rfl
        target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]; rfl }
    let e0_std : Path (StdSimplex.single (1 : Fin 3) : StdSimplex ℝ (Fin 3)) (StdSimplex.single 2) :=
      { toFun := fun t => StdSimplex.map (SimplexCategory.δ 0) (StdSimplex.homeomorphI.symm t)
        continuous_toFun := (StdSimplex.continuous_map (R := ℝ) _).comp StdSimplex.homeomorphI.symm.continuous
        source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]; rfl
        target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]; rfl }
    let e1_std : Path (StdSimplex.single (0 : Fin 3) : StdSimplex ℝ (Fin 3)) (StdSimplex.single 2) :=
      { toFun := fun t => StdSimplex.map (SimplexCategory.δ 1) (StdSimplex.homeomorphI.symm t)
        continuous_toFun := (StdSimplex.continuous_map (R := ℝ) _).comp StdSimplex.homeomorphI.symm.continuous
        source' := by rw [StdSimplex.homeomorphI_symm_zero, StdSimplex.map_single]; rfl
        target' := by rw [StdSimplex.homeomorphI_symm_one, StdSimplex.map_single]; rfl }
    have htri_std : Path.Homotopic (e2_std.trans e0_std) e1_std :=
      convex_paths_homotopic (e2_std.trans e0_std) e1_std
    have htri : Path.Homotopic ((e2_std.map fτ.continuous).trans (e0_std.map fτ.continuous))
        (e1_std.map fτ.continuous) := by
      have hm := htri_std.map fτ
      rwa [Path.map_trans] at hm
    have hv0_2 : v0 ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ) = fτ (StdSimplex.single 0) := by
      dsimp only [v0, fτ]; rw [toSSet_δ_apply, StdSimplex.map_single]; rfl
    have hv1_2 : v1 ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ) = fτ (StdSimplex.single 1) := by
      dsimp only [v1, fτ]; rw [toSSet_δ_apply, StdSimplex.map_single]; rfl
    have hv0_0 : v0 ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ) = fτ (StdSimplex.single 1) := by
      dsimp only [v0, fτ]; rw [toSSet_δ_apply, StdSimplex.map_single]; rfl
    have hv1_0 : v1 ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ) = fτ (StdSimplex.single 2) := by
      dsimp only [v1, fτ]; rw [toSSet_δ_apply, StdSimplex.map_single]; rfl
    have hv0_1 : v0 ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ) = fτ (StdSimplex.single 0) := by
      dsimp only [v0, fτ]; rw [toSSet_δ_apply, StdSimplex.map_single]; rfl
    have hv1_1 : v1 ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ) = fτ (StdSimplex.single 2) := by
      dsimp only [v1, fτ]; rw [toSSet_δ_apply, StdSimplex.map_single]; rfl
    have hp2 : pathOfSimplex1 ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ) =
        (e2_std.map fτ.continuous).cast hv0_2 hv1_2 := by
      ext t; rfl
    have hp0 : pathOfSimplex1 ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ) =
        (e0_std.map fτ.continuous).cast hv0_0 hv1_0 := by
      ext t; rfl
    have hp1 : pathOfSimplex1 ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ) =
        (e1_std.map fτ.continuous).cast hv0_1 hv1_1 := by
      ext t; rfl
    have hloop_eq : Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ)) =
        (Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ))).trans
        (Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ))) := by
      dsimp only [loopOf1]
      rw [hp0, hp1, hp2, loop_cast_eq η _ hv0_1 hv1_1, loop_cast_eq η _ hv0_2 hv1_2,
        loop_cast_eq η _ hv0_0 hv1_0]
      exact loop_triangle_eq η (e2_std.map fτ.continuous) (e0_std.map fτ.continuous)
        (e1_std.map fτ.continuous) htri
    have hmul : Group.Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ)))) =
        Group.Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ)))) *
        Group.Abelianization.of (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ)))) := by
      rw [← map_mul]
      exact congrArg (fun q => Group.Abelianization.of (FundamentalGroup.fromPath q)) hloop_eq
    dsimp only [Φ_gen]
    rw [hmul]
    set a0 := Group.Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ))))
    set a2 := Group.Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (loopOf1 ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ))))
    have hadd_ab : (Additive.ofMul (a0 * a2) : Additive (Group.Abelianization (FundamentalGroup W w))) =
        Additive.ofMul a0 + Additive.ofMul a2 := ofMul_mul a0 a2
    change (Additive.ofMul a0 : Additive _) + -(Additive.ofMul (a0 * a2) : Additive _) +
      (Additive.ofMul a2 : Additive _) = 0
    rw [hadd_ab]
    abel
  let Φ_op : (sChains W).opcycles 1 ⟶ M :=
    (sChains W).descOpcycles Φ 2 down_prev_1 hΦ_d2
  let Φ_H : (sChains W).homology 1 ⟶ M :=
    (sChains W).homologyι 1 ≫ Φ_op
  let Φ_H_add : H₁ W →+ Additive (Group.Abelianization (FundamentalGroup W w)) := Φ_H.hom.toAddMonoidHom
  let bwd : Multiplicative (H₁ W) →* Group.Abelianization (FundamentalGroup W w) :=
    { toFun := fun x => Additive.toMul (Φ_H_add (Multiplicative.toAdd x))
      map_one' := by
        change Additive.toMul (Φ_H_add 0) = 1
        rw [map_zero]; rfl
      map_mul' := fun x y => by
        change Additive.toMul (Φ_H_add (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
        rw [map_add]; rfl }
  have hleft : Function.LeftInverse bwd fwd := by
    intro a
    change (bwd.comp fwd) a = a
    suffices h : bwd.comp fwd = MonoidHom.id _ by exact DFunLike.congr_fun h a
    apply Group.Abelianization.hom_ext
    ext γ
    rcases γ with ⟨γ⟩; refine Quotient.inductionOn γ ?_
    intro p
    change Additive.toMul (Φ_H.hom ((hurHomLoop p).hom 1)) =
      Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    have hcomp : hurHomLoop p ≫ Φ_H =
        (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex (simplex1 p) ≫ Φ := by
      dsimp only [Φ_H, Φ_op]
      rw [← Category.assoc, hurHomLoop_comp_homologyι]
      dsimp only [op1]
      rw [Category.assoc, (sChains W).p_descOpcycles]
    have hval : Φ_H.hom ((hurHomLoop p).hom 1) = Φ_gen (simplex1 p) := by
      have := congrArg (fun m : ModuleCat.of ℤ ℤ ⟶ M => m.hom (1 : ℤ)) hcomp
      exact this.trans (hΦ_apply (simplex1 p))
    rw [hval]
    change Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf1 (simplex1 p)))) =
      Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    congr 1
    dsimp only [loopOf1]
    have hv0 : v0 (simplex1 p) = w := by simp [v0, simplex1, StdSimplex.homeomorphI_single_zero]
    have hv1 : v1 (simplex1 p) = w := by simp [v1, simplex1, StdSimplex.homeomorphI_single_one]
    have hp : pathOfSimplex1 (simplex1 p) = p.cast hv0 hv1 := by
      ext t; exact pathOfSimplex1_simplex1 p t
    rw [hp, loop_cast_eq η p hv0 hv1, hηw, Path.refl_symm]
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hright : Function.RightInverse bwd fwd := by
    intro x
    change Multiplicative.ofAdd (Multiplicative.toAdd (fwd (bwd x))) = x
    suffices h : Multiplicative.toAdd (fwd (bwd x)) = Multiplicative.toAdd x by
      rw [h]; rfl
    let fA : Additive (Group.Abelianization (FundamentalGroup W w)) → (sChains W).homology 1 :=
      fun a => Multiplicative.toAdd (fwd (Additive.toMul a))
    have hfA_add : ∀ u v, fA (u + v) = fA u + fA v := fun u v => by
      change Multiplicative.toAdd (fwd (Additive.toMul u * Additive.toMul v)) = _
      rw [map_mul]; rfl
    have hfA_zero : fA 0 = 0 := by
      change Multiplicative.toAdd (fwd 1) = 0; rw [map_one]; rfl
    let fAdd : (M : Type) →+ ((sChains W).homology 1 : Type) :=
      { toFun := fA, map_zero' := hfA_zero, map_add' := hfA_add }
    let fwdMap : M →ₗ[ℤ] (sChains W).homology 1 :=
      { toFun := fA
        map_add' := hfA_add
        map_smul' := fun r a => by
          rw [RingHom.id_apply]
          have h1 := int_smul_eq_zsmul M.isModule r a
          have h2 := int_smul_eq_zsmul ((sChains W).homology 1).isModule r (fA a)
          exact (congrArg fA h1).trans ((fAdd.map_zsmul r a).trans h2.symm) }
    let fwdM : M ⟶ (sChains W).homology 1 := ModuleCat.ofHom fwdMap
    suffices hId : Φ_H ≫ fwdM = 𝟙 ((sChains W).homology 1) by
      exact congrArg (fun m : (sChains W).homology 1 ⟶ (sChains W).homology 1 =>
        m.hom (Multiplicative.toAdd x)) hId
    rw [← cancel_mono ((sChains W).homologyι 1), ← cancel_epi ((sChains W).homologyπ 1),
      Category.id_comp, Category.assoc, (sChains W).homology_π_ι, ← Category.assoc,
      ← Category.assoc]
    dsimp only [Φ_H]
    rw [(sChains W).homology_π_ι_assoc]
    let Θ : (sChains W).X 0 ⟶ (sChains W).opcycles 1 :=
      Sigma.desc fun x0 : sSimplex W 0 =>
        op1 (simplex1 (η ((TopCat.toSSetObjEquiv (TopCat.of W) (.op ⦋0⦌) x0) (StdSimplex.single 0))))
    have hC1 : Φ ≫ fwdM ≫ (sChains W).homologyι 1 =
        (sChains W).pOpcycles 1 - (sChains W).d 1 0 ≫ Θ := by
      apply SSet.chainComplex_hom_ext
      intro x1
      rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc]
      have hLHS : ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ Φ) ≫ fwdM ≫
          (sChains W).homologyι 1 = op1 (simplex1 (loopOf1 x1)) := by
        have h1 : (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ Φ ≫ fwdM =
            hurHomLoop (loopOf1 x1) := by
          ext1; apply LinearMap.ext_ring
          change fwdM.hom (((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ Φ).hom 1) =
            (hurHomLoop (loopOf1 x1)).hom 1
          rw [hΦ_apply]
          change Multiplicative.toAdd (fwd (Additive.toMul (Φ_gen x1))) = (hurHomLoop (loopOf1 x1)).hom 1
          dsimp only [fwd, Φ_gen]
          change Multiplicative.toAdd (Group.Abelianization.lift (hur W w)
            (Group.Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf1 x1))))) = _
          rw [Group.Abelianization.lift_apply_of, hur_apply_mk]
          rfl
        calc ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ Φ) ≫ fwdM ≫
              (sChains W).homologyι 1
            = ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ Φ ≫ fwdM) ≫
              (sChains W).homologyι 1 := by simp only [Category.assoc]
          _ = hurHomLoop (loopOf1 x1) ≫ (sChains W).homologyι 1 := by rw [h1]
          _ = op1 (simplex1 (loopOf1 x1)) := hurHomLoop_comp_homologyι _
      rw [Category.assoc, hLHS]
      have hRHS_d : (TopCat.toSSet.obj (TopCat.of W)).ιChainComplex x1 ≫ (sChains W).d 1 0 ≫ Θ =
          op1 (simplex1 (η (v1 x1))) - op1 (simplex1 (η (v0 x1))) := by
        rw [← Category.assoc]
        conv_lhs => rw [← simplex1_pathOfSimplex1 x1]
        rw [ι_simplex1_d, Preadditive.sub_comp]
        congr 1
        · change (Sigma.ι (fun _ : sSimplex W 0 => ModuleCat.of ℤ ℤ) (simplex0 (v1 x1)) ≫ Θ) = _
          simp only [Θ, simplex0, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]; rfl
        · change (Sigma.ι (fun _ : sSimplex W 0 => ModuleCat.of ℤ ℤ) (simplex0 (v0 x1)) ≫ Θ) = _
          simp only [Θ, simplex0, colimit.ι_desc, Cofan.mk_pt, Cofan.mk_ι_app]; rfl
      rw [hRHS_d]
      change op1 (simplex1 (((η (v0 x1)).trans (pathOfSimplex1 x1)).trans (η (v1 x1)).symm)) =
        op1 x1 - (op1 (simplex1 (η (v1 x1))) - op1 (simplex1 (η (v0 x1))))
      rw [op1_simplex1_trans, op1_simplex1_trans, op1_simplex1_symm, simplex1_pathOfSimplex1]
      abel
    have hpop : (sChains W).pOpcycles 1 ≫ Φ_op ≫ fwdM ≫ (sChains W).homologyι 1 =
        (sChains W).pOpcycles 1 - (sChains W).d 1 0 ≫ Θ := by
      rw [← Category.assoc, ← Category.assoc]
      dsimp only [Φ_op]
      rw [(sChains W).p_descOpcycles]
      simpa [Category.assoc] using hC1
    calc (sChains W).iCycles 1 ≫ (sChains W).pOpcycles 1 ≫ Φ_op ≫ fwdM ≫ (sChains W).homologyι 1
        = (sChains W).iCycles 1 ≫ ((sChains W).pOpcycles 1 - (sChains W).d 1 0 ≫ Θ) := by
            rw [hpop]
      _ = (sChains W).iCycles 1 ≫ (sChains W).pOpcycles 1 -
            ((sChains W).iCycles 1 ≫ (sChains W).d 1 0) ≫ Θ := by
            rw [Preadditive.comp_sub, Category.assoc]
      _ = (sChains W).iCycles 1 ≫ (sChains W).pOpcycles 1 := by
            rw [(sChains W).iCycles_d, Limits.zero_comp, sub_zero]
  exact { Equiv.mk fwd bwd hleft hright with map_mul' := fwd.map_mul' }

lemma hur_surjective (W : Type) [TopologicalSpace W] [PathConnectedSpace W] (w : W) :
    Function.Surjective (hur W w) := by
  intro y
  obtain ⟨a, ha⟩ := (hurewiczEquiv W w).surjective y
  obtain ⟨γ, rfl⟩ := Quot.exists_rep a
  exact ⟨γ, ha⟩

lemma hur_ker (W : Type) [TopologicalSpace W] [PathConnectedSpace W] (w : W) :
    (hur W w).ker = commutator (FundamentalGroup W w) := by
  ext γ
  change hur W w γ = 1 ↔ γ ∈ commutator (FundamentalGroup W w)
  have h : hur W w γ = (hurewiczEquiv W w) (Group.Abelianization.of γ) := rfl
  rw [h, map_eq_one_iff _ (hurewiczEquiv W w).injective, ← Group.Abelianization.ker_of]
  rfl

end Hurewicz

/-! ## Part 2: Two-open-cover simple connectivity and `SimplyConnectedSpace Sphere3` -/

section SimplyConnected

def restrictPath {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    {a b : I} (hab : a ≤ b) : Path (p a) (p b) where
  toFun t := p ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ha0 := a.2.1; have ha1 := a.2.2; have hb0 := b.2.1; have hb1 := b.2.2
    have ht0 := t.2.1; have ht1 := t.2.2
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    constructor <;> nlinarith⟩
  continuous_toFun := p.continuous.comp (Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _)
  source' := by congr 1; apply Subtype.ext; simp
  target' := by congr 1; apply Subtype.ext; simp

lemma path_homotopic_split {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (c : I) : Path.Homotopic (p.cast p.source p.target)
      ((restrictPath p (show (0 : I) ≤ c from c.2.1)).trans
       (restrictPath p (show c ≤ (1 : I) from c.2.2))) := by
  let f : I → I := fun t =>
    ⟨if (t : ℝ) ≤ 1 / 2 then (2 * (t : ℝ)) * (c : ℝ)
      else (2 - 2 * (t : ℝ)) * (c : ℝ) + (2 * (t : ℝ) - 1), by
      have hc0 := c.2.1; have hc1 := c.2.2; have ht0 := t.2.1; have ht1 := t.2.2
      split_ifs with h <;> constructor <;> nlinarith⟩
  have hf_cont : Continuous f := by
    apply Continuous.subtype_mk
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
    intro t ht; simp [ht]; ring
  have hf0 : f 0 = 0 := by apply Subtype.ext; simp [f]
  have hf1 : f 1 = 1 := by apply Subtype.ext; simp [f]; norm_num
  have heq : (restrictPath p (show (0 : I) ≤ c from c.2.1)).trans
      (restrictPath p (show c ≤ (1 : I) from c.2.2)) =
      (p.cast p.source p.target).reparam f hf_cont hf0 hf1 := by
    ext t
    rw [Path.trans_apply]
    simp only [Path.reparam, Function.comp_apply, Path.coe_mk_mk, Path.cast_coe, f, restrictPath]
    split_ifs with h
    · congr 1; apply Subtype.ext
      change (1 - 2 * (t : ℝ)) * 0 + 2 * (t : ℝ) * (c : ℝ) = 2 * (t : ℝ) * (c : ℝ); ring
    · congr 1; apply Subtype.ext
      change (1 - (2 * (t : ℝ) - 1)) * (c : ℝ) + (2 * (t : ℝ) - 1) * 1 =
        (2 - 2 * (t : ℝ)) * (c : ℝ) + (2 * (t : ℝ) - 1); ring
  rw [heq]
  exact ⟨Path.Homotopy.reparam (p.cast p.source p.target) f hf_cont hf0 hf1⟩

lemma path_in_open_homotopic_to_inter {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsSimplyConnected U) (hV : IsSimplyConnected V)
    (hUV : IsPathConnected (U ∩ V)) :
    ∀ (m : ℕ) {a b : X} (p : Path a b), a ∈ U ∩ V → b ∈ U ∩ V →
      (∃ t : Fin (m + 1) → I, Monotone t ∧ t 0 = 0 ∧ t (Fin.last m) = 1 ∧
        ∀ k : Fin m, (∀ s : I, t k.castSucc ≤ s → s ≤ t k.succ → p s ∈ U) ∨
                     (∀ s : I, t k.castSucc ≤ s → s ≤ t k.succ → p s ∈ V)) →
      ∃ q : Path a b, (∀ s : I, q s ∈ U ∩ V) ∧ Path.Homotopic p q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b p ha hb ⟨t, hmono, ht0, htm, hcov⟩
    cases m with
    | zero =>
      have : (0 : I) = 1 := ht0.symm.trans htm
      have : (0 : ℝ) = 1 := congrArg Subtype.val this
      norm_num at this
    | succ m' =>
      cases m' with
      | zero =>
        obtain ⟨q, hqUV⟩ := hUV.joinedIn a ha b hb
        refine ⟨q, hqUV, ?_⟩
        have h0 := hcov ⟨0, Nat.zero_lt_one⟩
        have hcast : (⟨0, Nat.zero_lt_one⟩ : Fin 1).castSucc = 0 := rfl
        have hsucc : (⟨0, Nat.zero_lt_one⟩ : Fin 1).succ = Fin.last 1 := rfl
        rw [hcast, hsucc, ht0, htm] at h0
        rcases h0 with hpU | hpV
        · have hpU' : ∀ s, p s ∈ U := fun s => hpU s s.2.1 s.2.2
          let pU : Path (⟨a, ha.1⟩ : U) ⟨b, hb.1⟩ :=
            { toFun := fun s => ⟨p s, hpU' s⟩
              continuous_toFun := p.continuous.subtype_mk _
              source' := Subtype.ext p.source
              target' := Subtype.ext p.target }
          let qU : Path (⟨a, ha.1⟩ : U) ⟨b, hb.1⟩ :=
            { toFun := fun s => ⟨q s, (hqUV s).1⟩
              continuous_toFun := q.continuous.subtype_mk _
              source' := Subtype.ext q.source
              target' := Subtype.ext q.target }
          have : SimplyConnectedSpace U := hU
          exact (SimplyConnectedSpace.paths_homotopic pU qU).map
            ⟨Subtype.val, continuous_subtype_val⟩
        · have hpV' : ∀ s, p s ∈ V := fun s => hpV s s.2.1 s.2.2
          let pV : Path (⟨a, ha.2⟩ : V) ⟨b, hb.2⟩ :=
            { toFun := fun s => ⟨p s, hpV' s⟩
              continuous_toFun := p.continuous.subtype_mk _
              source' := Subtype.ext p.source
              target' := Subtype.ext p.target }
          let qV : Path (⟨a, ha.2⟩ : V) ⟨b, hb.2⟩ :=
            { toFun := fun s => ⟨q s, (hqUV s).2⟩
              continuous_toFun := q.continuous.subtype_mk _
              source' := Subtype.ext q.source
              target' := Subtype.ext q.target }
          have : SimplyConnectedSpace V := hV
          exact (SimplyConnectedSpace.paths_homotopic pV qV).map
            ⟨Subtype.val, continuous_subtype_val⟩
      | succ m'' =>
        set c : I := t ⟨1, by omega⟩
        by_cases hpc : p c ∈ U ∩ V
        · let p1 := restrictPath p (show (0 : I) ≤ c from c.2.1)
          let p2 := restrictPath p (show c ≤ (1 : I) from c.2.2)
          have hp1_res : ∃ q1 : Path (p 0) (p c), (∀ s, q1 s ∈ U ∩ V) ∧ Path.Homotopic p1 q1 := by
            apply ih 1 (by omega) p1 (by rw [p.source]; exact ha) hpc
            refine ⟨![0, 1], ?_, rfl, rfl, ?_⟩
            · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
            · intro k
              have hk : k = 0 := Fin.eq_zero k
              subst hk
              have h0 := hcov ⟨0, by omega⟩
              have hmap : ∀ s : I, t (⟨0, by omega⟩ : Fin (m'' + 2)).castSucc ≤
                    ⟨(1 - (s : ℝ)) * (0 : ℝ) + (s : ℝ) * (c : ℝ), by
                      have := s.2.1; have := s.2.2; have := c.2.1; have := c.2.2; constructor <;> nlinarith⟩ ∧
                  (⟨(1 - (s : ℝ)) * (0 : ℝ) + (s : ℝ) * (c : ℝ), by
                      have := s.2.1; have := s.2.2; have := c.2.1; have := c.2.2; constructor <;> nlinarith⟩ : I) ≤ c := by
                intro s
                have htz : t (⟨0, by omega⟩ : Fin (m'' + 2)).castSucc = 0 := ht0
                rw [htz]
                change (0 : ℝ) ≤ _ ∧ _ ≤ (c : ℝ)
                have := s.2.1; have := s.2.2; have := c.2.1; have := c.2.2
                constructor <;> nlinarith
              rcases h0 with hU0 | hV0
              · left; intro s _ _
                exact hU0 _ (hmap s).1 (hmap s).2
              · right; intro s _ _
                exact hV0 _ (hmap s).1 (hmap s).2
          have hp2_res : ∃ q2 : Path (p c) (p 1), (∀ s, q2 s ∈ U ∩ V) ∧ Path.Homotopic p2 q2 := by
            by_cases hc1 : c = 1
            · have hc1' : p 1 = p c := by rw [hc1]
              refine ⟨(Path.refl (p c)).cast rfl hc1', fun _ => hpc, ?_⟩
              have hp2c : p2 = (Path.refl (p c)).cast rfl hc1' := by
                ext s; simp only [p2, restrictPath, Path.cast_coe, Path.coe_mk_mk, Path.refl_apply, hc1]
                congr 1; apply Subtype.ext; change (1 - (s : ℝ)) * 1 + (s : ℝ) * 1 = 1; ring
              rw [hp2c]
            · have hc_lt : (c : ℝ) < 1 := lt_of_le_of_ne c.2.2 (fun h => hc1 (Subtype.ext h))
              have hden : 0 < 1 - (c : ℝ) := by linarith
              let t2 : Fin (m'' + 2) → I := fun i =>
                ⟨((t i.succ : ℝ) - (c : ℝ)) / (1 - (c : ℝ)), by
                  have hge : (c : ℝ) ≤ (t i.succ : ℝ) := hmono (Fin.mk_le_mk.mpr (by omega))
                  have hle : (t i.succ : ℝ) ≤ 1 := (t i.succ).2.2
                  constructor
                  · exact div_nonneg (by linarith) hden.le
                  · rw [div_le_one hden]; linarith⟩
              apply ih (m'' + 1) (by omega) p2 hpc (by rw [p.target]; exact hb)
              refine ⟨t2, ?_, ?_, ?_, ?_⟩
              · intro i j hij
                change ((t i.succ : ℝ) - (c : ℝ)) / (1 - (c : ℝ)) ≤
                  ((t j.succ : ℝ) - (c : ℝ)) / (1 - (c : ℝ))
                have h1 : (t i.succ : ℝ) ≤ (t j.succ : ℝ) := hmono (Fin.succ_le_succ_iff.mpr hij)
                exact div_le_div_of_nonneg_right (by linarith) hden.le
              · apply Subtype.ext; simp [t2, c]
              · apply Subtype.ext
                change ((t (Fin.last (m'' + 2)) : ℝ) - (c : ℝ)) / (1 - (c : ℝ)) = 1
                rw [htm]; exact div_self hden.ne'
              · intro k
                have hk := hcov k.succ
                have haff : ∀ s : I, t2 k.castSucc ≤ s → s ≤ t2 k.succ →
                    t k.succ.castSucc ≤ ⟨(1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * 1, by
                      have := s.2.1; have := s.2.2; have := c.2.1; have := c.2.2; constructor <;> nlinarith⟩ ∧
                    (⟨(1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * 1, by
                      have := s.2.1; have := s.2.2; have := c.2.1; have := c.2.2; constructor <;> nlinarith⟩ : I) ≤
                      t k.succ.succ := by
                  intro s hs1 hs2
                  change ((t k.castSucc.succ : ℝ) - (c : ℝ)) / (1 - (c : ℝ)) ≤ (s : ℝ) at hs1
                  change (s : ℝ) ≤ ((t k.succ.succ : ℝ) - (c : ℝ)) / (1 - (c : ℝ)) at hs2
                  rw [div_le_iff₀ hden] at hs1
                  rw [le_div_iff₀ hden] at hs2
                  have hcc : k.castSucc.succ = k.succ.castSucc := rfl
                  rw [hcc] at hs1
                  change (t k.succ.castSucc : ℝ) ≤ _ ∧ _ ≤ (t k.succ.succ : ℝ)
                  constructor <;> nlinarith
                rcases hk with hUk | hVk
                · left; intro s hs1 hs2
                  exact hUk _ (haff s hs1 hs2).1 (haff s hs1 hs2).2
                · right; intro s hs1 hs2
                  exact hVk _ (haff s hs1 hs2).1 (haff s hs1 hs2).2
          obtain ⟨q1, hq1UV, hq1⟩ := hp1_res
          obtain ⟨q2, hq2UV, hq2⟩ := hp2_res
          refine ⟨(q1.trans q2).cast p.source.symm p.target.symm, ?_, ?_⟩
          · intro s
            change (q1.trans q2) s ∈ U ∩ V
            rw [Path.trans_apply]
            split_ifs
            · exact hq1UV _
            · exact hq2UV _
          · have hsp := path_homotopic_split p c
            have htr : Path.Homotopic (p1.trans p2) (q1.trans q2) := hq1.hcomp hq2
            have h1 : Path.Homotopic (p.cast p.source p.target) (q1.trans q2) :=
              hsp.trans htr
            have hcast_id : (p.cast p.source p.target).cast p.source.symm p.target.symm = p := by
              ext s; rfl
            have h2 := h1.pathCast p.source.symm p.target.symm
            rwa [hcast_id] at h2
        · let t' : Fin (m'' + 2) → I := fun i =>
            if i.val = 0 then 0 else t ⟨i.val + 1, by omega⟩
          apply ih (m'' + 1) (by omega) p ha hb
          refine ⟨t', ?_, ?_, ?_, ?_⟩
          · intro i j hij
            dsimp only [t']
            split_ifs with hi hj hj
            · exact le_rfl
            · exact (t _).2.1
            · omega
            · exact hmono (Fin.mk_le_mk.mpr (Nat.add_le_add_right hij 1))
          · simp [t']
          · have hne : (Fin.last (m'' + 1)).val ≠ 0 := by simp
            simp only [t', hne, ↓reduceIte]
            exact htm
          · intro k
            by_cases hk0 : k.val = 0
            · have hk_eq : k = 0 := Fin.ext hk0
              subst hk_eq
              have h0 := hcov ⟨0, by omega⟩
              have h1 := hcov ⟨1, by omega⟩
              have ht'0 : t' (0 : Fin (m'' + 1)).castSucc = 0 := by simp [t']
              have ht'1 : t' (0 : Fin (m'' + 1)).succ = t ⟨2, by omega⟩ := by simp [t']
              rw [ht'0, ht'1]
              have h01 : (⟨0, by omega⟩ : Fin (m'' + 3)) ≤ ⟨1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
              have h12 : (⟨1, by omega⟩ : Fin (m'' + 3)) ≤ ⟨2, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
              by_cases hpcU : p c ∈ U
              · have hpcV : p c ∉ V := fun hV' => hpc ⟨hpcU, hV'⟩
                have h0U : ∀ s : I, t ⟨0, by omega⟩ ≤ s → s ≤ c → p s ∈ U := by
                  rcases h0 with h | h
                  · exact h
                  · exact absurd (h c (hmono h01) le_rfl) hpcV
                have h1U : ∀ s : I, c ≤ s → s ≤ t ⟨2, by omega⟩ → p s ∈ U := by
                  rcases h1 with h | h
                  · exact h
                  · exact absurd (h c le_rfl (hmono h12)) hpcV
                left; intro s hs0 hs2
                by_cases hsc : s ≤ c
                · exact h0U s (ht0.symm ▸ hs0) hsc
                · exact h1U s (le_of_not_ge hsc) hs2
              · have h0V : ∀ s : I, t ⟨0, by omega⟩ ≤ s → s ≤ c → p s ∈ V := by
                  rcases h0 with h | h
                  · exact absurd (h c (hmono h01) le_rfl) hpcU
                  · exact h
                have h1V : ∀ s : I, c ≤ s → s ≤ t ⟨2, by omega⟩ → p s ∈ V := by
                  rcases h1 with h | h
                  · exact absurd (h c le_rfl (hmono h12)) hpcU
                  · exact h
                right; intro s hs0 hs2
                by_cases hsc : s ≤ c
                · exact h0V s (ht0.symm ▸ hs0) hsc
                · exact h1V s (le_of_not_ge hsc) hs2
            · have hk_ne1 : k.castSucc.val ≠ 0 := by simpa using hk0
              have hk_ne2 : k.succ.val ≠ 0 := by simp
              have ht'l : t' k.castSucc = t ⟨k.val + 1, by omega⟩ := by
                simp only [t', hk_ne1, ↓reduceIte]; rfl
              have ht'r : t' k.succ = t ⟨k.val + 2, by omega⟩ := by
                simp only [t', hk_ne2, ↓reduceIte]; rfl
              rw [ht'l, ht'r]
              exact hcov ⟨k.val + 1, by omega⟩

/-- Two-open-cover simple connectivity: if `X = U ∪ V` with `U, V` open and simply connected
and `U ∩ V` path-connected, then `X` is simply connected. -/
theorem simplyConnectedSpace_of_two_open_cover {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hUo : IsOpen U) (hVo : IsOpen V) (hUV_cov : U ∪ V = Set.univ)
    (hU : IsSimplyConnected U) (hV : IsSimplyConnected V) (hUV : IsPathConnected (U ∩ V)) :
    SimplyConnectedSpace X := by
  obtain ⟨x₀, hx₀⟩ := hUV.nonempty
  have hpc : PathConnectedSpace X := by
    rw [pathConnectedSpace_iff_univ, ← hUV_cov]
    exact hU.isPathConnected.union hV.isPathConnected ⟨x₀, hx₀⟩
  have hnull_x0 : ∀ γ : Path x₀ x₀, Path.Homotopic γ (Path.refl x₀) := by
    intro γ
    have hcov_I : (⋃ b : Bool, if b then γ ⁻¹' U else γ ⁻¹' V) = Set.univ := by
      ext t; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have ht : γ t ∈ U ∪ V := hUV_cov ▸ Set.mem_univ _
      rcases ht with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    have hopen_I : ∀ b : Bool, IsOpen (if b then γ ⁻¹' U else γ ⁻¹' V) := fun b => by
      cases b
      · simpa using hVo.preimage γ.continuous
      · simpa using hUo.preimage γ.continuous
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_I
      (by simp [hcov_I])
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.le_zero.mp h0
      rw [hN0] at hN; simp at hN; linarith [div_pos one_pos hδ]
    let t : Fin (N + 1) → I := fun i =>
      ⟨(i.val : ℝ) / (N : ℝ), by
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
        exact ⟨div_nonneg (Nat.cast_nonneg _) hNp.le,
          (div_le_one hNp).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩⟩
    have hq : ∃ q : Path x₀ x₀, (∀ s, q s ∈ U ∩ V) ∧ Path.Homotopic γ q := by
      apply path_in_open_homotopic_to_inter hU hV hUV N γ hx₀ hx₀
      refine ⟨t, ?_, ?_, ?_, ?_⟩
      · intro i j hij
        change (i.val : ℝ) / (N : ℝ) ≤ (j.val : ℝ) / (N : ℝ)
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)
      · apply Subtype.ext; simp [t]
      · apply Subtype.ext
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
        simp [t, div_self hNne]
      · intro k
        obtain ⟨b, hb⟩ := hleb (t k.castSucc) (Set.mem_univ _)
        have hball : ∀ s : I, t k.castSucc ≤ s → s ≤ t k.succ → s ∈ Metric.ball (t k.castSucc) δ := by
          intro s hs1 hs2
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
          have h1 : (t k.castSucc : ℝ) ≤ (s : ℝ) := hs1
          have h2 : (s : ℝ) ≤ (t k.succ : ℝ) := hs2
          rw [abs_of_nonneg (by linarith)]
          have hstep : (t k.succ : ℝ) - (t k.castSucc : ℝ) = 1 / (N : ℝ) := by
            simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
            ring
          have hinv : 1 / (N : ℝ) < δ := by
            rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
            have := (div_lt_iff₀ hδ).mp hN
            linarith
          linarith
        cases b
        · right; intro s hs1 hs2; exact hb (hball s hs1 hs2)
        · left; intro s hs1 hs2; exact hb (hball s hs1 hs2)
    obtain ⟨q, hqUV, hγq⟩ := hq
    let qU : Path (⟨x₀, hx₀.1⟩ : U) ⟨x₀, hx₀.1⟩ :=
      { toFun := fun s => ⟨q s, (hqUV s).1⟩
        continuous_toFun := q.continuous.subtype_mk _
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }
    have : SimplyConnectedSpace U := hU
    have hq_refl : Path.Homotopic q (Path.refl x₀) :=
      (SimplyConnectedSpace.paths_homotopic qU (Path.refl _)).map
        ⟨Subtype.val, continuous_subtype_val⟩
    exact hγq.trans hq_refl
  rw [simply_connected_iff_loops_nullhomotopic]
  refine ⟨hpc, fun x γ => ?_⟩
  obtain ⟨η⟩ := PathConnectedSpace.joined x₀ x
  have hconj := hnull_x0 ((η.trans γ).trans η.symm)
  apply Path.Homotopic.Quotient.eq.mp
  have hq : (Path.Homotopic.Quotient.mk η).trans
      ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk η).symm) =
      Path.Homotopic.Quotient.refl x₀ := by
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_refl]
    exact Path.Homotopic.Quotient.eq.mpr hconj
  calc Path.Homotopic.Quotient.mk γ
      = (Path.Homotopic.Quotient.mk η).symm.trans
          (((Path.Homotopic.Quotient.mk η).trans
            ((Path.Homotopic.Quotient.mk γ).trans (Path.Homotopic.Quotient.mk η).symm)).trans
            (Path.Homotopic.Quotient.mk η)) := by
          simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.trans_refl]
          rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans]
    _ = (Path.Homotopic.Quotient.mk η).symm.trans
          ((Path.Homotopic.Quotient.refl x₀).trans (Path.Homotopic.Quotient.mk η)) := by rw [hq]
    _ = Path.Homotopic.Quotient.mk (Path.refl x) := by
          rw [Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.mk_refl]

/-! ### Proof of `SimplyConnectedSpace Sphere3` via explicit stereographic charts -/

lemma sphere3_norm_sq (x : Sphere3) : ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 = 1 := by
  have h1 : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  have h2 : ‖x.val‖ ^ 2 = ∑ i : Fin 2, ‖x.val i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [h1, one_pow, Fin.sum_univ_two] at h2
  exact h2.symm

abbrev northPole : Sphere3 := lensNorthPole

def southPole : Sphere3 :=
  ⟨WithLp.toLp 2 ![-1, 0], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

lemma sphere3_re_lt_one_of_ne_north {x : Sphere3} (hx : x ≠ northPole) :
    (x.val 0).re < 1 := by
  have hsq := sphere3_norm_sq x
  have h0sq : (x.val 0).re ^ 2 + (x.val 0).im ^ 2 = ‖x.val 0‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hle : (x.val 0).re ≤ 1 := by nlinarith [sq_nonneg (x.val 0).im, sq_nonneg ‖x.val 1‖]
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply hx; apply Subtype.ext; ext i; fin_cases i
  · have him : (x.val 0).im = 0 := by nlinarith [sq_nonneg ‖x.val 1‖]
    apply Complex.ext
    · simpa [northPole, lensNorthPole, lensNorthPole] using heq
    · simpa [northPole, lensNorthPole, lensNorthPole] using him
  · have hw : ‖x.val 1‖ = 0 := by nlinarith [sq_nonneg (x.val 0).im]
    simpa [northPole, lensNorthPole, lensNorthPole] using norm_eq_zero.mp hw

def sphere3ComplNorth : Set Sphere3 := {x | x ≠ northPole}

def stereoNorth : sphere3ComplNorth ≃ₜ ℝ × ℂ where
  toFun x :=
    ((x.1.val 0).im / (1 - (x.1.val 0).re),
     (x.1.val 1) / ((1 - (x.1.val 0).re : ℝ) : ℂ))
  invFun p :=
    let D : ℝ := 1 + p.1 ^ 2 + ‖p.2‖ ^ 2
    ⟨⟨WithLp.toLp 2 ![(((D - 2) / D : ℝ) : ℂ) + Complex.I * ((2 * p.1 / D : ℝ) : ℂ),
        ((2 / D : ℝ) : ℂ) * p.2], by
      have hD : 0 < D := by dsimp [D]; positivity
      simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [Real.sqrt_eq_one]
      have h1 : ‖(((D - 2) / D : ℝ) : ℂ) + Complex.I * ((2 * p.1 / D : ℝ) : ℂ)‖ ^ 2 =
          ((D - 2) / D) ^ 2 + (2 * p.1 / D) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring
      have h2 : ‖((2 / D : ℝ) : ℂ) * p.2‖ ^ 2 = (2 / D) ^ 2 * ‖p.2‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
      rw [h1, h2]
      have hDne : D ≠ 0 := hD.ne'
      field_simp [hDne]
      dsimp [D]; ring⟩, by
      intro hEq
      have h0 := congrArg (fun y : Sphere3 => (y.val 0).re) hEq
      simp only [northPole, lensNorthPole, WithLp.ofLp_toLp, Matrix.cons_val_zero, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.one_re] at h0
      have hD : 0 < 1 + p.1 ^ 2 + ‖p.2‖ ^ 2 := by positivity
      have hDne : (1 + p.1 ^ 2 + ‖p.2‖ ^ 2 : ℝ) ≠ 0 := hD.ne'
      rw [div_eq_iff hDne] at h0
      linarith⟩
  left_inv x := by
    apply Subtype.ext; apply Subtype.ext
    have hr_pos : 0 < 1 - (x.1.val 0).re := by linarith [sphere3_re_lt_one_of_ne_north x.2]
    set r : ℝ := 1 - (x.1.val 0).re
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hsq := sphere3_norm_sq x.1
    have h0sq : (x.1.val 0).re ^ 2 + (x.1.val 0).im ^ 2 = ‖x.1.val 0‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hD_eq : 1 + ((x.1.val 0).im / r) ^ 2 + ‖x.1.val 1 / (r : ℂ)‖ ^ 2 = 2 / r := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_pow, div_pow]
      field_simp [hr_ne]
      have : r = 1 - (x.1.val 0).re := rfl
      nlinarith
    ext i; fin_cases i
    · change ((((1 + ((x.1.val 0).im / r) ^ 2 + ‖x.1.val 1 / (r : ℂ)‖ ^ 2) - 2) /
        (1 + ((x.1.val 0).im / r) ^ 2 + ‖x.1.val 1 / (r : ℂ)‖ ^ 2) : ℝ) : ℂ) +
        Complex.I * ((2 * ((x.1.val 0).im / r) /
          (1 + ((x.1.val 0).im / r) ^ 2 + ‖x.1.val 1 / (r : ℂ)‖ ^ 2) : ℝ) : ℂ) = x.1.val 0
      rw [hD_eq]
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
        field_simp [hr_ne]
        dsimp [r]; ring
      · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
        field_simp [hr_ne]
    · change ((2 / (1 + ((x.1.val 0).im / r) ^ 2 + ‖x.1.val 1 / (r : ℂ)‖ ^ 2) : ℝ) : ℂ) *
        (x.1.val 1 / (r : ℂ)) = x.1.val 1
      rw [hD_eq]
      have h2D : (2 : ℝ) / (2 / r) = r := by field_simp [hr_ne]
      rw [h2D]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
      exact mul_div_cancel₀ _ hrC
  right_inv p := by
    set D : ℝ := 1 + p.1 ^ 2 + ‖p.2‖ ^ 2
    have hD : 0 < D := by dsimp [D]; positivity
    have hDne : D ≠ 0 := hD.ne'
    have h1m : 1 - (D - 2) / D = 2 / D := by field_simp [hDne]; ring
    ext
    · dsimp only [D]
      simp only [Matrix.cons_val_zero, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re, one_mul, zero_add,
        Complex.add_re, Complex.mul_re, mul_zero, sub_zero, add_zero]
      change (2 * p.1 / D) / (1 - (D - 2) / D) = p.1
      rw [h1m]; field_simp [hDne]
    · dsimp only [D]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero]
      change (((2 / D : ℝ) : ℂ) * p.2) / ((1 - (D - 2) / D : ℝ) : ℂ) = p.2
      rw [h1m]
      have h2Dne : ((2 / D : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      exact mul_div_cancel_left₀ p.2 h2Dne
  continuous_toFun := by
    have h0 : Continuous (fun x : sphere3ComplNorth => x.1.val 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have h1 : Continuous (fun x : sphere3ComplNorth => x.1.val 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hden_ne : ∀ x : sphere3ComplNorth, 1 - (x.1.val 0).re ≠ 0 :=
      fun x => by linarith [sphere3_re_lt_one_of_ne_north x.2]
    refine Continuous.prodMk ?_ ?_
    · exact (Complex.continuous_im.comp h0).div (continuous_const.sub (Complex.continuous_re.comp h0)) hden_ne
    · exact h1.div (Complex.continuous_ofReal.comp (continuous_const.sub (Complex.continuous_re.comp h0)))
        (fun x => Complex.ofReal_ne_zero.mpr (hden_ne x))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hD : Continuous (fun p : ℝ × ℂ => 1 + p.1 ^ 2 + ‖p.2‖ ^ 2) := by fun_prop
    have hDne : ∀ p : ℝ × ℂ, 1 + p.1 ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := fun p => by positivity
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · change Continuous (fun p : ℝ × ℂ =>
        ((((1 + p.1 ^ 2 + ‖p.2‖ ^ 2) - 2) / (1 + p.1 ^ 2 + ‖p.2‖ ^ 2) : ℝ) : ℂ) +
        Complex.I * ((2 * p.1 / (1 + p.1 ^ 2 + ‖p.2‖ ^ 2) : ℝ) : ℂ))
      exact (Complex.continuous_ofReal.comp ((hD.sub continuous_const).div hD hDne)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_fst).div hD hDne)))
    · change Continuous (fun p : ℝ × ℂ =>
        ((2 / (1 + p.1 ^ 2 + ‖p.2‖ ^ 2) : ℝ) : ℂ) * p.2)
      exact (Complex.continuous_ofReal.comp (continuous_const.div hD hDne)).mul continuous_snd

lemma isPathConnected_compl_zero_R_prod_C :
    IsPathConnected ({(0 : ℝ × ℂ)}ᶜ : Set (ℝ × ℂ)) := by
  let base : ℝ × ℂ := (1, 0)
  have hbase : base ∈ ({(0 : ℝ × ℂ)}ᶜ : Set (ℝ × ℂ)) := by simp [base]
  refine ⟨base, hbase, ?_⟩
  intro p hp
  have hp_ne : p ≠ (0, 0) := hp
  have hseg : ∀ a b : ℝ × ℂ, (∀ s : I, ((1 - (s : ℝ)) * a.1 + (s : ℝ) * b.1,
      ((1 - (s : ℝ) : ℝ) : ℂ) * a.2 + ((s : ℝ) : ℂ) * b.2) ≠ (0, 0)) →
      JoinedIn ({(0 : ℝ × ℂ)}ᶜ : Set (ℝ × ℂ)) a b := by
    intro a b hne
    refine ⟨{
      toFun := fun s => ((1 - (s : ℝ)) * a.1 + (s : ℝ) * b.1,
        ((1 - (s : ℝ) : ℝ) : ℂ) * a.2 + ((s : ℝ) : ℂ) * b.2)
      continuous_toFun := by fun_prop
      source' := by ext <;> simp
      target' := by ext <;> simp }, fun s => hne s⟩
  by_cases hw : p.2 ≠ 0
  · refine (hseg p base ?_).symm
    intro s heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only [base, mul_zero, add_zero, mul_one] at h1 h2
    by_cases hs : (s : ℝ) = 1
    · rw [hs] at h1; norm_num at h1
    · have h1ms : ((1 - (s : ℝ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hs))
      exact hw ((mul_eq_zero.mp h2).resolve_left h1ms)
  · push Not at hw
    have ht : p.1 ≠ 0 := fun h => hp_ne (Prod.ext h hw)
    by_cases hpos : 0 < p.1
    · refine (hseg p base ?_).symm
      intro s heq
      have h1 := congrArg Prod.fst heq
      simp only [base, mul_one] at h1
      have hs0 := s.2.1; have hs1 := s.2.2
      by_cases hs : (s : ℝ) = 0
      · rw [hs] at h1; linarith
      · have hs_pos : 0 < (s : ℝ) := lt_of_le_of_ne hs0 (Ne.symm hs)
        have hterm : 0 ≤ (1 - (s : ℝ)) * p.1 := mul_nonneg (by linarith) hpos.le
        linarith
    · let mid : ℝ × ℂ := (0, 1)
      have h1 : JoinedIn ({(0 : ℝ × ℂ)}ᶜ : Set (ℝ × ℂ)) base mid := by
        refine hseg base mid ?_
        intro s heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only [base, mid, mul_one, mul_zero, add_zero, zero_add] at h1 h2
        have hs0 : (s : ℝ) = 0 := Complex.ofReal_eq_zero.mp h2
        rw [hs0] at h1; norm_num at h1
      have h2 : JoinedIn ({(0 : ℝ × ℂ)}ᶜ : Set (ℝ × ℂ)) mid p := by
        refine hseg mid p ?_
        intro s heq
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only [mid, hw, mul_zero, zero_add, mul_one, add_zero] at h1 h2
        have hs1 : (s : ℝ) = 1 := by linarith [Complex.ofReal_eq_zero.mp h2]
        rw [hs1, one_mul] at h1
        exact ht h1
      exact h1.trans h2

instance simplyConnectedSpace_sphere3 : SimplyConnectedSpace Sphere3 := by
  let U : Set Sphere3 := sphere3ComplNorth
  let V : Set Sphere3 := {x | x ≠ southPole}
  have hUo : IsOpen U := isClosed_singleton.isOpen_compl
  have hVo : IsOpen V := isClosed_singleton.isOpen_compl
  have hNS : northPole ≠ southPole := by
    intro h
    have := congrArg (fun y : Sphere3 => (y.val 0).re) h
    simp only [northPole, lensNorthPole, southPole, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Complex.one_re, Complex.neg_re] at this
    norm_num at this
  have hUV_cov : U ∪ V = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, U, V, sphere3ComplNorth]
    by_cases hx : x = northPole
    · right; rw [hx]; exact hNS
    · left; exact hx
  have hRC_sc : SimplyConnectedSpace (ℝ × ℂ) := by
    rw [simply_connected_iff_paths_homotopic']
    refine ⟨⟨⟨(0, 0)⟩, fun a b => ⟨{
      toFun := fun t => ((1 - (t : ℝ)) • a + (t : ℝ) • b)
      continuous_toFun := ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp }⟩⟩, fun {a b} p₁ p₂ => ⟨{
      toFun := fun st => (1 - (st.1 : ℝ)) • p₁ st.2 + (st.1 : ℝ) • p₂ st.2
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (p₁.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (p₂.continuous.comp continuous_snd))
      map_zero_left := fun t => by simp
      map_one_left := fun t => by simp
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · change (1 - (s : ℝ)) • p₁ 0 + (s : ℝ) • p₂ 0 = p₁ 0
          rw [p₁.source, p₂.source]; module
        · change (1 - (s : ℝ)) • p₁ 1 + (s : ℝ) • p₂ 1 = p₁ 1
          rw [p₁.target, p₂.target]; module }⟩⟩
  have hU_sc : IsSimplyConnected U := by
    change SimplyConnectedSpace sphere3ComplNorth
    exact stereoNorth.toHomotopyEquiv.simplyConnectedSpace_iff.mpr hRC_sc
  let negHomeo : Sphere3 ≃ₜ Sphere3 :=
    { toFun := fun x => ⟨-x.val, by simp⟩
      invFun := fun x => ⟨-x.val, by simp⟩
      left_inv := fun x => Subtype.ext (neg_neg _)
      right_inv := fun x => Subtype.ext (neg_neg _)
      continuous_toFun := continuous_subtype_val.neg.subtype_mk (fun x => by simp)
      continuous_invFun := continuous_subtype_val.neg.subtype_mk (fun x => by simp) }
  have hneg_im : negHomeo '' U = V := by
    ext y; simp only [Set.mem_image, U, V, sphere3ComplNorth, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩ hy
      apply hx; apply Subtype.ext
      have h1 : -x.val = southPole.val := congrArg Subtype.val hy
      have h2 : x.val = -southPole.val := by rw [← neg_neg x.val, h1]
      rw [h2]; ext i; fin_cases i <;> simp [southPole, northPole, lensNorthPole]
    · intro hy
      refine ⟨negHomeo y, ?_, by apply Subtype.ext; exact neg_neg _⟩
      intro hx; apply hy; apply Subtype.ext
      have h1 : -y.val = northPole.val := congrArg Subtype.val hx
      have h2 : y.val = -northPole.val := by rw [← neg_neg y.val, h1]
      rw [h2]; ext i; fin_cases i <;> simp [southPole, northPole, lensNorthPole]
  have hV_sc : IsSimplyConnected V := by
    rw [← hneg_im]
    exact (negHomeo.isSimplyConnected_image).mpr hU_sc
  have hUV_pc : IsPathConnected (U ∩ V) := by
    have hIm : (Subtype.val ∘ stereoNorth.symm) '' ({(0 : ℝ × ℂ)}ᶜ : Set (ℝ × ℂ)) = U ∩ V := by
      ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
        Function.comp_apply, Set.mem_inter_iff, U, V, sphere3ComplNorth, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, hp0, rfl⟩
        refine ⟨(stereoNorth.symm p).2, ?_⟩
        intro hS; apply hp0
        have hSS : stereoNorth.symm p = ⟨southPole, hNS.symm⟩ := Subtype.ext hS
        have hp_eq : p = (0, 0) := by
          rw [← stereoNorth.apply_symm_apply p, hSS]
          ext <;> simp [stereoNorth, southPole]
        exact hp_eq
      · rintro ⟨hxN, hxS⟩
        refine ⟨stereoNorth ⟨x, hxN⟩, ?_, congrArg Subtype.val (stereoNorth.symm_apply_apply ⟨x, hxN⟩)⟩
        intro hp0
        have h1 : (stereoNorth ⟨x, hxN⟩).1 = 0 := congrArg Prod.fst hp0
        have h2 : (stereoNorth ⟨x, hxN⟩).2 = 0 := congrArg Prod.snd hp0
        have hr_ne : 1 - (x.val 0).re ≠ 0 := by linarith [sphere3_re_lt_one_of_ne_north hxN]
        have him : (x.val 0).im = 0 := (div_eq_zero_iff.mp h1).resolve_right hr_ne
        have hw : x.val 1 = 0 :=
          (div_eq_zero_iff.mp h2).resolve_right (Complex.ofReal_ne_zero.mpr hr_ne)
        have hsq := sphere3_norm_sq x
        rw [hw, norm_zero, zero_pow two_ne_zero, add_zero, Complex.sq_norm, Complex.normSq_apply,
          him, mul_zero, add_zero] at hsq
        have hre_neg : (x.val 0).re = -1 := by
          have hlt := sphere3_re_lt_one_of_ne_north hxN
          nlinarith
        apply hxS; apply Subtype.ext; ext i; fin_cases i
        · apply Complex.ext
          · simpa [southPole] using hre_neg
          · simpa [southPole] using him
        · simpa [southPole] using hw
    rw [← hIm]
    exact isPathConnected_compl_zero_R_prod_C.image'
      (continuous_subtype_val.comp stereoNorth.symm.continuous).continuousOn
  exact simplyConnectedSpace_of_two_open_cover hUo hVo hUV_cov hU_sc hV_sc hUV_pc

end SimplyConnected

/-! ## Part 3: General lens spaces `LensSpace n q`, covering map, `lensMarking`, and nullity -/

section LensSpace

abbrev zetaNat (n : ℕ) (k : ℕ) : ℂ := Frontier.Neon07LensCobordism.zeta n (k : ℤ)

lemma zeta_zero (n : ℕ) : zetaNat n 0 = 1 := by simp [zetaNat, Frontier.Neon07LensCobordism.zeta]

lemma zeta_add (n a b : ℕ) : zetaNat n (a + b) = zetaNat n a * zetaNat n b := by
  simp only [zetaNat, Frontier.Neon07LensCobordism.zeta, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma zeta_mod (n k : ℕ) [NeZero n] : zetaNat n (k % n) = zetaNat n k := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : k = k % n + n * (k / n) := (Nat.mod_add_div k n).symm
  conv_rhs => rw [hdiv]
  rw [zeta_add]
  have hmul : zetaNat n (n * (k / n)) = 1 := by
    simp only [zetaNat, Frontier.Neon07LensCobordism.zeta]
    have : 2 * ↑Real.pi * Complex.I * (((n * (k / n) : ℕ) : ℤ) : ℂ) / (n : ℂ) =
        ((k / n : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [Int.cast_natCast, Nat.cast_mul]; field_simp [hne]
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hmul, mul_one]

lemma norm_zeta (n k : ℕ) : ‖zetaNat n k‖ = 1 := by
  simp only [zetaNat, Frontier.Neon07LensCobordism.zeta]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℕ) : ℤ) : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma zeta_eq_one_iff (n k : ℕ) [NeZero n] : zetaNat n k = 1 ↔ n ∣ k := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [zetaNat, Frontier.Neon07LensCobordism.zeta, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have h1 : (k : ℂ) / (n : ℂ) = (m : ℂ) := by
      have : (2 * ↑Real.pi * Complex.I) * ((k : ℂ) / (n : ℂ)) =
          (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by
        calc (2 * ↑Real.pi * Complex.I) * ((k : ℂ) / (n : ℂ))
            = 2 * ↑Real.pi * Complex.I * (k : ℂ) / (n : ℂ) := by ring
          _ = (m : ℂ) * (2 * ↑Real.pi * Complex.I) := hm
          _ = (2 * ↑Real.pi * Complex.I) * (m : ℂ) := by ring
      exact mul_left_cancel₀ hpi this
    have h2 : (k : ℂ) = (m : ℂ) * (n : ℂ) := (div_eq_iff hne).mp h1
    have h3 : (k : ℤ) = m * (n : ℤ) := by exact_mod_cast h2
    have hm0 : 0 ≤ m := by
      by_contra hm_neg; push Not at hm_neg
      have hnp : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
      nlinarith
    lift m to ℕ using hm0
    exact ⟨m, by exact_mod_cast (by linarith : (k : ℤ) = (n : ℤ) * m)⟩
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ℤ), ?_⟩
    push_cast; field_simp [hne]

lemma pow_eq_one_iff_exists_zeta (n : ℕ) [NeZero n] (u : ℂ) :
    u ^ n = 1 ↔ ∃ a : ZMod n, u = zetaNat n a.val := by
  constructor
  · intro hu
    have hprim : IsPrimitiveRoot (zetaNat n 1) n := by
      simpa [zeta] using Complex.isPrimitiveRoot_exp n (NeZero.ne n)
    obtain ⟨k, _, hk⟩ := hprim.eq_pow_of_pow_eq_one hu
    refine ⟨(k : ZMod n), ?_⟩
    rw [ZMod.val_natCast, zeta_mod, ← hk]
    simp only [zetaNat, Frontier.Neon07LensCobordism.zeta, Int.cast_natCast, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  · rintro ⟨a, rfl⟩
    simp only [zetaNat, Frontier.Neon07LensCobordism.zeta, Int.cast_natCast, ← Complex.exp_nat_mul]
    have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (n : ℂ)) =
        (a.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      field_simp [hne]
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]


@[instance_reducible]
def lensAddAction (n q : ℕ) [NeZero n] : AddAction (ZMod n) Sphere3 where
  vadd := lensVAdd n q
  zero_vadd x := by
    apply Subtype.ext; ext i; fin_cases i
    · change zetaNat n (0 : ZMod n).val * x.val 0 = x.val 0
      simp [zeta_zero]
    · change zetaNat n (q * (0 : ZMod n).val) * x.val 1 = x.val 1
      simp [zeta_zero]
  add_vadd a b x := by
    apply Subtype.ext; ext i; fin_cases i
    · change zetaNat n (a + b).val * x.val 0 = zetaNat n a.val * (zetaNat n b.val * x.val 0)
      rw [ZMod.val_add, zeta_mod, zeta_add, mul_assoc]
    · change zetaNat n (q * (a + b).val) * x.val 1 = zetaNat n (q * a.val) * (zetaNat n (q * b.val) * x.val 1)
      have hmod : q * (a + b).val % n = (q * a.val + q * b.val) % n := by
        rw [ZMod.val_add, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
      rw [← zeta_mod n (q * (a + b).val), hmod, zeta_mod, zeta_add, mul_assoc]


lemma lensRelQ_one_eq_lensRel (n : ℕ) [NeZero n] : lensRelQ n 1 = lensRel n := by
  funext x y
  apply propext
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨zetaNat n a.val, (pow_eq_one_iff_exists_zeta n _).mpr ⟨a, rfl⟩, ?_⟩
    ext i; fin_cases i <;> simp [lensVAdd, zetaNat]
  · rintro ⟨u, hu, hy⟩
    obtain ⟨a, rfl⟩ := (pow_eq_one_iff_exists_zeta n u).mp hu
    refine ⟨a, Subtype.ext ?_⟩
    rw [hy]; ext i; fin_cases i <;> simp [lensVAdd, zetaNat]

/-- `LensSpace n 1` is canonically homeomorphic to `Review07LensCobordism.Lens n`. -/
def lensSpaceOneHomeomorph (n : ℕ) [NeZero n] : LensSpace n 1 ≃ₜ Lens n :=
  { toFun := Quot.lift (Quot.mk (lensRel n)) (fun x y h =>
      Quot.sound (by rwa [← lensRelQ_one_eq_lensRel n]))
    invFun := Quot.lift (Quot.mk (lensRelQ n 1)) (fun x y h =>
      Quot.sound (by rwa [lensRelQ_one_eq_lensRel n]))
    left_inv := fun x => Quot.inductionOn x (fun _ => rfl)
    right_inv := fun x => Quot.inductionOn x (fun _ => rfl)
    continuous_toFun := continuous_quot_lift _ continuous_quot_mk
    continuous_invFun := continuous_quot_lift _ continuous_quot_mk }

lemma lensRelQ_equiv (n q : ℕ) [NeZero n] : Equivalence (lensRelQ n q) := by
  let _ := lensAddAction n q
  refine ⟨fun x => ⟨0, (zero_vadd (ZMod n) x).symm⟩, ?_, ?_⟩
  · rintro x y ⟨a, rfl⟩
    exact ⟨-a, by change x = (-a) +ᵥ (a +ᵥ x); rw [neg_vadd_vadd]⟩
  · rintro x y z ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨b + a, by change b +ᵥ (a +ᵥ x) = (b + a) +ᵥ x; rw [add_vadd]⟩

/-- The quotient map `Sphere3 → LensSpace n q` is a `ZMod n` quotient covering map
whenever `Nat.Coprime n q`. -/
theorem isAddQuotientCoveringMap_lensSpace (n q : ℕ) [NeZero n] (hcop : Nat.Coprime n q) :
    letI := lensAddAction n q
    IsAddQuotientCoveringMap (Quot.mk (lensRelQ n q)) (ZMod n) := by
  let _ := lensAddAction n q
  have hcont : ContinuousConstVAdd (ZMod n) Sphere3 :=
    ⟨fun a => by
      apply Continuous.subtype_mk
      refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
      · exact continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)⟩
  have hfree : ∀ (a : ZMod n) (e : Sphere3), a +ᵥ e = e → a = 0 := by
    intro a e h
    have h0 : zetaNat n a.val * e.val 0 = e.val 0 := congrArg (fun y : Sphere3 => y.val 0) h
    have h1 : zetaNat n (q * a.val) * e.val 1 = e.val 1 := congrArg (fun y : Sphere3 => y.val 1) h
    by_cases he0 : e.val 0 ≠ 0
    · have hz : zetaNat n a.val = 1 :=
        mul_right_cancel₀ he0 (h0.trans (one_mul _).symm)
      have hdvd : n ∣ a.val := (zeta_eq_one_iff n a.val).mp hz
      have h0v : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt
      exact (ZMod.val_eq_zero a).mp h0v
    · push Not at he0
      have he1 : e.val 1 ≠ 0 := by
        intro h10
        have hsq := sphere3_norm_sq e
        rw [he0, h10, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
        norm_num at hsq
      have hz : zetaNat n (q * a.val) = 1 :=
        mul_right_cancel₀ he1 (h1.trans (one_mul _).symm)
      have hdvd : n ∣ q * a.val := (zeta_eq_one_iff n (q * a.val)).mp hz
      have hdvd' : n ∣ a.val := hcop.dvd_of_dvd_mul_left hdvd
      have h0v : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd' a.val_lt
      exact (ZMod.val_eq_zero a).mp h0v
  refine
    { surjective := Quot.exists_rep
      eq_coinduced := rfl
      continuous_const_vadd := hcont.continuous_const_vadd
      apply_eq_iff_mem_orbit := fun {e₁ e₂} => by
        rw [Quot.eq]
        constructor
        · intro h
          have hr : lensRelQ n q e₁ e₂ :=
            Relation.EqvGen.rec (fun _ _ h => h) (lensRelQ_equiv n q).refl
              (fun _ _ _ h => (lensRelQ_equiv n q).symm h)
              (fun _ _ _ _ _ h1 h2 => (lensRelQ_equiv n q).trans h1 h2) h
          obtain ⟨a, ha⟩ := hr
          exact ⟨-a, by change (-a) +ᵥ e₂ = e₁; rw [ha]; exact neg_vadd_vadd a e₁⟩
        · rintro ⟨a, rfl⟩
          exact Relation.EqvGen.rel _ _ ⟨-a, (neg_vadd_vadd a e₂).symm⟩
      disjoint := fun e => by
        have hsep : ∀ a : ZMod n, a ≠ 0 →
            ∃ U V : Set Sphere3, IsOpen U ∧ IsOpen V ∧ e ∈ U ∧ a +ᵥ e ∈ V ∧ Disjoint U V := by
          intro a ha
          exact t2_separation (fun h => ha (hfree a e h.symm))
        choose U V hUo hVo heU haV hdisj using hsep
        let W : Set Sphere3 := ⋂ (a : ZMod n) (ha : a ≠ 0), U a ha ∩ ((fun x => a +ᵥ x) ⁻¹' V a ha)
        have hWo : IsOpen W := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun ha =>
          (hUo a ha).inter ((hVo a ha).preimage (continuous_const_vadd a))
        have heW : e ∈ W := Set.mem_iInter.mpr fun a => Set.mem_iInter.mpr fun ha =>
          ⟨heU a ha, haV a ha⟩
        refine ⟨W, hWo.mem_nhds heW, ?_⟩
        intro g ⟨y, ⟨x, hxW, hxy⟩, hgxW⟩
        subst hxy
        by_contra hg0
        have hgxU : g +ᵥ x ∈ U g hg0 := ((Set.mem_iInter.mp (Set.mem_iInter.mp hgxW g) hg0)).1
        have hgxV : g +ᵥ x ∈ V g hg0 := ((Set.mem_iInter.mp (Set.mem_iInter.mp hxW g) hg0)).2
        exact Set.disjoint_left.mp (hdisj g hg0) hgxU hgxV }

abbrev lensBase (n q : ℕ) [NeZero n] : LensSpace n q := lensSpaceBase n q

abbrev lensBase1 (n : ℕ) [NeZero n] : Lens n := lensBasePt n

instance pathConnectedSpace_lensSpace (n q : ℕ) [NeZero n] :
    PathConnectedSpace (LensSpace n q) :=
  Function.Surjective.pathConnectedSpace Quot.exists_rep continuous_quot_mk

instance pathConnectedSpace_lens (n : ℕ) [NeZero n] :
    PathConnectedSpace (Lens n) :=
  (lensSpaceOneHomeomorph n).surjective.pathConnectedSpace (lensSpaceOneHomeomorph n).continuous

/-- Fundamental group isomorphism `π₁(L(n, q)) ≃* Multiplicative (ZMod n)`. -/
def lensSpacePi1Equiv (n q : ℕ) [NeZero n] (hcop : Nat.Coprime n q) :
    FundamentalGroup (LensSpace n q) (lensBase n q) ≃* Multiplicative (ZMod n) :=
  letI := lensAddAction n q
  let hcov := isAddQuotientCoveringMap_lensSpace n q hcop
  (hcov.fundamentalGroupEquiv ⟨northPole, rfl⟩).trans
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := MulOpposite.op_unop
      right_inv := MulOpposite.unop_op
      map_mul' := fun x y => by
        rw [MulOpposite.unop_mul, mul_comm] }

/-- Explicit canonical marking `ZMod n ≃+ H₁ (LensSpace n q)` via Hurewicz. -/
def lensSpaceMarking (n q : ℕ) [NeZero n] (hcop : Nat.Coprime n q) :
    ZMod n ≃+ H₁ (LensSpace n q) :=
  let e1 : Multiplicative (ZMod n) ≃* Group.Abelianization (FundamentalGroup (LensSpace n q) (lensBase n q)) :=
    (Group.Abelianization.equivOfComm (H := Multiplicative (ZMod n))).trans
      (MulEquiv.abelianizationCongr (lensSpacePi1Equiv n q hcop).symm)
  let e2 : Multiplicative (ZMod n) ≃* Multiplicative (H₁ (LensSpace n q)) :=
    e1.trans (hurewiczEquiv (LensSpace n q) (lensBase n q))
  { toFun := fun a => Multiplicative.toAdd (e2 (Multiplicative.ofAdd a))
    invFun := fun y => Multiplicative.toAdd (e2.symm (Multiplicative.ofAdd y))
    left_inv := fun a => by simp
    right_inv := fun y => by simp
    map_add' := fun a b => by
      change Multiplicative.toAdd (e2 (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) = _
      rw [map_mul]; rfl }

/-- Explicit canonical marking `lensMarking n : ZMod n ≃+ H₁ (Lens n)` for `Review07LensCobordism.Lens n`. -/
def lensMarking (n : ℕ) [NeZero n] : ZMod n ≃+ H₁ (Lens n) :=
  let f : C(LensSpace n 1, Lens n) := ⟨lensSpaceOneHomeomorph n, (lensSpaceOneHomeomorph n).continuous⟩
  let f' : C(Lens n, LensSpace n 1) := ⟨(lensSpaceOneHomeomorph n).symm, (lensSpaceOneHomeomorph n).symm.continuous⟩
  let fwd := induced f
  let bwd := induced f'
  (lensSpaceMarking n 1 (Nat.coprime_one_right n)).trans
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => by
        change (((homology ℤ 1).map (TopCat.ofHom f) ≫
          (homology ℤ 1).map (TopCat.ofHom f')).hom) x = x
        rw [← CategoryTheory.Functor.map_comp]
        have hcomp : TopCat.ofHom f ≫ TopCat.ofHom f' = 𝟙 _ := by
          ext y; exact (lensSpaceOneHomeomorph n).left_inv y
        rw [hcomp, CategoryTheory.Functor.map_id]; rfl
      right_inv := fun x => by
        change (((homology ℤ 1).map (TopCat.ofHom f') ≫
          (homology ℤ 1).map (TopCat.ofHom f)).hom) x = x
        rw [← CategoryTheory.Functor.map_comp]
        have hcomp : TopCat.ofHom f' ≫ TopCat.ofHom f = 𝟙 _ := by
          ext y; exact (lensSpaceOneHomeomorph n).right_inv y
        rw [hcomp, CategoryTheory.Functor.map_id]; rfl
      map_add' := fwd.map_add' }

/-- Fundamental group isomorphism `π₁(Lens n) ≃* Multiplicative (ZMod n)` compatible with `lensMarking`. -/
def lensPi1Equiv (n : ℕ) [NeZero n] :
    FundamentalGroup (Lens n) (lensBase1 n) ≃* Multiplicative (ZMod n) :=
  let f : C(LensSpace n 1, Lens n) := ⟨lensSpaceOneHomeomorph n, (lensSpaceOneHomeomorph n).continuous⟩
  let f' : C(Lens n, LensSpace n 1) := ⟨(lensSpaceOneHomeomorph n).symm, (lensSpaceOneHomeomorph n).symm.continuous⟩
  let fwd : FundamentalGroup (Lens n) (lensBase1 n) →* FundamentalGroup (LensSpace n 1) (lensBase n 1) :=
    FundamentalGroup.map f' (lensBase1 n)
  let bwd : FundamentalGroup (LensSpace n 1) (lensBase n 1) →* FundamentalGroup (Lens n) (lensBase1 n) :=
    FundamentalGroup.map f (lensBase n 1)
  let φ : FundamentalGroup (Lens n) (lensBase1 n) ≃*
      FundamentalGroup (LensSpace n 1) (lensBase n 1) :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun γ => by
        rcases γ with ⟨γ⟩; refine Quotient.inductionOn γ ?_
        intro p
        ext; change Path.Homotopic.Quotient.mk ((p.map f'.continuous).map f.continuous) =
          Path.Homotopic.Quotient.mk p
        congr 1; ext t; exact (lensSpaceOneHomeomorph n).right_inv (p t)
      right_inv := fun γ => by
        rcases γ with ⟨γ⟩; refine Quotient.inductionOn γ ?_
        intro p
        ext; change Path.Homotopic.Quotient.mk ((p.map f.continuous).map f'.continuous) =
          Path.Homotopic.Quotient.mk p
        congr 1; ext t; exact (lensSpaceOneHomeomorph n).left_inv (p t)
      map_mul' := fwd.map_mul' }
  φ.trans (lensSpacePi1Equiv n 1 (Nat.coprime_one_right n))

lemma hur_lens_eq_lensMarking (n : ℕ) [NeZero n] (γ : FundamentalGroup (Lens n) (lensBase1 n)) :
    Multiplicative.toAdd (hur (Lens n) (lensBase1 n) γ) =
      lensMarking n (Multiplicative.toAdd (lensPi1Equiv n γ)) := by
  let f : C(LensSpace n 1, Lens n) := ⟨lensSpaceOneHomeomorph n, (lensSpaceOneHomeomorph n).continuous⟩
  let f' : C(Lens n, LensSpace n 1) := ⟨(lensSpaceOneHomeomorph n).symm, (lensSpaceOneHomeomorph n).symm.continuous⟩
  let γ₁ : FundamentalGroup (LensSpace n 1) (lensBase n 1) :=
    FundamentalGroup.map f' (lensBase1 n) γ
  have hγ : FundamentalGroup.map f (lensBase n 1) γ₁ = γ := by
    dsimp only [γ₁]
    rcases γ with ⟨γ⟩; refine Quotient.inductionOn γ ?_
    intro p
    ext; change Path.Homotopic.Quotient.mk ((p.map f'.continuous).map f.continuous) =
      Path.Homotopic.Quotient.mk p
    congr 1; ext t; exact (lensSpaceOneHomeomorph n).right_inv (p t)
  have hnat := hur_naturality f (lensBase n 1) γ₁
  change hur (Lens n) (lensBase1 n) (FundamentalGroup.map f (lensBase n 1) γ₁) = _ at hnat
  rw [hγ] at hnat
  have h1 : Multiplicative.toAdd (hur (Lens n) (lensBase1 n) γ) =
      induced f (Multiplicative.toAdd (hur (LensSpace n 1) (lensBase n 1) γ₁)) := by
    rw [hnat]; rfl
  rw [h1]
  change induced f (Multiplicative.toAdd (hur (LensSpace n 1) (lensBase n 1) γ₁)) =
    induced f (lensSpaceMarking n 1 (Nat.coprime_one_right n)
      (Multiplicative.toAdd (lensSpacePi1Equiv n 1 (Nat.coprime_one_right n) γ₁)))
  congr 1
  change Multiplicative.toAdd (hur (LensSpace n 1) (lensBase n 1) γ₁) =
    Multiplicative.toAdd (hurewiczEquiv (LensSpace n 1) (lensBase n 1)
      (Group.Abelianization.map (lensSpacePi1Equiv n 1 (Nat.coprime_one_right n)).symm.toMonoidHom
        (Group.Abelianization.of (lensSpacePi1Equiv n 1 (Nat.coprime_one_right n) γ₁))))
  rw [Group.Abelianization.map_of]
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  rfl

/-- Spherical-cover nullity: every nontrivial rank-1 local system on `L(n, q)` has
`firstTwisted hur (lensBase n q) χ = 0`. -/
theorem lensSpace_firstTwisted_eq_zero (n q : ℕ) [NeZero n] (hcop : Nat.Coprime n q)
    (χ : AddChar (H₁ (LensSpace n q)) ℂ) (hχ : χ ≠ 1) :
    firstTwisted hur (lensBase n q) χ = 0 := by
  let A := FundamentalGroup (LensSpace n q) (lensBase n q)
  let e : A ≃* Multiplicative (ZMod n) := lensSpacePi1Equiv n q hcop
  let ρ : A → ℂ := fun g => χ (Multiplicative.toAdd (hur (LensSpace n q) (lensBase n q) g))
  have hρ_mul : ∀ x y : A, ρ (x * y) = ρ x * ρ y := by
    intro x y
    change χ (Multiplicative.toAdd (hur (LensSpace n q) (lensBase n q) (x * y))) = _
    rw [map_mul, toAdd_mul, AddChar.map_add_eq_mul]
  let g₁ : A := e.symm (Multiplicative.ofAdd (1 : ZMod n))
  have hρ_g1 : ρ g₁ ≠ 1 := by
    intro h1
    apply hχ; ext y
    obtain ⟨g, hg⟩ := hur_surjective (LensSpace n q) (lensBase n q) (Multiplicative.ofAdd y)
    have hge : ∃ k : ℕ, g = g₁ ^ k := by
      refine ⟨(Multiplicative.toAdd (e g)).val, ?_⟩
      apply e.injective
      rw [map_pow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd]
    obtain ⟨k, rfl⟩ := hge
    have hρk : ∀ m : ℕ, ρ (g₁ ^ m) = 1 := by
      intro m; induction m with
      | zero => simp [ρ]
      | succ m ih => rw [pow_succ, hρ_mul, ih, h1, mul_one]
    have hy : Multiplicative.toAdd (hur (LensSpace n q) (lensBase n q) (g₁ ^ k)) = y := by
      rw [hg]; rfl
    change χ y = 1
    rw [← hy]
    exact hρk k
  let ev : crossed ρ →ₗ[ℂ] ℂ :=
    { toFun := fun z => z.1 g₁
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    intro z₁ z₂ heq
    have hz_diff : (z₁ - z₂).1 g₁ = 0 := sub_eq_zero.mpr heq
    have hz_pow : ∀ k : ℕ, (z₁ - z₂).1 (g₁ ^ k) = 0 := by
      intro k; induction k with
      | zero =>
        have h0 := (z₁ - z₂).2 1 1
        have hρ1 : ρ 1 = 1 := by
          change χ (Multiplicative.toAdd (hur (LensSpace n q) (lensBase n q) 1)) = 1
          rw [map_one, toAdd_one, AddChar.map_zero_eq_one]
        rw [mul_one, hρ1, one_mul] at h0
        have hsub := congrArg (· - (z₁ - z₂).1 1) h0
        simpa using hsub.symm
      | succ k ih =>
        rw [pow_succ, (z₁ - z₂).2 (g₁ ^ k) g₁, ih, hz_diff, mul_zero, add_zero]
    apply Subtype.ext; ext g
    have hge : ∃ k : ℕ, g = g₁ ^ k := by
      refine ⟨(Multiplicative.toAdd (e g)).val, ?_⟩
      apply e.injective
      rw [map_pow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul, nsmul_eq_mul, mul_one,
        ZMod.natCast_zmod_val, ofAdd_toAdd]
    obtain ⟨k, rfl⟩ := hge
    exact sub_eq_zero.mp (hz_pow k)
  have hle : Module.finrank ℂ (crossed ρ) ≤ 1 := by
    have := LinearMap.finrank_le_finrank_of_injective hev_inj
    simpa using this
  let princ : crossed ρ :=
    ⟨fun g => ρ g - 1, fun x y => by change ρ (x * y) - 1 = (ρ x - 1) + ρ x * (ρ y - 1); rw [hρ_mul]; ring⟩
  have hprinc_ne : princ ≠ 0 := by
    intro h0
    have := congrArg (fun z : crossed ρ => z.1 g₁) h0
    exact hρ_g1 (sub_eq_zero.mp this)
  have hge : 1 ≤ Module.finrank ℂ (crossed ρ) := by
    have : FiniteDimensional ℂ (crossed ρ) :=
      Module.Finite.of_injective ev hev_inj
    have hpos : 0 < Module.finrank ℂ (crossed ρ) :=
      Module.finrank_pos_iff.mpr ⟨⟨princ, 0, hprinc_ne⟩⟩
    omega
  change Module.finrank ℂ (crossed ρ) - 1 = 0
  omega

end LensSpace
end Pillar2

namespace Pillar3
open CategoryTheory Limits AlgebraicTopology
open scoped Manifold unitInterval Topology
open CategoryTheory Limits AlgebraicTopology Frontier.Review07LensCobordism
open scoped Manifold unitInterval Topology

/-! ## Part 1: Local simply-connected open balls and star-refining cover on TOP 4-manifolds -/

section StarRefiningCover

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

lemma halfSpace_ball_isSimplyConnected (c : EuclideanHalfSpace 4) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected {y : EuclideanHalfSpace 4 | dist y.1 c.1 < r} := by
  let B : Set (EuclideanHalfSpace 4) := {y | dist y.1 c.1 < r}
  have hcB : c ∈ B := by simp [B, hr]
  have hconv : ∀ (a b : B) (t : I),
      (1 - (t : ℝ)) • a.1.1 + (t : ℝ) • b.1.1 ∈ {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 0} ∧
      dist ((1 - (t : ℝ)) • a.1.1 + (t : ℝ) • b.1.1) c.1 < r := by
    intro a b t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
    refine ⟨?_, ?_⟩
    · change 0 ≤ ((1 - (t : ℝ)) • a.1.1 + (t : ℝ) • b.1.1) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ht1 a.1.2) (mul_nonneg ht0 b.1.2)
    · have hsub : (1 - (t : ℝ)) • a.1.1 + (t : ℝ) • b.1.1 - c.1 =
          (1 - (t : ℝ)) • (a.1.1 - c.1) + (t : ℝ) • (b.1.1 - c.1) := by
        module
      rw [dist_eq_norm, hsub]
      calc ‖(1 - (t : ℝ)) • (a.1.1 - c.1) + (t : ℝ) • (b.1.1 - c.1)‖
          ≤ ‖(1 - (t : ℝ)) • (a.1.1 - c.1)‖ + ‖(t : ℝ) • (b.1.1 - c.1)‖ := norm_add_le _ _
        _ = (1 - (t : ℝ)) * dist a.1.1 c.1 + (t : ℝ) * dist b.1.1 c.1 := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0,
              dist_eq_norm, dist_eq_norm]
        _ < (1 - (t : ℝ)) * r + (t : ℝ) * r := by
            have ha : dist a.1.1 c.1 < r := a.2
            have hb : dist b.1.1 c.1 < r := b.2
            by_cases ht : (t : ℝ) = 0
            · rw [ht]; linarith
            · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm ht)
              nlinarith
        _ = r := by ring
  change SimplyConnectedSpace B
  rw [simply_connected_iff_paths_homotopic']
  refine ⟨?_, ?_⟩
  · refine ⟨⟨c, hcB⟩, fun x y => ?_⟩
    exact ⟨{
      toFun := fun t => ⟨⟨(1 - (t : ℝ)) • x.1.1 + (t : ℝ) • y.1.1, (hconv x y t).1⟩, (hconv x y t).2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by apply Subtype.ext; apply Subtype.ext; simp
      target' := by apply Subtype.ext; apply Subtype.ext; simp }⟩
  · intro a b p₁ p₂
    refine ⟨{
      toFun := fun st =>
        ⟨⟨(1 - (st.1 : ℝ)) • (p₁ st.2).1.1 + (st.1 : ℝ) • (p₂ st.2).1.1,
          (hconv (p₁ st.2) (p₂ st.2) st.1).1⟩, (hconv (p₁ st.2) (p₂ st.2) st.1).2⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        apply Continuous.subtype_mk
        have h1 : Continuous (fun st : I × I => (p₁ st.2).1.1) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp (p₁.continuous.comp continuous_snd))
        have h2 : Continuous (fun st : I × I => (p₂ st.2).1.1) :=
          continuous_subtype_val.comp (continuous_subtype_val.comp (p₂.continuous.comp continuous_snd))
        have hs : Continuous (fun st : I × I => (st.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact ((continuous_const.sub hs).smul h1).add (hs.smul h2)
      map_zero_left := fun t => by apply Subtype.ext; apply Subtype.ext; simp
      map_one_left := fun t => by apply Subtype.ext; apply Subtype.ext; simp
      prop' := fun s t ht => by
        rcases ht with rfl | rfl
        · apply Subtype.ext; apply Subtype.ext
          change (1 - (s : ℝ)) • (p₁ 0).1.1 + (s : ℝ) • (p₂ 0).1.1 = (p₁ 0).1.1
          rw [p₁.source, p₂.source]; module
        · apply Subtype.ext; apply Subtype.ext
          change (1 - (s : ℝ)) • (p₁ 1).1.1 + (s : ℝ) • (p₂ 1).1.1 = (p₁ 1).1.1
          rw [p₁.target, p₂.target]; module }⟩

lemma exists_simplyConnected_open_nhds (x : W) {S : Set W} (hSo : IsOpen S) (hxS : x ∈ S) :
    ∃ U : Set W, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧ IsSimplyConnected U := by
  let φ := chartAt (EuclideanHalfSpace 4) x
  have hx_src : x ∈ φ.source := mem_chart_source _ x
  have hV_open : IsOpen (φ.target ∩ φ.symm ⁻¹' S) := φ.isOpen_inter_preimage_symm hSo
  have hx_V : φ x ∈ φ.target ∩ φ.symm ⁻¹' S :=
    ⟨φ.map_source hx_src, by simpa [φ.left_inv hx_src] using hxS⟩
  rw [isOpen_induced_iff] at hV_open
  obtain ⟨T, hTo, hT_eq⟩ := hV_open
  have hx_T : (φ x).1 ∈ T := by
    have : φ x ∈ Subtype.val ⁻¹' T := hT_eq.symm ▸ hx_V
    exact this
  rw [Metric.isOpen_iff] at hTo
  obtain ⟨r, hr, hball⟩ := hTo (φ x).1 hx_T
  let B : Set (EuclideanHalfSpace 4) := {y | dist y.1 (φ x).1 < r}
  have hB_open : IsOpen B := isOpen_lt
    (continuous_subtype_val.dist continuous_const) continuous_const
  have hB_sub : B ⊆ φ.target ∩ φ.symm ⁻¹' S := fun y hy => by
    have hyT : y ∈ Subtype.val ⁻¹' T := hball hy
    exact hT_eq ▸ hyT
  let U : Set W := φ.source ∩ φ ⁻¹' B
  have hUo : IsOpen U := φ.isOpen_inter_preimage hB_open
  have hxU : x ∈ U := ⟨hx_src, by simp [B, hr]⟩
  have hUS : U ⊆ S := by
    intro y ⟨hy_src, hyB⟩
    have hmem : φ y ∈ φ.symm ⁻¹' S := (hB_sub hyB).2
    simpa [φ.left_inv hy_src] using hmem
  have hU_homeo : U ≃ₜ B :=
    { toFun := fun y => ⟨φ y.1, y.2.2⟩
      invFun := fun z => ⟨φ.symm z.1,
        ⟨φ.map_target (hB_sub z.2).1, by show φ (φ.symm z.1) ∈ B; rw [φ.right_inv (hB_sub z.2).1]; exact z.2⟩⟩
      left_inv := fun y => Subtype.ext (φ.left_inv y.2.1)
      right_inv := fun z => Subtype.ext (φ.right_inv (hB_sub z.2).1)
      continuous_toFun := (φ.continuousOn.comp_continuous continuous_subtype_val
        (fun y => y.2.1)).subtype_mk _
      continuous_invFun := (φ.symm.continuousOn.comp_continuous continuous_subtype_val
        (fun z => (hB_sub z.2).1)).subtype_mk _ }
  have hB_sc : SimplyConnectedSpace B := halfSpace_ball_isSimplyConnected (φ x) hr
  have hU_sc : IsSimplyConnected U := hU_homeo.toHomotopyEquiv.simplyConnectedSpace_iff.mpr hB_sc
  exact ⟨U, hUo, hxU, hUS, hU_sc⟩

lemma pathConnectedSpace_of_chartedSpace [ConnectedSpace W] : PathConnectedSpace W := by
  obtain ⟨w₀⟩ := ConnectedSpace.toNonempty (α := W)
  let P : Set W := {x | Joined w₀ x}
  have hPo : IsOpen P := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hUo, hxU, _, hUsc⟩ := exists_simplyConnected_open_nhds x isOpen_univ (Set.mem_univ x)
    refine Filter.mem_of_superset (hUo.mem_nhds hxU) ?_
    intro y hy
    exact hx.trans (hUsc.isPathConnected.joinedIn x hxU y hy).joined
  have hPc : IsOpen Pᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hUo, hxU, _, hUsc⟩ := exists_simplyConnected_open_nhds x isOpen_univ (Set.mem_univ x)
    refine Filter.mem_of_superset (hUo.mem_nhds hxU) ?_
    intro y hy hyP
    exact hx (hyP.trans (hUsc.isPathConnected.joinedIn y hy x hxU).joined)
  have hPclopen : IsClopen P := ⟨isOpen_compl_iff.mp hPc, hPo⟩
  have hPne : P.Nonempty := ⟨w₀, Joined.refl w₀⟩
  have hPuniv : P = Set.univ := (isClopen_iff.mp hPclopen).resolve_left hPne.ne_empty
  refine ⟨⟨w₀⟩, fun x y => ?_⟩
  have hx : Joined w₀ x := show x ∈ P from hPuniv.symm ▸ Set.mem_univ x
  have hy : Joined w₀ y := show y ∈ P from hPuniv.symm ▸ Set.mem_univ y
  exact hx.symm.trans hy

/-- Every compact connected Hausdorff TOP 4-manifold with boundary admits a finite open cover
`U : Fin M → Set W` by path-connected open sets with basepoints `x a ∈ U a` (`x a₀ = w`)
such that the star of every point `z : W` lies inside a simply-connected open subset of `W`. -/
theorem exists_star_refining_good_cover [T2Space W] [CompactSpace W] [ConnectedSpace W] (w : W) :
    ∃ (M : ℕ) (U : Fin M → Set W) (x : Fin M → W) (a₀ : Fin M),
      x a₀ = w ∧
      (∀ a, IsOpen (U a) ∧ IsPathConnected (U a) ∧ x a ∈ U a) ∧
      (⋃ a, U a) = Set.univ ∧
      (∀ z : W, ∃ V : Set W, IsSimplyConnected V ∧ ∀ a : Fin M, z ∈ U a → U a ⊆ V) := by
  classical
  -- Step 1: finite cover by simply-connected open sets
  have hsc_nhds : ∀ y : W, ∃ V : Set W, IsOpen V ∧ y ∈ V ∧ IsSimplyConnected V := fun y => by
    obtain ⟨V, hVo, hyV, _, hVsc⟩ := exists_simplyConnected_open_nhds y isOpen_univ (Set.mem_univ y)
    exact ⟨V, hVo, hyV, hVsc⟩
  choose V0 hV0_open hV0_mem hV0_sc using hsc_nhds
  obtain ⟨tV, htV⟩ := isCompact_univ.elim_finite_subcover V0 hV0_open
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hV0_mem y⟩)
  let K := tV.card
  let eV : Fin K ≃ tV := (Fintype.equivFinOfCardEq (Fintype.card_coe tV)).symm
  let Wcov : Fin K → Set W := fun k => V0 (eV k).1
  have hWcov_open : ∀ k, IsOpen (Wcov k) := fun k => hV0_open _
  have hWcov_sc : ∀ k, IsSimplyConnected (Wcov k) := fun k => hV0_sc _
  have hWcov_univ : (⋃ k, Wcov k) = Set.univ := by
    apply Set.eq_univ_of_forall; intro y
    have hy := htV (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy ⊢
    obtain ⟨z, hz, hyz⟩ := hy
    exact ⟨eV.symm ⟨z, hz⟩, by simpa [Wcov] using hyz⟩
  -- Step 2: shrink to closed cover `F k ⊆ Wcov k` via `NormalSpace` shrinking lemma
  obtain ⟨F, hF_univ, hF_closed, hF_sub⟩ :=
    exists_iUnion_eq_closed_subset hWcov_open (fun _ => Set.toFinite _) hWcov_univ
  -- Step 3: star-refining open neighborhoods `S y`
  let S : W → Set W := fun y =>
    (⋂ (k : Fin K) (_ : y ∈ F k), Wcov k) ∩ (⋂ (k : Fin K) (_ : y ∉ F k), (F k)ᶜ)
  have hS_open : ∀ y, IsOpen (S y) := fun y =>
    (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => hWcov_open k).inter
      (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ => (hF_closed k).isOpen_compl)
  have hyS : ∀ y, y ∈ S y := fun y =>
    ⟨Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hyF => hF_sub k hyF,
     Set.mem_iInter.mpr fun k => Set.mem_iInter.mpr fun hyF => hyF⟩
  have hB : ∀ y : W, ∃ B : Set W, IsOpen B ∧ y ∈ B ∧ B ⊆ S y ∧ IsPathConnected B := fun y => by
    obtain ⟨B, hBo, hyB, hBS, hBsc⟩ := exists_simplyConnected_open_nhds y (hS_open y) (hyS y)
    exact ⟨B, hBo, hyB, hBS, hBsc.isPathConnected⟩
  choose B hB_open hB_mem hB_sub hB_pc using hB
  obtain ⟨tB, htB⟩ := isCompact_univ.elim_finite_subcover B hB_open
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hB_mem y⟩)
  let M' := tB.card
  let eB : Fin M' ≃ tB := (Fintype.equivFinOfCardEq (Fintype.card_coe tB)).symm
  let M := M' + 1
  let pts : Fin M → W := Fin.cons w (fun i => (eB i).1)
  let U : Fin M → Set W := fun a => B (pts a)
  refine ⟨M, U, pts, 0, rfl, ?_, ?_, ?_⟩
  · intro a; exact ⟨hB_open _, hB_pc _, hB_mem _⟩
  · apply Set.eq_univ_of_forall; intro y
    have hy := htB (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy ⊢
    obtain ⟨z, hz, hyz⟩ := hy
    exact ⟨(eB.symm ⟨z, hz⟩).succ, by simpa [U, pts] using hyz⟩
  · intro z
    have hzF : z ∈ ⋃ k, F k := hF_univ.symm ▸ Set.mem_univ z
    obtain ⟨k, hzk⟩ := Set.mem_iUnion.mp hzF
    refine ⟨Wcov k, hWcov_sc k, fun a hza => ?_⟩
    have hzS : z ∈ S (pts a) := hB_sub (pts a) hza
    have hptF : pts a ∈ F k := by
      by_contra hnot
      exact (Set.mem_iInter.mp (Set.mem_iInter.mp hzS.2 k) hnot) hzk
    exact (hB_sub (pts a)).trans (fun u hu => Set.mem_iInter.mp (Set.mem_iInter.mp hu.1 k) hptF)

end StarRefiningCover

/-! ## Part 2: Explicit finite presentation of `FundamentalGroup W w` via the nerve 2-skeleton -/

section NervePresentation

/-- Auxiliary path-splitting helper: restrict a path to `[a, b]`. -/
def restrictPath {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    {a b : I} (hab : a ≤ b) : Path (p a) (p b) where
  toFun t := p ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    have ha0 := a.2.1; have ha1 := a.2.2; have hb0 := b.2.1; have hb1 := b.2.2
    have ht0 := t.2.1; have ht1 := t.2.2
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    constructor <;> nlinarith⟩
  continuous_toFun := p.continuous.comp (Continuous.subtype_mk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)) _)
  source' := by congr 1; apply Subtype.ext; simp
  target' := by congr 1; apply Subtype.ext; simp

lemma path_homotopic_split {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    (c : I) : Path.Homotopic (p.cast p.source p.target)
      ((restrictPath p (show (0 : I) ≤ c from c.2.1)).trans
       (restrictPath p (show c ≤ (1 : I) from c.2.2))) := by
  let f : I → I := fun t =>
    ⟨if (t : ℝ) ≤ 1 / 2 then (2 * (t : ℝ)) * (c : ℝ)
      else (2 - 2 * (t : ℝ)) * (c : ℝ) + (2 * (t : ℝ) - 1), by
      have hc0 := c.2.1; have hc1 := c.2.2; have ht0 := t.2.1; have ht1 := t.2.2
      split_ifs with h <;> constructor <;> nlinarith⟩
  have hf_cont : Continuous f := by
    apply Continuous.subtype_mk
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtype_val continuous_const ?_
    intro t ht; simp [ht]; ring
  have hf0 : f 0 = 0 := by apply Subtype.ext; simp [f]
  have hf1 : f 1 = 1 := by apply Subtype.ext; simp [f]; norm_num
  have heq : (restrictPath p (show (0 : I) ≤ c from c.2.1)).trans
      (restrictPath p (show c ≤ (1 : I) from c.2.2)) =
      (p.cast p.source p.target).reparam f hf_cont hf0 hf1 := by
    ext t
    rw [Path.trans_apply]
    simp only [Path.reparam, Function.comp_apply, Path.coe_mk_mk, Path.cast_coe, f, restrictPath]
    split_ifs with h
    · congr 1; apply Subtype.ext
      change (1 - 2 * (t : ℝ)) * 0 + 2 * (t : ℝ) * (c : ℝ) = 2 * (t : ℝ) * (c : ℝ); ring
    · congr 1; apply Subtype.ext
      change (1 - (2 * (t : ℝ) - 1)) * (c : ℝ) + (2 * (t : ℝ) - 1) * 1 =
        (2 - 2 * (t : ℝ)) * (c : ℝ) + (2 * (t : ℝ) - 1); ring
  rw [heq]
  exact ⟨Path.Homotopy.reparam (p.cast p.source p.target) f hf_cont hf0 hf1⟩

lemma paths_homotopic_in_simplyConnected {W : Type} [TopologicalSpace W]
    {V : Set W} (hV : IsSimplyConnected V) {x y : W} (p q : Path x y)
    (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V) : Path.Homotopic p q := by
  let pV : Path (⟨x, p.source ▸ hp 0⟩ : V) ⟨y, p.target ▸ hp 1⟩ :=
    { toFun := fun t => ⟨p t, hp t⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  let qV : Path (⟨x, p.source ▸ hp 0⟩ : V) ⟨y, p.target ▸ hp 1⟩ :=
    { toFun := fun t => ⟨q t, hq t⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  have : SimplyConnectedSpace V := hV
  exact (SimplyConnectedSpace.paths_homotopic pV qV).map ⟨Subtype.val, continuous_subtype_val⟩

/-- Main theorem: every compact connected Hausdorff TOP 4-manifold with boundary has a
finitely presented fundamental group. -/
inductive NerveWalk {W : Type} {M : ℕ} (U : Fin M → Set W) (a : Fin M) : Fin M → Type
  | nil : NerveWalk U a a
  | snoc {b c : Fin M} : NerveWalk U a b → (U b ∩ U c).Nonempty → NerveWalk U a c

def NerveWalk.len {W : Type} {M : ℕ} {U : Fin M → Set W} {a : Fin M} :
    ∀ {b : Fin M}, NerveWalk U a b → ℕ
  | _, .nil => 0
  | _, .snoc w _ => w.len + 1

def NerveWalk.append {W : Type} {M : ℕ} {U : Fin M → Set W} {a b : Fin M}
    (w₁ : NerveWalk U a b) : ∀ {c : Fin M}, NerveWalk U b c → NerveWalk U a c
  | _, .nil => w₁
  | _, .snoc w₂ h => .snoc (w₁.append w₂) h

lemma nonempty_inter_symm {W : Type} {A B : Set W} (h : (A ∩ B).Nonempty) :
    (B ∩ A).Nonempty :=
  let ⟨z, hza, hzb⟩ := h; ⟨z, hzb, hza⟩

def NerveWalk.reverse {W : Type} {M : ℕ} {U : Fin M → Set W} {a : Fin M} :
    ∀ {b : Fin M}, NerveWalk U a b → NerveWalk U b a
  | _, .nil => .nil
  | _, .snoc w h =>
    (NerveWalk.snoc (NerveWalk.nil (U := U)) (nonempty_inter_symm h)).append w.reverse

def NerveWalk.evalPath {W : Type} [TopologicalSpace W] {M : ℕ} {U : Fin M → Set W}
    (x : Fin M → W)
    (edgePath : ∀ e : { p : Fin M × Fin M // (U p.1 ∩ U p.2).Nonempty }, Path (x e.1.1) (x e.1.2))
    {a : Fin M} : ∀ {b : Fin M}, NerveWalk U a b → Path (x a) (x b)
  | _, .nil => Path.refl (x a)
  | _, .snoc nw hbc => (nw.evalPath x edgePath).trans (edgePath ⟨(_, _), hbc⟩)

def NerveWalk.evalWord {W : Type} {M : ℕ} {U : Fin M → Set W} {Q : Type} [Group Q]
    (π : FreeGroup { p : Fin M × Fin M // (U p.1 ∩ U p.2).Nonempty } →* Q)
    {a : Fin M} : ∀ {b : Fin M}, NerveWalk U a b → Q
  | _, .nil => 1
  | _, .snoc nw hbc => π (FreeGroup.of ⟨(_, _), hbc⟩) * nw.evalWord π

def bdistPath {W : Type} [TopologicalSpace W] {M : ℕ} {U : Fin M → Set W}
    (w : W) (x : Fin M → W) (a₀ : Fin M) (hx0 : x a₀ = w)
    (edgePath : ∀ e : { p : Fin M × Fin M // (U p.1 ∩ U p.2).Nonempty }, Path (x e.1.1) (x e.1.2))
    (bdist : Fin M → ℕ) (hbdist_zero : ∀ a, bdist a = 0 → a = a₀)
    (par : ∀ a, bdist a ≠ 0 → Fin M)
    (hpar_spec : ∀ (a : Fin M) (hne : bdist a ≠ 0),
      bdist (par a hne) < bdist a ∧ (U (par a hne) ∩ U a).Nonempty) :
    ∀ d : ℕ, ∀ a : Fin M, bdist a ≤ d → Path w (x a)
  | 0, a, ha => (Path.refl w).cast rfl (by rw [hbdist_zero a (Nat.le_zero.mp ha), hx0])
  | d + 1, a, ha =>
    if hle : bdist a ≤ d then
      bdistPath w x a₀ hx0 edgePath bdist hbdist_zero par hpar_spec d a hle
    else
      have hne : bdist a ≠ 0 := by omega
      (bdistPath w x a₀ hx0 edgePath bdist hbdist_zero par hpar_spec d (par a hne)
        (by have := (hpar_spec a hne).1; omega)).trans
        (edgePath ⟨(par a hne, a), (hpar_spec a hne).2⟩)

theorem exists_finite_presentation_pi1 (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [T2Space W] [CompactSpace W] [ConnectedSpace W]
    (w : W) :
    ∃ (m r : ℕ) (φ : FreeGroup (Fin m) →* FundamentalGroup W w) (R : Fin r → FreeGroup (Fin m)),
      Function.Surjective φ ∧ φ.ker = Subgroup.normalClosure (Set.range R) := by
  classical
  obtain ⟨M, U, x, a₀, hx0, hU, hU_univ, hstar⟩ := exists_star_refining_good_cover w
  -- Nerve edge type `E`
  let E := { p : Fin M × Fin M // (U p.1 ∩ U p.2).Nonempty }
  have hE_refl : ∀ a : Fin M, (U a ∩ U a).Nonempty := fun a => ⟨x a, (hU a).2.2, (hU a).2.2⟩
  -- Choose an edge path `edgePath e : Path (x a) (x b)` for each `e = (a, b) ∈ E`
  have hedge_data : ∀ e : E, ∃ p : W, p ∈ U e.1.1 ∩ U e.1.2 ∧
      ∃ (α : Path (x e.1.1) p) (β : Path p (x e.1.2)),
        (∀ t, α t ∈ U e.1.1) ∧ (∀ t, β t ∈ U e.1.2) := by
    intro ⟨⟨a, b⟩, ⟨p, hpa, hpb⟩⟩
    obtain ⟨α, hα⟩ := (hU a).2.1.joinedIn (x a) (hU a).2.2 p hpa
    obtain ⟨β, hβ⟩ := (hU b).2.1.joinedIn p hpb (x b) (hU b).2.2
    exact ⟨p, ⟨hpa, hpb⟩, α, β, hα, hβ⟩
  choose mid hmid αe βe hαe hβe using hedge_data
  let edgePath : ∀ e : E, Path (x e.1.1) (x e.1.2) := fun e => (αe e).trans (βe e)
  have hedge_left : ∀ (e : E) (t : I), (t : ℝ) ≤ 1 / 2 → edgePath e t ∈ U e.1.1 := fun e t ht => by
    change ((αe e).trans (βe e)) t ∈ U e.1.1
    rw [Path.trans_apply]; simp only [ht]; exact hαe e _
  have hedge_right : ∀ (e : E) (t : I), 1 / 2 ≤ (t : ℝ) → edgePath e t ∈ U e.1.2 := fun e t ht => by
    change ((αe e).trans (βe e)) t ∈ U e.1.2
    rw [Path.trans_apply]
    split_ifs with h
    · have ht' : (t : ℝ) = 1 / 2 := le_antisymm h ht
      have harg : ∀ h, (⟨2 * (t : ℝ), h⟩ : I) = 1 := fun _ =>
        Subtype.ext (by change 2 * (t : ℝ) = 1; linarith)
      rw [harg, (αe e).target]; exact (hmid e).2
    · exact hβe e _
  have hedge_union : ∀ (e : E) (t : I), edgePath e t ∈ U e.1.1 ∪ U e.1.2 := fun e t => by
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · exact Or.inl (hedge_left e t ht)
    · exact Or.inr (hedge_right e t (le_of_not_ge ht))
  -- Spanning tree via BFS reachability distance on `Fin M`
  let Reach : ℕ → Set (Fin M) := Nat.rec {a₀} fun _ S =>
    S ∪ {b | ∃ a ∈ S, (U a ∩ U b).Nonempty}
  have hReach_all : ∀ a : Fin M, ∃ d : ℕ, a ∈ Reach d := by
    let Rset : Set (Fin M) := ⋃ d, Reach d
    let O1 : Set W := ⋃ (a : Fin M) (_ : a ∈ Rset), U a
    let O2 : Set W := ⋃ (a : Fin M) (_ : a ∉ Rset), U a
    have hO1 : IsOpen O1 := isOpen_iUnion fun a => isOpen_iUnion fun _ => (hU a).1
    have hO2 : IsOpen O2 := isOpen_iUnion fun a => isOpen_iUnion fun _ => (hU a).1
    have hdisj : Disjoint O1 O2 := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [O1, O2, Set.mem_iUnion] at hz1 hz2
      obtain ⟨a, haR, hza⟩ := hz1
      obtain ⟨b, hbR, hzb⟩ := hz2
      obtain ⟨d, had⟩ := Set.mem_iUnion.mp haR
      have hb_next : b ∈ Reach (d + 1) := Or.inr ⟨a, had, ⟨z, hza, hzb⟩⟩
      exact hbR (Set.mem_iUnion.mpr ⟨d + 1, hb_next⟩)
    have hunion : O1 ∪ O2 = Set.univ := by
      apply Set.eq_univ_of_forall; intro z
      have hz : z ∈ ⋃ a, U a := hU_univ.symm ▸ Set.mem_univ z
      obtain ⟨a, hza⟩ := Set.mem_iUnion.mp hz
      by_cases ha : a ∈ Rset
      · exact Or.inl (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hza⟩⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨ha, hza⟩⟩)
    have hO1_ne : O1.Nonempty := ⟨w, Set.mem_iUnion.mpr ⟨a₀, Set.mem_iUnion.mpr
      ⟨Set.mem_iUnion.mpr ⟨0, Set.mem_singleton a₀⟩, hx0 ▸ (hU a₀).2.2⟩⟩⟩
    have hO1_clopen : IsClopen O1 := by
      refine ⟨?_, hO1⟩
      have hcompl : O1ᶜ = O2 := by
        ext z; constructor
        · intro hz1
          rcases (hunion.symm ▸ Set.mem_univ z : z ∈ O1 ∪ O2) with h | h
          · exact absurd h hz1
          · exact h
        · intro hz2 hz1; exact Set.disjoint_left.mp hdisj hz1 hz2
      rw [← isOpen_compl_iff, hcompl]; exact hO2
    have hO1_univ : O1 = Set.univ := (isClopen_iff.mp hO1_clopen).resolve_left hO1_ne.ne_empty
    intro a
    by_contra hnot
    have hxa_O2 : x a ∈ O2 := Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨fun h => hnot (Set.mem_iUnion.mp h), (hU a).2.2⟩⟩
    exact Set.disjoint_left.mp hdisj (hO1_univ.symm ▸ Set.mem_univ (x a)) hxa_O2
  let bdist : Fin M → ℕ := fun a => @Nat.find _ (Classical.decPred _) (hReach_all a)
  have hbdist_zero : ∀ a, bdist a = 0 → a = a₀ := fun a h0 => by
    have hspec : a ∈ Reach (bdist a) := @Nat.find_spec _ (Classical.decPred _) (hReach_all a)
    rw [h0] at hspec; exact hspec
  have hbdist_a0 : bdist a₀ = 0 :=
    Nat.eq_zero_of_le_zero (@Nat.find_min' _ (Classical.decPred _) (hReach_all a₀) 0 (Set.mem_singleton a₀))
  have hparent : ∀ a : Fin M, bdist a ≠ 0 →
      ∃ p : Fin M, bdist p < bdist a ∧ (U p ∩ U a).Nonempty := by
    intro a hne
    have hpos : 0 < bdist a := Nat.pos_of_ne_zero hne
    have hspec : a ∈ Reach (bdist a) := @Nat.find_spec _ (Classical.decPred _) (hReach_all a)
    have hlt : bdist a - 1 < bdist a := by omega
    have hnot : a ∉ Reach (bdist a - 1) := @Nat.find_min _ (Classical.decPred _) (hReach_all a) _ hlt
    have heq : bdist a = (bdist a - 1) + 1 := by omega
    rw [heq] at hspec
    rcases hspec with hprev | ⟨p, hp, hinter⟩
    · exact absurd hprev hnot
    · refine ⟨p, ?_, hinter⟩
      exact lt_of_le_of_lt (@Nat.find_min' _ (Classical.decPred _) (hReach_all p) _ hp) hlt
  let par (a : Fin M) (hne : bdist a ≠ 0) : Fin M := Classical.choose (hparent a hne)
  have hpar_spec (a : Fin M) (hne : bdist a ≠ 0) :
      bdist (par a hne) < bdist a ∧ (U (par a hne) ∩ U a).Nonempty :=
    Classical.choose_spec (hparent a hne)
  -- Spanning-tree paths `η a : Path w (x a)` by recursion on `d ≥ bdist a`
  let η_rec : ∀ d : ℕ, ∀ a : Fin M, bdist a ≤ d → Path w (x a) :=
    bdistPath w x a₀ hx0 edgePath bdist hbdist_zero par hpar_spec
  have hη_indep : ∀ d₁ d₂ (a : Fin M) (h1 : bdist a ≤ d₁) (h2 : bdist a ≤ d₂),
      η_rec d₁ a h1 = η_rec d₂ a h2 := by
    intro d₁
    induction d₁ with
    | zero =>
      intro d₂ a h1 h2
      induction d₂ with
      | zero => rfl
      | succ d₂ ih2 =>
        have hle : bdist a ≤ d₂ := Nat.le_trans h1 (Nat.zero_le d₂)
        simp only [η_rec, bdistPath, hle, ↓reduceDIte]
        exact ih2 hle
    | succ d₁ ih1 =>
      intro d₂ a h1 h2
      by_cases h1' : bdist a ≤ d₁
      · simp only [η_rec, bdistPath, h1', ↓reduceDIte]
        exact ih1 d₂ a h1' h2
      · induction d₂ with
        | zero => omega
        | succ d₂ ih2 =>
          by_cases h2' : bdist a ≤ d₂
          · simp only [η_rec, bdistPath, h2', ↓reduceDIte]
            exact ih2 h2'
          · have hd : d₁ = d₂ := by omega
            subst hd; rfl
  let η : ∀ a : Fin M, Path w (x a) := fun a => η_rec (bdist a) a le_rfl
  have hη_a0 : η a₀ = (Path.refl w).cast rfl hx0 :=
    hη_indep (bdist a₀) 0 a₀ le_rfl (by omega)
  have hη_step : ∀ (a : Fin M) (hne : bdist a ≠ 0),
      η a = (η (par a hne)).trans (edgePath ⟨(par a hne, a), (hpar_spec a hne).2⟩) := by
    intro a hne
    set d := bdist a - 1
    have hnot : ¬ bdist a ≤ d := by omega
    have hp_le : bdist (par a hne) ≤ d := by have := (hpar_spec a hne).1; omega
    calc η a = η_rec (d + 1) a (by omega) := hη_indep (bdist a) (d + 1) a le_rfl (by omega)
      _ = (η_rec d (par a hne) hp_le).trans (edgePath ⟨(par a hne, a), (hpar_spec a hne).2⟩) := by
          simp only [η_rec, bdistPath, hnot, ↓reduceDIte]
      _ = (η (par a hne)).trans (edgePath ⟨(par a hne, a), (hpar_spec a hne).2⟩) := by
          rw [hη_indep d (bdist (par a hne)) (par a hne) hp_le le_rfl]
  -- Define `φ : FreeGroup E →* FundamentalGroup W w`
  let loopE (e : E) : Path w w := ((η e.1.1).trans (edgePath e)).trans (η e.1.2).symm
  let φ : FreeGroup E →* FundamentalGroup W w :=
    FreeGroup.lift fun e => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopE e))
  -- Define finite relator set `Rset : Set (FreeGroup E)`
  let R_refl : Set (FreeGroup E) := {r | ∃ a : Fin M, r = FreeGroup.of ⟨(a, a), hE_refl a⟩}
  let R_tree : Set (FreeGroup E) :=
    {r | ∃ (a : Fin M) (hne : bdist a ≠ 0),
      r = FreeGroup.of ⟨(par a hne, a), (hpar_spec a hne).2⟩}
  let R_tri : Set (FreeGroup E) :=
    {r | ∃ (a b c : Fin M) (hab : (U a ∩ U b).Nonempty) (hbc : (U b ∩ U c).Nonempty)
      (hac : (U a ∩ U c).Nonempty), (U a ∩ U b ∩ U c).Nonempty ∧
      r = FreeGroup.of ⟨(b, c), hbc⟩ * FreeGroup.of ⟨(a, b), hab⟩ *
          (FreeGroup.of ⟨(a, c), hac⟩)⁻¹}
  let Rall : Set (FreeGroup E) := R_refl ∪ R_tree ∪ R_tri
  have hR_fin : Rall.Finite := by
    have h1 : R_refl.Finite := (Set.finite_univ.image fun a : Fin M => FreeGroup.of ⟨(a, a), hE_refl a⟩).subset
      (by rintro r ⟨a, rfl⟩; exact ⟨a, Set.mem_univ a, rfl⟩)
    have h2 : R_tree.Finite := by
      refine (Set.finite_univ.image fun e : E => FreeGroup.of e).subset ?_
      rintro r ⟨a, hne, rfl⟩; exact ⟨_, Set.mem_univ _, rfl⟩
    have h3 : R_tri.Finite := by
      refine ((Set.finite_univ (α := E × E × E)).image
        fun t => FreeGroup.of t.2.1 * FreeGroup.of t.1 * (FreeGroup.of t.2.2)⁻¹).subset ?_
      rintro r ⟨a, b, c, hab, hbc, hac, _, rfl⟩
      exact ⟨(⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, ⟨(a, c), hac⟩), Set.mem_univ _, rfl⟩
    exact (h1.union h2).union h3
  -- Prove `Rall ⊆ φ.ker`
  have hR_ker : Rall ⊆ φ.ker := by
    rintro r ((⟨a, rfl⟩ | ⟨a, hne, rfl⟩) | ⟨a, b, c, hab, hbc, hac, ⟨z, ⟨hza, hzb⟩, hzc⟩, rfl⟩)
    · -- Self-loop `(a, a)`: `edgePath (a, a)` stays in `U a ⊆ V` simply connected
      obtain ⟨V, hVsc, hVsub⟩ := hstar (x a)
      have hUaV : U a ⊆ V := hVsub a (hU a).2.2
      have hedge_hom : Path.Homotopic (edgePath ⟨(a, a), hE_refl a⟩) (Path.refl (x a)) :=
        paths_homotopic_in_simplyConnected hVsc _ _
          (fun t => by rcases hedge_union ⟨(a, a), hE_refl a⟩ t with h | h <;> exact hUaV h)
          (fun _ => hUaV (hU a).2.2)
      change φ (FreeGroup.of ⟨(a, a), hE_refl a⟩) = 1
      simp only [φ, FreeGroup.lift_apply_of]
      ext; apply Path.Homotopic.Quotient.eq.mpr
      change Path.Homotopic (loopE ⟨(a, a), hE_refl a⟩) (Path.refl w)
      dsimp only [loopE]
      exact Path.Homotopic.Quotient.eq.mp (by
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.eq.mpr hedge_hom, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm])
    · -- Tree edge `(par a, a)`: cancels by `hη_step`
      change φ (FreeGroup.of ⟨(par a hne, a), (hpar_spec a hne).2⟩) = 1
      simp only [φ, FreeGroup.lift_apply_of]
      ext; apply Path.Homotopic.Quotient.eq.mpr
      change Path.Homotopic (loopE ⟨(par a hne, a), (hpar_spec a hne).2⟩) (Path.refl w)
      dsimp only [loopE]
      rw [← hη_step a hne]
      exact Path.Homotopic.Quotient.eq.mp (by
        simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.mk_refl])
    · -- Triangle `(b, c) * (a, b) * (a, c)⁻¹`: all three edges stay in `U a ∪ U b ∪ U c ⊆ V`
      obtain ⟨V, hVsc, hVsub⟩ := hstar z
      have hUa : U a ⊆ V := hVsub a hza
      have hUb : U b ⊆ V := hVsub b hzb
      have hUc : U c ⊆ V := hVsub c hzc
      have htri : Path.Homotopic ((edgePath ⟨(a, b), hab⟩).trans (edgePath ⟨(b, c), hbc⟩))
          (edgePath ⟨(a, c), hac⟩) := by
        refine paths_homotopic_in_simplyConnected hVsc _ _ ?_ ?_
        · intro t
          rw [Path.trans_apply]
          split_ifs
          · rcases hedge_union ⟨(a, b), hab⟩ _ with h | h
            · exact hUa h
            · exact hUb h
          · rcases hedge_union ⟨(b, c), hbc⟩ _ with h | h
            · exact hUb h
            · exact hUc h
        · intro t
          rcases hedge_union ⟨(a, c), hac⟩ t with h | h
          · exact hUa h
          · exact hUc h
      change φ (FreeGroup.of ⟨(b, c), hbc⟩ * FreeGroup.of ⟨(a, b), hab⟩ *
        (FreeGroup.of ⟨(a, c), hac⟩)⁻¹) = 1
      rw [map_mul, map_mul, map_inv, mul_inv_eq_one]
      simp only [φ, FreeGroup.lift_apply_of]
      ext; change Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk (loopE ⟨(a, b), hab⟩))
        (Path.Homotopic.Quotient.mk (loopE ⟨(b, c), hbc⟩)) =
        Path.Homotopic.Quotient.mk (loopE ⟨(a, c), hac⟩)
      dsimp only [loopE]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (η b)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (edgePath ⟨(a, b), hab⟩)),
        ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr htri]
  -- Prove `Function.Surjective φ` by 1D Lebesgue subdivision
  have hφ_surj : Function.Surjective φ := by
    intro γ
    rcases γ with ⟨γ⟩; refine Quotient.inductionOn γ ?_
    intro p
    have hcov_I : (⋃ a : Fin M, p ⁻¹' U a) = Set.univ := by
      ext t; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
      exact Set.mem_iUnion.mp (hU_univ.symm ▸ Set.mem_univ (p t))
    have hopen_I : ∀ a : Fin M, IsOpen (p ⁻¹' U a) := fun a => (hU a).1.preimage p.continuous
    obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_I (by simp [hcov_I])
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    have hNpos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.le_zero.mp h0
      rw [hN0] at hN; simp at hN; linarith [div_pos one_pos hδ]
    let t : Fin (N + 1) → I := fun i =>
      ⟨(i.val : ℝ) / (N : ℝ), by
        have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
        exact ⟨div_nonneg (Nat.cast_nonneg _) hNp.le,
          (div_le_one hNp).mpr (by exact_mod_cast Nat.le_of_lt_succ i.isLt)⟩⟩
    have hmono : Monotone t := fun i j hij => by
      change (i.val : ℝ) / (N : ℝ) ≤ (j.val : ℝ) / (N : ℝ)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg _)
    have ht0 : t 0 = 0 := Subtype.ext (by simp [t])
    have htN : t (Fin.last N) = 1 := Subtype.ext (by simp [t, div_self (Nat.cast_ne_zero (R := ℝ).mpr hNpos.ne')])
    have hpiece : ∀ k : Fin N, ∃ a : Fin M, ∀ s : I, t k.castSucc ≤ s → s ≤ t k.succ → p s ∈ U a := by
      intro k
      obtain ⟨a, ha⟩ := hleb (t k.castSucc) (Set.mem_univ _)
      refine ⟨a, fun s hs1 hs2 => ha ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have h1 : (t k.castSucc : ℝ) ≤ (s : ℝ) := hs1
      have h2 : (s : ℝ) ≤ (t k.succ : ℝ) := hs2
      rw [abs_of_nonneg (by linarith)]
      have hstep : (t k.succ : ℝ) - (t k.castSucc : ℝ) = 1 / (N : ℝ) := by
        simp only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; ring
      have hinv : 1 / (N : ℝ) < δ := by
        rw [div_lt_iff₀ (Nat.cast_pos.mpr hNpos)]
        have := (div_lt_iff₀ hδ).mp hN
        linarith
      linarith
    choose a ha using hpiece
    -- For each `k ≤ N`, choose a vertex `v k` with `p (t k) ∈ U (v k)` (`v 0 = v N = a₀`)
    -- and a path `sp k : Path (x (v k)) (p (t k))` inside `U (v k)`
    let v : Fin (N + 1) → Fin M := fun i =>
      if h0 : i.val = 0 then a₀
      else if hN' : i.val = N then a₀
      else a ⟨i.val, by omega⟩
    have hpv : ∀ i : Fin (N + 1), p (t i) ∈ U (v i) := fun i => by
      dsimp only [v]
      split_ifs with h0 hN'
      · have hi : i = 0 := Fin.ext h0
        rw [hi, ht0, p.source, ← hx0]; exact (hU a₀).2.2
      · have hi : i = Fin.last N := Fin.ext hN'
        rw [hi, htN, p.target, ← hx0]; exact (hU a₀).2.2
      · exact ha ⟨i.val, by omega⟩ (t i) le_rfl (hmono (Fin.mk_le_mk.mpr (by omega)))
    have hsp_ex : ∀ i : Fin (N + 1), ∃ q : Path (x (v i)) (p (t i)), ∀ s, q s ∈ U (v i) :=
      fun i => (hU (v i)).2.1.joinedIn (x (v i)) (hU (v i)).2.2 (p (t i)) (hpv i)
    choose sp hsp using hsp_ex
    -- Each subsegment `p|[t k, t (k+1)]` conjugated by `sp k` and `sp (k+1)` equals a product of 2 nerve edges!
    have hseg_word : ∀ k : Fin N, ∃ w_k : FreeGroup E,
        φ w_k = FundamentalGroup.fromPath
          (((Path.Homotopic.Quotient.mk (η (v k.castSucc))).trans
            ((Path.Homotopic.Quotient.mk (sp k.castSucc)).trans
              ((Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.castSucc_le_succ k)))).trans
                (Path.Homotopic.Quotient.mk (sp k.succ)).symm))).trans
            (Path.Homotopic.Quotient.mk (η (v k.succ))).symm) := by
      intro k
      have hl_mem : p (t k.castSucc) ∈ U (v k.castSucc) ∩ U (a k) :=
        ⟨hpv k.castSucc, ha k (t k.castSucc) le_rfl (hmono (Fin.castSucc_le_succ k))⟩
      have hr_mem : p (t k.succ) ∈ U (a k) ∩ U (v k.succ) :=
        ⟨ha k (t k.succ) (hmono (Fin.castSucc_le_succ k)) le_rfl, hpv k.succ⟩
      let e1 : E := ⟨(v k.castSucc, a k), ⟨p (t k.castSucc), hl_mem⟩⟩
      let e2 : E := ⟨(a k, v k.succ), ⟨p (t k.succ), hr_mem⟩⟩
      refine ⟨FreeGroup.of e2 * FreeGroup.of e1, ?_⟩
      rw [map_mul]
      simp only [φ, FreeGroup.lift_apply_of]
      -- Pick paths in `U (a k)` from `x (a k)` to `p (t k)` and `p (t (k+1))`
      obtain ⟨τ1, hτ1⟩ := (hU (a k)).2.1.joinedIn (x (a k)) (hU (a k)).2.2 (p (t k.castSucc)) hl_mem.2
      obtain ⟨τ2, hτ2⟩ := (hU (a k)).2.1.joinedIn (x (a k)) (hU (a k)).2.2 (p (t k.succ)) hr_mem.1
      obtain ⟨V1, hV1, hV1s⟩ := hstar (p (t k.castSucc))
      obtain ⟨V2, hV2, hV2s⟩ := hstar (p (t k.succ))
      obtain ⟨Va, hVa, hVas⟩ := hstar (x (a k))
      have he1_hom : Path.Homotopic (edgePath e1) ((sp k.castSucc).trans τ1.symm) := by
        refine paths_homotopic_in_simplyConnected hV1 _ _ ?_ ?_
        · intro s; rcases hedge_union e1 s with h | h
          · exact hV1s _ hl_mem.1 h
          · exact hV1s _ hl_mem.2 h
        · intro s; rw [Path.trans_apply]; split_ifs
          · exact hV1s _ hl_mem.1 (hsp k.castSucc _)
          · exact hV1s _ hl_mem.2 (hτ1 _)
      have he2_hom : Path.Homotopic (edgePath e2) (τ2.trans (sp k.succ).symm) := by
        refine paths_homotopic_in_simplyConnected hV2 _ _ ?_ ?_
        · intro s; rcases hedge_union e2 s with h | h
          · exact hV2s _ hr_mem.1 h
          · exact hV2s _ hr_mem.2 h
        · intro s; rw [Path.trans_apply]; split_ifs
          · exact hV2s _ hr_mem.1 (hτ2 _)
          · exact hV2s _ hr_mem.2 (hsp k.succ _)
      have hmid_hom : Path.Homotopic (τ1.symm.trans τ2) (restrictPath p (hmono (Fin.castSucc_le_succ k))) := by
        refine paths_homotopic_in_simplyConnected hVa _ _ ?_ ?_
        · intro s; rw [Path.trans_apply]; split_ifs
          · exact hVas _ (hU (a k)).2.2 (hτ1 _)
          · exact hVas _ (hU (a k)).2.2 (hτ2 _)
        · intro s
          have hle : (t k.castSucc : ℝ) ≤ (t k.succ : ℝ) := hmono (Fin.castSucc_le_succ k)
          have hmem_s : ∀ h, t k.castSucc ≤ (⟨(1 - (s : ℝ)) * (t k.castSucc : ℝ) + (s : ℝ) * (t k.succ : ℝ), h⟩ : I) ∧
              (⟨(1 - (s : ℝ)) * (t k.castSucc : ℝ) + (s : ℝ) * (t k.succ : ℝ), h⟩ : I) ≤ t k.succ := fun _ => by
            have := s.2.1; have := s.2.2
            constructor
            · change (t k.castSucc : ℝ) ≤ (1 - (s : ℝ)) * (t k.castSucc : ℝ) + (s : ℝ) * (t k.succ : ℝ)
              nlinarith
            · change (1 - (s : ℝ)) * (t k.castSucc : ℝ) + (s : ℝ) * (t k.succ : ℝ) ≤ (t k.succ : ℝ)
              nlinarith
          exact hVas _ (hU (a k)).2.2 (ha k _ (hmem_s _).1 (hmem_s _).2)
      ext; change Path.Homotopic.Quotient.trans
        (Path.Homotopic.Quotient.mk (loopE e1))
        (Path.Homotopic.Quotient.mk (loopE e2)) =
        (((Path.Homotopic.Quotient.mk (η (v k.castSucc))).trans
          ((Path.Homotopic.Quotient.mk (sp k.castSucc)).trans
            ((Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.castSucc_le_succ k)))).trans
              (Path.Homotopic.Quotient.mk (sp k.succ)).symm))).trans
          (Path.Homotopic.Quotient.mk (η (v k.succ))).symm)
      dsimp only [loopE]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.eq.mpr he1_hom, Path.Homotopic.Quotient.eq.mpr he2_hom,
        Path.Homotopic.Quotient.trans_assoc]
      congr 1; congr 1
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (η (a k))).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk τ1).symm,
        ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.eq.mpr hmid_hom]
    choose wk hwk using hseg_word
    -- Induction over prefixes `k = 0 .. N`: `p|[t 0, t k]` matches product of `wk 0, ..., wk (k-1)`
    have ht0R : (t 0 : ℝ) = 0 := congrArg Subtype.val ht0
    have hprefix : ∀ (k : ℕ) (hk : k ≤ N), ∃ Wk : FreeGroup E,
        φ Wk = FundamentalGroup.fromPath
          (((Path.Homotopic.Quotient.mk (η (v 0))).trans
            ((Path.Homotopic.Quotient.mk (sp 0)).trans
              ((Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.zero_le ⟨k, by omega⟩)))).trans
                (Path.Homotopic.Quotient.mk (sp ⟨k, by omega⟩)).symm))).trans
            (Path.Homotopic.Quotient.mk (η (v ⟨k, by omega⟩))).symm) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨1, ?_⟩
        rw [map_one]
        have hr0 : restrictPath p (hmono (Fin.zero_le (0 : Fin (N + 1)))) =
            Path.refl (p (t 0)) := by
          ext s
          change p ⟨(1 - (s : ℝ)) * (t 0 : ℝ) + (s : ℝ) * (t 0 : ℝ), _⟩ = p (t 0)
          exact congrArg p (Subtype.ext (by change (1 - (s : ℝ)) * (t 0 : ℝ) + (s : ℝ) * (t 0 : ℝ) = (t 0 : ℝ); ring))
        ext; change Path.Homotopic.Quotient.refl w =
          (((Path.Homotopic.Quotient.mk (η (v 0))).trans
            ((Path.Homotopic.Quotient.mk (sp 0)).trans
              ((Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.zero_le (0 : Fin (N + 1)))))).trans
                (Path.Homotopic.Quotient.mk (sp 0)).symm))).trans
            (Path.Homotopic.Quotient.mk (η (v 0))).symm)
        rw [hr0, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
          Path.Homotopic.Quotient.trans_symm]
      | succ k ih =>
        intro hk
        obtain ⟨Wk, hWk⟩ := ih (by omega)
        let kf : Fin N := ⟨k, by omega⟩
        refine ⟨wk kf * Wk, ?_⟩
        rw [map_mul, hwk kf, hWk]
        have hsplit : Path.Homotopic (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩)))
            ((restrictPath p (hmono (Fin.zero_le ⟨k, by omega⟩))).trans
              (restrictPath p (hmono (Fin.castSucc_le_succ kf)))) := by
          have hpos_k1 : (0 : ℝ) < (t ⟨k + 1, by omega⟩ : ℝ) := by
            change 0 < ((k + 1 : ℕ) : ℝ) / (N : ℝ); positivity
          let cI : I := ⟨(t ⟨k, by omega⟩ : ℝ) / (t ⟨k + 1, by omega⟩ : ℝ), by
            have hle : (t ⟨k, by omega⟩ : ℝ) ≤ (t ⟨k + 1, by omega⟩ : ℝ) :=
              hmono (Fin.castSucc_le_succ kf)
            exact ⟨div_nonneg (t _).2.1 hpos_k1.le, (div_le_one hpos_k1).mpr hle⟩⟩
          have hsp := path_homotopic_split (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))) cI
          have hc0 : (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))) 0 = p (t 0) :=
            (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))).source
          have hc1 : (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))) 1 = p (t ⟨k + 1, by omega⟩) :=
            (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))).target
          have hcm : (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))) cI = p (t ⟨k, by omega⟩) := by
            change p ⟨(1 - (cI : ℝ)) * (t 0 : ℝ) + (cI : ℝ) * (t ⟨k + 1, by omega⟩ : ℝ), _⟩ = p (t ⟨k, by omega⟩)
            exact congrArg p (Subtype.ext (by
              change (1 - (cI : ℝ)) * (t 0 : ℝ) + (cI : ℝ) * (t ⟨k + 1, by omega⟩ : ℝ) = (t ⟨k, by omega⟩ : ℝ)
              rw [ht0R]; simp only [cI, mul_zero, zero_add, div_mul_cancel₀ _ hpos_k1.ne']))
          have h1 : restrictPath (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))) cI.2.1 =
              (restrictPath p (hmono (Fin.zero_le ⟨k, by omega⟩))).cast hc0 hcm := by
            ext s
            change p ⟨_, _⟩ = p ⟨_, _⟩
            exact congrArg p (Subtype.ext (by
              change (1 - ((1 - (s : ℝ)) * 0 + (s : ℝ) * ((t ⟨k, by omega⟩ : ℝ) / (t ⟨k + 1, by omega⟩ : ℝ)))) * (t 0 : ℝ) +
                  ((1 - (s : ℝ)) * 0 + (s : ℝ) * ((t ⟨k, by omega⟩ : ℝ) / (t ⟨k + 1, by omega⟩ : ℝ))) * (t ⟨k + 1, by omega⟩ : ℝ) =
                (1 - (s : ℝ)) * (t 0 : ℝ) + (s : ℝ) * (t ⟨k, by omega⟩ : ℝ)
              rw [ht0R]; field_simp [hpos_k1.ne']; ring))
          have h2 : restrictPath (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))) cI.2.2 =
              (restrictPath p (hmono (Fin.castSucc_le_succ kf))).cast hcm hc1 := by
            ext s
            change p ⟨_, _⟩ = p ⟨_, _⟩
            have hts0 : (t kf.castSucc : ℝ) = (t ⟨k, by omega⟩ : ℝ) := rfl
            have hts1 : (t kf.succ : ℝ) = (t ⟨k + 1, by omega⟩ : ℝ) :=
              congrArg (fun i => (t i : ℝ)) (Fin.ext (by simp [kf]))
            exact congrArg p (Subtype.ext (by
              change (1 - ((1 - (s : ℝ)) * ((t ⟨k, by omega⟩ : ℝ) / (t ⟨k + 1, by omega⟩ : ℝ)) + (s : ℝ) * 1)) * (t 0 : ℝ) +
                  ((1 - (s : ℝ)) * ((t ⟨k, by omega⟩ : ℝ) / (t ⟨k + 1, by omega⟩ : ℝ)) + (s : ℝ) * 1) * (t ⟨k + 1, by omega⟩ : ℝ) =
                (1 - (s : ℝ)) * (t kf.castSucc : ℝ) + (s : ℝ) * (t kf.succ : ℝ)
              rw [ht0R, hts0, hts1]; field_simp [hpos_k1.ne']; ring))
          have hcast_trans :
              ((restrictPath p (hmono (Fin.zero_le ⟨k, by omega⟩))).cast hc0 hcm).trans
                ((restrictPath p (hmono (Fin.castSucc_le_succ kf))).cast hcm hc1) =
              ((restrictPath p (hmono (Fin.zero_le ⟨k, by omega⟩))).trans
                (restrictPath p (hmono (Fin.castSucc_le_succ kf)))).cast hc0 hc1 := by
            ext s; simp only [Path.trans_apply, Path.cast_coe]
          rw [h1, h2, hcast_trans] at hsp
          obtain ⟨Hsp⟩ := hsp
          exact ⟨{ toFun := Hsp.toFun
                   continuous_toFun := Hsp.continuous_toFun
                   map_zero_left := Hsp.map_zero_left
                   map_one_left := Hsp.map_one_left
                   prop' := fun t x hx => Hsp.prop' t x hx }⟩
        have hmerge_step :
            ∀ {p0 p1 p2 p3 p4 p5 p6 : W}
              (a : Path.Homotopic.Quotient p0 p1)
              (b : Path.Homotopic.Quotient p1 p2)
              (c : Path.Homotopic.Quotient p2 p3)
              (d : Path.Homotopic.Quotient p3 p4)
              (s1 : Path.Homotopic.Quotient p5 p3)
              (e1 : Path.Homotopic.Quotient p0 p5)
              (s2 : Path.Homotopic.Quotient p6 p4)
              (e2 : Path.Homotopic.Quotient p0 p6),
              (((a.trans (b.trans (c.trans s1.symm))).trans e1.symm).trans
               ((e1.trans (s1.trans (d.trans s2.symm))).trans e2.symm)) =
              (a.trans (b.trans ((c.trans d).trans s2.symm))).trans e2.symm := by
          intro p0 p1 p2 p3 p4 p5 p6 a b c d s1 e1 s2 e2
          simp only [Path.Homotopic.Quotient.trans_assoc]
          congr 1; congr 1
          rw [← Path.Homotopic.Quotient.trans_assoc e1.symm, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans,
            ← Path.Homotopic.Quotient.trans_assoc s1.symm, Path.Homotopic.Quotient.symm_trans,
            Path.Homotopic.Quotient.refl_trans]
        have hcd :
            (Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.zero_le ⟨k, by omega⟩)))).trans
              (Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.castSucc_le_succ kf)))) =
            Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.zero_le ⟨k + 1, by omega⟩))) :=
          (Path.Homotopic.Quotient.mk_trans _ _).symm.trans (Path.Homotopic.Quotient.eq.mpr hsplit).symm
        ext
        exact (hmerge_step
          (Path.Homotopic.Quotient.mk (η (v 0)))
          (Path.Homotopic.Quotient.mk (sp 0))
          (Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.zero_le ⟨k, by omega⟩))))
          (Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.castSucc_le_succ kf))))
          (Path.Homotopic.Quotient.mk (sp kf.castSucc))
          (Path.Homotopic.Quotient.mk (η (v kf.castSucc)))
          (Path.Homotopic.Quotient.mk (sp kf.succ))
          (Path.Homotopic.Quotient.mk (η (v kf.succ)))).trans
          (congrArg (fun q =>
            ((Path.Homotopic.Quotient.mk (η (v 0))).trans
              ((Path.Homotopic.Quotient.mk (sp 0)).trans
                (q.trans (Path.Homotopic.Quotient.mk (sp kf.succ)).symm))).trans
              (Path.Homotopic.Quotient.mk (η (v kf.succ))).symm) hcd)
    obtain ⟨WN, hWN⟩ := hprefix N le_rfl
    refine ⟨WN, ?_⟩
    rw [hWN]
    -- At `k = N`, `v 0 = v N = a₀`, `η a₀ = refl w`, `sp 0` and `sp N` are loops in `U a₀` hence null-homotopic!
    obtain ⟨V0, hV0sc, hV0s⟩ := hstar w
    have hUa0V0 : U a₀ ⊆ V0 := hV0s a₀ (hx0 ▸ (hU a₀).2.2)
    have hv0 : v 0 = a₀ := by simp [v]
    have hvN : v ⟨N, by omega⟩ = a₀ := by simp [v, hNpos.ne']
    have hsub0 : U (v 0) ⊆ V0 := by rw [hv0]; exact hUa0V0
    have hsubN : U (v ⟨N, by omega⟩) ⊆ V0 := by rw [hvN]; exact hUa0V0
    have hsp0_null : Path.Homotopic (sp 0) ((Path.refl w).cast (by rw [hv0, hx0]) (by rw [ht0, p.source])) :=
      paths_homotopic_in_simplyConnected hV0sc _ _
        (fun s => hsub0 (hsp 0 s))
        (fun _ => hUa0V0 (hx0 ▸ (hU a₀).2.2))
    have hspN_null : Path.Homotopic (sp ⟨N, by omega⟩) ((Path.refl w).cast (by rw [hvN, hx0]) (by rw [show t ⟨N, by omega⟩ = 1 from htN, p.target])) :=
      paths_homotopic_in_simplyConnected hV0sc _ _
        (fun s => hsubN (hsp ⟨N, by omega⟩ s))
        (fun _ => hUa0V0 (hx0 ▸ (hU a₀).2.2))
    have hfull : restrictPath p (hmono (Fin.zero_le ⟨N, by omega⟩)) =
        p.cast (by rw [ht0, p.source]) (by rw [show t ⟨N, by omega⟩ = 1 from htN, p.target]) := by
      ext s; simp only [restrictPath, Path.cast_coe, Path.coe_mk_mk]
      have h1 : (t ⟨N, by omega⟩ : ℝ) = 1 := congrArg Subtype.val htN
      congr 1; apply Subtype.ext; simp [ht0R, h1]
    ext; apply Path.Homotopic.Quotient.eq.mpr
    have hη_eq : ∀ (b : Fin M) (hb : b = a₀),
        Path.Homotopic.Quotient.mk (η b) =
        (Path.Homotopic.Quotient.refl w).cast rfl (by rw [hb, hx0]) := by
      intro b hb; subst b
      rw [hη_a0]
      have hcast_refl : ∀ (u : W) (hu : u = w),
          Path.Homotopic.Quotient.mk ((Path.refl w).cast rfl hu) =
          (Path.Homotopic.Quotient.refl w).cast rfl hu := by
        intro u hu; subst u; exact Path.Homotopic.Quotient.mk_refl w
      exact hcast_refl (x a₀) hx0
    have hsr : (Path.Homotopic.Quotient.refl w).symm = Path.Homotopic.Quotient.refl w := by
      rw [← Path.Homotopic.Quotient.mk_refl w, ← Path.Homotopic.Quotient.mk_symm]
      congr 1
    have hcast_kill : ∀ {a b c d : W} (ha : a = w) (hb : b = w) (hc : c = w) (hd : d = w),
        (((Path.Homotopic.Quotient.refl w).cast rfl ha).trans
          ((Path.Homotopic.Quotient.mk ((Path.refl w).cast ha hb)).trans
            ((Path.Homotopic.Quotient.mk (p.cast hb hc)).trans
              (Path.Homotopic.Quotient.mk ((Path.refl w).cast hd hc)).symm))).trans
          ((Path.Homotopic.Quotient.refl w).cast rfl hd).symm =
        Path.Homotopic.Quotient.mk p := by
      intro a b c d ha hb hc hd
      subst a; subst b; subst c; subst d
      change ((Path.Homotopic.Quotient.refl w).trans
        ((Path.Homotopic.Quotient.mk (Path.refl w)).trans
          ((Path.Homotopic.Quotient.mk p).trans
            (Path.Homotopic.Quotient.mk (Path.refl w)).symm))).trans
        (Path.Homotopic.Quotient.refl w).symm = Path.Homotopic.Quotient.mk p
      rw [Path.Homotopic.Quotient.mk_refl, hsr,
        Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_refl]
    have hq_eq : (((Path.Homotopic.Quotient.mk (η (v 0))).trans
          ((Path.Homotopic.Quotient.mk (sp 0)).trans
            ((Path.Homotopic.Quotient.mk (restrictPath p (hmono (Fin.zero_le ⟨N, by omega⟩)))).trans
              (Path.Homotopic.Quotient.mk (sp ⟨N, by omega⟩)).symm))).trans
          (Path.Homotopic.Quotient.mk (η (v ⟨N, by omega⟩))).symm) =
        Path.Homotopic.Quotient.mk p := by
      rw [Path.Homotopic.Quotient.eq.mpr hsp0_null, Path.Homotopic.Quotient.eq.mpr hspN_null,
        hfull, hη_eq (v 0) hv0, hη_eq (v ⟨N, by omega⟩) hvN]
      exact hcast_kill _ _ _ _
    exact Path.Homotopic.Quotient.eq.mp hq_eq
  -- Prove `φ.ker = Subgroup.normalClosure Rall`
  let Q := FreeGroup E ⧸ Subgroup.normalClosure Rall
  let π : FreeGroup E →* Q := QuotientGroup.mk' (Subgroup.normalClosure Rall)
  have hπ_refl : ∀ a : Fin M, π (FreeGroup.of ⟨(a, a), hE_refl a⟩) = 1 := fun a =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl (Or.inl ⟨a, rfl⟩)))
  have hπ_tree : ∀ (a : Fin M) (hne : bdist a ≠ 0),
      π (FreeGroup.of ⟨(par a hne, a), (hpar_spec a hne).2⟩) = 1 := fun a hne =>
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inl (Or.inr ⟨a, hne, rfl⟩)))
  have hπ_tri : ∀ {a b c : Fin M} (hab : (U a ∩ U b).Nonempty) (hbc : (U b ∩ U c).Nonempty)
      (hac : (U a ∩ U c).Nonempty), (U a ∩ U b ∩ U c).Nonempty →
      π (FreeGroup.of ⟨(b, c), hbc⟩) * π (FreeGroup.of ⟨(a, b), hab⟩) =
      π (FreeGroup.of ⟨(a, c), hac⟩) := by
    intro a b c hab hbc hac htri
    have h1 : π (FreeGroup.of ⟨(b, c), hbc⟩ * FreeGroup.of ⟨(a, b), hab⟩ *
        (FreeGroup.of ⟨(a, c), hac⟩)⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.subset_normalClosure (Or.inr ⟨a, b, c, hab, hbc, hac, htri, rfl⟩))
    rw [map_mul, map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  have hπ_symm : ∀ {a b : Fin M} (hab : (U a ∩ U b).Nonempty) (hba : (U b ∩ U a).Nonempty),
      (π (FreeGroup.of ⟨(a, b), hab⟩))⁻¹ = π (FreeGroup.of ⟨(b, a), hba⟩) := by
    intro a b hab hba
    have htri : (U a ∩ U b ∩ U a).Nonempty := by
      obtain ⟨z, hza, hzb⟩ := hab; exact ⟨z, ⟨hza, hzb⟩, hza⟩
    have h1 := hπ_tri hab hba (hE_refl a) htri
    rw [hπ_refl a] at h1
    exact eq_inv_of_mul_eq_one_left h1 |>.symm
  -- Walk path `walkPath` and walk word `walkWord` via top-level `NerveWalk.evalPath/evalWord`
  let walkPath {a b : Fin M} (nw : NerveWalk U a b) : Path (x a) (x b) := nw.evalPath x edgePath
  let walkWord {a b : Fin M} (nw : NerveWalk U a b) : Q := nw.evalWord π
  have hwalkWord_append : ∀ {a b c : Fin M} (w₁ : NerveWalk U a b) (w₂ : NerveWalk U b c),
      walkWord (w₁.append w₂) = walkWord w₂ * walkWord w₁ := by
    intro a b c w₁ w₂
    induction w₂ with
    | nil => simp [NerveWalk.append, walkWord, NerveWalk.evalWord]
    | snoc w₂' h ih =>
      simp only [NerveWalk.append, walkWord, NerveWalk.evalWord]
      change π (FreeGroup.of ⟨(_, _), h⟩) * walkWord (w₁.append w₂') =
        π (FreeGroup.of ⟨(_, _), h⟩) * walkWord w₂' * walkWord w₁
      rw [ih, mul_assoc]
  have hwalkPath_append : ∀ {a b c : Fin M} (w₁ : NerveWalk U a b) (w₂ : NerveWalk U b c),
      Path.Homotopic (walkPath (w₁.append w₂)) ((walkPath w₁).trans (walkPath w₂)) := by
    intro a b c w₁ w₂
    induction w₂ with
    | nil =>
      simp only [NerveWalk.append, walkPath, NerveWalk.evalPath]
      exact Path.Homotopic.Quotient.eq.mp (by
        rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
          Path.Homotopic.Quotient.trans_refl])
    | snoc w₂' h ih =>
      simp only [NerveWalk.append, walkPath, NerveWalk.evalPath]
      exact Path.Homotopic.Quotient.eq.mp (by
        simp only [Path.Homotopic.Quotient.mk_trans]
        change (Path.Homotopic.Quotient.mk (walkPath (w₁.append w₂'))).trans _ =
          (Path.Homotopic.Quotient.mk (walkPath w₁)).trans ((Path.Homotopic.Quotient.mk (walkPath w₂')).trans _)
        rw [Path.Homotopic.Quotient.eq.mpr ih, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.trans_assoc])
  have hedge_symm_hom : ∀ {a b : Fin M} (hab : (U a ∩ U b).Nonempty) (hba : (U b ∩ U a).Nonempty),
      Path.Homotopic (edgePath ⟨(b, a), hba⟩) (edgePath ⟨(a, b), hab⟩).symm := by
    intro a b hab hba
    let z := hab.choose
    have hza : z ∈ U a := hab.choose_spec.1
    have hzb : z ∈ U b := hab.choose_spec.2
    obtain ⟨Vz, hVz, hVzs⟩ := hstar z
    refine paths_homotopic_in_simplyConnected hVz _ _ ?_ ?_
    · intro s; rcases hedge_union ⟨(b, a), hba⟩ s with h | h
      · exact hVzs _ hzb h
      · exact hVzs _ hza h
    · intro s; rcases hedge_union ⟨(a, b), hab⟩ (unitInterval.symm s) with h | h
      · exact hVzs _ hza h
      · exact hVzs _ hzb h
  have hwalkWord_reverse : ∀ {a b : Fin M} (nw : NerveWalk U a b),
      walkWord nw.reverse = (walkWord nw)⁻¹ := by
    intro a b nw
    induction nw with
    | nil => simp [NerveWalk.reverse, walkWord, NerveWalk.evalWord]
    | snoc nw' h ih =>
      simp only [NerveWalk.reverse, hwalkWord_append, ih, walkWord, NerveWalk.evalWord,
        mul_one, mul_inv_rev]
      rw [hπ_symm h (nonempty_inter_symm h)]
  have hwalkPath_reverse : ∀ {a b : Fin M} (nw : NerveWalk U a b),
      Path.Homotopic (walkPath nw.reverse) (walkPath nw).symm := by
    intro a b nw
    induction nw with
    | nil =>
      simp only [NerveWalk.reverse, walkPath, NerveWalk.evalPath, Path.refl_symm]
      exact Path.Homotopic.refl _
    | snoc nw' h ih =>
      simp only [NerveWalk.reverse]
      have h1 := hwalkPath_append (NerveWalk.snoc (NerveWalk.nil (U := U)) (nonempty_inter_symm h)) nw'.reverse
      have h2 : Path.Homotopic (walkPath (NerveWalk.snoc (NerveWalk.nil (U := U)) (nonempty_inter_symm h)))
          (edgePath ⟨(_, _), h⟩).symm := by
        simp only [walkPath, NerveWalk.evalPath]
        have hstep := hedge_symm_hom h (nonempty_inter_symm h)
        exact Path.Homotopic.Quotient.eq.mp (by
          rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl,
            Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.eq.mpr hstep])
      exact Path.Homotopic.Quotient.eq.mp (by
        have hsymm_trans : ∀ {p0 p1 p2 : W} (q1 : Path.Homotopic.Quotient p0 p1)
            (q2 : Path.Homotopic.Quotient p1 p2), (q1.trans q2).symm = q2.symm.trans q1.symm := by
          intro p0 p1 p2 q1 q2
          have hcancel : (q1.trans q2).trans (q2.symm.trans q1.symm) = Path.Homotopic.Quotient.refl p0 := by
            rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc q2,
              Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
              Path.Homotopic.Quotient.trans_symm]
          calc (q1.trans q2).symm
              = (q1.trans q2).symm.trans (Path.Homotopic.Quotient.refl p0) :=
                  (Path.Homotopic.Quotient.trans_refl _).symm
            _ = (q1.trans q2).symm.trans ((q1.trans q2).trans (q2.symm.trans q1.symm)) := by rw [hcancel]
            _ = ((q1.trans q2).symm.trans (q1.trans q2)).trans (q2.symm.trans q1.symm) :=
                  (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
            _ = q2.symm.trans q1.symm := by
                  rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        have hq : Path.Homotopic.Quotient.mk (walkPath (nw'.snoc h)).symm =
            (Path.Homotopic.Quotient.mk (edgePath ⟨(_, _), h⟩)).symm.trans
              (Path.Homotopic.Quotient.mk (walkPath nw')).symm := by
          simp only [walkPath, NerveWalk.evalPath, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.mk_trans]
          exact hsymm_trans _ _
        rw [Path.Homotopic.Quotient.eq.mpr h1, Path.Homotopic.Quotient.mk_trans,
          Path.Homotopic.Quotient.eq.mpr h2, Path.Homotopic.Quotient.eq.mpr ih,
          Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm, hq])
  -- Tree walk from `a₀` to `a` with `walkWord = 1` and `walkPath ≈ η a`
  have htree_walk : ∀ a : Fin M, ∃ nw : NerveWalk U a₀ a,
      walkWord nw = 1 ∧ Path.Homotopic ((walkPath nw).cast hx0.symm rfl) (η a) := by
    have hind : ∀ d (a : Fin M), bdist a ≤ d → ∃ nw : NerveWalk U a₀ a,
        walkWord nw = 1 ∧ Path.Homotopic ((walkPath nw).cast hx0.symm rfl) (η a) := by
      intro d
      induction d with
      | zero =>
        intro a ha
        have hbd : bdist a = 0 := Nat.le_zero.mp ha
        have ha0 : a = a₀ := hbdist_zero a hbd
        subst a
        refine ⟨.nil, rfl, ?_⟩
        rw [hη_a0]
        change Path.Homotopic ((Path.refl (x a₀)).cast hx0.symm rfl) ((Path.refl w).cast rfl hx0)
        cases hx0; exact Path.Homotopic.refl _
      | succ d ih =>
        intro a ha
        by_cases hle : bdist a ≤ d
        · exact ih a hle
        · have hne : bdist a ≠ 0 := by omega
          have hp_le : bdist (par a hne) ≤ d := by have := (hpar_spec a hne).1; omega
          obtain ⟨nw', hcw', hph'⟩ := ih (par a hne) hp_le
          refine ⟨.snoc nw' (hpar_spec a hne).2, ?_, ?_⟩
          · simp only [walkWord, NerveWalk.evalWord]
            change π (FreeGroup.of ⟨(par a hne, a), (hpar_spec a hne).2⟩) * walkWord nw' = 1
            rw [hcw', mul_one]
            exact hπ_tree a hne
          · rw [hη_step a hne]
            have hcast : ((walkPath (nw'.snoc (hpar_spec a hne).2)).cast hx0.symm rfl) =
                ((walkPath nw').cast hx0.symm rfl).trans (edgePath ⟨(par a hne, a), (hpar_spec a hne).2⟩) := by
              cases hx0; rfl
            rw [hcast]
            exact Path.Homotopic.Quotient.eq.mp (by
              simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.mpr hph'])
    exact fun a => hind (bdist a) a le_rfl
  -- Every word `g : FreeGroup E` equals `walkWord nw` for a closed walk `nw : NerveWalk U a₀ a₀`
  -- with `φ g = FundamentalGroup.fromPath ⟦(walkPath nw).cast hx0.symm hx0.symm⟧`!
  have hword_to_walk : ∀ g : FreeGroup E, ∃ nw : NerveWalk U a₀ a₀,
      π g = walkWord nw ∧
      φ g = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((walkPath nw).cast hx0.symm hx0.symm)) := by
    intro g
    refine FreeGroup.induction_on g ?_ ?_ ?_ ?_
    · refine ⟨.nil, rfl, ?_⟩
      rw [map_one]
      ext; change Path.Homotopic.Quotient.refl w = Path.Homotopic.Quotient.mk ((Path.refl (x a₀)).cast hx0.symm hx0.symm)
      cases hx0; exact (Path.Homotopic.Quotient.mk_refl _).symm
    · intro e
      obtain ⟨nwa, hcwa, hpha⟩ := htree_walk e.1.1
      obtain ⟨nwb, hcwb, hphb⟩ := htree_walk e.1.2
      let nw : NerveWalk U a₀ a₀ := (nwa.snoc e.2).append nwb.reverse
      refine ⟨nw, ?_, ?_⟩
      · simp only [nw, hwalkWord_append, hwalkWord_reverse, hcwb, inv_one, one_mul,
          walkWord, NerveWalk.evalWord]
        change π (FreeGroup.of e) = π (FreeGroup.of e) * walkWord nwa
        rw [hcwa, mul_one]
      · simp only [φ, FreeGroup.lift_apply_of]
        dsimp only [loopE]
        have h1 := hwalkPath_append (nwa.snoc e.2) nwb.reverse
        have h2 := hwalkPath_reverse nwb
        ext; apply Path.Homotopic.Quotient.eq.mpr
        have hpa : Path.Homotopic ((walkPath nwa).cast hx0.symm rfl) (η e.1.1) := hpha
        have hpb : Path.Homotopic ((walkPath nwb).cast hx0.symm rfl) (η e.1.2) := hphb
        cases hx0
        have hpa' : (walkPath nwa).Homotopic (η e.1.1) := hpa
        have hpb' : (walkPath nwb).Homotopic (η e.1.2) := hpb
        change Path.Homotopic (((η e.1.1).trans (edgePath e)).trans (η e.1.2).symm) (walkPath nw)
        exact Path.Homotopic.Quotient.eq.mp (by
          symm
          dsimp only [nw]
          rw [Path.Homotopic.Quotient.eq.mpr h1, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.eq.mpr h2]
          simp only [walkPath, NerveWalk.evalPath, Path.Homotopic.Quotient.mk_trans,
            Path.Homotopic.Quotient.mk_symm]
          rw [Path.Homotopic.Quotient.eq.mpr hpa', Path.Homotopic.Quotient.eq.mpr hpb'])
    · intro g ⟨nw, hcw, hφg⟩
      refine ⟨nw.reverse, ?_, ?_⟩
      · rw [map_inv, hcw, hwalkWord_reverse]
      · rw [map_inv, hφg]
        have hrev := hwalkPath_reverse nw
        cases hx0
        ext; change (Path.Homotopic.Quotient.mk (walkPath nw)).symm =
          Path.Homotopic.Quotient.mk (walkPath nw.reverse)
        rw [Path.Homotopic.Quotient.eq.mpr hrev, Path.Homotopic.Quotient.mk_symm]
    · intro g₁ g₂ ⟨nw₁, hcw₁, hφ₁⟩ ⟨nw₂, hcw₂, hφ₂⟩
      -- Note `φ (g₁ * g₂) = φ g₁ * φ g₂ = (φ g₂).trans (φ g₁)`! So append `nw₁` after `nw₂`!
      refine ⟨nw₂.append nw₁, ?_, ?_⟩
      · rw [map_mul, hcw₁, hcw₂, hwalkWord_append]
      · rw [map_mul, hφ₁, hφ₂]
        have happ := hwalkPath_append nw₂ nw₁
        cases hx0
        ext; change (Path.Homotopic.Quotient.mk (walkPath nw₂)).trans
            (Path.Homotopic.Quotient.mk (walkPath nw₁)) =
          Path.Homotopic.Quotient.mk (walkPath (nw₂.append nw₁))
        rw [Path.Homotopic.Quotient.eq.mpr happ, Path.Homotopic.Quotient.mk_trans]
  -- Helper: row word of a length-K sequence `p : Fin K → Fin M` with `K > 0`
  let rowWord (K : ℕ) (hK : 0 < K) (p : Fin K → Fin M)
      (h0 : (U a₀ ∩ U (p ⟨0, hK⟩)).Nonempty)
      (hL : (U (p ⟨K - 1, by omega⟩) ∩ U a₀).Nonempty)
      (hadj : ∀ j : Fin (K - 1), (U (p ⟨j.val, by omega⟩) ∩ U (p ⟨j.val + 1, by omega⟩)).Nonempty) : Q :=
    let pref : ∀ k : ℕ, k < K → Q := Nat.rec
      (fun _ => π (FreeGroup.of ⟨(a₀, p ⟨0, hK⟩), h0⟩))
      (fun k ih hk =>
        π (FreeGroup.of ⟨(p ⟨k, by omega⟩, p ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩) * ih (by omega))
    π (FreeGroup.of ⟨(p ⟨K - 1, by omega⟩, a₀), hL⟩) * pref (K - 1) (by omega)
  -- Key 15-line universal quad-comparison lemma!
  have hrow_eq_of_quads : ∀ (K : ℕ) (hK : 0 < K) (p q : Fin K → Fin M)
      (hp0 : (U a₀ ∩ U (p ⟨0, hK⟩)).Nonempty) (hpL : (U (p ⟨K - 1, by omega⟩) ∩ U a₀).Nonempty)
      (hpadj : ∀ j : Fin (K - 1), (U (p ⟨j.val, by omega⟩) ∩ U (p ⟨j.val + 1, by omega⟩)).Nonempty)
      (hq0 : (U a₀ ∩ U (q ⟨0, hK⟩)).Nonempty) (hqL : (U (q ⟨K - 1, by omega⟩) ∩ U a₀).Nonempty)
      (hqadj : ∀ j : Fin (K - 1), (U (q ⟨j.val, by omega⟩) ∩ U (q ⟨j.val + 1, by omega⟩)).Nonempty),
      (U a₀ ∩ U (p ⟨0, hK⟩) ∩ U (q ⟨0, hK⟩)).Nonempty →
      (U (p ⟨K - 1, by omega⟩) ∩ U (q ⟨K - 1, by omega⟩) ∩ U a₀).Nonempty →
      (∀ j : Fin (K - 1), ∃ z : W, z ∈ U (p ⟨j.val, by omega⟩) ∧ z ∈ U (p ⟨j.val + 1, by omega⟩) ∧
        z ∈ U (q ⟨j.val, by omega⟩) ∧ z ∈ U (q ⟨j.val + 1, by omega⟩)) →
      rowWord K hK p hp0 hpL hpadj = rowWord K hK q hq0 hqL hqadj := by
    intro K hK p q hp0 hpL hpadj hq0 hqL hqadj ht0 htL hquad
    let prefP : ∀ k : ℕ, k < K → Q := Nat.rec
      (fun _ => π (FreeGroup.of ⟨(a₀, p ⟨0, hK⟩), hp0⟩))
      (fun k ih hk =>
        π (FreeGroup.of ⟨(p ⟨k, by omega⟩, p ⟨k + 1, hk⟩), hpadj ⟨k, by omega⟩⟩) * ih (by omega))
    let prefQ : ∀ k : ℕ, k < K → Q := Nat.rec
      (fun _ => π (FreeGroup.of ⟨(a₀, q ⟨0, hK⟩), hq0⟩))
      (fun k ih hk =>
        π (FreeGroup.of ⟨(q ⟨k, by omega⟩, q ⟨k + 1, hk⟩), hqadj ⟨k, by omega⟩⟩) * ih (by omega))
    have hdiag : ∀ k (hk : k < K), (U (p ⟨k, hk⟩) ∩ U (q ⟨k, hk⟩)).Nonempty := fun k hk => by
      cases k with
      | zero => obtain ⟨z, ⟨_, hzp⟩, hzq⟩ := ht0; exact ⟨z, hzp, hzq⟩
      | succ k => obtain ⟨z, _, hzp, _, hzq⟩ := hquad ⟨k, by omega⟩; exact ⟨z, hzp, hzq⟩
    have hind : ∀ k (hk : k < K),
        π (FreeGroup.of ⟨(p ⟨k, hk⟩, q ⟨k, hk⟩), hdiag k hk⟩) * prefP k hk = prefQ k hk := by
      intro k
      induction k with
      | zero =>
        intro hk
        exact hπ_tri hp0 (hdiag 0 hk) hq0 ht0
      | succ k ih =>
        intro hk
        obtain ⟨z, hzp0, hzp1, hzq0, hzq1⟩ := hquad ⟨k, by omega⟩
        have hdiag_cross : (U (p ⟨k, by omega⟩) ∩ U (q ⟨k + 1, hk⟩)).Nonempty := ⟨z, hzp0, hzq1⟩
        have htri1 : π (FreeGroup.of ⟨(p ⟨k + 1, hk⟩, q ⟨k + 1, hk⟩), hdiag (k + 1) hk⟩) *
            π (FreeGroup.of ⟨(p ⟨k, by omega⟩, p ⟨k + 1, hk⟩), hpadj ⟨k, by omega⟩⟩) =
            π (FreeGroup.of ⟨(p ⟨k, by omega⟩, q ⟨k + 1, hk⟩), hdiag_cross⟩) :=
          hπ_tri (hpadj ⟨k, by omega⟩) (hdiag (k + 1) hk) hdiag_cross ⟨z, ⟨hzp0, hzp1⟩, hzq1⟩
        have htri2 : π (FreeGroup.of ⟨(q ⟨k, by omega⟩, q ⟨k + 1, hk⟩), hqadj ⟨k, by omega⟩⟩) *
            π (FreeGroup.of ⟨(p ⟨k, by omega⟩, q ⟨k, by omega⟩), hdiag k (by omega)⟩) =
            π (FreeGroup.of ⟨(p ⟨k, by omega⟩, q ⟨k + 1, hk⟩), hdiag_cross⟩) :=
          hπ_tri (hdiag k (by omega)) (hqadj ⟨k, by omega⟩) hdiag_cross ⟨z, ⟨hzp0, hzq0⟩, hzq1⟩
        calc π (FreeGroup.of ⟨(p ⟨k + 1, hk⟩, q ⟨k + 1, hk⟩), hdiag (k + 1) hk⟩) * prefP (k + 1) hk
            = (π (FreeGroup.of ⟨(p ⟨k + 1, hk⟩, q ⟨k + 1, hk⟩), hdiag (k + 1) hk⟩) *
                π (FreeGroup.of ⟨(p ⟨k, by omega⟩, p ⟨k + 1, hk⟩), hpadj ⟨k, by omega⟩⟩)) *
                prefP k (by omega) := by dsimp only [prefP]; rw [mul_assoc]
          _ = π (FreeGroup.of ⟨(p ⟨k, by omega⟩, q ⟨k + 1, hk⟩), hdiag_cross⟩) *
                prefP k (by omega) := by rw [htri1]
          _ = (π (FreeGroup.of ⟨(q ⟨k, by omega⟩, q ⟨k + 1, hk⟩), hqadj ⟨k, by omega⟩⟩) *
                π (FreeGroup.of ⟨(p ⟨k, by omega⟩, q ⟨k, by omega⟩), hdiag k (by omega)⟩)) *
                prefP k (by omega) := by rw [← htri2]
          _ = π (FreeGroup.of ⟨(q ⟨k, by omega⟩, q ⟨k + 1, hk⟩), hqadj ⟨k, by omega⟩⟩) *
                (π (FreeGroup.of ⟨(p ⟨k, by omega⟩, q ⟨k, by omega⟩), hdiag k (by omega)⟩) *
                prefP k (by omega)) := by rw [mul_assoc]
          _ = prefQ (k + 1) hk := by rw [ih (by omega)]
    have htriEnd : π (FreeGroup.of ⟨(q ⟨K - 1, by omega⟩, a₀), hqL⟩) *
        π (FreeGroup.of ⟨(p ⟨K - 1, by omega⟩, q ⟨K - 1, by omega⟩), hdiag (K - 1) (by omega)⟩) =
        π (FreeGroup.of ⟨(p ⟨K - 1, by omega⟩, a₀), hpL⟩) :=
      hπ_tri (hdiag (K - 1) (by omega)) hqL hpL htL
    change π (FreeGroup.of ⟨(p ⟨K - 1, by omega⟩, a₀), hpL⟩) * prefP (K - 1) (by omega) =
      π (FreeGroup.of ⟨(q ⟨K - 1, by omega⟩, a₀), hqL⟩) * prefQ (K - 1) (by omega)
    rw [← hind (K - 1) (by omega), ← mul_assoc, htriEnd]
  -- Dyadic top-row cover of `iterTrans L v`: 15-line induction on `L`!
  let segWord (K : ℕ) (hK : 0 < K) (b : Fin K → Fin M)
      (hadj : ∀ j : Fin (K - 1), (U (b ⟨j.val, by omega⟩) ∩ U (b ⟨j.val + 1, by omega⟩)).Nonempty) : Q :=
    let pref : ∀ k : ℕ, k < K → Q := Nat.rec
      (fun _ => 1)
      (fun k ih hk =>
        π (FreeGroup.of ⟨(b ⟨k, by omega⟩, b ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩) * ih (by omega))
    pref (K - 1) (by omega)
  have hrow_eq_seg : ∀ (K : ℕ) (hK : 0 < K) (b : Fin K → Fin M)
      (hb0 : b ⟨0, hK⟩ = a₀) (hbL : b ⟨K - 1, by omega⟩ = a₀)
      (h0 : (U a₀ ∩ U (b ⟨0, hK⟩)).Nonempty) (hL : (U (b ⟨K - 1, by omega⟩) ∩ U a₀).Nonempty)
      (hadj : ∀ j : Fin (K - 1), (U (b ⟨j.val, by omega⟩) ∩ U (b ⟨j.val + 1, by omega⟩)).Nonempty),
      rowWord K hK b h0 hL hadj = segWord K hK b hadj := by
    intro K hK b hb0 hbL h0 hL hadj
    have hp0 : π (FreeGroup.of ⟨(a₀, b ⟨0, hK⟩), h0⟩) = 1 := by
      have : (⟨(a₀, b ⟨0, hK⟩), h0⟩ : E) = ⟨(a₀, a₀), hE_refl a₀⟩ := by
        apply Subtype.ext; exact Prod.ext rfl hb0
      rw [this]; exact hπ_refl a₀
    have hpL : π (FreeGroup.of ⟨(b ⟨K - 1, by omega⟩, a₀), hL⟩) = 1 := by
      have : (⟨(b ⟨K - 1, by omega⟩, a₀), hL⟩ : E) = ⟨(a₀, a₀), hE_refl a₀⟩ := by
        apply Subtype.ext; exact Prod.ext hbL rfl
      rw [this]; exact hπ_refl a₀
    have hpref : ∀ k (hk : k < K),
        (Nat.rec (fun _ => π (FreeGroup.of ⟨(a₀, b ⟨0, hK⟩), h0⟩))
          (fun k ih hk => π (FreeGroup.of ⟨(b ⟨k, by omega⟩, b ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩) * ih (by omega)) k hk : Q) =
        (Nat.rec (fun _ => (1 : Q))
          (fun k ih hk => π (FreeGroup.of ⟨(b ⟨k, by omega⟩, b ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩) * ih (by omega)) k hk : Q) := by
      intro k; induction k with
      | zero => intro _; exact hp0
      | succ k ih => intro hk; dsimp only; rw [ih (by omega)]
    dsimp only [rowWord, segWord]
    rw [hpL, one_mul, hpref (K - 1) (by omega)]
  have hdyadic_cover : ∀ {a b : Fin M} (nw : NerveWalk U a b) (m : ℕ) (hm : 0 < m),
      let K := 2 ^ (nw.len + 1) * m
      have hK : 0 < K := by positivity
      ∃ (bs : Fin K → Fin M)
        (hadj : ∀ j : Fin (K - 1), (U (bs ⟨j.val, by omega⟩) ∩ U (bs ⟨j.val + 1, by omega⟩)).Nonempty),
        bs ⟨0, hK⟩ = a ∧ bs ⟨K - 1, by omega⟩ = b ∧
        segWord K hK bs hadj = walkWord nw ∧
        ∀ (j : Fin K) (t : I), (j.val : ℝ) / (K : ℝ) ≤ (t : ℝ) →
          (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) → walkPath nw t ∈ U (bs j) := by
    intro a b nw
    induction nw with
    | nil =>
      intro m hm
      let K := 2 ^ 1 * m
      have hK : 0 < K := by positivity
      refine ⟨fun _ => a, fun _ => hE_refl a, rfl, rfl, ?_, ?_⟩
      · have h1 : ∀ k (hk : k < K),
            (Nat.rec (fun _ => (1 : Q))
              (fun k ih hk => π (FreeGroup.of ⟨(a, a), hE_refl a⟩) * ih (by omega)) k hk : Q) = 1 := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro hk; dsimp only; rw [ih (by omega), hπ_refl a, one_mul]
        exact h1 (K - 1) (by omega)
      · intro j t _ _
        exact (hU a).2.2
    | @snoc b c nw' hbc ih =>
      intro m hm
      let K0 := 2 ^ (nw'.len + 1) * m
      have hK0 : 0 < K0 := by positivity
      let K := 2 ^ ((nw'.snoc hbc).len + 1) * m
      have hK_eq : K = 2 * K0 := by
        dsimp [K, K0, NerveWalk.len]; ring
      have hK : 0 < K := by positivity
      have hK0_even : ∃ H, K0 = 2 * H ∧ 0 < H := ⟨2 ^ nw'.len * m, by dsimp [K0]; ring, by positivity⟩
      obtain ⟨H, hK0H, hHpos⟩ := hK0_even
      obtain ⟨b0, hadj0, hb0_start, hb0_end, hseg0, hcov0⟩ := ih m hm
      let bs : Fin K → Fin M := fun j =>
        if hj : j.val < K0 then b0 ⟨j.val, hj⟩
        else if j.val < K0 + H then b
        else c
      have hadj : ∀ j : Fin (K - 1), (U (bs ⟨j.val, by omega⟩) ∩ U (bs ⟨j.val + 1, by omega⟩)).Nonempty := by
        intro j
        by_cases h1 : j.val + 1 < K0
        · have h0 : j.val < K0 := by omega
          have hj0 : j.val < K0 - 1 := by omega
          simpa [bs, h0, h1] using hadj0 ⟨j.val, hj0⟩
        · by_cases h2 : j.val < K0
          · have hj_eq : j.val = K0 - 1 := by omega
            have hl : bs ⟨j.val, by omega⟩ = b := by
              simp only [bs, h2, ↓reduceDIte]
              simpa [hj_eq] using hb0_end
            have hr : bs ⟨j.val + 1, by omega⟩ = b := by
              simp only [bs, show ¬ j.val + 1 < K0 by omega, ↓reduceDIte,
                show j.val + 1 < K0 + H by omega, ↓reduceIte]
            rw [hl, hr]; exact hE_refl _
          · by_cases h3 : j.val + 1 < K0 + H
            · have hl : bs ⟨j.val, by omega⟩ = b := by
                simp only [bs, h2, ↓reduceDIte, show j.val < K0 + H by omega, ↓reduceIte]
              have hr : bs ⟨j.val + 1, by omega⟩ = b := by
                simp only [bs, show ¬ j.val + 1 < K0 by omega, ↓reduceDIte, h3, ↓reduceIte]
              rw [hl, hr]; exact hE_refl _
            · by_cases h4 : j.val < K0 + H
              · have hl : bs ⟨j.val, by omega⟩ = b := by
                  simp only [bs, h2, ↓reduceDIte, h4, ↓reduceIte]
                have hr : bs ⟨j.val + 1, by omega⟩ = c := by
                  simp only [bs, show ¬ j.val + 1 < K0 by omega, ↓reduceDIte, h3, ↓reduceIte]
                rw [hl, hr]; exact hbc
              · have hl : bs ⟨j.val, by omega⟩ = c := by
                  simp only [bs, h2, ↓reduceDIte, h4, ↓reduceIte]
                have hr : bs ⟨j.val + 1, by omega⟩ = c := by
                  simp only [bs, show ¬ j.val + 1 < K0 by omega, ↓reduceDIte, h3, ↓reduceIte]
                rw [hl, hr]; exact hE_refl _
      refine ⟨bs, hadj, ?_, ?_, ?_, ?_⟩
      · simp [bs, hK0, hb0_start]
      · change bs ⟨K - 1, by omega⟩ = c
        simp [bs, show ¬ K - 1 < K0 by omega, show ¬ K - 1 < K0 + H by omega]
      · let prefB : ∀ k : ℕ, k < K → Q := Nat.rec
          (fun _ => 1)
          (fun k ih hk =>
            π (FreeGroup.of ⟨(bs ⟨k, by omega⟩, bs ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩) * ih (by omega))
        let pref0 : ∀ k : ℕ, k < K0 → Q := Nat.rec
          (fun _ => 1)
          (fun k ih hk =>
            π (FreeGroup.of ⟨(b0 ⟨k, by omega⟩, b0 ⟨k + 1, hk⟩), hadj0 ⟨k, by omega⟩⟩) * ih (by omega))
        have hprefB_succ : ∀ k (hk : k + 1 < K),
            prefB (k + 1) hk =
              π (FreeGroup.of ⟨(bs ⟨k, by omega⟩, bs ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩) *
              prefB k (by omega) := fun _ _ => rfl
        have hpref0_succ : ∀ k (hk : k + 1 < K0),
            pref0 (k + 1) hk =
              π (FreeGroup.of ⟨(b0 ⟨k, by omega⟩, b0 ⟨k + 1, hk⟩), hadj0 ⟨k, by omega⟩⟩) *
              pref0 k (by omega) := fun _ _ => rfl
        have hpref0_eq : ∀ {a₁ a₂ : ℕ} (h1 : a₁ < K0) (h2 : a₂ < K0), a₁ = a₂ →
            pref0 a₁ h1 = pref0 a₂ h2 := by
          rintro a₁ _ h1 h2 rfl; rfl
        have hpref_le : ∀ k (hk : k < K0), prefB k (by omega) = pref0 k hk := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hk
            rw [hprefB_succ, hpref0_succ, ihk (by omega)]
            congr 3; apply Subtype.ext; apply Prod.ext <;> simp [bs, hk, show k < K0 by omega]
        have hpref_mid : ∀ k (hk : k < K0 + H), K0 - 1 ≤ k → prefB k (by omega) = pref0 (K0 - 1) (by omega) := by
          intro k
          induction k with
          | zero => intro _ hge; omega
          | succ k ihk =>
            intro hk hge
            by_cases heq : k + 1 = K0 - 1
            · rw [hpref_le (k + 1) (by omega)]; exact hpref0_eq _ _ heq
            · have hk_ge : K0 - 1 ≤ k := by omega
              rw [hprefB_succ, ihk (by omega) hk_ge]
              have hsame : bs ⟨k, by omega⟩ = b ∧ bs ⟨k + 1, by omega⟩ = b := by
                constructor
                · by_cases hlt : k < K0
                  · have : k = K0 - 1 := by omega
                    simp only [bs, hlt, ↓reduceDIte]; simpa [this] using hb0_end
                  · simp only [bs, hlt, ↓reduceDIte, show k < K0 + H by omega, ↓reduceIte]
                · simp only [bs, show ¬ k + 1 < K0 by omega, ↓reduceDIte, hk, ↓reduceIte]
              have he_refl : (⟨(bs ⟨k, by omega⟩, bs ⟨k + 1, by omega⟩), hadj ⟨k, by omega⟩⟩ : E) =
                  ⟨(b, b), hE_refl b⟩ := by
                apply Subtype.ext; exact Prod.ext hsame.1 hsame.2
              rw [he_refl, hπ_refl, one_mul]
        have hpref_hi : ∀ k (hk : k < K), K0 + H ≤ k →
            prefB k hk = π (FreeGroup.of ⟨(b, c), hbc⟩) * pref0 (K0 - 1) (by omega) := by
          intro k
          induction k with
          | zero => intro _ hge; omega
          | succ k ihk =>
            intro hk hge
            rw [hprefB_succ]
            by_cases heq : k + 1 = K0 + H
            · rw [hpref_mid k (by omega) (by omega)]
              have hl : bs ⟨k, by omega⟩ = b := by
                simp only [bs, show ¬ k < K0 by omega, ↓reduceDIte, show k < K0 + H by omega, ↓reduceIte]
              have hr : bs ⟨k + 1, hk⟩ = c := by
                simp only [bs, show ¬ k + 1 < K0 by omega, ↓reduceDIte, show ¬ k + 1 < K0 + H by omega, ↓reduceIte]
              have he_step : (⟨(bs ⟨k, by omega⟩, bs ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩ : E) =
                  ⟨(b, c), hbc⟩ := by
                apply Subtype.ext; exact Prod.ext hl hr
              rw [he_step]
            · rw [ihk (by omega) (by omega)]
              have hl : bs ⟨k, by omega⟩ = c := by
                simp only [bs, show ¬ k < K0 by omega, ↓reduceDIte, show ¬ k < K0 + H by omega, ↓reduceIte]
              have hr : bs ⟨k + 1, hk⟩ = c := by
                simp only [bs, show ¬ k + 1 < K0 by omega, ↓reduceDIte, show ¬ k + 1 < K0 + H by omega, ↓reduceIte]
              have he_refl : (⟨(bs ⟨k, by omega⟩, bs ⟨k + 1, hk⟩), hadj ⟨k, by omega⟩⟩ : E) =
                  ⟨(c, c), hE_refl c⟩ := by
                apply Subtype.ext; exact Prod.ext hl hr
              rw [he_refl, hπ_refl, one_mul]
        change prefB (K - 1) (by omega) = _
        rw [hpref_hi (K - 1) (by omega) (by omega)]
        change _ * segWord K0 hK0 b0 hadj0 = _
        rw [hseg0]; rfl
      · intro j t ht1 ht2
        change (j.val : ℝ) / (K : ℝ) ≤ (t : ℝ) at ht1
        change (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) at ht2
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
        have hK0_pos : (0 : ℝ) < (K0 : ℝ) := Nat.cast_pos.mpr hK0
        have hK_real : (K : ℝ) = 2 * (K0 : ℝ) := by exact_mod_cast hK_eq
        simp only [walkPath, NerveWalk.evalPath]
        rw [Path.trans_apply]
        by_cases hj1 : j.val < K0
        · have ht_half : (t : ℝ) ≤ 1 / 2 := by
            have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (K0 : ℝ) := by exact_mod_cast hj1
            have : ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 / 2 := by
              rw [hK_real, div_le_iff₀ (by positivity)]; linarith
            linarith
          simp only [ht_half]
          simp only [bs, hj1, ↓reduceDIte]
          apply hcov0 ⟨j.val, hj1⟩ ⟨2 * (t : ℝ), by constructor <;> linarith [t.2.1]⟩
          · change (j.val : ℝ) / (K0 : ℝ) ≤ 2 * (t : ℝ)
            rw [div_le_iff₀ hK0_pos]
            have h1 := (div_le_iff₀ hK_pos).mp ht1
            rw [hK_real] at h1
            linarith
          · change 2 * (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (K0 : ℝ)
            rw [le_div_iff₀ hK0_pos]
            have h2 := (le_div_iff₀ hK_pos).mp ht2
            rw [hK_real] at h2
            linarith
        · have ht_ge : 1 / 2 ≤ (t : ℝ) := by
            have hj_ge : (K0 : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hj1
            have : 1 / 2 ≤ (j.val : ℝ) / (K : ℝ) := by
              rw [le_div_iff₀ hK_pos, hK_real]; linarith
            linarith
          split_ifs with hle_half
          · have ht_eq : (t : ℝ) = 1 / 2 := le_antisymm hle_half ht_ge
            have hj_eq : j.val = K0 := by
              have h1 : (j.val : ℝ) / (K : ℝ) ≤ 1 / 2 := by linarith
              rw [div_le_iff₀ hK_pos, hK_real] at h1
              have : j.val ≤ K0 := by exact_mod_cast (by linarith : (j.val : ℝ) ≤ (K0 : ℝ))
              omega
            have h2t : ∀ h, (⟨2 * (t : ℝ), h⟩ : I) = 1 := fun _ =>
              Subtype.ext (by change 2 * (t : ℝ) = 1; linarith)
            rw [h2t, (walkPath nw').target]
            simp only [bs, hj1, ↓reduceDIte, show j.val < K0 + H by omega, ↓reduceIte]
            exact (hU b).2.2
          · by_cases hj2 : j.val < K0 + H
            · simp only [bs, hj1, ↓reduceDIte, hj2, ↓reduceIte]
              apply hedge_left ⟨(b, c), hbc⟩
              change 2 * (t : ℝ) - 1 ≤ 1 / 2
              have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ (K0 : ℝ) + (H : ℝ) := by exact_mod_cast hj2
              have hH_real : (K0 : ℝ) = 2 * (H : ℝ) := by exact_mod_cast hK0H
              have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
              have h2 := (le_div_iff₀ hK_pos).mp ht2
              rw [hK_real, hH_real] at h2
              nlinarith
            · simp only [bs, hj1, ↓reduceDIte, hj2, ↓reduceIte]
              apply hedge_right ⟨(b, c), hbc⟩
              change 1 / 2 ≤ 2 * (t : ℝ) - 1
              have hj_ge : (K0 : ℝ) + (H : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast Nat.le_of_not_lt hj2
              have hH_real : (K0 : ℝ) = 2 * (H : ℝ) := by exact_mod_cast hK0H
              have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
              have h1 := (div_le_iff₀ hK_pos).mp ht1
              rw [hK_real, hH_real] at h1
              nlinarith
  -- Now prove `φ.ker ≤ Subgroup.normalClosure Rall` using 2D Lebesgue grid + `hrow_eq_of_quads`!
  have hker_eq : φ.ker = Subgroup.normalClosure Rall := by
    apply le_antisymm
    · intro g hg
      rw [← QuotientGroup.eq_one_iff]
      change π g = 1
      obtain ⟨nw, hπg, hφg⟩ := hword_to_walk g
      let L := nw.len
      rw [hπg]
      have hnull : Path.Homotopic ((walkPath nw).cast hx0.symm hx0.symm)
          (Path.refl w) := by
        apply Path.Homotopic.Quotient.eq.mp
        rw [Path.Homotopic.Quotient.mk_refl]
        exact congrArg FundamentalGroup.toPath (hφg.symm.trans hg)
      obtain ⟨H⟩ := hnull
      -- 2D Lebesgue number lemma on `I × I`
      have hcov_sq : (⋃ a : Fin M, H ⁻¹' U a) = Set.univ := by
        ext st; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
        exact Set.mem_iUnion.mp (hU_univ.symm ▸ Set.mem_univ (H st))
      have hopen_sq : ∀ a : Fin M, IsOpen (H ⁻¹' U a) := fun a => (hU a).1.preimage H.continuous
      obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen_sq (by simp [hcov_sq])
      obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / δ)
      let m' := max m 1
      have hm' : 0 < m' := by omega
      let K := 2 ^ (L + 1) * m'
      have hK : 0 < K := by positivity
      have hK_inv : 1 / (K : ℝ) < δ := by
        have hle_m : (m : ℝ) ≤ (K : ℝ) := by
          have : m ≤ m' := le_max_left m 1
          have : m' ≤ K := Nat.le_mul_of_pos_left m' (by positivity)
          exact_mod_cast le_trans ‹m ≤ m'› this
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
        rw [div_lt_iff₀ hK_pos]
        have := (div_lt_iff₀ hδ).mp hm_gt
        nlinarith
      -- Assign `grid i j : Fin M` covering the square `[i/K, (i+1)/K] × [j/K, (j+1)/K]`
      have hgrid_ex : ∀ i j : Fin K, ∃ a : Fin M,
          ∀ s t : I, (i.val : ℝ) / (K : ℝ) ≤ (s : ℝ) → (s : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / (K : ℝ) →
            (j.val : ℝ) / (K : ℝ) ≤ (t : ℝ) → (t : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) →
            H (s, t) ∈ U a := by
        intro i j
        let s0 : I := ⟨(i.val : ℝ) / (K : ℝ), by
          have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
          exact ⟨div_nonneg (Nat.cast_nonneg _) hKp.le,
            (div_le_one hKp).mpr (by exact_mod_cast i.isLt.le)⟩⟩
        let t0 : I := ⟨(j.val : ℝ) / (K : ℝ), by
          have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
          exact ⟨div_nonneg (Nat.cast_nonneg _) hKp.le,
            (div_le_one hKp).mpr (by exact_mod_cast j.isLt.le)⟩⟩
        obtain ⟨a, ha⟩ := hleb (s0, t0) (Set.mem_univ _)
        refine ⟨a, fun s t hs1 hs2 ht1 ht2 => ha ?_⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hstep_s : ((i.val + 1 : ℕ) : ℝ) / (K : ℝ) - (i.val : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
          push_cast; ring
        have hstep_t : ((j.val + 1 : ℕ) : ℝ) / (K : ℝ) - (j.val : ℝ) / (K : ℝ) = 1 / (K : ℝ) := by
          push_cast; ring
        constructor
        · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by change 0 ≤ (s : ℝ) - (i.val : ℝ) / (K : ℝ); linarith)]
          change (s : ℝ) - (i.val : ℝ) / (K : ℝ) < δ; linarith
        · rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by change 0 ≤ (t : ℝ) - (j.val : ℝ) / (K : ℝ); linarith)]
          change (t : ℝ) - (j.val : ℝ) / (K : ℝ) < δ; linarith
      choose grid hgrid using hgrid_ex
      -- Helper points on grid
      let pt (k : ℕ) (hk : k ≤ K) : I := ⟨(k : ℝ) / (K : ℝ), by
        have hKp : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        exact ⟨div_nonneg (Nat.cast_nonneg _) hKp.le, (div_le_one hKp).mpr (by exact_mod_cast hk)⟩⟩
      have hpt0 : pt 0 (Nat.zero_le K) = 0 := Subtype.ext (by simp [pt])
      have hptK : pt K le_rfl = 1 := Subtype.ext (by simp [pt, div_self (Nat.cast_ne_zero (R := ℝ).mpr hK.ne')])
      have hgrid_pt : ∀ (i j : Fin K) (si sj : ℕ) (hsi : si = i.val ∨ si = i.val + 1)
          (hsj : sj = j.val ∨ sj = j.val + 1),
          H (pt si (by omega), pt sj (by omega)) ∈ U (grid i j) := by
        intro i j si sj hsi hsj
        apply hgrid i j
        · rcases hsi with rfl | rfl
          · exact le_rfl
          · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg _)
        · rcases hsi with rfl | rfl
          · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg _)
          · exact le_rfl
        · rcases hsj with rfl | rfl
          · exact le_rfl
          · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg _)
        · rcases hsj with rfl | rfl
          · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg _)
          · exact le_rfl
      -- Well-formedness of every row `grid i`
      have hrow0 : ∀ i : Fin K, (U a₀ ∩ U (grid i ⟨0, hK⟩)).Nonempty := fun i => by
        refine ⟨w, hx0 ▸ (hU a₀).2.2, ?_⟩
        have hmem := hgrid_pt i ⟨0, hK⟩ i.val 0 (Or.inl rfl) (Or.inl rfl)
        rwa [hpt0, H.source] at hmem
      have hrowL : ∀ i : Fin K, (U (grid i ⟨K - 1, by omega⟩) ∩ U a₀).Nonempty := fun i => by
        refine ⟨w, ?_, hx0 ▸ (hU a₀).2.2⟩
        have hmem := hgrid_pt i ⟨K - 1, by omega⟩ i.val K (Or.inl rfl) (Or.inr (by dsimp; omega))
        rwa [hptK, H.target] at hmem
      have hrowAdj : ∀ (i : Fin K) (j : Fin (K - 1)),
          (U (grid i ⟨j.val, by omega⟩) ∩ U (grid i ⟨j.val + 1, by omega⟩)).Nonempty := fun i j =>
        ⟨H (pt i.val (by omega), pt (j.val + 1) (by omega)),
          hgrid_pt i ⟨j.val, by omega⟩ i.val (j.val + 1) (Or.inl rfl) (Or.inr rfl),
          hgrid_pt i ⟨j.val + 1, by omega⟩ i.val (j.val + 1) (Or.inl rfl) (Or.inl rfl)⟩
      -- Step A: all rows equal: `row (grid 0) = row (grid (K - 1))`
      have hrows_eq : ∀ i (hi : i < K),
          rowWord K hK (grid ⟨0, hK⟩) (hrow0 _) (hrowL _) (hrowAdj _) =
          rowWord K hK (grid ⟨i, hi⟩) (hrow0 _) (hrowL _) (hrowAdj _) := by
        intro i
        induction i with
        | zero => intro _; rfl
        | succ i ihi =>
          intro hi
          rw [ihi (by omega)]
          apply hrow_eq_of_quads
          · refine ⟨w, ⟨hx0 ▸ (hU a₀).2.2, ?_⟩, ?_⟩
            · have hm := hgrid_pt ⟨i, by omega⟩ ⟨0, hK⟩ (i + 1) 0 (Or.inr rfl) (Or.inl rfl)
              rwa [hpt0, H.source] at hm
            · have hm := hgrid_pt ⟨i + 1, hi⟩ ⟨0, hK⟩ (i + 1) 0 (Or.inl rfl) (Or.inl rfl)
              rwa [hpt0, H.source] at hm
          · refine ⟨w, ⟨?_, ?_⟩, hx0 ▸ (hU a₀).2.2⟩
            · have hm := hgrid_pt ⟨i, by omega⟩ ⟨K - 1, by omega⟩ (i + 1) K (Or.inr rfl) (Or.inr (by dsimp; omega))
              rwa [hptK, H.target] at hm
            · have hm := hgrid_pt ⟨i + 1, hi⟩ ⟨K - 1, by omega⟩ (i + 1) K (Or.inl rfl) (Or.inr (by dsimp; omega))
              rwa [hptK, H.target] at hm
          · intro j
            exact ⟨H (pt (i + 1) (by omega), pt (j.val + 1) (by omega)),
              hgrid_pt ⟨i, by omega⟩ ⟨j.val, by omega⟩ (i + 1) (j.val + 1) (Or.inr rfl) (Or.inr rfl),
              hgrid_pt ⟨i, by omega⟩ ⟨j.val + 1, by omega⟩ (i + 1) (j.val + 1) (Or.inr rfl) (Or.inl rfl),
              hgrid_pt ⟨i + 1, hi⟩ ⟨j.val, by omega⟩ (i + 1) (j.val + 1) (Or.inl rfl) (Or.inr rfl),
              hgrid_pt ⟨i + 1, hi⟩ ⟨j.val + 1, by omega⟩ (i + 1) (j.val + 1) (Or.inl rfl) (Or.inl rfl)⟩
      -- Step B: bottom row `grid (K - 1)` equals constant `a₀` row = 1
      have hbot_one : rowWord K hK (grid ⟨K - 1, by omega⟩) (hrow0 _) (hrowL _) (hrowAdj _) = 1 := by
        have hconst_eq : rowWord K hK (grid ⟨K - 1, by omega⟩) (hrow0 _) (hrowL _) (hrowAdj _) =
            rowWord K hK (fun _ => a₀) (hE_refl a₀) (hE_refl a₀) (fun _ => hE_refl a₀) := by
          refine hrow_eq_of_quads K hK (grid ⟨K - 1, by omega⟩) (fun _ => a₀)
            (hrow0 _) (hrowL _) (hrowAdj _) (hE_refl a₀) (hE_refl a₀) (fun _ => hE_refl a₀) ?_ ?_ ?_
          · refine ⟨w, ⟨hx0 ▸ (hU a₀).2.2, ?_⟩, hx0 ▸ (hU a₀).2.2⟩
            have hm := hgrid_pt ⟨K - 1, by omega⟩ ⟨0, hK⟩ K 0 (Or.inr (by dsimp; omega)) (Or.inl rfl)
            rwa [hptK, H.apply_one] at hm
          · refine ⟨w, ⟨?_, hx0 ▸ (hU a₀).2.2⟩, hx0 ▸ (hU a₀).2.2⟩
            have hm := hgrid_pt ⟨K - 1, by omega⟩ ⟨K - 1, by omega⟩ K K (Or.inr (by dsimp; omega)) (Or.inr (by dsimp; omega))
            rwa [hptK, H.apply_one] at hm
          · intro j
            refine ⟨w, ?_, ?_, hx0 ▸ (hU a₀).2.2, hx0 ▸ (hU a₀).2.2⟩
            · have hm := hgrid_pt ⟨K - 1, by omega⟩ ⟨j.val, by omega⟩ K (j.val + 1) (Or.inr (by dsimp; omega)) (Or.inr rfl)
              rwa [hptK, H.apply_one] at hm
            · have hm := hgrid_pt ⟨K - 1, by omega⟩ ⟨j.val + 1, by omega⟩ K (j.val + 1) (Or.inr (by dsimp; omega)) (Or.inl rfl)
              rwa [hptK, H.apply_one] at hm
        rw [hconst_eq, hrow_eq_seg K hK (fun _ => a₀) rfl rfl (hE_refl a₀) (hE_refl a₀) (fun _ => hE_refl a₀)]
        have h1 : ∀ k (hk : k < K),
            (Nat.rec (fun _ => (1 : Q))
              (fun k ih hk => π (FreeGroup.of ⟨(a₀, a₀), hE_refl a₀⟩) * ih (by omega)) k hk : Q) = 1 := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ih => intro hk; dsimp only; rw [ih (by omega), hπ_refl a₀, one_mul]
        exact h1 (K - 1) (by omega)
      -- Step C: top row `grid 0` equals dyadic cover `bs`, which equals `walkWord nw`!
      obtain ⟨bs, hadj_b, hb0, hbL, hseg_b, hcov_b⟩ := hdyadic_cover nw m' hm'
      have htop_eq : walkWord nw =
          rowWord K hK (grid ⟨0, hK⟩) (hrow0 _) (hrowL _) (hrowAdj _) := by
        rw [← hseg_b, ← hrow_eq_seg K hK bs hb0 hbL
          (by rw [hb0]; exact hE_refl a₀) (by rw [hbL]; exact hE_refl a₀) hadj_b]
        apply hrow_eq_of_quads
        · refine ⟨w, ⟨hx0 ▸ (hU a₀).2.2, by rw [hb0]; exact hx0 ▸ (hU a₀).2.2⟩, ?_⟩
          have hm := hgrid_pt ⟨0, hK⟩ ⟨0, hK⟩ 0 0 (Or.inl rfl) (Or.inl rfl)
          rwa [hpt0, H.source] at hm
        · refine ⟨w, ⟨by rw [hbL]; exact hx0 ▸ (hU a₀).2.2, ?_⟩, hx0 ▸ (hU a₀).2.2⟩
          have hm := hgrid_pt ⟨0, hK⟩ ⟨K - 1, by omega⟩ 0 K (Or.inl rfl) (Or.inr (by dsimp; omega))
          rwa [hptK, H.target] at hm
        · intro j
          have hj_lt : j.val < K - 1 := j.isLt
          have hK_def : K = 2 ^ (nw.len + 1) * m' := rfl
          let tj := pt (j.val + 1) (by omega)
          have hH0 : H (0, tj) = walkPath nw tj := H.apply_zero tj
          refine ⟨walkPath nw tj, ?_, ?_, ?_, ?_⟩
          · exact hcov_b ⟨j.val, by omega⟩ tj
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg _)) le_rfl
          · exact hcov_b ⟨j.val + 1, by omega⟩ tj le_rfl
              (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ _) (Nat.cast_nonneg _))
          · have hm := hgrid_pt ⟨0, hK⟩ ⟨j.val, by omega⟩ 0 (j.val + 1) (Or.inl rfl) (Or.inr rfl)
            rwa [hpt0, hH0] at hm
          · have hm := hgrid_pt ⟨0, hK⟩ ⟨j.val + 1, by omega⟩ 0 (j.val + 1) (Or.inl rfl) (Or.inl rfl)
            rwa [hpt0, hH0] at hm
      rw [htop_eq, hrows_eq (K - 1) (by omega), hbot_one]
    · exact Subgroup.normalClosure_le_normal hR_ker
  -- Reindex finite types `E ≃ Fin m` and `Rall ≃ Fin r`
  have : Fintype E := Fintype.ofFinite E
  let eE : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  let : Fintype Rall := hR_fin.fintype
  let eR : Fin (Fintype.card Rall) ≃ Rall := (Fintype.equivFin Rall).symm
  let iso : FreeGroup (Fin (Fintype.card E)) ≃* FreeGroup E := FreeGroup.freeGroupCongr eE
  let φ' : FreeGroup (Fin (Fintype.card E)) →* FundamentalGroup W w := φ.comp iso.toMonoidHom
  let R' : Fin (Fintype.card Rall) → FreeGroup (Fin (Fintype.card E)) := fun k => iso.symm (eR k).1
  refine ⟨Fintype.card E, Fintype.card Rall, φ', R', hφ_surj.comp iso.surjective, ?_⟩
  have hrange : Set.range R' = iso.symm '' Rall := by
    ext x; simp only [Set.mem_range, Set.mem_image, R']
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨(eR k).1, (eR k).2, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨eR.symm ⟨y, hy⟩, by simp⟩
  rw [hrange]
  ext x
  simp only [MonoidHom.mem_ker, φ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have h1 : φ (iso x) = 1 ↔ iso x ∈ Subgroup.normalClosure Rall := by
    rw [← hker_eq]; rfl
  rw [h1]
  have hmap : Subgroup.map iso.symm.toMonoidHom (Subgroup.normalClosure Rall) =
      Subgroup.normalClosure (iso.symm '' Rall) :=
    Subgroup.map_normalClosure Rall iso.symm.toMonoidHom iso.symm.surjective
  constructor
  · intro hx
    rw [← hmap]
    exact ⟨iso x, hx, iso.symm_apply_apply x⟩
  · intro hx
    rw [← hmap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = iso x := by rw [← hyx]; exact (iso.apply_symm_apply y).symm
    rwa [← this]

end NervePresentation

/-! ## Part 3: Clear-denominators torsion theorem and unconditional `Finite (H₁ W)` -/

section ClearDenominators

open scoped Simplicial

abbrev sChainsR (R : Type) [CommRing R] (W : Type) [TopologicalSpace W] :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  (TopCat.toSSet.obj (TopCat.of W)).chainComplex (ModuleCat.of R R)

abbrev sSimplex (W : Type) [TopologicalSpace W] (n : ℕ) :=
  (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌

def finsuppIso (R : Type) [CommRing R] (W : Type) [TopologicalSpace W] (k : ℕ) :
    (sChainsR R W).X k ≅ ModuleCat.of R (sSimplex W k →₀ R) :=
  IsColimit.coconePointUniqueUpToIso
    ((TopCat.toSSet.obj (TopCat.of W)).isColimitChainComplexXCofan (ModuleCat.of R R) k)
    (ModuleCat.finsuppCoconeIsColimit R R (sSimplex W k))

lemma ι_finsuppIso_hom (R : Type) [CommRing R] (W : Type) [TopologicalSpace W] (k : ℕ)
    (s : sSimplex W k) :
    ((TopCat.toSSet.obj (TopCat.of W)).ιChainComplex s ≫ (finsuppIso R W k).hom).hom (1 : R) =
      Finsupp.single s (1 : R) := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    ((TopCat.toSSet.obj (TopCat.of W)).isColimitChainComplexXCofan (ModuleCat.of R R) k)
    (ModuleCat.finsuppCoconeIsColimit R R (sSimplex W k)) ⟨s⟩
  exact congrArg (fun m => m.hom (1 : R)) h

def d1Finsupp (R : Type) [CommRing R] (W : Type) [TopologicalSpace W] :
    (sSimplex W 1 →₀ R) →ₗ[R] (sSimplex W 0 →₀ R) :=
  Finsupp.lsum R fun s =>
    LinearMap.toSpanSingleton R _
      (Finsupp.single ((TopCat.toSSet.obj (TopCat.of W)).δ 0 s) (1 : R) -
       Finsupp.single ((TopCat.toSSet.obj (TopCat.of W)).δ 1 s) (1 : R))

def d2Finsupp (R : Type) [CommRing R] (W : Type) [TopologicalSpace W] :
    (sSimplex W 2 →₀ R) →ₗ[R] (sSimplex W 1 →₀ R) :=
  Finsupp.lsum R fun τ =>
    LinearMap.toSpanSingleton R _
      (Finsupp.single ((TopCat.toSSet.obj (TopCat.of W)).δ 0 τ) (1 : R) -
       Finsupp.single ((TopCat.toSSet.obj (TopCat.of W)).δ 1 τ) (1 : R) +
       Finsupp.single ((TopCat.toSSet.obj (TopCat.of W)).δ 2 τ) (1 : R))

lemma d1_finsuppIso (R : Type) [CommRing R] (W : Type) [TopologicalSpace W] :
    (sChainsR R W).d 1 0 ≫ (finsuppIso R W 0).hom =
      (finsuppIso R W 1).hom ≫ ModuleCat.ofHom (d1Finsupp R W) := by
  apply SSet.chainComplex_hom_ext
  intro s
  ext1; apply LinearMap.ext_ring
  rw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_two, ← Category.assoc]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Preadditive.add_comp, Preadditive.neg_comp, ModuleCat.hom_add, ModuleCat.hom_neg,
    LinearMap.add_apply, LinearMap.neg_apply]
  conv_rhs => rw [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_ofHom]
  rw [ι_finsuppIso_hom, ι_finsuppIso_hom, ι_finsuppIso_hom]
  simp [d1Finsupp, sub_eq_add_neg]

lemma d2_finsuppIso (R : Type) [CommRing R] (W : Type) [TopologicalSpace W] :
    (sChainsR R W).d 2 1 ≫ (finsuppIso R W 1).hom =
      (finsuppIso R W 2).hom ≫ ModuleCat.ofHom (d2Finsupp R W) := by
  apply SSet.chainComplex_hom_ext
  intro τ
  ext1; apply LinearMap.ext_ring
  rw [← Category.assoc, SSet.ιChainComplex_d, Fin.sum_univ_three, ← Category.assoc]
  simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_one_zsmul,
    Fin.val_two, even_two, Even.neg_pow, one_pow, one_zsmul,
    Preadditive.add_comp, Preadditive.neg_comp, ModuleCat.hom_add, ModuleCat.hom_neg,
    LinearMap.add_apply, LinearMap.neg_apply]
  conv_rhs => rw [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_ofHom]
  rw [ι_finsuppIso_hom, ι_finsuppIso_hom, ι_finsuppIso_hom, ι_finsuppIso_hom]
  simp [d2Finsupp, sub_eq_add_neg]

/-- Every integral 1-homology class of a rationally acyclic space is torsion
(elementary clear-denominators proof directly on singular chains). -/
theorem h1_torsion_of_rationallyAcyclic (W : Type) [TopologicalSpace W]
    (hW : RationallyAcyclic W) (x : H₁ W) :
    ∃ D : ℕ, 0 < D ∧ D • x = 0 := by
  classical
  -- Use `sc' 2 1 0` to identify `H₁ W` with `ker d₁ / im d₂`
  let isoZ := (HomologicalComplex.natIsoSc' (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) 2 1 0
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)).app (sChainsR ℤ W)
  let eHZ : (sChainsR ℤ W).homology 1 ≅ ((sChainsR ℤ W).sc' 2 1 0).moduleCatLeftHomologyData.H :=
    ShortComplex.homologyMapIso isoZ ≪≫ ((sChainsR ℤ W).sc' 2 1 0).moduleCatHomologyIso
  let isoQ := (HomologicalComplex.natIsoSc' (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) 2 1 0
    ((ComplexShape.down ℕ).prev_eq' rfl) ((ComplexShape.down ℕ).next_eq' rfl)).app (sChainsR ℚ W)
  let eHQ : (sChainsR ℚ W).homology 1 ≅ ((sChainsR ℚ W).sc' 2 1 0).moduleCatLeftHomologyData.H :=
    ShortComplex.homologyMapIso isoQ ≪≫ ((sChainsR ℚ W).sc' 2 1 0).moduleCatHomologyIso
  -- Lift `x` to a 1-cycle `z_cyc ∈ K` via `moduleCatLeftHomologyData.π` (zero Module diamond!)
  let x' : ↥((sChainsR ℤ W).homology 1) := x
  let S_Z := (sChainsR ℤ W).sc' 2 1 0
  let dZ := S_Z.moduleCatLeftHomologyData
  have hπ_surj : Function.Surjective dZ.π.hom :=
    (ModuleCat.epi_iff_surjective dZ.π).mp inferInstance
  obtain ⟨z_cyc, hzx⟩ := hπ_surj (eHZ.hom.hom x')
  let z0 : (sChainsR ℤ W).X 1 := dZ.i.hom z_cyc
  have hz0 : ((sChainsR ℤ W).d 1 0).hom z0 = 0 := by
    have hwi := congrArg (fun m : dZ.K ⟶ S_Z.X₃ => m.hom z_cyc) dZ.wi
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at hwi
    exact hwi
  let zZ : sSimplex W 1 →₀ ℤ := (finsuppIso ℤ W 1).hom.hom z0
  have hzZ_cyc : d1Finsupp ℤ W zZ = 0 := by
    have h1 := congrArg (fun m : (sChainsR ℤ W).X 1 ⟶ ModuleCat.of ℤ (sSimplex W 0 →₀ ℤ) => m.hom z0)
      (d1_finsuppIso ℤ W)
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, hz0, map_zero] at h1
    exact h1.symm
  -- Map `zZ` to `zQ : sSimplex W 1 →₀ ℚ`
  let castF {k : ℕ} : (sSimplex W k →₀ ℤ) →+ (sSimplex W k →₀ ℚ) :=
    Finsupp.mapRange.addMonoidHom (Int.castAddHom ℚ)
  have hcast_d1 : ∀ c : sSimplex W 1 →₀ ℤ, castF (d1Finsupp ℤ W c) = d1Finsupp ℚ W (castF c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single s n =>
      simp only [castF, d1Finsupp, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        Int.coe_castAddHom, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, smul_sub,
        Finsupp.smul_single, smul_eq_mul, mul_one, map_sub]
  have hcast_d2 : ∀ c : sSimplex W 2 →₀ ℤ, castF (d2Finsupp ℤ W c) = d2Finsupp ℚ W (castF c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single τ n =>
      simp only [castF, d2Finsupp, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
        Int.coe_castAddHom, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, smul_add, smul_sub,
        Finsupp.smul_single, smul_eq_mul, mul_one, map_add, map_sub]
  let zQ : sSimplex W 1 →₀ ℚ := castF zZ
  have hzQ_cyc : d1Finsupp ℚ W zQ = 0 := by
    rw [← hcast_d1, hzZ_cyc, map_zero]
  -- Pull `zQ` back to `ker ((sChainsR ℚ W).d 1 0)`
  let zQ0 : (sChainsR ℚ W).X 1 := (finsuppIso ℚ W 1).inv.hom zQ
  have hzQ0_cyc : ((sChainsR ℚ W).d 1 0).hom zQ0 = 0 := by
    have h1 := congrArg (fun m : (sChainsR ℚ W).X 1 ⟶ ModuleCat.of ℚ (sSimplex W 0 →₀ ℚ) => m.hom zQ0)
      (d1_finsuppIso ℚ W)
    have hinv : (finsuppIso ℚ W 1).hom.hom zQ0 = zQ := by
      change ((finsuppIso ℚ W 1).inv ≫ (finsuppIso ℚ W 1).hom).hom zQ = zQ
      rw [Iso.inv_hom_id]; rfl
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, hinv, hzQ_cyc] at h1
    have hinj : Function.Injective (finsuppIso ℚ W 0).hom.hom :=
      (ModuleCat.mono_iff_injective (finsuppIso ℚ W 0).hom).mp inferInstance
    exact hinj (h1.trans (map_zero _).symm)
  -- Since `RationallyAcyclic W`, `H₁(W; ℚ)` is `Subsingleton`, so `zQ0 ∈ im(d 2 1)`!
  have : Subsingleton ↥((sChainsR ℚ W).homology 1) := hW 0
  have hq0 : Submodule.Quotient.mk (p := LinearMap.range ((sChainsR ℚ W).sc' 2 1 0).moduleCatToCycles)
      ⟨zQ0, hzQ0_cyc⟩ = 0 := by
    have hsubH : Subsingleton (↥(ModuleCat.Hom.hom ((sChainsR ℚ W).sc' 2 1 0).g).ker ⧸
        LinearMap.range ((sChainsR ℚ W).sc' 2 1 0).moduleCatToCycles) :=
      Equiv.subsingleton
        { toFun := eHQ.inv.hom
          invFun := eHQ.hom.hom
          left_inv := fun a => by change (eHQ.inv ≫ eHQ.hom).hom a = a; rw [Iso.inv_hom_id]; rfl
          right_inv := fun a => by change (eHQ.hom ≫ eHQ.inv).hom a = a; rw [Iso.hom_inv_id]; rfl }
    exact @Subsingleton.elim _ hsubH _ _
  rw [Submodule.Quotient.mk_eq_zero] at hq0
  obtain ⟨bQ0, hbQ0⟩ := hq0
  let bQ : sSimplex W 2 →₀ ℚ := (finsuppIso ℚ W 2).hom.hom bQ0
  have hbQ_eq : d2Finsupp ℚ W bQ = zQ := by
    have h1 := congrArg (fun m : (sChainsR ℚ W).X 2 ⟶ ModuleCat.of ℚ (sSimplex W 1 →₀ ℚ) => m.hom bQ0)
      (d2_finsuppIso ℚ W)
    have hb2 : ((sChainsR ℚ W).d 2 1).hom bQ0 = zQ0 := congrArg Subtype.val hbQ0
    have hinv : (finsuppIso ℚ W 1).hom.hom zQ0 = zQ := by
      change ((finsuppIso ℚ W 1).inv ≫ (finsuppIso ℚ W 1).hom).hom zQ = zQ
      rw [Iso.inv_hom_id]; rfl
    change (finsuppIso ℚ W 1).hom.hom (((sChainsR ℚ W).d 2 1).hom bQ0) = d2Finsupp ℚ W bQ at h1
    rw [hb2, hinv] at h1
    exact h1.symm
  -- Clear denominators of `bQ` over its finite support!
  let D : ℕ := ∏ τ ∈ bQ.support, (bQ τ).den
  have hD_pos : 0 < D := Finset.prod_pos fun τ _ => (bQ τ).pos
  let bZ : sSimplex W 2 →₀ ℤ :=
    Finsupp.onFinset bQ.support
      (fun τ => ((D / (bQ τ).den : ℕ) : ℤ) * (bQ τ).num)
      (fun τ hτ => by
        by_contra hnot
        have h0 : bQ τ = 0 := Finsupp.notMem_support_iff.mp hnot
        simp [h0] at hτ)
  have hcast_bZ : castF bZ = (D : ℚ) • bQ := by
    ext τ
    change ((bZ τ : ℤ) : ℚ) = (D : ℚ) * bQ τ
    by_cases hτ : τ ∈ bQ.support
    · simp only [bZ, Finsupp.onFinset_apply, Int.cast_mul, Int.cast_natCast]
      have hdvd : (bQ τ).den ∣ D := Finset.dvd_prod_of_mem (fun s => (bQ s).den) hτ
      have hden_ne : ((bQ τ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (bQ τ).pos.ne'
      have hmul : ((D / (bQ τ).den : ℕ) : ℚ) * ((bQ τ).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      conv_rhs => rw [← Rat.num_div_den (bQ τ)]
      rw [← hmul]
      field_simp [hden_ne]
    · have h0 : bQ τ = 0 := Finsupp.notMem_support_iff.mp hτ
      simp [bZ, h0]
  have hd2_bZ : d2Finsupp ℤ W bZ = D • zZ := by
    have hQ : castF (d2Finsupp ℤ W bZ) = castF (D • zZ) := by
      rw [hcast_d2, hcast_bZ, map_smul, hbQ_eq, map_nsmul]
      ext s
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, zQ]
    ext s
    have hs := congrArg (fun f : sSimplex W 1 →₀ ℚ => f s) hQ
    exact Int.cast_injective hs
  -- Transport back to `H₁ W`
  let bZ0 : (sChainsR ℤ W).X 2 := (finsuppIso ℤ W 2).inv.hom bZ
  have hd2_bZ0 : ((sChainsR ℤ W).d 2 1).hom bZ0 = D • z0 := by
    have h1 := congrArg (fun m : (sChainsR ℤ W).X 2 ⟶ ModuleCat.of ℤ (sSimplex W 1 →₀ ℤ) => m.hom bZ0)
      (d2_finsuppIso ℤ W)
    have hinv : (finsuppIso ℤ W 2).hom.hom bZ0 = bZ := by
      change ((finsuppIso ℤ W 2).inv ≫ (finsuppIso ℤ W 2).hom).hom bZ = bZ
      rw [Iso.inv_hom_id]; rfl
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.coe_comp,
      Function.comp_apply, hinv, hd2_bZ] at h1
    have hD_hom : (finsuppIso ℤ W 1).hom.hom (D • z0) = D • zZ := map_nsmul _ D z0
    have hinj : Function.Injective (finsuppIso ℤ W 1).hom.hom :=
      (ModuleCat.mono_iff_injective (finsuppIso ℤ W 1).hom).mp inferInstance
    exact hinj (h1.trans hD_hom.symm)
  refine ⟨D, hD_pos, ?_⟩
  have hf'_eq : dZ.f'.hom bZ0 = D • z_cyc := by
    apply (ModuleCat.mono_iff_injective dZ.i).mp inferInstance
    rw [map_nsmul]
    have hfi : dZ.i.hom (dZ.f'.hom bZ0) = ((sChainsR ℤ W).d 2 1).hom bZ0 :=
      congrArg (fun m : S_Z.X₁ ⟶ S_Z.X₂ => m.hom bZ0) dZ.f'_i
    exact hfi.trans hd2_bZ0
  have hDx : eHZ.hom.hom (D • x') = 0 := by
    rw [map_nsmul, ← hzx, ← map_nsmul, ← hf'_eq]
    have hfπ : dZ.π.hom (dZ.f'.hom bZ0) = 0 :=
      congrArg (fun m : S_Z.X₁ ⟶ dZ.H => m.hom bZ0) dZ.f'_π
    exact hfπ
  have hinj : Function.Injective eHZ.hom.hom :=
    (ModuleCat.mono_iff_injective eHZ.hom).mp inferInstance
  exact hinj (hDx.trans (map_zero _).symm)

/-- Every finitely generated torsion abelian group is finite. -/
theorem finite_of_fg_of_torsion {G : Type} [AddCommGroup G] [hfg : AddGroup.FG G]
    (htor : ∀ x : G, ∃ D : ℕ, 0 < D ∧ D • x = 0) : Finite G := by
  classical
  obtain ⟨_, S, _, hS⟩ := AddGroup.fg_iff'.mp hfg
  choose D hD_pos hD_zero using htor
  let M : ℕ := ∏ s ∈ S, D s
  have hM_pos : 0 < M := Finset.prod_pos fun s _ => hD_pos s
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hM_ann : ∀ x : G, M • x = 0 := by
    intro x
    have hx : x ∈ AddSubgroup.closure (S : Set G) := hS.symm ▸ AddSubgroup.mem_top x
    refine AddSubgroup.closure_induction ?_ (by simp) (fun a b _ _ ha hb => by rw [nsmul_add, ha, hb, add_zero])
      (fun a _ ha => by rw [smul_neg, ha, neg_zero]) hx
    intro s hs
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem D hs
    dsimp only [M]
    rw [hk, mul_nsmul, hD_zero s, smul_zero]
  -- Surjection from finite type `(S → ZMod M)` onto `G`
  let f : (S → ZMod M) → G := fun c => ∑ s : S, (c s).val • s.1
  have hf_surj : Function.Surjective f := by
    intro x
    have hmem : x ∈ AddSubgroup.closure (S : Set G) := hS.symm ▸ AddSubgroup.mem_top x
    have hrange : ∀ y ∈ AddSubgroup.closure (S : Set G), ∃ c : S → ZMod M, f c = y := by
      intro y hy
      refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hy
      · intro s hs
        refine ⟨Function.update 0 ⟨s, hs⟩ (1 : ZMod M), ?_⟩
        dsimp only [f]
        rw [Finset.sum_eq_single ⟨s, hs⟩]
        · simp only [Function.update_self]
          by_cases hM1 : M = 1
          · have h1 : s = 0 := by simpa [hM1] using hM_ann s
            have h0 : (1 : ZMod M).val = 0 := by rw [← Nat.cast_one (R := ZMod M), ZMod.val_natCast, hM1]
            rw [h0, zero_nsmul, h1]
          · have : Fact (1 < M) := ⟨by omega⟩
            simp [ZMod.val_one]
        · intro b _ hb; simp [Function.update_of_ne hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · exact ⟨0, by simp [f]⟩
      · rintro a b _ _ ⟨ca, rfl⟩ ⟨cb, rfl⟩
        refine ⟨ca + cb, ?_⟩
        dsimp only [f]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Pi.add_apply, ZMod.val_add, ← add_nsmul]
        have hmod : (ca s).val + (cb s).val =
            ((ca s).val + (cb s).val) % M + M * (((ca s).val + (cb s).val) / M) :=
          (Nat.mod_add_div _ M).symm
        conv_rhs => rw [hmod, add_nsmul, mul_nsmul, hM_ann s.1, smul_zero, add_zero]
      · rintro a _ ⟨ca, rfl⟩
        refine ⟨-ca, ?_⟩
        dsimp only [f]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hzero : ((-ca s).val + (ca s).val) • s.1 = 0 := by
          have hadd : (-ca s + ca s).val = 0 := by simp
          rw [ZMod.val_add] at hadd
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
          rw [hq, mul_nsmul, hM_ann s.1, smul_zero]
        rw [add_nsmul] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
    exact hrange x hmem
  exact Finite.of_surjective f hf_surj

end ClearDenominators
end Pillar3

namespace Pillar4
open Matrix
open Matrix Frontier.Review07LensCobordism

/-! ## Part 1: Abelianized Fox calculus via semidirect product `FoxSemi G` -/

section FoxCalculus

/-- Semidirect product `Multiplicative G ⋉ AddMonoidAlgebra ℤ G` whose `FreeGroup.lift`
automatically computes abelianized Fox derivatives with zero word-reduction proofs. -/
structure FoxSemi (G : Type) [AddCommGroup G] where
  grp : Multiplicative G
  der : AddMonoidAlgebra ℤ G

namespace FoxSemi

variable {G : Type} [AddCommGroup G]

@[ext]
lemma ext {x y : FoxSemi G} (h1 : x.grp = y.grp) (h2 : x.der = y.der) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1; subst h2; rfl

abbrev emb (g : Multiplicative G) : AddMonoidAlgebra ℤ G :=
  AddMonoidAlgebra.single (Multiplicative.toAdd g) (1 : ℤ)

lemma emb_one : emb (1 : Multiplicative G) = 1 := rfl

lemma emb_mul (a b : Multiplicative G) : emb (a * b) = emb a * emb b := by
  simp only [emb, toAdd_mul, AddMonoidAlgebra.single_mul_single, mul_one]

lemma emb_inv_mul (a : Multiplicative G) : emb a⁻¹ * emb a = 1 := by
  rw [← emb_mul, inv_mul_cancel, emb_one]

lemma emb_mul_inv (a : Multiplicative G) : emb a * emb a⁻¹ = 1 := by
  rw [← emb_mul, mul_inv_cancel, emb_one]

instance : Group (FoxSemi G) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.grp * y.grp, x.der + emb x.grp * y.der⟩
  inv x := ⟨x.grp⁻¹, -(emb x.grp⁻¹ * x.der)⟩
  mul_assoc x y z := by
    apply ext
    · exact mul_assoc x.grp y.grp z.grp
    · change (x.der + emb x.grp * y.der) + emb (x.grp * y.grp) * z.der =
        x.der + emb x.grp * (y.der + emb y.grp * z.der)
      rw [emb_mul, mul_add, ← mul_assoc, add_assoc]
  one_mul x := by
    apply ext
    · exact one_mul x.grp
    · change 0 + emb 1 * x.der = x.der
      rw [emb_one, one_mul, zero_add]
  mul_one x := by
    apply ext
    · exact mul_one x.grp
    · change x.der + emb x.grp * 0 = x.der
      rw [mul_zero, add_zero]
  inv_mul_cancel x := by
    apply ext
    · exact inv_mul_cancel x.grp
    · change -(emb x.grp⁻¹ * x.der) + emb x.grp⁻¹ * x.der = 0
      exact neg_add_cancel _

@[simp] lemma one_grp : (1 : FoxSemi G).grp = 1 := rfl
@[simp] lemma one_der : (1 : FoxSemi G).der = 0 := rfl
@[simp] lemma mul_grp (x y : FoxSemi G) : (x * y).grp = x.grp * y.grp := rfl
@[simp] lemma mul_der (x y : FoxSemi G) :
    (x * y).der = x.der + AddMonoidAlgebra.single (Multiplicative.toAdd x.grp) (1 : ℤ) * y.der := rfl
@[simp] lemma inv_grp (x : FoxSemi G) : x⁻¹.grp = x.grp⁻¹ := rfl
@[simp] lemma inv_der (x : FoxSemi G) :
    x⁻¹.der = -(AddMonoidAlgebra.single (Multiplicative.toAdd x.grp⁻¹) (1 : ℤ) * x.der) := rfl

end FoxSemi

variable {m : ℕ} {G : Type} [AddCommGroup G]

/-- Homomorphism `FreeGroup (Fin m) →* FoxSemi G` computing the `j`-th abelianized Fox derivative. -/
def foxHom (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m) :
    FreeGroup (Fin m) →* FoxSemi G :=
  FreeGroup.lift fun k => ⟨ab (FreeGroup.of k), if k = j then 1 else 0⟩

/-- The `j`-th abelianized Fox derivative `∂w/∂g_j ∈ ℤ[G]`. -/
def foxDeriv (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m)
    (w : FreeGroup (Fin m)) : AddMonoidAlgebra ℤ G :=
  (foxHom ab j w).der

lemma foxHom_grp (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m) (w : FreeGroup (Fin m)) :
    (foxHom ab j w).grp = ab w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro k; simp [foxHom]
  · intro k ih; simp [map_inv, ih]
  · intro x y ihx ihy; simp [map_mul, ihx, ihy]

lemma foxDeriv_one (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m) :
    foxDeriv ab j 1 = 0 := by
  simp [foxDeriv]

lemma foxDeriv_of (ab : FreeGroup (Fin m) →* Multiplicative G) (j k : Fin m) :
    foxDeriv ab j (FreeGroup.of k) = if k = j then 1 else 0 := by
  simp [foxDeriv, foxHom]

lemma foxDeriv_mul (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m)
    (x y : FreeGroup (Fin m)) :
    foxDeriv ab j (x * y) =
      foxDeriv ab j x + AddMonoidAlgebra.single (Multiplicative.toAdd (ab x)) (1 : ℤ) * foxDeriv ab j y := by
  simp only [foxDeriv, map_mul, FoxSemi.mul_der, foxHom_grp]

lemma foxDeriv_inv (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m)
    (x : FreeGroup (Fin m)) :
    foxDeriv ab j x⁻¹ =
      -(AddMonoidAlgebra.single (Multiplicative.toAdd (ab x⁻¹)) (1 : ℤ) * foxDeriv ab j x) := by
  dsimp only [foxDeriv]
  rw [map_inv, FoxSemi.inv_der, foxHom_grp, ← map_inv]

lemma foxDeriv_pow (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m)
    (u : FreeGroup (Fin m)) (n : ℕ) :
    foxDeriv ab j (u ^ n) =
      (∑ t ∈ Finset.range n, AddMonoidAlgebra.single (t • Multiplicative.toAdd (ab u)) (1 : ℤ)) *
        foxDeriv ab j u := by
  induction n with
  | zero => simp [foxDeriv_one]
  | succ n ih =>
    rw [pow_succ, foxDeriv_mul, ih, Finset.sum_range_succ, add_mul]
    congr 1
    rw [map_pow, toAdd_pow]

lemma foxDeriv_conj_of_ab_one (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m)
    {c r : FreeGroup (Fin m)} (hr : ab r = 1) :
    foxDeriv ab j (c * r * c⁻¹) =
      AddMonoidAlgebra.single (Multiplicative.toAdd (ab c)) (1 : ℤ) * foxDeriv ab j r := by
  rw [foxDeriv_mul, foxDeriv_mul, foxDeriv_inv]
  have hab_cr : ab (c * r) = ab c := by rw [map_mul, hr, mul_one]
  rw [hab_cr, map_inv]
  have h1 : AddMonoidAlgebra.single (Multiplicative.toAdd (ab c)) (1 : ℤ) *
      -(AddMonoidAlgebra.single (Multiplicative.toAdd (ab c)⁻¹) (1 : ℤ) * foxDeriv ab j c) =
      -foxDeriv ab j c := by
    rw [mul_neg, ← mul_assoc, AddMonoidAlgebra.single_mul_single, mul_one, ← toAdd_mul,
      mul_inv_cancel, toAdd_one]
    change -(1 * foxDeriv ab j c) = _
    rw [one_mul]
  rw [h1]
  abel

/-- Fundamental identity of abelianized Fox calculus:
`∑ j, (g_j - 1) * ∂w/∂g_j = ab(w) - 1` in `ℤ[G]`. -/
theorem fox_fundamental_identity (ab : FreeGroup (Fin m) →* Multiplicative G)
    (w : FreeGroup (Fin m)) :
    ∑ j : Fin m, (AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of j))) (1 : ℤ) - 1) *
        foxDeriv ab j w =
      AddMonoidAlgebra.single (Multiplicative.toAdd (ab w)) (1 : ℤ) - 1 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [foxDeriv_one, ← AddMonoidAlgebra.one_def]
  · intro k
    rw [Finset.sum_eq_single k]
    · simp [foxDeriv_of]
    · intro j _ hjk; simp [foxDeriv_of, Ne.symm hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro k ih
    simp only [foxDeriv_inv, mul_neg, Finset.sum_neg_distrib]
    have hpull : ∀ j : Fin m,
        (AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of j))) (1 : ℤ) - 1) *
          (AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of k)⁻¹)) (1 : ℤ) *
            foxDeriv ab j (FreeGroup.of k)) =
        AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of k)⁻¹)) (1 : ℤ) *
          ((AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of j))) (1 : ℤ) - 1) *
            foxDeriv ab j (FreeGroup.of k)) := by
      intro j; ring
    simp only [hpull, ← Finset.mul_sum, ih, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single,
      ← toAdd_mul, ← map_mul, inv_mul_cancel, map_one, toAdd_one]
    change -(1 - AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of k)⁻¹)) (1 : ℤ)) = _
    abel
  · intro x y ihx ihy
    simp only [foxDeriv_mul, mul_add, Finset.sum_add_distrib, ihx]
    have hpull : ∀ j : Fin m,
        (AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of j))) (1 : ℤ) - 1) *
          (AddMonoidAlgebra.single (Multiplicative.toAdd (ab x)) (1 : ℤ) * foxDeriv ab j y) =
        AddMonoidAlgebra.single (Multiplicative.toAdd (ab x)) (1 : ℤ) *
          ((AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of j))) (1 : ℤ) - 1) *
            foxDeriv ab j y) := by
      intro j; ring
    simp only [hpull, ← Finset.mul_sum, ihy, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single,
      ← toAdd_mul, ← map_mul]
    abel

lemma aug_single (g : G) : aug G (AddMonoidAlgebra.single g (1 : ℤ)) = 1 := by
  simp [aug]

lemma aug_foxDeriv_mul (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m)
    (x y : FreeGroup (Fin m)) :
    aug G (foxDeriv ab j (x * y)) = aug G (foxDeriv ab j x) + aug G (foxDeriv ab j y) := by
  rw [foxDeriv_mul, map_add, map_mul, aug_single, one_mul]

lemma aug_foxDeriv_inv (ab : FreeGroup (Fin m) →* Multiplicative G) (j : Fin m)
    (x : FreeGroup (Fin m)) :
    aug G (foxDeriv ab j x⁻¹) = -aug G (foxDeriv ab j x) := by
  rw [foxDeriv_inv, map_neg, map_mul, aug_single, one_mul]

lemma aug_foxDeriv_sum (ab : FreeGroup (Fin m) →* Multiplicative G) (w : FreeGroup (Fin m)) :
    ∑ j : Fin m, aug G (foxDeriv ab j w) • Multiplicative.toAdd (ab (FreeGroup.of j)) =
      Multiplicative.toAdd (ab w) := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [foxDeriv_one]
  · intro k
    rw [Finset.sum_eq_single k]
    · simp [foxDeriv_of]
    · intro j _ hjk; simp [foxDeriv_of, Ne.symm hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro k ih
    simp only [aug_foxDeriv_inv, neg_zsmul, Finset.sum_neg_distrib, ih, map_inv, toAdd_inv]
  · intro x y ihx ihy
    simp only [aug_foxDeriv_mul, add_zsmul, Finset.sum_add_distrib, ihx, ihy, map_mul, toAdd_mul]

/-- Any element of `Subgroup.normalClosure (Set.range R)` is a finite product of signed conjugates. -/
lemma mem_normalClosure_range_iff {α : Type*} {r : ℕ} (R : Fin r → FreeGroup α)
    {w : FreeGroup α} (hw : w ∈ Subgroup.normalClosure (Set.range R)) :
    ∃ L : List (FreeGroup α × Fin r × Bool),
      w = (L.map fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod := by
  let H : Subgroup (FreeGroup α) :=
    { carrier := {x | ∃ L : List (FreeGroup α × Fin r × Bool),
        x = (L.map fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod}
      one_mem' := ⟨[], rfl⟩
      mul_mem' := fun {a b} ⟨La, ha⟩ ⟨Lb, hb⟩ => ⟨La ++ Lb, by simp [ha, hb]⟩
      inv_mem' := fun {a} ⟨L, ha⟩ => by
        refine ⟨(L.reverse.map fun p => (p.1, p.2.1, !p.2.2)), ?_⟩
        rw [ha]
        have hinvL : ∀ L0 : List (FreeGroup α × Fin r × Bool),
            (L0.map fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod⁻¹ =
            ((L0.reverse.map fun p => (p.1, p.2.1, !p.2.2)).map
              fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod := by
          intro L0
          induction L0 with
          | nil => simp
          | cons p t ih =>
            simp only [List.map_cons, List.prod_cons, _root_.mul_inv_rev, List.reverse_cons,
              List.map_append, List.prod_append]
            rw [ih]
            congr 1
            cases p.2.2 <;> simp [mul_assoc]
        exact hinvL L }
  have hnorm : H.Normal :=
    { conj_mem := fun a ⟨L, ha⟩ g => by
        refine ⟨L.map fun p => (g * p.1, p.2.1, p.2.2), ?_⟩
        rw [ha]
        have hconjL : ∀ L0 : List (FreeGroup α × Fin r × Bool),
            g * (L0.map fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod * g⁻¹ =
            ((L0.map fun p => (g * p.1, p.2.1, p.2.2)).map
              fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod := by
          intro L0
          induction L0 with
          | nil => simp
          | cons p t ih =>
            simp only [List.map_cons, List.prod_cons]
            calc g * (p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹ *
                  (t.map fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod) * g⁻¹
                = (g * p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * (g * p.1)⁻¹) *
                  (g * (t.map fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod * g⁻¹) := by
                    simp [mul_assoc]
              _ = _ := by rw [ih]
        exact hconjL L }
  have hsub : Set.range R ⊆ (H : Set (FreeGroup α)) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨[(1, k, true)], by simp⟩
  exact Subgroup.normalClosure_le_normal hsub hw

lemma foxDeriv_of_signed_conj_prod (ab : FreeGroup (Fin m) →* Multiplicative G)
    {r : ℕ} (R : Fin r → FreeGroup (Fin m)) (hRab : ∀ k, ab (R k) = 1)
    (L : List (FreeGroup (Fin m) × Fin r × Bool)) :
    let w := (L.map fun p => p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹).prod
    ∀ j : Fin m, foxDeriv ab j w =
      ∑ k : Fin r, foxDeriv ab j (R k) *
        (L.map fun p => if p.2.1 = k then
          (if p.2.2 then (1 : ℤ) else -1) •
            AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ)
          else 0).sum := by
  intro w j
  dsimp only [w]
  induction L with
  | nil => simp [foxDeriv_one]
  | cons p t ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hp_ab : ab (p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹) = 1 := by
      rw [map_mul, map_mul, map_inv]
      cases p.2.2 <;> simp [hRab]
    rw [foxDeriv_mul, hp_ab, toAdd_one]
    have hone : AddMonoidAlgebra.single (0 : G) (1 : ℤ) = (1 : AddMonoidAlgebra ℤ G) := rfl
    rw [hone, one_mul, ih]
    have hhead : foxDeriv ab j (p.1 * (if p.2.2 then R p.2.1 else (R p.2.1)⁻¹) * p.1⁻¹) =
        foxDeriv ab j (R p.2.1) * ((if p.2.2 then (1 : ℤ) else -1) •
          AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ)) := by
      cases hbool : p.2.2
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_zsmul]
        rw [foxDeriv_conj_of_ab_one ab j (by simp [hRab]), foxDeriv_inv, map_inv, hRab, inv_one,
          toAdd_one, hone, one_mul]
        ring
      · simp only [↓reduceIte, one_zsmul]
        rw [foxDeriv_conj_of_ab_one ab j (hRab p.2.1)]
        ring
    rw [hhead]
    have hsplit : (∑ k : Fin r, foxDeriv ab j (R k) *
        ((if p.2.1 = k then (if p.2.2 then (1 : ℤ) else -1) •
            AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0) +
          (t.map fun q => if q.2.1 = k then (if q.2.2 then (1 : ℤ) else -1) •
            AddMonoidAlgebra.single (Multiplicative.toAdd (ab q.1)) (1 : ℤ) else 0).sum)) =
      (∑ k : Fin r, foxDeriv ab j (R k) *
        (if p.2.1 = k then (if p.2.2 then (1 : ℤ) else -1) •
          AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0)) +
      (∑ k : Fin r, foxDeriv ab j (R k) *
        (t.map fun q => if q.2.1 = k then (if q.2.2 then (1 : ℤ) else -1) •
          AddMonoidAlgebra.single (Multiplicative.toAdd (ab q.1)) (1 : ℤ) else 0).sum) := by
      simp only [mul_add, Finset.sum_add_distrib]
    rw [hsplit]
    congr 1
    rw [Finset.sum_eq_single p.2.1]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h

/-! ## Part 2: Crossed homomorphisms vs Fox Jacobian transpose -/

lemma evalAt_single (ψ : AddChar G ℂ) (g : G) :
    evalAt ψ (AddMonoidAlgebra.single g (1 : ℤ)) = ψ g := by
  simp [evalAt]

lemma fox_crossed_eval {π : Type} [Group π] (h : π →* Multiplicative G)
    (φ : FreeGroup (Fin m) →* π) (ψ : AddChar G ℂ)
    (z : crossed (fun g : π => ψ (Multiplicative.toAdd (h g)))) (w : FreeGroup (Fin m)) :
    z.1 (φ w) = ∑ j : Fin m, evalAt ψ (foxDeriv (h.comp φ) j w) * z.1 (φ (FreeGroup.of j)) := by
  let ab := h.comp φ
  have hz1 : z.1 1 = 0 := by
    have h0 := z.2 1 1
    simp only [mul_one, map_one, toAdd_one, AddChar.map_zero_eq_one, one_mul] at h0
    have hsub := congrArg (· - z.1 1) h0
    simpa using hsub.symm
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [hz1, foxDeriv_one]
  · intro k
    rw [Finset.sum_eq_single k]
    · simp [foxDeriv_of]
    · intro j _ hjk; simp [foxDeriv_of, Ne.symm hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro k ih
    have hinv : z.1 (φ (FreeGroup.of k)⁻¹) =
        -(ψ (Multiplicative.toAdd (ab (FreeGroup.of k)⁻¹)) * z.1 (φ (FreeGroup.of k))) := by
      have h0 := z.2 (φ (FreeGroup.of k)⁻¹) (φ (FreeGroup.of k))
      rw [← map_mul, inv_mul_cancel, map_one, hz1] at h0
      exact eq_neg_of_add_eq_zero_left h0.symm
    rw [hinv, ih]
    simp only [foxDeriv_inv, map_neg, map_mul, evalAt_single, neg_mul, Finset.sum_neg_distrib,
      Finset.mul_sum, mul_assoc, ab]
  · intro x y ihx ihy
    rw [map_mul, z.2 (φ x) (φ y), ihx, ihy]
    simp only [foxDeriv_mul, map_add, map_mul, evalAt_single, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc, MonoidHom.comp_apply]

/-- Exact `ℂ`-linear equivalence between crossed homomorphisms of `π` and `ker (A(ψ)ᵀ)`. -/
def crossedEquivKerTranspose {π : Type} [Group π] (h : π →* Multiplicative G)
    {r : ℕ} (φ : FreeGroup (Fin m) →* π) (R : Fin r → FreeGroup (Fin m))
    (hsurj : Function.Surjective φ) (hker : φ.ker = Subgroup.normalClosure (Set.range R))
    (ψ : AddChar G ℂ) :
    let Aψ : Mat ℂ m r := Matrix.of fun j k => evalAt ψ (foxDeriv (h.comp φ) j (R k))
    crossed (fun g : π => ψ (Multiplicative.toAdd (h g))) ≃ₗ[ℂ]
      LinearMap.ker (Aψ.transpose).toLin' := by
  intro Aψ
  let ab := h.comp φ
  have hRab : ∀ k, ab (R k) = 1 := fun k => by
    have hRk : φ (R k) = 1 := by
      change R k ∈ φ.ker
      rw [hker]
      exact Subgroup.subset_normalClosure ⟨k, rfl⟩
    change h (φ (R k)) = 1
    rw [hRk, map_one]
  let toFun : crossed (fun g : π => ψ (Multiplicative.toAdd (h g))) →ₗ[ℂ]
      LinearMap.ker (Aψ.transpose).toLin' :=
    { toFun := fun z =>
        ⟨fun j => z.1 (φ (FreeGroup.of j)), by
          rw [LinearMap.mem_ker]
          ext k
          change ∑ j : Fin m, evalAt ψ (foxDeriv ab j (R k)) * z.1 (φ (FreeGroup.of j)) = 0
          rw [← fox_crossed_eval h φ ψ z (R k)]
          have hRk : φ (R k) = 1 := by
            change R k ∈ φ.ker; rw [hker]; exact Subgroup.subset_normalClosure ⟨k, rfl⟩
          rw [hRk]
          have h0 := z.2 1 1
          simp only [mul_one, map_one, toAdd_one, AddChar.map_zero_eq_one, one_mul] at h0
          have hsub := congrArg (· - z.1 1) h0
          simpa using hsub.symm⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Inverse map: given `v ∈ ker (Aψᵀ)`, build crossed homomorphism on `π` via `foxDeriv`!
  let invFun : LinearMap.ker (Aψ.transpose).toLin' →
      crossed (fun g : π => ψ (Multiplicative.toAdd (h g))) := fun v =>
    let evalV (w : FreeGroup (Fin m)) : ℂ :=
      ∑ j : Fin m, evalAt ψ (foxDeriv ab j w) * v.1 j
    have hevalV_mul : ∀ x y, evalV (x * y) = evalV x + ψ (Multiplicative.toAdd (ab x)) * evalV y := by
      intro x y
      simp only [evalV, foxDeriv_mul, map_add, map_mul, evalAt_single, add_mul,
        Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hevalV_ker : ∀ w ∈ φ.ker, evalV w = 0 := by
      intro w hw
      rw [hker] at hw
      obtain ⟨L, rfl⟩ := mem_normalClosure_range_iff R hw
      simp only [evalV, foxDeriv_of_signed_conj_prod ab R hRab L, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hv_k : ∑ j : Fin m, evalAt ψ (foxDeriv ab j (R k)) * v.1 j = 0 :=
        congrFun (LinearMap.mem_ker.mp v.2) k
      have hfac : (∑ j : Fin m, evalAt ψ (foxDeriv ab j (R k)) *
          evalAt ψ (L.map fun p => if p.2.1 = k then
            (if p.2.2 then (1 : ℤ) else -1) •
              AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum *
          v.1 j) =
        evalAt ψ (L.map fun p => if p.2.1 = k then
            (if p.2.2 then (1 : ℤ) else -1) •
              AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum *
          (∑ j : Fin m, evalAt ψ (foxDeriv ab j (R k)) * v.1 j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, hv_k, mul_zero]
    have hevalV_eq : ∀ w₁ w₂, φ w₁ = φ w₂ → evalV w₁ = evalV w₂ := by
      intro w₁ w₂ heq
      have hmem : w₂⁻¹ * w₁ ∈ φ.ker := by
        change φ (w₂⁻¹ * w₁) = 1; rw [map_mul, map_inv, heq, inv_mul_cancel]
      have h0 := hevalV_ker (w₂⁻¹ * w₁) hmem
      have hprod := hevalV_mul w₂ (w₂⁻¹ * w₁)
      rw [mul_inv_cancel_left, h0, mul_zero, add_zero] at hprod
      exact hprod
    ⟨fun g => evalV (Classical.choose (hsurj g)), fun x y => by
      let wx := Classical.choose (hsurj x)
      let wy := Classical.choose (hsurj y)
      let wxy := Classical.choose (hsurj (x * y))
      have hwx : φ wx = x := Classical.choose_spec (hsurj x)
      have hwy : φ wy = y := Classical.choose_spec (hsurj y)
      have hwxy : φ wxy = x * y := Classical.choose_spec (hsurj (x * y))
      have heq : φ wxy = φ (wx * wy) := by rw [hwxy, map_mul, hwx, hwy]
      change evalV wxy = evalV wx + ψ (Multiplicative.toAdd (h x)) * evalV wy
      rw [hevalV_eq wxy (wx * wy) heq, hevalV_mul wx wy]
      simp only [ab, MonoidHom.comp_apply, hwx]⟩
  refine LinearEquiv.ofLinearMap toFun
    { toFun := invFun
      map_add' := fun v₁ v₂ => by
        apply Subtype.ext; ext g
        change (∑ j : Fin m, evalAt ψ (foxDeriv ab j (Classical.choose (hsurj g))) * (v₁.1 j + v₂.1 j)) =
          (∑ j : Fin m, evalAt ψ (foxDeriv ab j (Classical.choose (hsurj g))) * v₁.1 j) +
          (∑ j : Fin m, evalAt ψ (foxDeriv ab j (Classical.choose (hsurj g))) * v₂.1 j)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply Subtype.ext; ext g
        change (∑ j : Fin m, evalAt ψ (foxDeriv ab j (Classical.choose (hsurj g))) * (c * v.1 j)) =
          c * (∑ j : Fin m, evalAt ψ (foxDeriv ab j (Classical.choose (hsurj g))) * v.1 j)
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring }
    ?_ ?_
  · ext v j
    change ∑ k : Fin m, evalAt ψ (foxDeriv ab k (Classical.choose (hsurj (φ (FreeGroup.of j))))) * v.1 k = v.1 j
    -- `invFun v` applied to `φ (of j)` equals `evalV (of j) = v j`
    have hsp : φ (Classical.choose (hsurj (φ (FreeGroup.of j)))) = φ (FreeGroup.of j) :=
      Classical.choose_spec (hsurj (φ (FreeGroup.of j)))
    have hker_diff : (FreeGroup.of j)⁻¹ * Classical.choose (hsurj (φ (FreeGroup.of j))) ∈ φ.ker := by
      change φ ((FreeGroup.of j)⁻¹ * _) = 1; rw [map_mul, map_inv, hsp, inv_mul_cancel]
    -- Directly use `hevalV_eq` via `invFun` construction:
    have hmem : (FreeGroup.of j)⁻¹ * Classical.choose (hsurj (φ (FreeGroup.of j))) ∈
        Subgroup.normalClosure (Set.range R) := hker ▸ hker_diff
    obtain ⟨L, hL⟩ := mem_normalClosure_range_iff R hmem
    have hzero : ∑ k : Fin m, evalAt ψ (foxDeriv ab k ((FreeGroup.of j)⁻¹ *
        Classical.choose (hsurj (φ (FreeGroup.of j))))) * v.1 k = 0 := by
      rw [hL]
      simp only [foxDeriv_of_signed_conj_prod ab R hRab L, map_sum, map_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun t _ => ?_
      have hv_t : ∑ k : Fin m, evalAt ψ (foxDeriv ab k (R t)) * v.1 k = 0 :=
        congrFun (LinearMap.mem_ker.mp v.2) t
      have hfac : (∑ k : Fin m, evalAt ψ (foxDeriv ab k (R t)) *
          evalAt ψ (L.map fun p => if p.2.1 = t then
            (if p.2.2 then (1 : ℤ) else -1) •
              AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum *
          v.1 k) =
        evalAt ψ (L.map fun p => if p.2.1 = t then
            (if p.2.2 then (1 : ℤ) else -1) •
              AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum *
          (∑ k : Fin m, evalAt ψ (foxDeriv ab k (R t)) * v.1 k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac, hv_t, mul_zero]
    have hdecomp : Classical.choose (hsurj (φ (FreeGroup.of j))) =
        FreeGroup.of j * ((FreeGroup.of j)⁻¹ * Classical.choose (hsurj (φ (FreeGroup.of j)))) :=
      (mul_inv_cancel_left _ _).symm
    have hfx : ∀ k : Fin m, foxDeriv ab k (Classical.choose (hsurj (φ (FreeGroup.of j)))) =
        foxDeriv ab k (FreeGroup.of j) +
          AddMonoidAlgebra.single (Multiplicative.toAdd (ab (FreeGroup.of j))) (1 : ℤ) *
            foxDeriv ab k ((FreeGroup.of j)⁻¹ * Classical.choose (hsurj (φ (FreeGroup.of j)))) := by
      intro k; conv_lhs => rw [hdecomp]
      exact foxDeriv_mul ab k _ _
    simp only [hfx, map_add, map_mul, evalAt_single, add_mul, Finset.sum_add_distrib]
    have h2 : (∑ k : Fin m, ψ (Multiplicative.toAdd (ab (FreeGroup.of j))) *
        evalAt ψ (foxDeriv ab k ((FreeGroup.of j)⁻¹ * Classical.choose (hsurj (φ (FreeGroup.of j))))) *
        v.1 k) = 0 := by
      have : (∑ k : Fin m, ψ (Multiplicative.toAdd (ab (FreeGroup.of j))) *
          evalAt ψ (foxDeriv ab k ((FreeGroup.of j)⁻¹ * Classical.choose (hsurj (φ (FreeGroup.of j))))) *
          v.1 k) = ψ (Multiplicative.toAdd (ab (FreeGroup.of j))) *
          (∑ k : Fin m, evalAt ψ (foxDeriv ab k ((FreeGroup.of j)⁻¹ *
            Classical.choose (hsurj (φ (FreeGroup.of j))))) * v.1 k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, hzero, mul_zero]
    rw [h2, add_zero, Finset.sum_eq_single j]
    · simp [foxDeriv_of]
    · intro k _ hkj; simp [foxDeriv_of, Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  · ext z g
    change ∑ j : Fin m, evalAt ψ (foxDeriv ab j (Classical.choose (hsurj g))) *
      z.1 (φ (FreeGroup.of j)) = z.1 g
    rw [← fox_crossed_eval h φ ψ z (Classical.choose (hsurj g)), Classical.choose_spec (hsurj g)]

/-- Main Fox-calculus `Cells` builder: from ANY finite presentation of `π`, a Hurewicz surjection
`h : π →* Multiplicative G` with `h.ker = commutator π`, and an element `u : FreeGroup (Fin m)`
representing the boundary generator `i 1` of `ZMod n →+ G`, construct an explicit `C : Cells i`
with `OneEdge C` and `∀ ψ ≠ 1, C.interior ψ = finrank (crossed (ψ ∘ h)) - 1`. -/
theorem cells_of_finite_presentation {n : ℕ} [NeZero n] {G π : Type}
    [AddCommGroup G] [Group π]
    (i : ZMod n →+ G) (h : π →* Multiplicative G)
    (hh_surj : Function.Surjective h) (hh_ker : h.ker = commutator π)
    (m r : ℕ) (φ : FreeGroup (Fin m) →* π) (R : Fin r → FreeGroup (Fin m))
    (hφ_surj : Function.Surjective φ) (hφ_ker : φ.ker = Subgroup.normalClosure (Set.range R))
    (u : FreeGroup (Fin m)) (hu_pow : φ (u ^ n) = 1)
    (hu_img : Multiplicative.toAdd (h (φ u)) = i 1) :
    ∃ C : Cells i, OneEdge C ∧
      ∀ ψ : AddChar G ℂ, ψ ≠ 1 →
        C.interior ψ = Module.finrank ℂ (crossed (fun g : π => ψ (Multiplicative.toAdd (h g)))) - 1 := by
  let ab : FreeGroup (Fin m) →* Multiplicative G := h.comp φ
  have hRab : ∀ k, ab (R k) = 1 := fun k => by
    have hRk : φ (R k) = 1 := by
      change R k ∈ φ.ker; rw [hφ_ker]; exact Subgroup.subset_normalClosure ⟨k, rfl⟩
    change h (φ (R k)) = 1; rw [hRk, map_one]
  -- Write `u ^ n` as a product of signed conjugates of `R k`
  have hun_ker : u ^ n ∈ Subgroup.normalClosure (Set.range R) := by
    rw [← hφ_ker]; exact hu_pow
  obtain ⟨L, hL⟩ := mem_normalClosure_range_iff R hun_ker
  let g_vec : Fin m → G := fun j => Multiplicative.toAdd (ab (FreeGroup.of j))
  let Dmat : Mat (AddMonoidAlgebra ℤ G) 1 m := Matrix.of fun _ j =>
    AddMonoidAlgebra.single (g_vec j) (1 : ℤ) - 1
  let Emat : Mat (AddMonoidAlgebra ℤ G) 1 1 := Matrix.of fun _ _ =>
    AddMonoidAlgebra.single (i 1) (1 : ℤ) - 1
  let Amat : Mat (AddMonoidAlgebra ℤ G) m r := Matrix.of fun j k => foxDeriv ab j (R k)
  let Imat : Mat (AddMonoidAlgebra ℤ G) m 1 := Matrix.of fun j _ => foxDeriv ab j u
  let Tmat : Mat (AddMonoidAlgebra ℤ G) 1 1 := Matrix.of fun _ _ =>
    ∑ t ∈ Finset.range n, AddMonoidAlgebra.single (t • i 1) (1 : ℤ)
  let Jmat : Mat (AddMonoidAlgebra ℤ G) r 1 := Matrix.of fun k _ =>
    (L.map fun p => if p.2.1 = k then
      (if p.2.2 then (1 : ℤ) else -1) •
        AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum
  have hgen : ∀ H : AddSubgroup G, (∀ j, g_vec j ∈ H) → ∀ x, x ∈ H := by
    intro H hH x
    obtain ⟨g, hg⟩ := hh_surj (Multiplicative.ofAdd x)
    obtain ⟨w, rfl⟩ := hφ_surj g
    have hx : x = Multiplicative.toAdd (ab w) := by
      change x = Multiplicative.toAdd (h (φ w)); rw [hg]; rfl
    rw [hx, ← aug_foxDeriv_sum ab w]
    exact H.sum_mem fun j _ => H.zsmul_mem (hH j) _
  have hdd : Dmat * Amat = 0 := by
    refine Matrix.ext fun a k => ?_
    simp only [Matrix.mul_apply, Matrix.zero_apply, Dmat, Amat, Matrix.of_apply]
    have h1 := fox_fundamental_identity ab (R k)
    rw [hRab k, toAdd_one, ← AddMonoidAlgebra.one_def, sub_self] at h1
    exact h1
  have hedge : Dmat * Imat = Emat := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.mul_apply, Dmat, Imat, Emat, Matrix.of_apply]
    have h1 := fox_fundamental_identity ab u
    simpa [g_vec, ab, hu_img] using h1
  have hface : Imat * Tmat = Amat * Jmat := by
    refine Matrix.ext fun j b => ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Imat, Tmat, Amat, Jmat, Matrix.of_apply]
    have h1 : foxDeriv ab j (u ^ n) =
        foxDeriv ab j u * (∑ t ∈ Finset.range n, AddMonoidAlgebra.single (t • i 1) (1 : ℤ)) := by
      rw [foxDeriv_pow, mul_comm]
      congr 1; refine Finset.sum_congr rfl fun t _ => by simp [ab, hu_img]
    have h2 : foxDeriv ab j (u ^ n) =
        ∑ k : Fin r, foxDeriv ab j (R k) *
          (L.map fun p => if p.2.1 = k then
            (if p.2.2 then (1 : ℤ) else -1) •
              AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum := by
      conv_lhs => rw [hL]
      exact foxDeriv_of_signed_conj_prod ab R hRab L j
    exact h1.symm.trans h2
  -- Prove `idx : (lattice (Amat.map (aug G)) (Imat.map (aug G))).index = i.range.index`
  have hidx : (lattice (Amat.map (aug G)) (Imat.map (aug G))).index = i.range.index := by
    let π_ab : (Fin m → ℤ) →+ G :=
      { toFun := fun c => ∑ j : Fin m, c j • g_vec j
        map_zero' := by simp
        map_add' := fun a b => by simp only [Pi.add_apply, add_zsmul, Finset.sum_add_distrib] }
    have hπ_surj : Function.Surjective π_ab := by
      intro x
      obtain ⟨g, hg⟩ := hh_surj (Multiplicative.ofAdd x)
      obtain ⟨w, rfl⟩ := hφ_surj g
      refine ⟨fun j => aug G (foxDeriv ab j w), ?_⟩
      change ∑ j : Fin m, aug G (foxDeriv ab j w) • g_vec j = x
      rw [aug_foxDeriv_sum ab w]
      change Multiplicative.toAdd (h (φ w)) = x
      rw [hg]; rfl
    -- Prove `π_ab.ker = (LinearMap.range (Amat.map (aug G)).toLin').toAddSubgroup`
    have hπ_ker : π_ab.ker = (LinearMap.range (Amat.map (aug G)).toLin').toAddSubgroup := by
      ext c
      simp only [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, LinearMap.mem_range]
      constructor
      · intro hc
        -- Build word `w_c = ∏_j (of j) ^ (c j)` in `FreeGroup (Fin m)`
        let w_c : FreeGroup (Fin m) :=
          (List.finRange m).foldl (fun acc j => acc * (FreeGroup.of j) ^ (c j)) 1
        have hexp_fold : ∀ (l : List (Fin m)) (acc : FreeGroup (Fin m)) (j : Fin m),
            l.Nodup →
            aug G (foxDeriv ab j (l.foldl (fun a k => a * (FreeGroup.of k) ^ (c k)) acc)) =
              aug G (foxDeriv ab j acc) + (if j ∈ l then c j else 0) := by
          intro l
          induction l with
          | nil => intro acc j _; simp
          | cons hd tl ih =>
            intro acc j hnd
            rw [List.nodup_cons] at hnd
            simp only [List.foldl_cons, ih _ j hnd.2]
            have hpow : aug G (foxDeriv ab j ((FreeGroup.of hd) ^ (c hd))) =
                if j = hd then c hd else 0 := by
              -- `aug ∘ foxDeriv ab j` is a `MonoidHom` to `Multiplicative ℤ`!
              let expHom : FreeGroup (Fin m) →* Multiplicative ℤ :=
                { toFun := fun w => Multiplicative.ofAdd (aug G (foxDeriv ab j w))
                  map_one' := by simp [foxDeriv_one]
                  map_mul' := fun x y => by simp [aug_foxDeriv_mul, ofAdd_add] }
              have h1 : aug G (foxDeriv ab j ((FreeGroup.of hd) ^ (c hd))) =
                  c hd * aug G (foxDeriv ab j (FreeGroup.of hd)) := by
                have := congrArg Multiplicative.toAdd (expHom.map_zpow (FreeGroup.of hd) (c hd))
                simpa [expHom, zsmul_eq_mul] using this
              rw [h1, foxDeriv_of]
              by_cases hjeq : j = hd
              · subst hjeq; simp
              · simp [Ne.symm hjeq, hjeq]
            rw [aug_foxDeriv_mul, hpow]
            by_cases hjeq : j = hd
            · subst hjeq; simp [hnd.1]
            · simp [hjeq]
        have hw_c_exp : ∀ j : Fin m, aug G (foxDeriv ab j w_c) = c j := fun j => by
          have := hexp_fold (List.finRange m) 1 j (List.nodup_finRange m)
          simpa [w_c, foxDeriv_one] using this
        have hab_wc : ab w_c = 1 := by
          have hsum := aug_foxDeriv_sum ab w_c
          simp only [hw_c_exp] at hsum
          have h0 : Multiplicative.toAdd (ab w_c) = 0 := hsum.symm.trans hc
          exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
        have hφ_comm : φ w_c ∈ commutator π := by
          rw [← hh_ker]; exact hab_wc
        have hcomm_map : commutator π = Subgroup.map φ (commutator (FreeGroup (Fin m))) := by
          rw [commutator_eq_closure, commutator_eq_closure, MonoidHom.map_closure]
          congr 1; ext y; simp only [Set.mem_image]
          constructor
          · rintro ⟨a, b, rfl⟩
            obtain ⟨xa, rfl⟩ := hφ_surj a
            obtain ⟨xb, rfl⟩ := hφ_surj b
            exact ⟨_, ⟨xa, xb, rfl⟩, map_commutatorElement φ xa xb⟩
          · rintro ⟨_, ⟨xa, xb, rfl⟩, rfl⟩
            exact ⟨φ xa, φ xb, (map_commutatorElement φ xa xb).symm⟩
        rw [hcomm_map] at hφ_comm
        obtain ⟨γ, hγ_comm, hφγ⟩ := hφ_comm
        have hdiff_ker : w_c * γ⁻¹ ∈ Subgroup.normalClosure (Set.range R) := by
          rw [← hφ_ker]
          change φ (w_c * γ⁻¹) = 1
          rw [map_mul, map_inv, hφγ, mul_inv_cancel]
        obtain ⟨L', hL'⟩ := mem_normalClosure_range_iff R hdiff_ker
        -- `aug ∘ foxDeriv ab j` kills `γ ∈ commutator`!
        have hγ_exp : ∀ j : Fin m, aug G (foxDeriv ab j γ) = 0 := by
          intro j
          let expHom : FreeGroup (Fin m) →* Multiplicative ℤ :=
            { toFun := fun w => Multiplicative.ofAdd (aug G (foxDeriv ab j w))
              map_one' := by simp [foxDeriv_one]
              map_mul' := fun x y => by simp [aug_foxDeriv_mul, ofAdd_add] }
          have h1 : γ ∈ expHom.ker := Abelianization.commutator_subset_ker expHom hγ_comm
          exact Multiplicative.ofAdd.injective h1
        let y : Fin r → ℤ := fun k =>
          (L'.map fun p => if p.2.1 = k then (if p.2.2 then (1 : ℤ) else -1) else 0).sum
        refine ⟨y, ?_⟩
        ext j
        have h1 : aug G (foxDeriv ab j (w_c * γ⁻¹)) = c j := by
          rw [aug_foxDeriv_mul, aug_foxDeriv_inv, hw_c_exp, hγ_exp, neg_zero, add_zero]
        rw [← h1, hL', foxDeriv_of_signed_conj_prod ab R hRab L' j, map_sum]
        change ∑ k : Fin r, aug G (foxDeriv ab j (R k)) * y k =
          ∑ k : Fin r, aug G (foxDeriv ab j (R k) *
            (L'.map fun p => if p.2.1 = k then (if p.2.2 then (1 : ℤ) else -1) •
              AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum)
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul]; congr 1
        have haug_list : ∀ L0 : List (FreeGroup (Fin m) × Fin r × Bool),
            (L0.map fun p => if p.2.1 = k then (if p.2.2 then (1 : ℤ) else -1) else 0).sum =
            aug G (L0.map fun p => if p.2.1 = k then (if p.2.2 then (1 : ℤ) else -1) •
              AddMonoidAlgebra.single (Multiplicative.toAdd (ab p.1)) (1 : ℤ) else 0).sum := by
          intro L0
          induction L0 with
          | nil => simp
          | cons p t iht =>
            simp only [List.map_cons, List.sum_cons, map_add, iht]
            congr 1
            split_ifs with hk hbool
            · simp [aug_single]
            · simp [aug_single]
            · simp
        exact haug_list L'
      · rintro ⟨y, rfl⟩
        change ∑ j : Fin m, (∑ k : Fin r, aug G (foxDeriv ab j (R k)) * y k) • g_vec j = 0
        simp only [Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun k _ => ?_
        have h1 : (∑ j : Fin m, (aug G (foxDeriv ab j (R k)) * y k) • g_vec j) =
            y k • (∑ j : Fin m, aug G (foxDeriv ab j (R k)) • g_vec j) := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_zsmul]
        rw [h1, aug_foxDeriv_sum ab (R k), hRab k, toAdd_one, smul_zero]
    -- Prove `i.range.comap π_ab = lattice (Amat.map (aug G)) (Imat.map (aug G))`
    have hcomap : i.range.comap π_ab = lattice (Amat.map (aug G)) (Imat.map (aug G)) := by
      ext c
      simp only [AddSubgroup.mem_comap, AddMonoidHom.mem_range, lattice,
        Submodule.mem_toAddSubgroup, Submodule.mem_sup, LinearMap.mem_range]
      constructor
      · rintro ⟨a, ha⟩
        let colI : Fin m → ℤ := fun j => aug G (foxDeriv ab j u)
        have hπI : π_ab colI = i 1 := by
          change ∑ j : Fin m, aug G (foxDeriv ab j u) • g_vec j = i 1
          rw [aug_foxDeriv_sum ab u]; exact hu_img
        have hdiff_ker : c - (a.val : ℤ) • colI ∈ π_ab.ker := by
          change π_ab (c - (a.val : ℤ) • colI) = 0
          rw [map_sub, map_zsmul, hπI, ← ha, natCast_zsmul, ← map_nsmul, nsmul_eq_mul, mul_one,
            ZMod.natCast_zmod_val, sub_self]
        rw [hπ_ker] at hdiff_ker
        obtain ⟨y, hy⟩ := hdiff_ker
        refine ⟨c - (a.val : ℤ) • colI, ⟨y, hy⟩, (a.val : ℤ) • colI,
          ⟨fun _ => (a.val : ℤ), by
            ext j; simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
              Matrix.map_apply, Imat, Matrix.of_apply, Pi.smul_apply, zsmul_eq_mul, colI]
            rw [mul_comm]; simp⟩, sub_add_cancel _ _⟩
      · rintro ⟨v1, ⟨y, rfl⟩, v2, ⟨z, rfl⟩, rfl⟩
        have hv1 : π_ab ((Amat.map (aug G)).toLin' y) = 0 := by
          have : (Amat.map (aug G)).toLin' y ∈ π_ab.ker := by
            rw [hπ_ker]; exact ⟨y, rfl⟩
          exact this
        have hv2 : π_ab ((Imat.map (aug G)).toLin' z) = z 0 • i 1 := by
          have hveq : π_ab ((Imat.map (aug G)).toLin' z) =
              ∑ j : Fin m, (aug G (foxDeriv ab j u) * z 0) • g_vec j := by
            simp only [π_ab, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.toLin'_apply,
              Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.map_apply, Imat, Matrix.of_apply]
          rw [hveq]
          have hfac : (∑ j : Fin m, (aug G (foxDeriv ab j u) * z 0) • g_vec j) =
              z 0 • (∑ j : Fin m, aug G (foxDeriv ab j u) • g_vec j) := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_comm, mul_zsmul]
          rw [hfac, aug_foxDeriv_sum ab u]; change z 0 • Multiplicative.toAdd (h (φ u)) = z 0 • i 1; rw [hu_img]
        refine ⟨(z 0 : ZMod n), ?_⟩
        rw [map_add, hv1, zero_add, hv2, ← map_zsmul, zsmul_eq_mul, mul_one]
    rw [← hcomap]
    exact i.range.index_comap_of_surjective hπ_surj
  -- Assemble `C : Cells i`
  let C : Cells i :=
    { n := m
      r := r
      b := 1
      t := 1
      g := g_vec
      h := fun _ => 1
      gen := hgen
      D := Dmat
      E := Emat
      A := Amat
      T := Tmat
      I := Imat
      J := Jmat
      d := fun _ => rfl
      e := fun _ => rfl
      dd := hdd
      edge := hedge
      face := hface
      idx := hidx }
  refine ⟨C, ⟨0, rfl, fun k => Fin.eq_zero k⟩, ?_⟩
  -- Dimension identity: `C.interior ψ = finrank ℂ (crossed (ψ ∘ h)) - 1` for every `ψ ≠ 1`!
  intro ψ hψ
  let Dψ : Mat ℂ 1 m := C.D.map (evalAt ψ)
  let Aψ : Mat ℂ m r := C.A.map (evalAt ψ)
  have hDA0 : Dψ * Aψ = 0 := by
    have := congrArg (Matrix.map · (evalAt ψ)) C.dd
    simpa [Dψ, Aψ, Matrix.map_mul] using this
  -- `Dψ ≠ 0` since `ψ ≠ 1` and `C.g` generates `G`
  have hDψ_ne : Dψ.toLin' ≠ 0 := by
    intro h0
    apply hψ; ext x
    change ψ x = 1
    have hsub : ∀ j : Fin m, C.g j ∈ AddSubgroup.closure {y : G | ψ y = 1} := by
      intro j
      apply AddSubgroup.subset_closure
      have hj := congrFun (congrArg (fun f : (Fin m → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) => f (Pi.single j 1)) h0) 0
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        LinearMap.zero_apply, Pi.zero_apply] at hj
      have hDj : Dψ 0 j = ψ (C.g j) - 1 := by
        simp [Dψ, C, Dmat, evalAt_single]
      exact sub_eq_zero.mp (hDj ▸ hj)
    have hx_mem : x ∈ AddSubgroup.closure {y : G | ψ y = 1} := C.gen _ hsub x
    refine AddSubgroup.closure_induction (fun _ hy => hy) (by simp)
      (fun a b _ _ ha hb => by rw [AddChar.map_add_eq_mul, ha, hb, mul_one])
      (fun a _ ha => by rw [AddChar.map_neg_eq_inv, ha, inv_one]) hx_mem
  have hrangeD : Module.finrank ℂ (LinearMap.range Dψ.toLin') = 1 := by
    have hle : Module.finrank ℂ (LinearMap.range Dψ.toLin') ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range Dψ.toLin')
      simpa using this
    have hpos : 0 < Module.finrank ℂ (LinearMap.range Dψ.toLin') := by
      apply Module.finrank_pos_iff.mpr
      have hex : ∃ v, Dψ.toLin' v ≠ 0 := by
        by_contra hall; push Not at hall
        exact hDψ_ne (LinearMap.ext hall)
      obtain ⟨v, hv⟩ := hex
      exact ⟨⟨⟨Dψ.toLin' v, v, rfl⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
    omega
  have hm_ge1 : 1 ≤ m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Dψ.toLin'
    rw [hrangeD, Module.finrank_fin_fun] at hrn
    omega
  have hkerD : Module.finrank ℂ (LinearMap.ker Dψ.toLin') = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Dψ.toLin'
    rw [hrangeD] at hrn
    have hm : Module.finrank ℂ (Fin m → ℂ) = m := Module.finrank_fin_fun ℂ
    omega
  -- `range Aψ ≤ ker Dψ`, so `beta Dψ Aψ = finrank (ker Dψ) - rank Aψ = (m - 1) - rank Aψ`
  have hle_ker : LinearMap.range Aψ.toLin' ≤ LinearMap.ker Dψ.toLin' := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    have hcomp : Dψ.toLin' (Aψ.toLin' v) = (Dψ * Aψ).toLin' v := by
      rw [Matrix.toLin'_mul]; rfl
    rw [hcomp, hDA0]; simp
  have hbeta_eq : C.interior ψ = (m - 1) - Aψ.rank := by
    dsimp only [Cells.interior, beta]
    set Z := LinearMap.ker Dψ.toLin'
    set S := (LinearMap.range Aψ.toLin').comap Z.subtype
    have hq := Submodule.finrank_quotient_add_finrank S
    have hS_fin : Module.finrank ℂ S = Aψ.rank := by
      have hmap : S.map Z.subtype = LinearMap.range Aψ.toLin' :=
        Submodule.map_comap_eq_self (by simpa [Z] using hle_ker)
      have hinj : Function.Injective Z.subtype := Subtype.val_injective
      rw [LinearEquiv.finrank_eq (LinearEquiv.ofInjective (Z.subtype.domRestrict S)
        (fun a b h => Subtype.ext (hinj h)))]
      have hrange_eq : LinearMap.range (Z.subtype.domRestrict S) = LinearMap.range Aψ.toLin' := by
        rw [← hmap]; ext x; simp
      rw [hrange_eq]; exact Matrix.finrank_range_mulVecLin Aψ
    rw [hkerD, hS_fin] at hq
    change Module.finrank ℂ (↥Z ⧸ S) = (m - 1) - Aψ.rank
    omega
  -- On the other hand, `crossed ≃ₗ ker (Aψᵀ)` has `finrank = m - rank (Aψᵀ) = m - rank Aψ`!
  have hAψ_eq : Aψ = Matrix.of fun j k => evalAt ψ (foxDeriv (h.comp φ) j (R k)) := by
    ext j k; rfl
  have hcrossed_eq : Module.finrank ℂ (crossed (fun g : π => ψ (Multiplicative.toAdd (h g)))) =
      m - Aψ.rank := by
    have heq := LinearEquiv.finrank_eq (crossedEquivKerTranspose h φ R hφ_surj hφ_ker ψ)
    rw [heq, ← hAψ_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker (Aψ.transpose).toLin'
    have hm : Module.finrank ℂ (Fin m → ℂ) = m := Module.finrank_fin_fun ℂ
    have hrt : Module.finrank ℂ (LinearMap.range (Aψ.transpose).toLin') = Aψ.rank := by
      exact (Matrix.finrank_range_mulVecLin Aψᵀ).trans (Matrix.rank_transpose Aψ)
    omega
  have hrk_le : Aψ.rank ≤ m - 1 := by
    have := Submodule.finrank_mono hle_ker
    rw [hkerD] at this
    exact (Matrix.finrank_range_mulVecLin Aψ).symm.trans_le this
  have hm_pos : 1 ≤ m := by
    by_contra hm0; push Not at hm0
    have hm' : m = 0 := by omega
    subst hm'
    exact hDψ_ne (LinearMap.ext fun v => by ext i; simp [Matrix.toLin'_apply, Matrix.mulVec])
  rw [hbeta_eq, hcrossed_eq]
  omega

end FoxCalculus

/-! ## Part 3: Linking-free degree-2 cardinality reduction and Hermitian signature lemma -/

section LinkingFreeDuality

/-- Pure 5-term exact sequence cardinality identity: if
`0 → A₂ → R₂ → B —i→ G → R₁ → 0` is an exact sequence of finite abelian groups with
Poincaré-Lefschetz cardinality equalities `|R₂| = |G|` and `|A₂| = |R₁|`, then `|ker i|² = |B|`. -/
theorem card_ker_sq_eq_of_five_term_exact
    {A₂ R₂ B G R₁ : Type}
    [AddCommGroup A₂] [AddCommGroup R₂] [AddCommGroup B] [AddCommGroup G] [AddCommGroup R₁]
    [Finite A₂] [Finite R₂] [Finite B] [Finite G] [Finite R₁]
    (f₁ : A₂ →+ R₂) (f₂ : R₂ →+ B) (i : B →+ G) (f₃ : G →+ R₁)
    (hf₁_inj : Function.Injective f₁)
    (hex₁ : f₂.ker = f₁.range)
    (hex₂ : i.ker = f₂.range)
    (hex₃ : f₃.ker = i.range)
    (hf₃_surj : Function.Surjective f₃)
    (hcard_R₂ : Nat.card R₂ = Nat.card G)
    (hcard_A₂ : Nat.card A₂ = Nat.card R₁) :
    Nat.card i.ker * Nat.card i.ker = Nat.card B := by
  have h1 : Nat.card f₁.range = Nat.card A₂ :=
    Nat.card_congr (Equiv.ofBijective (fun a : A₂ => (⟨f₁ a, ⟨a, rfl⟩⟩ : f₁.range))
      ⟨fun a b h => hf₁_inj (congrArg Subtype.val h),
        fun ⟨_, a, ha⟩ => ⟨a, Subtype.ext ha⟩⟩).symm
  have h2 : Nat.card R₂ = Nat.card f₂.range * Nat.card f₂.ker := by
    have hq := AddSubgroup.card_mul_index f₂.ker
    have hidx : f₂.ker.index = Nat.card f₂.range := by
      have e := QuotientAddGroup.quotientKerEquivRange f₂
      rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv]
    rw [hidx, mul_comm] at hq
    exact hq.symm
  have h3 : Nat.card G = Nat.card f₃.range * Nat.card f₃.ker := by
    have hq := AddSubgroup.card_mul_index f₃.ker
    have hidx : f₃.ker.index = Nat.card f₃.range := by
      have e := QuotientAddGroup.quotientKerEquivRange f₃
      rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv]
    rw [hidx, mul_comm] at hq
    exact hq.symm
  have h4 : Nat.card f₃.range = Nat.card R₁ := by
    have htop : f₃.range = ⊤ := AddMonoidHom.range_eq_top.mpr hf₃_surj
    rw [htop]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  have h5 : Nat.card B = Nat.card i.range * Nat.card i.ker := by
    have hq := AddSubgroup.card_mul_index i.ker
    have hidx : i.ker.index = Nat.card i.range := by
      have e := QuotientAddGroup.quotientKerEquivRange i
      rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv]
    rw [hidx, mul_comm] at hq
    exact hq.symm
  have hker_eq_range : Nat.card i.ker = Nat.card i.range := by
    rw [hex₁, h1] at h2
    rw [← hex₂] at h2
    rw [h4, hex₃] at h3
    have hA_pos : 0 < Nat.card A₂ := Nat.card_pos
    have heq : Nat.card i.ker * Nat.card A₂ = Nat.card A₂ * Nat.card i.range := by
      calc Nat.card i.ker * Nat.card A₂ = Nat.card R₂ := h2.symm
        _ = Nat.card G := hcard_R₂
        _ = Nat.card R₁ * Nat.card i.range := h3
        _ = Nat.card A₂ * Nat.card i.range := by rw [hcard_A₂]
    rw [mul_comm (Nat.card A₂)] at heq
    exact Nat.eq_of_mul_eq_mul_right hA_pos heq
  rw [h5, ← hker_eq_range]

/-- For a cyclic boundary group `ZMod n`, the pure cardinality condition `|ker i|² = n`
automatically implies `Lag i.ker` and `Restrictions i` WITHOUT computing any linking form! -/
theorem lag_and_restrictions_of_card_ker_sq_eq {G : Type} [AddCommGroup G] [Finite G]
    (n : ℕ) [NeZero n] (i : ZMod n →+ G) (hcard : Nat.card i.ker * Nat.card i.ker = n) :
    Lag i.ker ∧ Restrictions i := by
  set m := Nat.card i.ker
  have hm_pos : 0 < m := Nat.card_pos
  have hle : i.ker ≤ multiples n m := by
    intro x hx
    have hord : m • x = 0 := by
      have h1 : (Nat.card i.ker) • (⟨x, hx⟩ : i.ker) = 0 :=
        card_nsmul_eq_zero' (x := (⟨x, hx⟩ : i.ker))
      exact congrArg Subtype.val h1
    have hval : (m * x.val) % n = 0 := by
      have h2 : ((m * x.val : ℕ) : ZMod n) = 0 := by
        simpa [nsmul_eq_mul, ZMod.natCast_zmod_val] using hord
      exact (ZMod.natCast_eq_zero_iff (m * x.val) n).mp h2 |> Nat.mod_eq_zero_of_dvd
    have hdvd : m * m ∣ m * x.val := by rw [hcard]; exact Nat.dvd_of_mod_eq_zero hval
    have hmdvd : m ∣ x.val := (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd
    obtain ⟨k, hk⟩ := hmdvd
    refine ⟨(k : ZMod n), ?_⟩
    change (m : ZMod n) * (k : ZMod n) = x
    rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  have hcard_mult : Nat.card (multiples n m) = m := by
    have hf : ((AddMonoidHom.mulLeft (m : ZMod n)).ker).index = Nat.card (multiples n m) := by
      have e := QuotientAddGroup.quotientKerEquivRange (AddMonoidHom.mulLeft (m : ZMod n))
      rw [AddSubgroup.index_eq_card, Nat.card_congr e.toEquiv]
      rfl
    have hker_eq : (AddMonoidHom.mulLeft (m : ZMod n)).ker = multiples n m := by
      ext x
      simp only [AddMonoidHom.mem_ker, multiples, AddMonoidHom.mem_range]
      constructor
      · intro hx
        change (m : ZMod n) * x = 0 at hx
        have h2 : ((m * x.val : ℕ) : ZMod n) = 0 := by
          simpa [ZMod.natCast_zmod_val] using hx
        have hdvd : m * m ∣ m * x.val := by rw [hcard]; exact (ZMod.natCast_eq_zero_iff _ _).mp h2
        obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd
        refine ⟨(k : ZMod n), ?_⟩
        change (m : ZMod n) * (k : ZMod n) = x
        rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
      · rintro ⟨y, rfl⟩
        change (m : ZMod n) * ((m : ZMod n) * y) = 0
        rw [← mul_assoc, ← Nat.cast_mul, hcard, ZMod.natCast_self, zero_mul]
    have hmul := AddSubgroup.card_mul_index (AddMonoidHom.mulLeft (m : ZMod n)).ker
    rw [hf, hker_eq, Nat.card_zmod] at hmul
    -- `Nat.card (multiples n m) ^ 2 = n = m ^ 2`
    nlinarith [Nat.card_pos (α := multiples n m)]
  have heq : i.ker = multiples n m := by
    have : Fintype i.ker := Fintype.ofFinite i.ker
    have : Fintype (multiples n m) := Fintype.ofFinite (multiples n m)
    have hinj : Function.Injective (AddSubgroup.inclusion hle) :=
      AddSubgroup.inclusion_injective hle
    have hfc : Fintype.card i.ker = Fintype.card (multiples n m) := by
      rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard_mult]
    have hbij : Function.Bijective (AddSubgroup.inclusion hle) :=
      (Fintype.bijective_iff_injective_and_card (AddSubgroup.inclusion hle)).mpr ⟨hinj, hfc⟩
    ext x; constructor
    · exact fun hx => hle hx
    · intro hx
      obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
      have : y.1 = x := congrArg Subtype.val hy
      exact this ▸ y.2
  have hlag : Lag i.ker := by
    rw [heq]
    intro x
    simp only [multiples, AddMonoidHom.mem_range]
    constructor
    · rintro ⟨a, rfl⟩ y ⟨b, rfl⟩
      change (m : ZMod n) * a * ((m : ZMod n) * b) = 0
      calc (m : ZMod n) * a * ((m : ZMod n) * b)
          = ((m * m : ℕ) : ZMod n) * (a * b) := by push_cast; ring
        _ = 0 := by rw [hcard, ZMod.natCast_self, zero_mul]
    · intro hall
      have hm_zero : x * (m : ZMod n) = 0 := hall (m : ZMod n) ⟨1, by change (m : ZMod n) * 1 = _; exact mul_one _⟩
      have h2 : ((m * x.val : ℕ) : ZMod n) = 0 := by
        simpa [mul_comm, ZMod.natCast_zmod_val] using hm_zero
      have hdvd : m * m ∣ m * x.val := by rw [hcard]; exact (ZMod.natCast_eq_zero_iff _ _).mp h2
      obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd
      refine ⟨(k : ZMod n), ?_⟩
      change (m : ZMod n) * (k : ZMod n) = x
      rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]
  exact ⟨hlag, (Frontier.Review07LensCobordism.restriction n i).mpr hlag⟩

/-- Algebraic Hermitian signature reduction: any orthogonal decomposition of a Hermitian form
on a `b₂`-dimensional `ℂ`-space with radical dimension `c`, positive subspace dimension `pos`,
negative subspace dimension `neg`, and Euler/duality relations `b₂ = 1 + b₁ + b₃`,
`b₁ + c = η + b₃`, `pos + neg + c = b₂` produces `SignatureData b₁ η R` for `R = ±(pos - neg)`. -/
theorem signatureData_of_sylvester_dims {b₁ b₂ b₃ η c pos neg : ℕ} {R : ℚ}
    (heuler : b₂ = 1 + b₁ + b₃) (hpair : b₁ + c = η + b₃)
    (hsylv : pos + neg + c = b₂) (hsign : R = (pos : ℚ) - neg ∨ R = (neg : ℚ) - pos) :
    SignatureData b₁ η R :=
  ⟨b₂, b₃, c, pos, neg, heuler, hpair, hsylv, hsign⟩

end LinkingFreeDuality
end Pillar4

namespace Pillar5
open Frontier.Review07LensCobordism

/-! ## Part 1: Explicit geometric symmetries on `Sphere3`, `Lens n`, and `LensSpace n q` -/

section GeometricSymmetries

abbrev zeta5 (n : ℕ) (k : ℕ) : ℂ :=
  Frontier.Neon07LensCobordism.zeta n (k : ℤ)

lemma zeta_add (n a b : ℕ) : zeta5 n (a + b) = zeta5 n a * zeta5 n b := by
  simp only [zeta5, Frontier.Neon07LensCobordism.zeta, ← Complex.exp_add]; congr 1; push_cast; ring

lemma zeta_mod (n k : ℕ) [NeZero n] : zeta5 n (k % n) = zeta5 n k := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : k = k % n + n * (k / n) := (Nat.mod_add_div k n).symm
  conv_rhs => rw [hdiv]
  rw [zeta_add]
  have hmul : zeta5 n (n * (k / n)) = 1 := by
    simp only [zeta5, Frontier.Neon07LensCobordism.zeta]
    have : 2 * ↑Real.pi * Complex.I * (((n * (k / n) : ℕ) : ℤ) : ℂ) / (n : ℂ) =
        ((k / n : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [Int.cast_natCast, Nat.cast_mul]; field_simp [hne]
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hmul, mul_one]

lemma norm_zeta (n k : ℕ) : ‖zeta5 n k‖ = 1 := by
  simp only [zeta5, Frontier.Neon07LensCobordism.zeta]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (((k : ℕ) : ℤ) : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma conj_zeta (n k : ℕ) [NeZero n] :
    starRingEnd ℂ (zeta5 n k) = zeta5 n ((-(k : ZMod n)).val) := by
  have hprod : zeta5 n k * zeta5 n ((-(k : ZMod n)).val) = 1 := by
    rw [← zeta_add, ← zeta_mod]
    have hsum : (k + (-(k : ZMod n)).val) % n = 0 := by
      have h0 : ((k + (-(k : ZMod n)).val : ℕ) : ZMod n) = 0 := by
        push_cast; rw [ZMod.natCast_zmod_val, add_neg_cancel]
      exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp h0)
    rw [hsum]; simp [zeta5, Frontier.Neon07LensCobordism.zeta]
  have hconj_mul : zeta5 n k * starRingEnd ℂ (zeta5 n k) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zeta]
    norm_num
  have hnz : zeta5 n k ≠ 0 := by
    intro h0; have := norm_zeta n k; rw [h0, norm_zero] at this; norm_num at this
  exact mul_left_cancel₀ hnz (hconj_mul.trans hprod.symm)

lemma sphere3_norm_sq (x : Sphere3) : ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 = 1 := by
  have h1 : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  have h2 : ‖x.val‖ ^ 2 = ∑ i : Fin 2, ‖x.val i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [h1, one_pow, Fin.sum_univ_two] at h2
  exact h2.symm

/-- Equivariance of `sphere3Amphicheiral` when `q^2 ≡ -1 (mod n)`:
`τ(ζ^a z, ζ^{qa} w) = (ζ^{-qa} w̄, ζ^{-q^2 a} z) = (-qa) +ᵥ τ(z, w)`. -/
theorem sphere3Amphicheiral_equivariant {n q : ℕ} [NeZero n] (hq : (q : ZMod n) * q = -1)
    (a : ZMod n) (x : Sphere3) :
    sphere3Amphicheiral (lensVAdd n q a x) =
      lensVAdd n q (-(q : ZMod n) * a) (sphere3Amphicheiral x) := by
  apply Subtype.ext; ext i; fin_cases i <;> dsimp only
  · change starRingEnd ℂ (zeta5 n (q * a.val) * x.val 1) =
      zeta5 n ((-(q : ZMod n) * a).val) * starRingEnd ℂ (x.val 1)
    rw [map_mul, conj_zeta]
    congr 1
    have heq : -((q * a.val : ℕ) : ZMod n) = -(q : ZMod n) * a := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val, neg_mul]
    rw [heq]
  · change zeta5 n a.val * x.val 0 = zeta5 n (q * (-(q : ZMod n) * a).val) * x.val 0
    congr 1
    rw [← zeta_mod n (q * (-(q : ZMod n) * a).val), ← zeta_mod n a.val]
    congr 1
    have hmod : ((q * (-(q : ZMod n) * a).val : ℕ) : ZMod n) = ((a.val : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      calc (q : ZMod n) * (-(q : ZMod n) * a) = -((q : ZMod n) * q) * a := by ring
        _ = -(-1) * a := by rw [hq]
        _ = a := by ring
    have h1 : (q * (-(q : ZMod n) * a).val) % n = a.val % n := by
      rw [← ZMod.val_natCast, ← ZMod.val_natCast, hmod]
    exact h1.symm

end GeometricSymmetries

/-! ## Part 2: Linking Witt group `W(ℚ/ℤ)` and metabolicity theorems -/

section LinkingWitt

lemma qModZ_eq_zero_iff (r : ℚ) :
    (QuotientAddGroup.mk r : QModZ) = 0 ↔ ∃ k : ℤ, (k : ℚ) = r := by
  rw [QuotientAddGroup.eq_zero_iff]
  simp only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul, mul_one]

lemma zmod_div_eq_zero_iff {n : ℕ} [NeZero n] (a : ℤ) :
    (QuotientAddGroup.mk ((a : ℚ) / (n : ℚ)) : QModZ) = 0 ↔ (a : ZMod n) = 0 := by
  rw [qModZ_eq_zero_iff]
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · rintro ⟨k, hk⟩
    have ha : (a : ℚ) = (k : ℚ) * (n : ℚ) := (eq_div_iff hne).mp hk |>.symm
    have haZ : a = k * (n : ℤ) := by exact_mod_cast ha
    rw [haZ, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero]
  · intro ha0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at ha0
    obtain ⟨k, hk⟩ := ha0
    refine ⟨k, ?_⟩
    rw [hk]; push_cast; field_simp [hne]

lemma lensLinkingForm_eq_zero_iff {n q : ℕ} [NeZero n] (hcop : Nat.Coprime n q) (x y : ZMod n) :
    (lensLinkingForm n q hcop).form x y = 0 ↔ (q : ZMod n) * x * y = 0 := by
  change (QuotientAddGroup.mk ((((q : ZMod n) * x * y).val : ℚ) / (n : ℚ)) : QModZ) = 0 ↔ _
  have h2 : (((((q : ZMod n) * x * y).val : ℤ) : ℚ) / (n : ℚ)) =
      (((q : ZMod n) * x * y).val : ℚ) / (n : ℚ) := by simp
  rw [← h2, zmod_div_eq_zero_iff]
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val]

/-- Every lens space `L(m², q)` (with `gcd(m², q) = 1`), including `L(16, 1)` and all `L(p^{2e}, q_e)`,
has metabolic linking form (zero in `W(ℚ/ℤ)`). -/
theorem lensLinkingForm_square_isMetabolic (m q : ℕ) [NeZero m]
    (hcop : Nat.Coprime (m * m) q) :
    have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
    (lensLinkingForm (m * m) q hcop).IsMetabolic := by
  have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
  have hu : IsUnit (q : ZMod (m * m)) := (ZMod.isUnit_iff_coprime q (m * m)).mpr hcop.symm
  refine ⟨multiples (m * m) m, fun (x : ZMod (m * m)) => ?_⟩
  change x ∈ multiples (m * m) m ↔
    ∀ y : ZMod (m * m), y ∈ multiples (m * m) m → (lensLinkingForm (m * m) q hcop).form x y = 0
  simp only [lensLinkingForm_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩ y ⟨b, rfl⟩
    change (q : ZMod (m * m)) * ((m : ZMod (m * m)) * a) * ((m : ZMod (m * m)) * b) = 0
    have hmul : (q : ZMod (m * m)) * ((m : ZMod (m * m)) * a) * ((m : ZMod (m * m)) * b) =
        ((m * m : ℕ) : ZMod (m * m)) * ((q : ZMod (m * m)) * a * b) := by
      push_cast; ring
    rw [hmul, ZMod.natCast_self, zero_mul]
  · intro hall
    have hm := hall (m : ZMod (m * m)) ⟨1, by change (m : ZMod (m * m)) * 1 = _; exact mul_one _⟩
    have hxm : x * (m : ZMod (m * m)) = 0 := by
      have : (q : ZMod (m * m)) * (x * (m : ZMod (m * m))) = 0 := by rwa [← mul_assoc]
      exact hu.mul_right_eq_zero.mp this
    have hdvd : m * m ∣ m * x.val := by
      have hcast : ((m * x.val : ℕ) : ZMod (m * m)) = 0 := by
        simpa [mul_comm, ZMod.natCast_zmod_val] using hxm
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
    obtain ⟨k, hk⟩ := (Nat.mul_dvd_mul_iff_left hm_pos).mp hdvd
    exact ⟨(k : ZMod (m * m)), by
      change (m : ZMod (m * m)) * (k : ZMod (m * m)) = x
      rw [← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]⟩

/-- Non-square lens spaces (e.g. `L(5, 1)`) are NOT metabolic in `W(ℚ/ℤ)`. -/
theorem lensLinkingForm_not_isMetabolic_of_not_square {n q : ℕ} [NeZero n]
    (hcop : Nat.Coprime n q) (hnsq : ¬ ∃ m : ℕ, n = m * m) :
    ¬ (lensLinkingForm n q hcop).IsMetabolic := by
  rintro ⟨K, hK⟩
  have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop.symm
  let K' : AddSubgroup (ZMod n) :=
    { carrier := K.carrier
      zero_mem' := K.zero_mem'
      add_mem' := K.add_mem'
      neg_mem' := K.neg_mem' }
  have hlag : Lag K' := by
    intro x
    have hKx : x ∈ K' ↔ ∀ y ∈ K', (lensLinkingForm n q hcop).form x y = 0 := hK x
    rw [hKx]
    constructor
    · intro h y hy
      have h0 := (lensLinkingForm_eq_zero_iff hcop x y).mp (h y hy)
      rw [mul_assoc] at h0
      exact hu.mul_right_eq_zero.mp h0
    · intro h y hy
      rw [lensLinkingForm_eq_zero_iff, mul_assoc, h y hy, mul_zero]
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  exact hnsq ((Frontier.Review07LensCobordism.metabolic n hpos).mp ⟨K', hlag⟩)

/-- Every two-prime amphicheiral difference `L(5p, q_+) # -L(5p, q_-)` with
`q_+ ≡ q_- (mod p)`, `q_+ ≡ 2 (mod 5)`, `q_- ≡ 3 (mod 5)` is metabolic (zero in `W(ℚ/ℤ)`). -/
theorem lensLinkingForm_five_pair_isMetabolic (p q1 q2 : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p)
    (heq_p : (q1 : ZMod p) = q2) (hsq_p : (q1 : ZMod p) ^ 2 = -1)
    (hq1_5 : (q1 : ZMod 5) = 2) (hq2_5 : (q2 : ZMod 5) = 3) :
    have : NeZero (5 * p) := ⟨mul_ne_zero (by decide) hp.out.ne_zero⟩
    ∃ (hc1 : Nat.Coprime (5 * p) q1) (hc2 : Nat.Coprime (5 * p) q2),
      ((lensLinkingForm (5 * p) q1 hc1).sum (lensLinkingForm (5 * p) q2 hc2).neg).IsMetabolic := by
  have : NeZero (5 * p) := ⟨mul_ne_zero (by decide) hp.out.ne_zero⟩
  have hcop5p : Nat.Coprime 5 p := (Nat.coprime_primes (by decide) hp.out).mpr (by omega)
  have hcop_q1_p : Nat.Coprime p q1 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hdvd
    have h0 : (q1 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q1 p).mpr hdvd
    rw [h0, zero_pow two_ne_zero] at hsq_p
    have : (1 : ZMod p) = 0 := by rw [← neg_neg (1 : ZMod p), ← hsq_p, neg_zero]
    exact one_ne_zero this
  have hcop_q2_p : Nat.Coprime p q2 := by
    rw [Nat.Prime.coprime_iff_not_dvd hp.out]
    intro hdvd
    have h0 : (q2 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q2 p).mpr hdvd
    rw [heq_p, h0, zero_pow two_ne_zero] at hsq_p
    have : (1 : ZMod p) = 0 := by rw [← neg_neg (1 : ZMod p), ← hsq_p, neg_zero]
    exact one_ne_zero this
  have hcop_q1_5 : Nat.Coprime 5 q1 := by
    rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
    intro hdvd
    have h0 : (q1 : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff q1 5).mpr hdvd
    rw [hq1_5] at h0; revert h0; decide
  have hcop_q2_5 : Nat.Coprime 5 q2 := by
    rw [Nat.Prime.coprime_iff_not_dvd (by decide)]
    intro hdvd
    have h0 : (q2 : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff q2 5).mpr hdvd
    rw [hq2_5] at h0; revert h0; decide
  have hc1 : Nat.Coprime (5 * p) q1 := hcop_q1_5.mul_left hcop_q1_p
  have hc2 : Nat.Coprime (5 * p) q2 := hcop_q2_5.mul_left hcop_q2_p
  refine ⟨hc1, hc2, ?_⟩
  -- Construct CRT multiplier `v : ZMod (5 * p)` with `v ≡ 2 (mod 5)` and `v ≡ 1 (mod p)`
  let eCRT : ZMod (5 * p) ≃+* ZMod 5 × ZMod p := ZMod.chineseRemainder hcop5p
  let v : ZMod (5 * p) := eCRT.symm (2, 1)
  have hv_sq : v ^ 2 * (q2 : ZMod (5 * p)) = (q1 : ZMod (5 * p)) := by
    apply eCRT.injective
    rw [map_mul, map_pow, RingEquiv.apply_symm_apply, map_natCast, map_natCast]
    ext
    · change (2 : ZMod 5) ^ 2 * (q2 : ZMod 5) = (q1 : ZMod 5)
      rw [hq1_5, hq2_5]; decide
    · change (1 : ZMod p) ^ 2 * (q2 : ZMod p) = (q1 : ZMod p)
      rw [one_pow, one_mul, heq_p]
  have hv_unit : IsUnit v := by
    have h1 : IsUnit (eCRT v) := by
      rw [RingEquiv.apply_symm_apply, Prod.isUnit_iff]
      exact ⟨⟨⟨2, 3, by decide, by decide⟩, rfl⟩, isUnit_one⟩
    obtain ⟨u, hu⟩ := h1
    refine ⟨⟨eCRT.symm u.val, eCRT.symm u.inv, by rw [← map_mul, u.val_inv, map_one], by rw [← map_mul, u.inv_val, map_one]⟩, ?_⟩
    change eCRT.symm u.val = v; rw [hu, RingEquiv.symm_apply_apply]
  let K : AddSubgroup (ZMod (5 * p) × ZMod (5 * p)) :=
    { carrier := {x | x.2 = v * x.1}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at ha hb ⊢; rw [ha, hb, mul_add]
      neg_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq, Prod.fst_neg, Prod.snd_neg] at ha ⊢; rw [ha, mul_neg] }
  refine ⟨K, fun (x : ZMod (5 * p) × ZMod (5 * p)) => ?_⟩
  -- Simplify `(L₁ ⊕ -L₂).form x y = 0` to `q1 * x.1 * y.1 - q2 * x.2 * y.2 = 0` in `ZMod (5*p)`
  have hform_zero : ∀ a b : ZMod (5 * p) × ZMod (5 * p),
      ((lensLinkingForm (5 * p) q1 hc1).sum (lensLinkingForm (5 * p) q2 hc2).neg).form a b = 0 ↔
      (q1 : ZMod (5 * p)) * a.1 * b.1 - (q2 : ZMod (5 * p)) * a.2 * b.2 = 0 := by
    intro a b
    change QuotientAddGroup.mk ((((q1 : ZMod (5 * p)) * a.1 * b.1).val : ℚ) / ((5 * p : ℕ) : ℚ)) +
      -QuotientAddGroup.mk ((((q2 : ZMod (5 * p)) * a.2 * b.2).val : ℚ) / ((5 * p : ℕ) : ℚ)) = 0 ↔ _
    rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
    have hsub : ((((q1 : ZMod (5 * p)) * a.1 * b.1).val : ℚ) / ((5 * p : ℕ) : ℚ) +
        -((((q2 : ZMod (5 * p)) * a.2 * b.2).val : ℚ) / ((5 * p : ℕ) : ℚ))) =
        ((((((q1 : ZMod (5 * p)) * a.1 * b.1).val : ℤ) - (((q2 : ZMod (5 * p)) * a.2 * b.2).val : ℤ) : ℤ) : ℚ) /
          ((5 * p : ℕ) : ℚ)) := by
      push_cast; ring
    rw [hsub, zmod_div_eq_zero_iff]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  change x ∈ K ↔
    ∀ y : ZMod (5 * p) × ZMod (5 * p), y ∈ K →
      ((lensLinkingForm (5 * p) q1 hc1).sum (lensLinkingForm (5 * p) q2 hc2).neg).form x y = 0
  simp only [hform_zero]
  constructor
  · intro hx y hy
    change x.2 = v * x.1 at hx
    change y.2 = v * y.1 at hy
    rw [hx, hy]
    calc (q1 : ZMod (5 * p)) * x.1 * y.1 - (q2 : ZMod (5 * p)) * (v * x.1) * (v * y.1)
        = ((q1 : ZMod (5 * p)) - v ^ 2 * (q2 : ZMod (5 * p))) * (x.1 * y.1) := by ring
      _ = 0 := by rw [hv_sq, sub_self, zero_mul]
  · intro hall
    have h1 := hall (1, v) (by change v = v * 1; rw [mul_one])
    rw [mul_one, ← hv_sq] at h1
    have hfac : v * (q2 : ZMod (5 * p)) * (v * x.1 - x.2) = 0 := by
      linear_combination h1
    have hu2 : IsUnit (q2 : ZMod (5 * p)) := (ZMod.isUnit_iff_coprime q2 (5 * p)).mpr hc2.symm
    have hdiff : v * x.1 - x.2 = 0 := (hv_unit.mul hu2).mul_right_eq_zero.mp hfac
    exact (sub_eq_zero.mp hdiff).symm

end LinkingWitt

/-! ## Part 3: Infinitely many primes `p ≡ 1 (mod 4)` and CRT two-prime witness sequence -/

section PrimesOneModFour

/-- Euclid's theorem for primes `p ≡ 1 (mod 4)`: there are arbitrarily large primes `p ≡ 1 (mod 4)`. -/
theorem exists_prime_gt_mod_four (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 4 = 1 := by
  let M : ℕ := (2 * N.factorial) ^ 2 + 1
  have hM_gt : 1 < M := by
    have hf : 1 ≤ N.factorial := Nat.factorial_pos N
    dsimp [M]; nlinarith
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hM_gt.ne'
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt : N < p := by
    by_contra hle; push Not at hle
    have hdvd_fac : p ∣ N.factorial := Nat.dvd_factorial hp.pos hle
    have hdvd_sq : p ∣ (2 * N.factorial) ^ 2 := dvd_pow (dvd_mul_of_dvd_right hdvd_fac 2) two_ne_zero
    have hdvd_one : p ∣ 1 := (Nat.dvd_add_right hdvd_sq).mp hdvd
    exact hp.not_dvd_one hdvd_one
  have hp_ne2 : p ≠ 2 := by
    intro hp2; subst hp2
    have hM2 : M = 2 * (2 * N.factorial * N.factorial) + 1 := by dsimp [M]; ring
    have hmod : M % 2 = 1 := by omega
    have h0 : M % 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hsq : IsSquare (-1 : ZMod p) := by
    refine ⟨((2 * N.factorial : ℕ) : ZMod p), ?_⟩
    have h0 : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hdvd
    dsimp [M] at h0
    push_cast at h0 ⊢
    rw [← sq]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  have hmod4 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hodd : p % 2 = 1 := hp.odd_of_ne_two hp_ne2 |> Nat.odd_iff.mp
  exact ⟨p, hp_gt, hp, by omega⟩

/-- Strictly increasing sequence of primes `> 5` congruent to `1 (mod 4)`. -/
def primeOneModFour : ℕ → ℕ
  | 0 => Classical.choose (exists_prime_gt_mod_four 5)
  | k + 1 => Classical.choose (exists_prime_gt_mod_four (primeOneModFour k))

lemma primeOneModFour_spec (k : ℕ) :
    5 < primeOneModFour k ∧ (primeOneModFour k).Prime ∧ primeOneModFour k % 4 = 1 := by
  induction k with
  | zero => exact Classical.choose_spec (exists_prime_gt_mod_four 5)
  | succ k ih =>
    have h := Classical.choose_spec (exists_prime_gt_mod_four (primeOneModFour k))
    exact ⟨lt_trans ih.1 h.1, h.2.1, h.2.2⟩

lemma primeOneModFour_strictMono : StrictMono primeOneModFour :=
  strictMono_nat_of_lt_succ fun k =>
    (Classical.choose_spec (exists_prime_gt_mod_four (primeOneModFour k))).1

/-- For every prime `p > 5` with `p ≡ 1 (mod 4)`, construct explicit CRT parameters `a, b < 5p`
satisfying all hypotheses of `Review07LensCobordism.Five_Stmt` and `FiveKernel_Stmt`,
and yielding a metabolic pair `L(5p, a) # -L(5p, b)` with nonzero defect difference. -/
theorem exists_five_pair_params (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 < p) (h4 : p % 4 = 1) :
    ∃ a b : ℕ, (a : ZMod p) = b ∧ (a : ZMod p) ^ 2 = -1 ∧
      (a : ZMod 5) = 2 ∧ (b : ZMod 5) = 3 ∧
      (a : ZMod (5 * p)) ^ 2 = -1 ∧ (b : ZMod (5 * p)) ^ 2 = -1 := by
  have hcop5p : Nat.Coprime 5 p := (Nat.coprime_primes (by decide) hp.out).mpr (by omega)
  have hsq : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  obtain ⟨r, hr0⟩ := hsq
  have hr : r ^ 2 = -1 := by rw [sq]; exact hr0.symm
  let eCRT : ZMod (5 * p) ≃+* ZMod 5 × ZMod p := ZMod.chineseRemainder hcop5p
  let aZ : ZMod (5 * p) := eCRT.symm (2, r)
  let bZ : ZMod (5 * p) := eCRT.symm (3, r)
  have : NeZero (5 * p) := ⟨mul_ne_zero (by decide) hp.out.ne_zero⟩
  have hcast_p : ∀ z : ZMod (5 * p), (z.val : ZMod p) = (eCRT z).2 := fun z => by
    have h1 : (eCRT (z.val : ZMod (5 * p))).2 = (z.val : ZMod p) := by
      rw [map_natCast]; rfl
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.symm
  have hcast_5 : ∀ z : ZMod (5 * p), (z.val : ZMod 5) = (eCRT z).1 := fun z => by
    have h1 : (eCRT (z.val : ZMod (5 * p))).1 = (z.val : ZMod 5) := by
      rw [map_natCast]; rfl
    rw [ZMod.natCast_zmod_val] at h1
    exact h1.symm
  refine ⟨aZ.val, bZ.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcast_p aZ, hcast_p bZ]; simp [aZ, bZ]
  · rw [hcast_p aZ]; simp [aZ, hr]
  · rw [hcast_5 aZ]; simp [aZ]
  · rw [hcast_5 bZ]; simp [bZ]
  · rw [ZMod.natCast_zmod_val]
    apply eCRT.injective
    rw [map_pow, map_neg, map_one, RingEquiv.apply_symm_apply]
    ext
    · change (2 : ZMod 5) ^ 2 = -1; decide
    · exact hr
  · rw [ZMod.natCast_zmod_val]
    apply eCRT.injective
    rw [map_pow, map_neg, map_one, RingEquiv.apply_symm_apply]
    ext
    · change (3 : ZMod 5) ^ 2 = -1; decide
    · exact hr

end PrimesOneModFour

/-! ## Part 4: Direct-sum subgroup embedding `ℤ^(ℕ) ⊕ (ℤ/2)^(ℕ) ↪ ker Λ` and mod-`ℓ` transfer -/

section GroupEmbeddings

/-- Any free family `x : ℕ → A` (all finite nontrivial `ℤ`-linear combinations nonzero) and
any independent 2-torsion family `y : ℕ → A` (`2 • y k = 0`, all nonempty finite sums nonzero),
both lying in `ker Λ`, automatically generate an injective direct-sum embedding
`(ℕ →₀ ℤ) × (ℕ →₀ ZMod 2) ↪ ker Λ`. -/
theorem directSum_embedding_into_ker {A W : Type} [AddCommGroup A] [AddCommGroup W]
    (Λ : A →+ W)
    (x : ℕ → A) (hx_ker : ∀ k, Λ (x k) = 0)
    (hx_free : ∀ c : ℕ →₀ ℤ, c ≠ 0 → c.sum (fun k n => n • x k) ≠ 0)
    (y : ℕ → A) (hy_ker : ∀ k, Λ (y k) = 0) (hy_two : ∀ k, (2 : ℕ) • y k = 0)
    (hy_indep : ∀ s : Finset ℕ, s.Nonempty → (∑ k ∈ s, y k) ≠ 0) :
    ∃ Φ : (ℕ →₀ ℤ) × (ℕ →₀ ZMod 2) →+ Λ.ker, Function.Injective Φ := by
  let fx : (ℕ →₀ ℤ) →+ A :=
    { toFun := fun c => c.sum fun k n => n • x k
      map_zero' := by simp
      map_add' := fun c₁ c₂ => by
        rw [Finsupp.sum_add_index']
        · intro k; simp
        · intro k a b; exact add_zsmul (x k) a b }
  let fy : (ℕ →₀ ZMod 2) →+ A :=
    { toFun := fun d => d.sum fun k a => a.val • y k
      map_zero' := by simp
      map_add' := fun d₁ d₂ => by
        rw [Finsupp.sum_add_index']
        · intro k; simp
        · intro k a b
          fin_cases a <;> fin_cases b
          · change (0 : ℕ) • y k = (0 : ℕ) • y k + (0 : ℕ) • y k; simp
          · change (1 : ℕ) • y k = (0 : ℕ) • y k + (1 : ℕ) • y k; simp
          · change (1 : ℕ) • y k = (1 : ℕ) • y k + (0 : ℕ) • y k; simp
          · change (0 : ℕ) • y k = (1 : ℕ) • y k + (1 : ℕ) • y k
            have h2 := hy_two k
            rw [two_nsmul] at h2
            simpa using h2.symm }
  have hfx_ker : ∀ c, Λ (fx c) = 0 := fun c => by
    change Λ (c.sum fun k n => n • x k) = 0
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_zsmul, hx_ker k, smul_zero]
  have hfy_ker : ∀ d, Λ (fy d) = 0 := fun d => by
    change Λ (d.sum fun k a => a.val • y k) = 0
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_nsmul, hy_ker k, smul_zero]
  have hfy_two : ∀ d, (2 : ℤ) • fy d = 0 := fun d => by
    change (2 : ℤ) • (d.sum fun k a => a.val • y k) = 0
    rw [Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul]
    rw [smul_comm, hy_two k, smul_zero]
  let Φ : (ℕ →₀ ℤ) × (ℕ →₀ ZMod 2) →+ Λ.ker :=
    { toFun := fun p => ⟨fx p.1 + fy p.2, by rw [AddMonoidHom.mem_ker, map_add, hfx_ker, hfy_ker, add_zero]⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun p q => by
        apply Subtype.ext
        change fx (p.1 + q.1) + fy (p.2 + q.2) = (fx p.1 + fy p.2) + (fx q.1 + fy q.2)
        rw [map_add, map_add]; abel }
  refine ⟨Φ, ?_⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨c, d⟩ hcd
  have hsum : fx c + fy d = 0 := congrArg Subtype.val hcd
  -- Multiply by 2: kills `fy d`, forcing `fx (2 • c) = 0`, hence `c = 0`!
  have h2c : fx ((2 : ℤ) • c) = 0 := by
    rw [map_zsmul]
    have h2 := congrArg ((2 : ℤ) • ·) hsum
    rw [smul_add, hfy_two d, add_zero, smul_zero] at h2
    exact h2
  have hc0 : c = 0 := by
    by_contra hc_ne
    have h2ne : (2 : ℤ) • c ≠ 0 := by
      intro h0
      apply hc_ne; ext k
      have hk := congrArg (fun f : ℕ →₀ ℤ => f k) h0
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hk
      change c k = 0
      omega
    exact hx_free ((2 : ℤ) • c) h2ne h2c
  subst hc0
  rw [map_zero, zero_add] at hsum
  have hd0 : d = 0 := by
    by_contra hd_ne
    have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd_ne
    have hfy_eq : fy d = ∑ k ∈ d.support, y k := by
      change (∑ k ∈ d.support, (d k).val • y k) = ∑ k ∈ d.support, y k
      refine Finset.sum_congr rfl fun k hk => ?_
      have hdk : d k ≠ 0 := Finsupp.mem_support_iff.mp hk
      have h1 : d k = 1 := by
        generalize hv : d k = z
        rw [hv] at hdk
        fin_cases z
        · exact absurd rfl hdk
        · rfl
      rw [h1, ZMod.val_one, one_nsmul]
    exact hy_indep d.support hsupp (hfy_eq.symm.trans hsum)
  exact Prod.ext rfl hd0

/-- Mod-`ℓ` transfer on 2-torsion: for any odd prime `ℓ`, any 2-torsion element `y` satisfies
`ℓ • y = y`; and for any prime `ℓ ≠ p`, `ZMod (p ^ (2 * e))` has trivial tensor product
with `ZMod ℓ` (`∀ x : ZMod (p^(2*e)), ∃ z, ℓ • z = x`, i.e. multiplication by `ℓ` is bijective,
so `L(p^(2e), q)` is a `ℤ/ℓ`-homology sphere). -/
theorem mod_ell_transfer_two_torsion {A : Type} [AddCommGroup A] {p ℓ : ℕ}
    [hp : Fact p.Prime] [hℓ : Fact ℓ.Prime] (hne : ℓ ≠ p) :
    (∀ e : ℕ, Function.Bijective (fun x : ZMod (p ^ (2 * e)) => (ℓ : ZMod (p ^ (2 * e))) * x)) ∧
    (ℓ ≠ 2 → ∀ y : A, (2 : ℕ) • y = 0 → ℓ • y = y) := by
  constructor
  · intro e
    have hcop : Nat.Coprime ℓ (p ^ (2 * e)) :=
      ((Nat.coprime_primes hℓ.out hp.out).mpr hne).pow_right (2 * e)
    have hu : IsUnit (ℓ : ZMod (p ^ (2 * e))) := (ZMod.isUnit_iff_coprime ℓ _).mpr hcop
    obtain ⟨u, hu'⟩ := hu
    refine ⟨fun a b hab => by
        have h := congrArg (u.inv * ·) hab
        simpa [← hu', ← mul_assoc] using h,
      fun b => ⟨u.inv * b, by simp [← hu', ← mul_assoc]⟩⟩
  · intro hℓ2 y hy
    have hodd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.out.odd_of_ne_two hℓ2)
    have hdiv : ℓ = 2 * (ℓ / 2) + 1 := by omega
    conv_lhs => rw [hdiv, add_nsmul, mul_nsmul, hy, smul_zero, zero_add, one_nsmul]

end GroupEmbeddings
end Pillar5

section Glue
open scoped unitInterval
/-! ## Glue lemmas and the 20 public theorems matching `Frontier.Neon07LensCobordism.Statements` -/

lemma zeta_mod_nat (n k : ℕ) [NeZero n] :
    zeta n ((k % n : ℕ) : ℤ) = zeta n (k : ℤ) := by
  have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hdiv : (k : ℤ) = ((k % n : ℕ) : ℤ) + (n : ℤ) * ((k / n : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div k n).symm
  conv_rhs => rw [hdiv]
  simp only [zeta]
  have hadd : 2 * (Real.pi : ℂ) * Complex.I *
        ((((k % n : ℕ) : ℤ) + (n : ℤ) * ((k / n : ℕ) : ℤ) : ℤ) : ℂ) / (n : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (((k % n : ℕ) : ℤ) : ℂ) / (n : ℂ) +
      (((k / n : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]
    field_simp [hne]
  rw [hadd, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

/-! ### Glue 1: `lensDeckLoop` lifts to `(1 : ZMod n) +ᵥ lensNorthPole` -/
lemma lensPi1Equiv_deckLoop (n : ℕ) [NeZero n] :
    Pillar2.lensPi1Equiv n
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lensDeckLoop n))) =
      Multiplicative.ofAdd (1 : ZMod n) := by
  let _ := Pillar2.lensAddAction n 1
  let hcov := Pillar2.isAddQuotientCoveringMap_lensSpace n 1 (Nat.coprime_one_right n)
  let Γ : Path lensNorthPole (lensVAdd n 1 1 lensNorthPole) :=
    { toFun := fun t =>
        ⟨WithLp.toLp 2 ![Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ) / (n : ℂ)), 0], by
          simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          have h : 2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ) / (n : ℂ) =
              ((2 * Real.pi * (t : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [h, Complex.norm_exp_ofReal_mul_I, one_pow, Real.sqrt_one]⟩
      continuous_toFun := by
        apply Continuous.subtype_mk
        refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
        rw [continuous_pi_iff]; intro i; fin_cases i
        · have hc : Continuous (fun t : I => ((t : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp continuous_subtype_val
          exact Complex.continuous_exp.comp ((continuous_const.mul hc).div_const _)
        · exact continuous_const
      source' := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [lensNorthPole]
      target' := by
        apply Subtype.ext; ext i; fin_cases i
        · change Complex.exp (2 * Real.pi * Complex.I * ((1 : I) : ℝ) / (n : ℂ)) =
            zeta n ((1 : ZMod n).val : ℤ) * (1 : ℂ)
          have hv : (1 : ZMod n).val = 1 % n := by
            rw [← Nat.cast_one (R := ZMod n), ZMod.val_natCast]
          rw [mul_one, hv, zeta_mod_nat]
          simp [zeta]
        · simp [lensVAdd, lensNorthPole] }
  let γ₁ : Path (lensSpaceBase n 1) (lensSpaceBase n 1) :=
    (Γ.map continuous_quot_mk).cast rfl
      (Quot.sound (⟨1, rfl⟩ : lensRelQ n 1 lensNorthPole (lensVAdd n 1 1 lensNorthPole)))
  let f' : C(Lens n, LensSpace n 1) :=
    ⟨(Pillar2.lensSpaceOneHomeomorph n).symm, (Pillar2.lensSpaceOneHomeomorph n).symm.continuous⟩
  have hmap_eq : (lensDeckLoop n).map f'.continuous = γ₁ := by
    ext t; rfl
  let ex : Quot.mk (lensRelQ n 1) ⁻¹' {lensSpaceBase n 1} := ⟨lensNorthPole, rfl⟩
  let ey : Quot.mk (lensRelQ n 1) ⁻¹' {lensSpaceBase n 1} :=
    ⟨lensVAdd n 1 1 lensNorthPole,
      (Quot.sound (⟨1, rfl⟩ : lensRelQ n 1 lensNorthPole (lensVAdd n 1 1 lensNorthPole))).symm⟩
  have hmap_lift : (Path.Homotopic.Quotient.mk Γ).map ⟨Quot.mk (lensRelQ n 1), continuous_quot_mk⟩ =
      (Path.Homotopic.Quotient.mk γ₁).cast ex.2 ey.2 := by
    change Path.Homotopic.Quotient.mk (Γ.map continuous_quot_mk) =
      Path.Homotopic.Quotient.mk (γ₁.cast ex.2 ey.2)
    congr 1
  have hmon : hcov.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ₁) ex = ey :=
    hcov.isCoveringMap.monodromy_eq_of_map_eq
      (γ := Path.Homotopic.Quotient.mk γ₁) (ex := ex) (ey := ey)
      (Path.Homotopic.Quotient.mk Γ) hmap_lift
  change MulOpposite.unop (hcov.fundamentalGroupEquiv ⟨lensNorthPole, rfl⟩
    (FundamentalGroup.map f' (lensBasePt n)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lensDeckLoop n))))) =
    Multiplicative.ofAdd (1 : ZMod n)
  have hfg : FundamentalGroup.map f' (lensBasePt n)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lensDeckLoop n))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) := by
    ext; change Path.Homotopic.Quotient.mk ((lensDeckLoop n).map f'.continuous) =
      Path.Homotopic.Quotient.mk γ₁
    rw [hmap_eq]; rfl
  rw [hfg]
  have hres : hcov.toMultiplicative.fundamentalGroupToMulOpposite ex
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁)) =
      MulOpposite.op (Multiplicative.ofAdd (1 : ZMod n)) := by
    rw [hcov.toMultiplicative.fundamentalGroupToMulOpposite_apply_eq_Iff]
    change lensVAdd n 1 1 lensNorthPole =
      (hcov.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ₁) ex).1
    rw [hmon]
  exact congrArg MulOpposite.unop hres

/-! ### Glue 2: Canonical marking for ANY `h` satisfying `IsHurewicz h` -/
lemma exists_lensMarking_of_isHurewicz {h : Hur} (hh : IsHurewicz h)
    (n : ℕ) [NeZero n] : ∃ μ : ZMod n ≃+ H₁ (Lens n), IsLensMarking n h μ := by
  have : PathConnectedSpace (Lens n) := Pillar2.pathConnectedSpace_lens n
  let e := Pillar2.lensPi1Equiv n
  have hsurj : Function.Surjective (h (Lens n) (lensBasePt n)) := (hh.2.2 (Lens n) (lensBasePt n)).1
  have hker : (h (Lens n) (lensBasePt n)).ker = commutator (FundamentalGroup (Lens n) (lensBasePt n)) :=
    (hh.2.2 (Lens n) (lensBasePt n)).2
  have hcomm_bot : commutator (FundamentalGroup (Lens n) (lensBasePt n)) = ⊥ := by
    rw [eq_bot_iff, commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    apply e.injective
    rw [map_commutatorElement, map_one, commutatorElement_eq_one_iff_commute]
    exact Commute.all (e a) (e b)
  have hinj : Function.Injective (h (Lens n) (lensBasePt n)) := by
    rw [← MonoidHom.ker_eq_bot_iff, hker, hcomm_bot]
  let hIso : FundamentalGroup (Lens n) (lensBasePt n) ≃* Multiplicative (H₁ (Lens n)) :=
    MulEquiv.ofBijective (h (Lens n) (lensBasePt n)) ⟨hinj, hsurj⟩
  let e2 : Multiplicative (ZMod n) ≃* Multiplicative (H₁ (Lens n)) := e.symm.trans hIso
  let μ : ZMod n ≃+ H₁ (Lens n) :=
    { toFun := fun a => Multiplicative.toAdd (e2 (Multiplicative.ofAdd a))
      invFun := fun y => Multiplicative.toAdd (e2.symm (Multiplicative.ofAdd y))
      left_inv := fun a => by simp
      right_inv := fun y => by simp
      map_add' := fun a b => by
        change Multiplicative.toAdd (e2 (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) = _
        rw [map_mul]; rfl }
  refine ⟨μ, e, lensPi1Equiv_deckLoop n, fun γ => ?_⟩
  change Multiplicative.toAdd (hIso γ) = Multiplicative.toAdd (hIso (e.symm (e γ)))
  rw [MulEquiv.symm_apply_apply]

/-! ### Glue 3: Universal `firstTwisted = 0` for cyclic `π₁` -/
lemma firstTwisted_eq_zero_of_cyclic_pi1
    {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (h : Hur) (n : ℕ) [NeZero n]
    (x_base x₀ : X) (e : FundamentalGroup X x_base ≃* Multiplicative (ZMod n))
    (ψ : AddChar (H₁ X) ℂ) :
    firstTwisted h x₀ ψ = 0 := by
  obtain ⟨β⟩ := PathConnectedSpace.joined x_base x₀
  let e₀ : FundamentalGroup X x₀ ≃* Multiplicative (ZMod n) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath β).symm.trans e
  let g : FundamentalGroup X x₀ := e₀.symm (Multiplicative.ofAdd 1)
  let ρ : FundamentalGroup X x₀ → ℂ := fun γ => ψ (Multiplicative.toAdd (h X x₀ γ))
  have hρ_one : ρ 1 = 1 := by
    dsimp only [ρ]
    rw [map_one, toAdd_one, AddChar.map_zero_eq_one]
  let ev : crossed ρ →ₗ[ℂ] ℂ :=
    { toFun := fun z => z.1 g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hzg : z.1 g = 0 := hz
    have hz1 : z.1 1 = 0 := by
      have h0 := z.2 1 1
      rw [mul_one, hρ_one, one_mul] at h0
      have hsub := congrArg (· - z.1 1) h0
      simpa using hsub.symm
    have hz_pow : ∀ k : ℕ, z.1 (g ^ k) = 0 := fun k => by
      induction k with
      | zero => simpa using hz1
      | succ k ih => rw [pow_succ, z.2, ih, hzg, mul_zero, add_zero]
    apply Subtype.ext; ext γ
    have hγ_eq : γ = g ^ (Multiplicative.toAdd (e₀ γ)).val := by
      apply e₀.injective
      rw [map_pow]
      change e₀ γ = (e₀ (e₀.symm (Multiplicative.ofAdd 1))) ^ (Multiplicative.toAdd (e₀ γ)).val
      rw [MulEquiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hγ_eq, hz_pow]; rfl
  have hle : Module.finrank ℂ (crossed ρ) ≤ 1 := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hev_inj
    simpa using h1
  dsimp only [firstTwisted]
  change Module.finrank ℂ (crossed ρ) - 1 = 0
  omega

/-! ### Glue 4: Unconditional `Finite (H₁ W)` -/
lemma finiteH1_resolved_proof : FiniteH1Resolved_Stmt := by
  classical
  intro W _ _ _ _ _ hW
  obtain ⟨w⟩ := ConnectedSpace.toNonempty (α := W)
  have : PathConnectedSpace W := Pillar3.pathConnectedSpace_of_chartedSpace
  obtain ⟨m, _, φ, _, hφ_surj, _⟩ := Pillar3.exists_finite_presentation_pi1 W w
  have hhur_surj := Pillar2.hur_surjective W w
  have hfg : AddGroup.FG (H₁ W) := by
    refine AddGroup.fg_iff'.mpr ⟨_, Finset.univ.image (fun j : Fin m =>
      Multiplicative.toAdd (Pillar2.hur W w (φ (FreeGroup.of j)))), rfl, ?_⟩
    rw [eq_top_iff]
    intro x _
    obtain ⟨γ, hγ⟩ := hhur_surj (Multiplicative.ofAdd x)
    obtain ⟨u, rfl⟩ := hφ_surj γ
    have hx : x = Multiplicative.toAdd (Pillar2.hur W w (φ u)) := by
      rw [hγ]; rfl
    rw [hx]
    refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
    · rw [map_one, map_one, toAdd_one]; exact zero_mem _
    · intro j
      exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    · intro j ih
      rw [map_inv, map_inv, toAdd_inv]; exact neg_mem ih
    · intro a b iha ihb
      rw [map_mul, map_mul, toAdd_mul]; exact add_mem iha ihb
  exact Pillar3.finite_of_fg_of_torsion (Pillar3.h1_torsion_of_rationallyAcyclic W hW)

/-! ### Glue 5: Unconditional `CellularInput μ h` -/
lemma cellularInput_resolved_proof : CellularInputResolved_Stmt := by
  intro n _ h μ hh hμ W _ _ _ _ _ w e
  have : PathConnectedSpace W := Pillar3.pathConnectedSpace_of_chartedSpace
  obtain ⟨m, r, φ, R, hφ_surj, hφ_ker⟩ := Pillar3.exists_finite_presentation_pi1 W w
  obtain ⟨eL, _, heL_hur⟩ := hμ
  let γL : FundamentalGroup (Lens n) (lensBasePt n) := eL.symm (Multiplicative.ofAdd (1 : ZMod n))
  have hγL_pow : γL ^ n = 1 := by
    apply eL.injective
    rw [map_pow, map_one]
    change (eL (eL.symm (Multiplicative.ofAdd (1 : ZMod n)))) ^ n = 1
    rw [MulEquiv.apply_symm_apply]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_one, ZMod.natCast_self]
  have hγL_hur : Multiplicative.toAdd (h (Lens n) (lensBasePt n) γL) = μ 1 := by
    rw [heL_hur γL]
    change μ (Multiplicative.toAdd (eL (eL.symm (Multiplicative.ofAdd (1 : ZMod n))))) = μ 1
    rw [MulEquiv.apply_symm_apply]; rfl
  let f : C(Lens n, W) := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
  let γ₁ : FundamentalGroup W (f (lensBasePt n)) := FundamentalGroup.map f (lensBasePt n) γL
  have hγ₁_pow : γ₁ ^ n = 1 := by rw [← map_pow, hγL_pow, map_one]
  have hγ₁_hur : Multiplicative.toAdd (h W (f (lensBasePt n)) γ₁) = MarkedMap e μ 1 := by
    rw [hh.1 f (lensBasePt n) γL]
    change induced f (Multiplicative.toAdd (h (Lens n) (lensBasePt n) γL)) = induced f (μ 1)
    rw [hγL_hur]
  obtain ⟨β⟩ := PathConnectedSpace.joined (f (lensBasePt n)) w
  let γW : FundamentalGroup W w := FundamentalGroup.fundamentalGroupMulEquivOfPath β γ₁
  have hγW_pow : γW ^ n = 1 := by rw [← map_pow, hγ₁_pow, map_one]
  have hγW_hur : Multiplicative.toAdd (h W w γW) = MarkedMap e μ 1 := by
    rw [hh.2.1 β γ₁, hγ₁_hur]
  obtain ⟨u, hu⟩ := hφ_surj γW
  exact Pillar4.cells_of_finite_presentation (MarkedMap e μ) (h W w)
    (hh.2.2 W w).1 (hh.2.2 W w).2 m r φ R hφ_surj hφ_ker u
    (by rw [map_pow, hu, hγW_pow]) (by rw [hu, hγW_hur])

/-! ## Public theorems matching all 20 locked `*_Stmt` targets -/

theorem dft : DFT_Stmt :=
  fun _ _ _ hcop _ hr => Pillar1.dft_Rdef hcop hr

theorem quantitativeDefectBound : QuantitativeDefectBound_Stmt :=
  fun _ _ _ _ hm hodd hmd hq2 x y hxy hc0 hc1 hd0 hd1 B hB =>
    Pillar1.quantitative_defect_bound hm hodd hmd hq2 x y hxy hc0 hc1 hd0 hd1 B hB

theorem singlePrimeUnbounded : SinglePrimeUnbounded_Stmt :=
  fun p _ h4 => Pillar1.single_prime_unbounded p h4

theorem singlePrimeSequence : SinglePrimeSequence_Stmt :=
  fun p _ h4 => Pillar1.single_prime_sequence p h4

theorem sphere3SimplyConnected : Sphere3SimplyConnected_Stmt :=
  Pillar2.simplyConnectedSpace_sphere3

theorem hurewiczExists : HurewiczExists_Stmt :=
  ⟨Pillar2.hur, Pillar2.hur_naturality, Pillar2.hur_conj_path,
    fun W _ _ w => ⟨Pillar2.hur_surjective W w, Pillar2.hur_ker W w⟩⟩

theorem lensTopology : LensTopology_Stmt := by
  intro h hh
  refine ⟨fun n _ => exists_lensMarking_of_isHurewicz hh n, fun n q _ hcop => ?_⟩
  have : PathConnectedSpace (LensSpace n q) := Pillar2.pathConnectedSpace_lensSpace n q
  have : PathConnectedSpace (Lens n) := Pillar2.pathConnectedSpace_lens n
  refine ⟨⟨Pillar2.lensSpaceOneHomeomorph n⟩,
    ⟨Pillar2.lensSpacePi1Equiv n q hcop⟩,
    ⟨Pillar2.lensSpaceMarking n q hcop⟩,
    fun x₀ ψ _ => firstTwisted_eq_zero_of_cyclic_pi1 h n (lensSpaceBase n q) x₀
      (Pillar2.lensSpacePi1Equiv n q hcop) ψ,
    fun x₀ ψ _ => firstTwisted_eq_zero_of_cyclic_pi1 h n (lensBasePt n) x₀
      (Pillar2.lensPi1Equiv n) ψ⟩

theorem finitePresentationPi1 : FinitePresentationPi1_Stmt :=
  Pillar3.exists_finite_presentation_pi1

theorem finiteH1Resolved : FiniteH1Resolved_Stmt :=
  finiteH1_resolved_proof

theorem cellularInputResolved : CellularInputResolved_Stmt :=
  cellularInput_resolved_proof

theorem fiveTermCard : FiveTermCard_Stmt :=
  fun {_ _ _ _ _} _ _ _ _ _ _ _ _ _ _ f₁ f₂ i f₃ h1 h2 h3 h4 h5 h6 h7 =>
    Pillar4.card_ker_sq_eq_of_five_term_exact f₁ f₂ i f₃ h1 h2 h3 h4 h5 h6 h7

theorem cyclicLagFromCard : CyclicLagFromCard_Stmt :=
  fun {_} _ _ n _ i h => Pillar4.lag_and_restrictions_of_card_ker_sq_eq n i h

theorem dualityFromHalfOrder : DualityFromHalfOrder_Stmt := by
  intro n _ μ hhalf W _ _ _ _ _ hW e
  have : Finite (H₁ W) := finiteH1Resolved W hW
  exact ⟨inferInstance, (cyclicLagFromCard n (MarkedMap e μ) (hhalf W hW e)).2⟩

theorem topReductionSharpened : TopReductionSharpened_Stmt := by
  intro n _ h μ hh hμ hhalf hsig hB
  exact Frontier.Review07LensCobordism.topReduction n μ h
    (dualityFromHalfOrder n μ hhalf)
    (cellularInputResolved n h μ hh hμ)
    hsig hB

theorem sixteenTopSharpened : SixteenTopSharpened_Stmt := by
  obtain ⟨h, hh⟩ := hurewiczExists
  obtain ⟨μ, hμ⟩ := (lensTopology h hh).1 16
  refine ⟨h, μ, hh, hμ, Frontier.Review07LensCobordism.sixteen.1,
    Frontier.Review07LensCobordism.sixteen.2.1, fun hhalf hsig hB => ?_⟩
  have h16 := topReductionSharpened 16 h μ hh hμ hhalf hsig hB
  omega

theorem lensSymmetries : LensSymmetries_Stmt := by
  refine ⟨fun n => ?_, fun n q _ hq => ?_⟩
  · ext x
    exact (lensConjHomeo n).left_inv x
  · refine ⟨fun a x => Pillar5.sphere3Amphicheiral_equivariant hq a x, ?_⟩
    have hfwd : ∀ x y : Sphere3, lensRelQ n q x y →
        lensRelQ n q (sphere3Amphicheiral x) (sphere3Amphicheiral y) := by
      rintro x y ⟨a, rfl⟩
      exact ⟨-(q : ZMod n) * a, Pillar5.sphere3Amphicheiral_equivariant hq a x⟩
    have hbwd : ∀ x y : Sphere3, lensRelQ n q x y →
        lensRelQ n q (sphere3Amphicheiral.symm x) (sphere3Amphicheiral.symm y) := by
      rintro x y ⟨a, rfl⟩
      refine ⟨(q : ZMod n) * a, ?_⟩
      apply sphere3Amphicheiral.injective
      rw [sphere3Amphicheiral.apply_symm_apply, Pillar5.sphere3Amphicheiral_equivariant hq,
        sphere3Amphicheiral.apply_symm_apply]
      have hqa : -(q : ZMod n) * ((q : ZMod n) * a) = a := by
        calc -(q : ZMod n) * ((q : ZMod n) * a) = -((q : ZMod n) * q) * a := by ring
          _ = -(-1 : ZMod n) * a := by rw [hq]
          _ = a := by ring
      rw [hqa]
    refine ⟨
      { toFun := Quot.lift (fun x => Quot.mk (lensRelQ n q) (sphere3Amphicheiral x))
          (fun x y h => Quot.sound (hfwd x y h))
        invFun := Quot.lift (fun x => Quot.mk (lensRelQ n q) (sphere3Amphicheiral.symm x))
          (fun x y h => Quot.sound (hbwd x y h))
        left_inv := fun z => Quot.inductionOn z fun x =>
          congrArg (Quot.mk (lensRelQ n q)) (sphere3Amphicheiral.left_inv x)
        right_inv := fun z => Quot.inductionOn z fun x =>
          congrArg (Quot.mk (lensRelQ n q)) (sphere3Amphicheiral.right_inv x)
        continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp sphere3Amphicheiral.continuous)
        continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp sphere3Amphicheiral.symm.continuous) },
      fun x => rfl⟩

theorem linkingWittMetabolic : LinkingWittMetabolic_Stmt :=
  ⟨fun m q _ hcop => Pillar5.lensLinkingForm_square_isMetabolic m q hcop,
   fun _ _ _ hcop hnsq => Pillar5.lensLinkingForm_not_isMetabolic_of_not_square hcop hnsq,
   fun p q1 q2 _ hp5 heq hsq hq1 hq2 =>
     Pillar5.lensLinkingForm_five_pair_isMetabolic p q1 q2 hp5 heq hsq hq1 hq2⟩

theorem primesOneModFour : PrimesOneModFour_Stmt :=
  ⟨Pillar5.exists_prime_gt_mod_four, fun p _ hp5 h4 => Pillar5.exists_five_pair_params p hp5 h4⟩

theorem directSumEmbedding : DirectSumEmbedding_Stmt :=
  fun {_ _} _ _ Λ x hx1 hx2 y hy1 hy2 hy3 =>
    Pillar5.directSum_embedding_into_ker Λ x hx1 hx2 y hy1 hy2 hy3

theorem modEllTransfer : ModEllTransfer_Stmt :=
  fun {_} _ _ _ _ _ hne => Pillar5.mod_ell_transfer_two_torsion hne

end Glue

end Frontier.Neon07LensCobordism
