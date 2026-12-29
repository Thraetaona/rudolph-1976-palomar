module

public import Frontier.RudolphSmooth.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Set Complex
open scoped ContDiff ComplexConjugate
noncomputable section

namespace Frontier.RudolphSmooth
namespace Controls

private theorem unit_smooth (s : Set ℂ) : SmoothNear s standard :=
  ⟨univ, isOpen_univ, subset_univ s, (contDiff_id.prodMk contDiff_const).contDiffOn⟩

private theorem unit_deriv (z v : ℂ) : fderiv ℝ standard z v = (v, 0) := by
  have H := (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const (0 : ℂ) z)
  exact DFunLike.congr_fun H.fderiv v

theorem great_circle : Knot standard := by
  refine ⟨unit_smooth _, ?_, fun _ _ _ _ h => congrArg Prod.fst h, ?_⟩
  · intro z hz
    change ‖z‖ = 1 at hz
    simp [standard, sphere3, radiusSq, normSq_eq_norm_sq, hz]
  · intro z hz
    change ‖z‖ = 1 at hz
    have nz : z ≠ 0 := by intro h; simp [h] at hz
    unfold tangent
    rw [unit_deriv]
    exact fun h => (mul_ne_zero I_ne_zero nz) (congrArg Prod.fst h)

theorem flat : Disk standard standard := by
  refine ⟨unit_smooth _, fun _ _ _ _ h => congrArg Prod.fst h, ?_, ?_, ?_, rfl⟩
  · intro z _ a b h
    rw [unit_deriv, unit_deriv] at h
    exact congrArg Prod.fst h
  · intro z hz
    change ‖z‖ ≤ 1 at hz
    simp [standard, ball4, radiusSq, normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  · intro z _
    simp [standard, sphere3, circle1, radiusSq, normSq_eq_norm_sq]
    intro h
    linarith [norm_nonneg z]

theorem joins : Splice standard standard standard :=
  ⟨great_circle, great_circle, great_circle, fun _ _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => h, fun _ _ h => h⟩

theorem doubled : HasSum [standard, standard] standard ∧ Disk standard standard := by
  have h := HasSum.one standard standard great_circle great_circle (.refl _)
  exact ⟨.join h h joins great_circle (.refl _), flat⟩

theorem wrong_rim : ¬ Disk (fun z => (0, z)) standard := by
  intro h
  have e : standard 1 ∈ standard '' circle1 := ⟨1, by simp [circle1], rfl⟩
  rw [h.rim] at e
  obtain ⟨z, _, hz⟩ := e
  exact zero_ne_one (congrArg Prod.fst hz)

theorem constant_fails : ¬ Knot (fun _ => standard 1) := by
  intro h
  have bad := h.injective (show (1 : ℂ) ∈ circle1 by simp [circle1])
    (show (0 : ℂ) + I ∈ circle1 by simp [circle1]) rfl
  have im := congrArg Complex.im bad
  simp at im

theorem negative_reverses :
    occurrence (n := 1) (m := 1) (fun _ => standard) (fun _ => 0)
      (fun _ => false) 0 I = (-I, 0) := by
  simp [occurrence, inverse, standard]

theorem mirror_second :
    inverse (fun z => (0, z)) I = (0, I) := by simp [inverse]

theorem signed_repetitions :
    count (n := 1) (m := 3) (fun _ => 0) (fun j => decide (j.val = 0)) 0 = -1 := by
  simp [count, Fin.sum_univ_succ]

theorem two_signs :
    count (n := 1) (m := 2) (fun _ => 0) (fun j => decide (j.val = 0)) 0 = 0 := by
  simp [count, Fin.sum_univ_succ]

theorem empty_disks : HasSum [] standard ∧ Disk standard standard :=
  ⟨.nil _ great_circle (.refl _), flat⟩

theorem real_complement :
    (0,1) ∈ complement standard ∧ (1,0) ∉ complement standard := by
  constructor
  · refine ⟨by simp [ball4, radiusSq], ?_⟩
    rintro ⟨z, _, hz⟩
    exact zero_ne_one (congrArg Prod.snd hz)
  · exact fun h => h.2 ⟨1, by simp [disk2], rfl⟩

theorem outward {f : E → ℂ} {r : ℝ} {k : Loop} (h : PositiveLink f r k)
    (z : ℂ) (hz : z ∈ circle1) :
    0 < fderiv ℝ radiusSq (r • k z) ((-I) • tangent k z) :=
  h.2.2 z hz

theorem appliesToSigned (goal : Rudolph)
    {n m : ℕ} (K : Fin n → Loop)
    (alg : ∀ i, Algebraic (K i)) (nt : ∀ i, ¬ Isotopic (K i) standard)
    (dist : ∀ i j, Isotopic (K i) (K j) → i = j)
    (idx : Fin m → Fin n) (pos : Fin m → Bool)
    (k d : Loop) (hs : HasSum (List.ofFn (occurrence K idx pos)) k) (hd : Disk k d) :
    ∀ i, count idx pos i = 0 :=
  goal K (count idx pos) alg nt dist idx pos (fun _ => rfl) k d hs hd

/-- Every witness supplied by the smooth hypothesis has exactly the
boundary circle on S³. This tests both directions of properness. -/
theorem onlyBoundary {k d : Loop} (h : Disk k d) (z : ℂ) (hz : z ∈ disk2) :
    d z ∈ sphere3 ↔ z ∈ circle1 := h.proper z hz

/-- This is a readback of the input quantifiers for the reverse direction
of appliesToSigned. The caller must prove vanishing on every such relation. -/
theorem allFamilies (h : ∀ {n m : ℕ} (K : Fin n → Loop)
    (idx : Fin m → Fin n) (pos : Fin m → Bool) (k d : Loop),
    (∀ i, Algebraic (K i)) → (∀ i, ¬ Isotopic (K i) standard) →
    (∀ i j, Isotopic (K i) (K j) → i = j) →
    HasSum (List.ofFn (occurrence K idx pos)) k → Disk k d → ∀ i, count idx pos i = 0) :
    Rudolph := by
  intro n K a alg nt dist m idx pos ha k d hs hd i
  exact (ha i).symm.trans (h K idx pos k d alg nt dist hs hd i)

end Controls
end Frontier.RudolphSmooth
end
