module

public import Frontier.Review07LensCobordism.Proofs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1200000

noncomputable section

/-!
# Neon 07 · Topological rational homology cobordism and lens spaces

This module strengthens `Frontier.Review07LensCobordism` across all five pillars of
Review 07 §§1–6 and the single-prime estimates note:
1. Exact discrete Fourier transform of lens-space defects, quantitative cotangent lower bound,
   and unconditional unboundedness + infinite sequence selection at every prime `p ≡ 1 (mod 4)`.
2. Explicit singular Hurewicz isomorphism, simple connectivity of `Sphere3`, general lens spaces
   `LensSpace n q`, canonical deck-loop markings `ZMod n ≃+ H₁ (Lens n)`, and spherical-cover
   nullity `firstTwisted = 0`.
3. Nerve finite presentation of `π₁(W, w)` and unconditional `Finite (H₁ W)` for every compact
   connected Hausdorff rationally acyclic TOP 4-manifold with boundary.
4. Abelianized Fox-calculus unconditional resolution of `CellularInput`, linking-free degree-2
   cardinality reduction (`|ker i|² = n → Lag ∧ Restrictions`), and sharpened TOP reductions
   (including `L(16, 1)`).
5. Geometric lens symmetries (`lensConjHomeo`, `sphere3Amphicheiral`), Linking Witt group
   `W(ℚ/ℤ)` metabolicity/non-metabolicity, Euclid's theorem for `p ≡ 1 (mod 4)` with CRT
   two-prime parameters, direct-sum embedding `ℤ^(ℕ) ⊕ (ℤ/2)^(ℕ) ↪ ker Λ`, and mod-`ℓ` transfer.
-/

namespace Frontier.Neon07LensCobordism

open AlgebraicTopology Frontier.Review07LensCobordism
open scoped Manifold unitInterval

/-! ## Pillar 1: Discrete Fourier transform and single-prime unboundedness -/

/-- Character-indexed lens-space defect `R_{n, q}(a)`, agreeing with `defect n q k` at `a = q * k`. -/
def Rdef (n q : ℕ) [NeZero n] (a : ZMod n) : ℚ :=
  defect n q ((q : ZMod n)⁻¹ * a).val

/-- Primitive `n`-th root of unity power `e^{2π i k / n}`. -/
def zeta (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ))

/-- Exact discrete Fourier transform of `Rdef n q` at every nonzero frequency `r : ZMod n`
(Review 07 §3). -/
abbrev DFT_Stmt : Prop :=
  ∀ (n q : ℕ) [NeZero n], Nat.Coprime n q → ∀ (r : ZMod n), r ≠ 0 →
    (∑ a : ZMod n, zeta n (r.val * a.val) * (Rdef n q a : ℂ)) =
      -((Real.cos (Real.pi * r.val / n) / Real.sin (Real.pi * r.val / n) *
        (Real.cos (Real.pi * ((q : ZMod n) * r).val / n) /
          Real.sin (Real.pi * ((q : ZMod n) * r).val / n)) : ℝ) : ℂ)

/-- Quantitative rational lower bound (Track note Inequality (1)) certifying `|defect (m^2) q t| > B`
for a multiple `m ∣ t`, `t < m^2`. -/
abbrev QuantitativeDefectBound_Stmt : Prop :=
  ∀ (m q d : ℕ) [NeZero m], 9 ≤ m → Odd m → m ≤ 2 ^ d →
    (q : ZMod m) ^ 2 = -1 →
    ∀ (x y : ℤ), ((q : ℤ) * x : ZMod (m * m)) = (y : ZMod (m * m)) →
    0 < (x : ℝ) / m → (x : ℝ) / m < 1 →
    0 < (y : ℝ) / m → (y : ℝ) / m < 1 →
    ∀ (B : ℚ),
      (B : ℝ) < (1 - 5 / (m : ℝ) ^ 2) ^ 2 / (10 * ((x : ℝ) / m) * ((y : ℝ) / m)) -
        (1 / (1 - (x : ℝ) / m) + 1 / (1 - (y : ℝ) / m) + 2 * d) /
          (2 * (Real.sqrt ((m : ℝ) / 2) - 1)) →
      ∃ t : ℕ, m ∣ t ∧ t < m * m ∧ B < |defect (m * m) q t|

/-- Unconditional unboundedness of restricted defects along `p^e ∣ t` for every prime `p ≡ 1 (mod 4)`
(Review 07 §6). -/
abbrev SinglePrimeUnbounded_Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
    ∃ q : ℕ → ℕ,
      (∀ e : ℕ, 0 < e → ((q e : ZMod (p ^ e * p ^ e)) ^ 2 = -1)) ∧
      (∀ (L : ℕ) (B : ℚ), ∃ e > L, largeAt p q e B)

/-- Unconditional strictly increasing single-prime sequence discharging
`Review07LensCobordism.Sequence_Stmt` for every prime `p ≡ 1 (mod 4)`. -/
abbrev SinglePrimeSequence_Stmt : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 →
    ∃ (q : ℕ → ℕ) (f : ℕ → ℕ),
      (∀ e : ℕ, 0 < e → ((q e : ZMod (p ^ e * p ^ e)) ^ 2 = -1)) ∧
      StrictMono f ∧
      ∀ j : ℕ, largeAt p q (f j) ((j : ℚ) + 1 + ∑ i ∈ Finset.range j, cost p q (f i))

/-! ## Pillar 2: Hurewicz isomorphism, `Sphere3`, `LensSpace n q`, and canonical markings -/

private lemma sphere3_norm_sq_stmt (x : Sphere3) : ‖x.val 0‖ ^ 2 + ‖x.val 1‖ ^ 2 = 1 := by
  have h1 : ‖x.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using x.2
  have h2 : ‖x.val‖ ^ 2 = ∑ i : Fin 2, ‖x.val i‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  rw [h1, one_pow, Fin.sum_univ_two] at h2
  exact h2.symm

private lemma norm_zeta_stmt (n : ℕ) (k : ℤ) : ‖zeta n k‖ = 1 := by
  simp only [zeta]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ) =
      ((2 * Real.pi * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The `(1, q)` deck action of `ZMod n` on `Sphere3` defining `L(n, q)`. -/
def lensVAdd (n q : ℕ) [NeZero n] (a : ZMod n) (x : Sphere3) : Sphere3 :=
  ⟨WithLp.toLp 2 ![zeta n a.val * x.val 0, zeta n (q * a.val : ℕ) * x.val 1], by
    simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      norm_mul, norm_zeta_stmt, one_mul]
    rw [Real.sqrt_eq_one]
    exact sphere3_norm_sq_stmt x⟩

def lensRelQ (n q : ℕ) [NeZero n] (x y : Sphere3) : Prop :=
  ∃ a : ZMod n, y = lensVAdd n q a x

/-- General 3-dimensional lens space `L(n, q) = S³ / ⟨(ζ_n, ζ_n^q)⟩`. -/
abbrev LensSpace (n q : ℕ) [NeZero n] := Quot (lensRelQ n q)

/-- Basepoint `(1, 0) ∈ Sphere3`. -/
def lensNorthPole : Sphere3 :=
  ⟨WithLp.toLp 2 ![(1 : ℂ), 0], by
    simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_one, norm_zero,
      one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one]⟩

def lensBasePt (n : ℕ) : Lens n := Quot.mk (lensRel n) lensNorthPole

def lensSpaceBase (n q : ℕ) [NeZero n] : LensSpace n q := Quot.mk (lensRelQ n q) lensNorthPole

/-- Explicit geometric generator loop `t ↦ [(e^{2π i t / n}, 0)]` on `Lens n` based at `lensBasePt n`. -/
def lensDeckLoop (n : ℕ) [NeZero n] : Path (lensBasePt n) (lensBasePt n) where
  toFun t := Quot.mk (lensRel n)
    ⟨WithLp.toLp 2 ![Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ) / (n : ℂ)), 0], by
      simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      have h : 2 * (Real.pi : ℂ) * Complex.I * ((t : ℝ) : ℂ) / (n : ℂ) =
          ((2 * Real.pi * (t : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h, Complex.norm_exp_ofReal_mul_I, one_pow, Real.sqrt_one]⟩
  continuous_toFun := by
    refine continuous_quot_mk.comp (Continuous.subtype_mk ?_ _)
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]
    intro i; fin_cases i
    · have hc : Continuous (fun t : I => ((t : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_subtype_val
      exact Complex.continuous_exp.comp ((continuous_const.mul hc).div_const _)
    · exact continuous_const
  source' := by
    change Quot.mk (lensRel n) _ = Quot.mk (lensRel n) lensNorthPole
    congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp [lensNorthPole]
  target' := by
    change Quot.mk (lensRel n) _ = Quot.mk (lensRel n) lensNorthPole
    symm; apply Quot.sound
    refine ⟨zeta n 1, ?_, ?_⟩
    · simp only [zeta, Int.cast_one, ← Complex.exp_nat_mul]
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      have h1 : (n : ℂ) * (2 * ↑Real.pi * Complex.I * (1 : ℂ) / (n : ℂ)) = 2 * ↑Real.pi * Complex.I := by
        field_simp [hne]
      rw [h1, Complex.exp_two_pi_mul_I]
    · ext i; fin_cases i <;> simp [lensNorthPole, zeta]

/-- Specification of a genuine natural singular Hurewicz homomorphism system:
natural under all continuous maps, invariant under basepoint-path conjugation, and inducing the
Hurewicz isomorphism `π₁(W, w)^ab ≃* Multiplicative (H₁ W)` on every path-connected space. -/
def IsHurewicz (h : Hur) : Prop :=
  (∀ {Y W : Type} [TopologicalSpace Y] [TopologicalSpace W] (f : C(Y, W)) (y : Y)
    (γ : FundamentalGroup Y y),
    h W (f y) (FundamentalGroup.map f y γ) =
      Multiplicative.ofAdd (induced f (Multiplicative.toAdd (h Y y γ)))) ∧
  (∀ {W : Type} [TopologicalSpace W] {w₀ w₁ : W} (β : Path w₀ w₁)
    (γ : FundamentalGroup W w₀),
    h W w₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath β γ) = h W w₀ γ) ∧
  (∀ (W : Type) [TopologicalSpace W] [PathConnectedSpace W] (w : W),
    Function.Surjective (h W w) ∧ (h W w).ker = commutator (FundamentalGroup W w))

/-- Specification of the canonical geometric deck-loop marking `μ : ZMod n ≃+ H₁ (Lens n)`:
compatible via `h` with a fundamental-group isomorphism sending `lensDeckLoop n` to `1 : ZMod n`. -/
def IsLensMarking (n : ℕ) [NeZero n] (h : Hur) (μ : ZMod n ≃+ H₁ (Lens n)) : Prop :=
  ∃ e : FundamentalGroup (Lens n) (lensBasePt n) ≃* Multiplicative (ZMod n),
    e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lensDeckLoop n))) =
      Multiplicative.ofAdd (1 : ZMod n) ∧
    ∀ γ : FundamentalGroup (Lens n) (lensBasePt n),
      Multiplicative.toAdd (h (Lens n) (lensBasePt n) γ) = μ (Multiplicative.toAdd (e γ))

/-- Simple connectivity of the unit 3-sphere `Sphere3`. -/
abbrev Sphere3SimplyConnected_Stmt : Prop :=
  SimplyConnectedSpace Sphere3

/-- Existence of a genuine singular Hurewicz homomorphism system satisfying `IsHurewicz`. -/
abbrev HurewiczExists_Stmt : Prop :=
  ∃ h : Hur, IsHurewicz h

/-- Canonical lens markings, general `LensSpace n q` fundamental group and `H₁`, and
spherical-cover twisted-`H₁` nullity `firstTwisted = 0` for all nontrivial characters. -/
abbrev LensTopology_Stmt : Prop :=
  ∀ (h : Hur), IsHurewicz h →
    (∀ (n : ℕ) [NeZero n], ∃ μ : ZMod n ≃+ H₁ (Lens n), IsLensMarking n h μ) ∧
    (∀ (n q : ℕ) [NeZero n], Nat.Coprime n q →
      Nonempty (LensSpace n 1 ≃ₜ Lens n) ∧
      Nonempty (FundamentalGroup (LensSpace n q) (lensSpaceBase n q) ≃* Multiplicative (ZMod n)) ∧
      Nonempty (ZMod n ≃+ H₁ (LensSpace n q)) ∧
      (∀ (x₀ : LensSpace n q) (ψ : AddChar (H₁ (LensSpace n q)) ℂ),
        ψ ≠ 1 → firstTwisted h x₀ ψ = 0) ∧
      (∀ (x₀ : Lens n) (ψ : AddChar (H₁ (Lens n)) ℂ),
        ψ ≠ 1 → firstTwisted h x₀ ψ = 0))

/-! ## Pillar 3: Nerve finite presentation of `π₁(W)` and unconditional `Finite (H₁ W)` -/

/-- Every compact connected Hausdorff TOP 4-manifold with boundary has finitely presented `π₁`. -/
abbrev FinitePresentationPi1_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W] (w : W),
    ∃ (m r : ℕ) (φ : FreeGroup (Fin m) →* FundamentalGroup W w) (R : Fin r → FreeGroup (Fin m)),
      Function.Surjective φ ∧ φ.ker = Subgroup.normalClosure (Set.range R)

/-- Unconditional finiteness of integral `H₁ W` for every compact connected Hausdorff
rationally acyclic TOP 4-manifold with boundary (resolving the finiteness half of `DualityInput`). -/
abbrev FiniteH1Resolved_Stmt : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W],
    RationallyAcyclic W → Finite (H₁ W)

/-! ## Pillar 4: Unconditional `CellularInput`, linking-free duality, and sharpened TOP reduction -/

/-- Unconditional resolution of `Review07LensCobordism.CellularInput` via abelianized Fox calculus
and the nerve finite presentation of `π₁(W, w)`. -/
abbrev CellularInputResolved_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (h : Hur) (μ : ZMod n ≃+ H₁ (Lens n)),
    IsHurewicz h → IsLensMarking n h μ → CellularInput μ h

/-- Pure 5-term exact sequence + degree-2 Poincaré–Lefschetz cardinality equalities force
`|ker i|² = |B|` without any linking form. -/
abbrev FiveTermCard_Stmt : Prop :=
  ∀ {A₂ R₂ B G R₁ : Type}
    [AddCommGroup A₂] [AddCommGroup R₂] [AddCommGroup B] [AddCommGroup G] [AddCommGroup R₁]
    [Finite A₂] [Finite R₂] [Finite B] [Finite G] [Finite R₁]
    (f₁ : A₂ →+ R₂) (f₂ : R₂ →+ B) (i : B →+ G) (f₃ : G →+ R₁),
    Function.Injective f₁ → f₂.ker = f₁.range → i.ker = f₂.range →
    f₃.ker = i.range → Function.Surjective f₃ →
    Nat.card R₂ = Nat.card G → Nat.card A₂ = Nat.card R₁ →
    Nat.card i.ker * Nat.card i.ker = Nat.card B

/-- For cyclic boundary `ZMod n`, the pure cardinality equation `|ker i|² = n` automatically
implies `Lag i.ker` and `Restrictions i` without computing any linking form. -/
abbrev CyclicLagFromCard_Stmt : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n] (i : ZMod n →+ G),
    Nat.card i.ker * Nat.card i.ker = n → Lag i.ker ∧ Restrictions i

/-- Residual degree-2 integral Poincaré–Lefschetz cardinality input for a cyclic lens boundary:
`|ker(H₁(L(n,1)) → H₁(W))|² = n` (strictly weaker than `DualityInput`: needs neither `Finite (H₁ W)`
nor any linking-form computation). -/
def HalfOrderKernel {n : ℕ} [NeZero n] (μ : ZMod n ≃+ H₁ (Lens n)) : Prop :=
  ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
    [T2Space W] [CompactSpace W] [ConnectedSpace W], RationallyAcyclic W →
    ∀ e : Lens n ≃ₜ Boundary W,
      Nat.card (MarkedMap e μ).ker * Nat.card (MarkedMap e μ).ker = n

/-- `HalfOrderKernel` alone implies the full `Review07LensCobordism.DualityInput`. -/
abbrev DualityFromHalfOrder_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (μ : ZMod n ≃+ H₁ (Lens n)),
    HalfOrderKernel μ → DualityInput μ

/-- Sharpened TOP reduction eliminating `h`, `μ`, `Finite (H₁ W)`, `CellularInput`, and linking
forms: only `HalfOrderKernel` and `SignatureInput` remain. -/
abbrev TopReductionSharpened_Stmt : Prop :=
  ∀ (n : ℕ) [NeZero n] (h : Hur) (μ : ZMod n ≃+ H₁ (Lens n)),
    IsHurewicz h → IsLensMarking n h μ →
    HalfOrderKernel μ → SignatureInput μ h → Bounds n → n = 1 ∨ n = 4

/-- Sharpened `L(16, 1)` TOP non-bounding theorem with concrete constructed `h` and `μ`. -/
abbrev SixteenTopSharpened_Stmt : Prop :=
  ∃ (h : Hur) (μ : ZMod 16 ≃+ H₁ (Lens 16)),
    IsHurewicz h ∧ IsLensMarking 16 h μ ∧
    Lag (multiples 16 4) ∧ defect 16 1 8 = 7 ∧
    (HalfOrderKernel μ → SignatureInput μ h → ¬ Bounds 16)

/-! ## Pillar 5: Geometric symmetries, Linking Witt group `W(ℚ/ℤ)`, and group embeddings -/

/-- Simultaneous complex conjugation `(z, w) ↦ (z̄, w̄)` on `Sphere3`. -/
def sphere3Conj : Sphere3 ≃ₜ Sphere3 where
  toFun x := ⟨WithLp.toLp 2 ![starRingEnd ℂ (x.val 0), starRingEnd ℂ (x.val 1)], by
    simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.norm_conj]
    rw [Real.sqrt_eq_one]; exact sphere3_norm_sq_stmt x⟩
  invFun x := ⟨WithLp.toLp 2 ![starRingEnd ℂ (x.val 0), starRingEnd ℂ (x.val 1)], by
    simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.norm_conj]
    rw [Real.sqrt_eq_one]; exact sphere3_norm_sq_stmt x⟩
  left_inv x := by
    apply Subtype.ext; ext i; fin_cases i
    · change starRingEnd ℂ (starRingEnd ℂ (x.val 0)) = x.val 0; simp
    · change starRingEnd ℂ (starRingEnd ℂ (x.val 1)) = x.val 1; simp
  right_inv x := by
    apply Subtype.ext; ext i; fin_cases i
    · change starRingEnd ℂ (starRingEnd ℂ (x.val 0)) = x.val 0; simp
    · change starRingEnd ℂ (starRingEnd ℂ (x.val 1)) = x.val 1; simp
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact Complex.continuous_conj.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
    · exact Complex.continuous_conj.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact Complex.continuous_conj.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)
    · exact Complex.continuous_conj.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)

/-- Descended involution on `Lens n` realizing `graph (-1)` on `L(16, 1) # -L(16, 1)`. -/
def lensConjHomeo (n : ℕ) : Lens n ≃ₜ Lens n := by
  have hrel : ∀ x y : Sphere3, lensRel n x y → lensRel n (sphere3Conj x) (sphere3Conj y) := by
    rintro x y ⟨u, hu, hy⟩
    refine ⟨starRingEnd ℂ u, by rw [← map_pow, hu, map_one], ?_⟩
    ext i; fin_cases i
    · change starRingEnd ℂ (y.val 0) = starRingEnd ℂ u * starRingEnd ℂ (x.val 0)
      rw [← map_mul]; exact congrArg (starRingEnd ℂ) (congrFun (congrArg WithLp.ofLp hy) 0)
    · change starRingEnd ℂ (y.val 1) = starRingEnd ℂ u * starRingEnd ℂ (x.val 1)
      rw [← map_mul]; exact congrArg (starRingEnd ℂ) (congrFun (congrArg WithLp.ofLp hy) 1)
  exact
    { toFun := Quot.lift (fun x => Quot.mk (lensRel n) (sphere3Conj x))
        (fun x y h => Quot.sound (hrel x y h))
      invFun := Quot.lift (fun x => Quot.mk (lensRel n) (sphere3Conj x))
        (fun x y h => Quot.sound (hrel x y h))
      left_inv := fun q => Quot.inductionOn q fun x =>
        congrArg (Quot.mk (lensRel n)) (sphere3Conj.left_inv x)
      right_inv := fun q => Quot.inductionOn q fun x =>
        congrArg (Quot.mk (lensRel n)) (sphere3Conj.right_inv x)
      continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp sphere3Conj.continuous)
      continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp sphere3Conj.continuous) }

/-- Orientation-reversing self-homeomorphism `(z, w) ↦ (w̄, z)` on `Sphere3` (determinant `-1` on `ℝ⁴`),
descending to `LensSpace n q` whenever `q^2 ≡ -1 (mod n)`. -/
def sphere3Amphicheiral : Sphere3 ≃ₜ Sphere3 where
  toFun x := ⟨WithLp.toLp 2 ![starRingEnd ℂ (x.val 1), x.val 0], by
    simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.norm_conj]
    rw [Real.sqrt_eq_one, add_comm]; exact sphere3_norm_sq_stmt x⟩
  invFun x := ⟨WithLp.toLp 2 ![x.val 1, starRingEnd ℂ (x.val 0)], by
    simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, RCLike.norm_conj]
    rw [Real.sqrt_eq_one, add_comm]; exact sphere3_norm_sq_stmt x⟩
  left_inv x := by
    apply Subtype.ext; ext i; fin_cases i
    · rfl
    · change starRingEnd ℂ (starRingEnd ℂ (x.val 1)) = x.val 1; simp
  right_inv x := by
    apply Subtype.ext; ext i; fin_cases i
    · change starRingEnd ℂ (starRingEnd ℂ (x.val 0)) = x.val 0; simp
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact Complex.continuous_conj.comp ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val)
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    refine (EuclideanSpace.equiv (Fin 2) ℂ).symm.continuous.comp ?_
    rw [continuous_pi_iff]; intro i; fin_cases i
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_subtype_val
    · exact Complex.continuous_conj.comp ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_subtype_val)

/-- Geometric symmetries of lens spaces: involution `lensConjHomeo` on `Lens n`, and
deck-equivariant amphicheiral self-homeomorphism on `LensSpace n q` whenever `q^2 ≡ -1 (mod n)`. -/
abbrev LensSymmetries_Stmt : Prop :=
  (∀ n : ℕ, (lensConjHomeo n).trans (lensConjHomeo n) = Homeomorph.refl (Lens n)) ∧
  (∀ (n q : ℕ) [NeZero n], (q : ZMod n) * q = -1 →
    (∀ (a : ZMod n) (x : Sphere3),
      sphere3Amphicheiral (lensVAdd n q a x) =
        lensVAdd n q (-(q : ZMod n) * a) (sphere3Amphicheiral x)) ∧
    ∃ φ : LensSpace n q ≃ₜ LensSpace n q,
      ∀ x : Sphere3, φ (Quot.mk (lensRelQ n q) x) = Quot.mk (lensRelQ n q) (sphere3Amphicheiral x))

/-- Target group `ℚ/ℤ` for finite linking forms. -/
abbrev QModZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

/-- A finite symmetric nondegenerate linking form `(A, λ : A × A → ℚ/ℤ)`. -/
structure LinkingForm where
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  [finite : Finite carrier]
  form : carrier →+ (carrier →+ QModZ)
  symm : ∀ x y, form x y = form y x
  nondeg : ∀ x, (∀ y, form x y = 0) → x = 0

attribute [instance] LinkingForm.addCommGroup LinkingForm.finite

/-- A linking form is metabolic (zero in `W(ℚ/ℤ)`) iff it has a self-orthogonal subgroup `K = K^⊥`. -/
def LinkingForm.IsMetabolic (L : LinkingForm) : Prop :=
  ∃ K : AddSubgroup L.carrier, ∀ x, x ∈ K ↔ ∀ y ∈ K, L.form x y = 0

def LinkingForm.neg (L : LinkingForm) : LinkingForm where
  carrier := L.carrier
  form := -L.form
  symm x y := by change -(L.form x y) = -(L.form y x); rw [L.symm]
  nondeg x hx := L.nondeg x fun y => neg_eq_zero.mp (hx y)

def LinkingForm.sum (L₁ L₂ : LinkingForm) : LinkingForm where
  carrier := L₁.carrier × L₂.carrier
  form :=
    { toFun := fun x =>
        { toFun := fun y => L₁.form x.1 y.1 + L₂.form x.2 y.2
          map_zero' := by simp
          map_add' := fun y₁ y₂ => by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }
      map_zero' := by ext y; simp
      map_add' := fun x₁ x₂ => by
        ext y; simp only [Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk, AddMonoidHom.add_apply]; abel }
  symm x y := by
    change L₁.form x.1 y.1 + L₂.form x.2 y.2 = L₁.form y.1 x.1 + L₂.form y.2 x.2
    rw [L₁.symm, L₂.symm]
  nondeg x hx := by
    apply Prod.ext
    · exact L₁.nondeg x.1 fun y₁ => by simpa using hx (y₁, 0)
    · exact L₂.nondeg x.2 fun y₂ => by simpa using hx (0, y₂)

private lemma zmod_div_eq_zero_iff_stmt {n : ℕ} [NeZero n] (k : ℤ) :
    (QuotientAddGroup.mk ((k : ℚ) / (n : ℚ)) : QModZ) = 0 ↔ (k : ZMod n) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  constructor
  · rintro ⟨m, hm⟩
    have hq : (k : ℚ) = (n : ℚ) * (m : ℚ) := by
      have hm' : (m : ℚ) = (k : ℚ) / (n : ℚ) := by simpa [zsmul_eq_mul] using hm
      field_simp [hne] at hm'; linarith
    have hz : k = (n : ℤ) * m := by exact_mod_cast hq
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨m, hz⟩
  · intro hk
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    obtain ⟨m, rfl⟩ := hk
    refine ⟨m, ?_⟩
    simp only [zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast]
    field_simp [hne]

/-- The standard linking form `(x, y) ↦ (q x y / n) mod ℤ` on `H₁(L(n, q)) = ZMod n`. -/
def lensLinkingForm (n q : ℕ) [NeZero n] (hcop : Nat.Coprime n q) : LinkingForm where
  carrier := ZMod n
  form :=
    { toFun := fun x =>
        { toFun := fun y => QuotientAddGroup.mk ((((q : ZMod n) * x * y).val : ℚ) / (n : ℚ))
          map_zero' := by simp
          map_add' := fun y₁ y₂ => by
            rw [← QuotientAddGroup.mk_add]
            apply QuotientAddGroup.eq.mpr
            rw [AddSubgroup.mem_zmultiples_iff]
            have h1 : (((q : ZMod n) * x * (y₁ + y₂)).val : ℤ) -
                ((((q : ZMod n) * x * y₁).val : ℤ) + (((q : ZMod n) * x * y₂).val : ℤ)) ≡
                0 [ZMOD (n : ℤ)] := by
              rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
              push_cast; simp only [ZMod.natCast_zmod_val]; ring
            obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp h1
            refine ⟨-k, ?_⟩
            have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
            have hq : ((((q : ZMod n) * x * (y₁ + y₂)).val : ℚ) -
                (((q : ZMod n) * x * y₁).val : ℚ) - (((q : ZMod n) * x * y₂).val : ℚ)) =
                (n : ℚ) * (k : ℚ) := by
              have : ((((q : ZMod n) * x * (y₁ + y₂)).val : ℤ) -
                (((q : ZMod n) * x * y₁).val : ℤ) - (((q : ZMod n) * x * y₂).val : ℤ)) = (n : ℤ) * k := by
                linarith
              exact_mod_cast this
            simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
            field_simp [hne]; linarith }
      map_zero' := by ext y; simp
      map_add' := fun x₁ x₂ => by
        ext y
        change QuotientAddGroup.mk ((((q : ZMod n) * (x₁ + x₂) * y).val : ℚ) / (n : ℚ)) =
          QuotientAddGroup.mk ((((q : ZMod n) * x₁ * y).val : ℚ) / (n : ℚ)) +
          QuotientAddGroup.mk ((((q : ZMod n) * x₂ * y).val : ℚ) / (n : ℚ))
        rw [← QuotientAddGroup.mk_add]
        apply QuotientAddGroup.eq.mpr
        rw [AddSubgroup.mem_zmultiples_iff]
        have h1 : (((q : ZMod n) * (x₁ + x₂) * y).val : ℤ) -
            ((((q : ZMod n) * x₁ * y).val : ℤ) + (((q : ZMod n) * x₂ * y).val : ℤ)) ≡
            0 [ZMOD (n : ℤ)] := by
          rw [Int.modEq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast; simp only [ZMod.natCast_zmod_val]; ring
        obtain ⟨k, hk⟩ := Int.modEq_zero_iff_dvd.mp h1
        refine ⟨-k, ?_⟩
        have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
        have hq : ((((q : ZMod n) * (x₁ + x₂) * y).val : ℚ) -
            (((q : ZMod n) * x₁ * y).val : ℚ) - (((q : ZMod n) * x₂ * y).val : ℚ)) =
            (n : ℚ) * (k : ℚ) := by
          have : ((((q : ZMod n) * (x₁ + x₂) * y).val : ℤ) -
            (((q : ZMod n) * x₁ * y).val : ℤ) - (((q : ZMod n) * x₂ * y).val : ℤ)) = (n : ℤ) * k := by
            linarith
          exact_mod_cast this
        simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
        field_simp [hne]; linarith }
  symm := fun x y => by
    change QuotientAddGroup.mk ((((q : ZMod n) * x * y).val : ℚ) / (n : ℚ)) =
      QuotientAddGroup.mk ((((q : ZMod n) * y * x).val : ℚ) / (n : ℚ))
    rw [mul_right_comm]
  nondeg := fun x hx => by
    have h1 := hx 1
    change (QuotientAddGroup.mk ((((q : ZMod n) * x * 1).val : ℚ) / (n : ℚ)) : QModZ) = 0 at h1
    have h2 : (((((q : ZMod n) * x * 1).val : ℤ) : ℚ) / (n : ℚ)) =
        (((q : ZMod n) * x * 1).val : ℚ) / (n : ℚ) := by simp
    rw [← h2, zmod_div_eq_zero_iff_stmt] at h1
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, mul_one] at h1
    have hu : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hcop.symm
    exact hu.mul_right_eq_zero.mp h1

/-- Linking Witt group `W(ℚ/ℤ)` metabolicity classification for lens spaces and two-prime pairs. -/
abbrev LinkingWittMetabolic_Stmt : Prop :=
  (∀ (m q : ℕ) [NeZero m] (hcop : Nat.Coprime (m * m) q),
    have : NeZero (m * m) := ⟨mul_ne_zero (NeZero.ne m) (NeZero.ne m)⟩
    (lensLinkingForm (m * m) q hcop).IsMetabolic) ∧
  (∀ (n q : ℕ) [NeZero n] (hcop : Nat.Coprime n q),
    (¬ ∃ m : ℕ, n = m * m) → ¬ (lensLinkingForm n q hcop).IsMetabolic) ∧
  (∀ (p q1 q2 : ℕ) [hp : Fact p.Prime], 5 < p →
    (q1 : ZMod p) = q2 → (q1 : ZMod p) ^ 2 = -1 →
    (q1 : ZMod 5) = 2 → (q2 : ZMod 5) = 3 →
    have : NeZero (5 * p) := ⟨mul_ne_zero (by decide) hp.out.ne_zero⟩
    ∃ (hc1 : Nat.Coprime (5 * p) q1) (hc2 : Nat.Coprime (5 * p) q2),
      ((lensLinkingForm (5 * p) q1 hc1).sum (lensLinkingForm (5 * p) q2 hc2).neg).IsMetabolic)

/-- Infinitely many primes `p ≡ 1 (mod 4)` and explicit CRT square roots for every `p > 5`. -/
abbrev PrimesOneModFour_Stmt : Prop :=
  (∀ N : ℕ, ∃ p : ℕ, N < p ∧ p.Prime ∧ p % 4 = 1) ∧
  (∀ (p : ℕ) [Fact p.Prime], 5 < p → p % 4 = 1 →
    ∃ a b : ℕ, (a : ZMod p) = b ∧ (a : ZMod p) ^ 2 = -1 ∧
      (a : ZMod 5) = 2 ∧ (b : ZMod 5) = 3 ∧
      (a : ZMod (5 * p)) ^ 2 = -1 ∧ (b : ZMod (5 * p)) ^ 2 = -1)

/-- Direct-sum subgroup embedding `ℤ^(ℕ) ⊕ (ℤ/2)^(ℕ) ↪ ker Λ` from any free family and independent
2-torsion family lying in `ker Λ`. -/
abbrev DirectSumEmbedding_Stmt : Prop :=
  ∀ {A W : Type} [AddCommGroup A] [AddCommGroup W] (Λ : A →+ W)
    (x : ℕ → A), (∀ k, Λ (x k) = 0) →
    (∀ c : ℕ →₀ ℤ, c ≠ 0 → c.sum (fun k n => n • x k) ≠ 0) →
    ∀ (y : ℕ → A), (∀ k, Λ (y k) = 0) → (∀ k, (2 : ℕ) • y k = 0) →
    (∀ s : Finset ℕ, s.Nonempty → (∑ k ∈ s, y k) ≠ 0) →
    ∃ Φ : (ℕ →₀ ℤ) × (ℕ →₀ ZMod 2) →+ Λ.ker, Function.Injective Φ

/-- Mod-`ℓ` homology-sphere and 2-torsion preservation for any prime `ℓ ≠ p`. -/
abbrev ModEllTransfer_Stmt : Prop :=
  ∀ {A : Type} [AddCommGroup A] {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime], ℓ ≠ p →
    (∀ e : ℕ, Function.Bijective (fun x : ZMod (p ^ (2 * e)) => (ℓ : ZMod (p ^ (2 * e))) * x)) ∧
    (ℓ ≠ 2 → ∀ y : A, (2 : ℕ) • y = 0 → ℓ • y = y)

end Frontier.Neon07LensCobordism
