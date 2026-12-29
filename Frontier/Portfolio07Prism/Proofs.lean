module

public import Frontier.Portfolio07Prism.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Prism

open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open Frontier.Portfolio07Chains Finsupp Canon.FiniteGauge
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {n k : ℕ}

section Motion

variable (θ : EdgeTwist X ℂ) (F : C(X × ℝ, X))

private abbrev Point (n : ℕ) := ClosedSimplex n × ℝ

private def sweep (σ : SingularSimplex X n) (v : Fin (k + 1) → Point n) :
    SingularSimplex X k := F.comp (prismSimplex σ v)

private lemma sweepFace (σ : SingularSimplex X n) (v : Fin (k + 2) → Point n)
    (j : Fin (k + 2)) : (sweep F σ v).face j = sweep F σ (v ∘ j.succAbove) :=
  congrArg F.comp (face_prismSimplex σ v j)

private lemma sweepSub (σ : SingularSimplex X n) (v : Fin (k + 1) → Point n)
    {l : ℕ} (f : Fin (l + 1) → Fin (k + 1)) :
    (sweep F σ v).comp (affineSimplex (simplexVertex ∘ f)) = sweep F σ (v ∘ f) := by
  ext t
  apply congrArg F
  apply Prod.ext
  · apply congrArg σ
    rw [affineSimplex_affineSimplex]
    refine congrArg (fun w => affineSimplex w t) ?_
    funext i
    exact affineSimplex_vertex _ _
  · exact (by
      have hh := straightSimplex_comp (Prod.snd ∘ v) f t
      rw [map_eq_affineSimplex] at hh
      exact hh.symm)

private def transport (σ : SingularSimplex X n) (p q : Point n) : ℂˣ :=
  θ.val (sweep F σ ![p,q])

private lemma trans (σ : SingularSimplex X n) (p q r : Point n) :
    transport θ F σ p r = transport θ F σ p q * transport θ F σ q r := by
  have he := θ.val_face_one (sweep F σ ![p,q,r])
  rw [sweepFace, sweepFace, sweepFace] at he
  have e1 : ![p,q,r] ∘ (1 : Fin 3).succAbove = ![p,r] := by funext i; fin_cases i <;> rfl
  have e2 : ![p,q,r] ∘ (2 : Fin 3).succAbove = ![p,q] := by funext i; fin_cases i <;> rfl
  have e0 : ![p,q,r] ∘ (0 : Fin 3).succAbove = ![q,r] := by funext i; fin_cases i <;> rfl
  rw [e1, e2, e0] at he
  exact he

private lemma heightSweep (σ : SingularSimplex X n) (v : Fin (k + 1) → Point n)
    (j : Fin (k + 1)) :
    θ.height (sweep F σ v) (simplexVertex j) = transport θ F σ (v 0) (v j) := by
  have he := sweepSub F σ v (l := 1) ![0,j]
  have h₁ : (simplexVertex ∘ ![0,j] : Fin 2 → ClosedSimplex k) =
      ![simplexVertex 0, simplexVertex j] := by funext i; fin_cases i <;> rfl
  have h₂ : (v ∘ ![0,j] : Fin 2 → Point n) = ![v 0, v j] := by funext i; fin_cases i <;> rfl
  rw [h₁, h₂] at he
  exact congrArg θ.val he

private lemma horizontal (σ : SingularSimplex X n) (s : ℝ) (hs : ∀ x, F (x,s) = x) :
    sweep F σ (levelVertices s n) = σ := by
  rw [sweep, prismSimplex_levelVertices]
  ext t
  exact hs _

private lemma vertical (σ : SingularSimplex X n) (q : ClosedSimplex n) :
    transport θ F σ (q,0) (q,1) = θ.val (orbit F (σ q)) := by
  unfold transport
  apply congrArg θ.val
  ext t
  apply congrArg F
  apply Prod.ext
  · apply congrArg σ
    apply Subtype.ext
    have h : t.val 0 + t.val 1 = 1 := by simpa using t.2.2
    change (affineSimplex (n := n) (k := 1) ![q,q] t).val = q.val
    change (∑ i : Fin 2, t.val i • (![q,q] i).val) = q.val
    rw [Fin.sum_univ_two]
    change t.val 0 • q.val + t.val 1 • q.val = _
    rw [← add_smul, h, one_smul]
  · change straightSimplex (n := 1) ![(0 : ℝ),1] t = t.val 1
    rw [straightSimplex_apply, Fin.sum_univ_two]
    simp
    rfl

private lemma orbitConstant [PathConnectedSpace X]
    (h0 : ∀ x, F (x,0) = x) (h1 : ∀ x, F (x,1) = x) (x y : X) :
    θ.val (orbit F x) = θ.val (orbit F y) := by
  let p := PathConnectedSpace.somePath x y
  let σ : SingularSimplex X 1 := Hurewicz.pathSimplex p
  have e₀ : σ (simplexVertex 0) = x := p.source
  have e₁ : σ (simplexVertex 1) = y := p.target
  let a := simplexVertex (0 : Fin 2)
  let b := simplexVertex (1 : Fin 2)
  have ht (s : ℝ) (hs : ∀ z, F (z,s) = z) : transport θ F σ (a,s) (b,s) = θ.val σ := by
    have he := (heightSweep θ F σ (levelVertices s 1) 1).symm
    rw [horizontal F σ s hs, θ.height_vertex_one] at he
    exact he
  have h := (trans θ F σ (a,0) (a,1) (b,1)).symm.trans (trans θ F σ (a,0) (b,0) (b,1))
  rw [vertical, vertical, ht _ h0, ht _ h1, mul_comm (θ.val σ)] at h
  unfold a b at h
  rw [e₀, e₁] at h
  exact mul_right_cancel h

/-- Transport from the first lower vertex makes the weighted boundary into
the ordinary alternating coboundary on vertex tuples. -/
private def weighted (σ : SingularSimplex X n) (v : Fin (k+1) → Point n) :
    TwistedChains X ℂ k :=
  (transport θ F σ (simplexVertex 0,0) (v 0) : ℂ) • single (sweep F σ v) 1

private lemma boundaryWeighted (σ : SingularSimplex X n) (v : Fin (k+2) → Point n) :
    θ.boundary k (weighted θ F σ v) = tupleCoboundary (weighted θ F σ) v := by
  rw [weighted, map_smul, EdgeTwist.boundary, linearCombination_single, one_smul,
    Finset.smul_sum, tupleCoboundary]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [weighted, Function.comp_apply, sweepFace, heightSweep, smul_smul,
    trans θ F σ (simplexVertex 0,0) (v 0) (v (i.succAbove 0)), Units.val_mul]
  rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  ring

private def prism (k : ℕ) : TwistedChains X ℂ k →ₗ[ℂ] TwistedChains X ℂ (k+1) :=
  linearCombination ℂ fun σ => prismSum (weighted θ F σ) (levelVertices 0 k) (levelVertices 1 k)

private lemma lower (σ : SingularSimplex X n) (j : Fin (n+1))
    (h0 : ∀ x, F (x,0) = x) :
    transport θ F σ (simplexVertex 0,0) (simplexVertex j,0) = θ.height σ (simplexVertex j) := by
  have he := (heightSweep θ F σ (levelVertices 0 n) j).symm
  rw [horizontal F σ 0 h0] at he
  exact he

private lemma side (σ : SingularSimplex X (n+1)) (j : Fin (n+2)) (h0 : ∀ x, F (x,0) = x) :
    prismSum (weighted θ F σ) (levelVertices 0 (n+1) ∘ j.succAbove)
        (levelVertices 1 (n+1) ∘ j.succAbove) =
      (θ.height σ (simplexVertex (j.succAbove 0)) : ℂ) • prism θ F n (single (σ.face j) 1) := by
  rw [prism, linearCombination_single, one_smul, prismSum, prismSum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_comm (θ.height σ _ : ℂ)]
  refine congrArg (fun c : TwistedChains X ℂ (n+1) => ((-1 : ℤ)^i.val) • c) ?_
  have hz {G : Type} (a b : Fin (n+1) → G) : prismVertices a b i 0 = a 0 := by
    simp [prismVertices]
  rw [weighted, weighted, hz, hz, Function.comp_apply, levelVertices, levelVertices,
    lower θ F σ _ h0, lower θ F (σ.face j) _ h0, θ.height_zero, Units.val_one, one_smul]
  apply congrArg (fun c : TwistedChains X ℂ (n+1) => (θ.height σ (simplexVertex (j.succAbove 0)) : ℂ) • c)
  apply congrArg (fun τ : SingularSimplex X (n+1) => single τ (1 : ℂ))
  rw [sweep, sweep, prismSimplex_map]
  congr 2
  funext l
  simp only [prismVertices, Function.comp_apply]
  split_ifs <;> simp [levelVertices, map_eq_affineSimplex]

variable [PathConnectedSpace X] (h0 : ∀ x, F (x,0) = x) (h1 : ∀ x, F (x,1) = x) (x : X)

include h0 h1 in
private lemma ends (σ : SingularSimplex X n) :
    weighted θ F σ (levelVertices 1 n) - weighted θ F σ (levelVertices 0 n) =
      ((θ.val (orbit F x) : ℂ) - 1) • single σ 1 := by
  rw [weighted, weighted, horizontal F σ _ h1, horizontal F σ _ h0]
  change (transport θ F σ (simplexVertex 0,0) (simplexVertex 0,1) : ℂ) • single σ 1 -
    (transport θ F σ (simplexVertex 0,0) (simplexVertex 0,0) : ℂ) • single σ 1 = _
  rw [lower θ F σ _ h0, θ.height_zero, vertical, orbitConstant θ F h0 h1 _ x,
    Units.val_one, sub_smul]

include h0 h1 in
private lemma prismZero (c : TwistedChains X ℂ 0) :
    θ.boundary 0 (prism θ F 0 c) = ((θ.val (orbit F x) : ℂ) - 1) • c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, map_add, hu, hv, smul_add]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smul, smul_comm _ a]
    refine congrArg (a • ·) ?_
    rw [prism, linearCombination_single, one_smul, prismSum_zero, boundaryWeighted,
      tupleCoboundary, Fin.sum_univ_two, ← ends θ F h0 h1 x σ]
    let v : Fin 2 → Point 0 := Fin.cons (levelVertices 0 0 0) (levelVertices 1 0)
    have e₀ : v ∘ (0 : Fin 2).succAbove = levelVertices 1 0 := by funext i; fin_cases i; rfl
    have e₁ : v ∘ (1 : Fin 2).succAbove = levelVertices 0 0 := by funext i; fin_cases i; rfl
    unfold v at e₀ e₁
    rw [e₀, e₁]
    simp [sub_eq_add_neg]

include h0 h1 in
private lemma prismSucc (c : TwistedChains X ℂ (n+1)) :
    θ.boundary (n+1) (prism θ F (n+1) c) =
      ((θ.val (orbit F x) : ℂ) - 1) • c - prism θ F n (θ.boundary n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, smul_add, map_add, map_add]
    abel
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smul, map_smul, map_smul,
      smul_comm _ a, ← smul_sub]
    refine congrArg (a • ·) ?_
    have he : θ.boundary (n+1) (prism θ F (n+1) (single σ 1)) =
        prismSum (tupleCoboundary (weighted θ F σ)) (levelVertices 0 (n+1))
          (levelVertices 1 (n+1)) := by
      rw [prism, linearCombination_single, one_smul, prismSum, prismSum, map_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [map_zsmul, boundaryWeighted]
    rw [he, prismSum_tupleCoboundary, ends θ F h0 h1 x σ,
      EdgeTwist.boundary, linearCombination_single, one_smul, map_sum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [side θ F σ j h0, map_smul, ← Int.cast_smul_eq_zsmul ℂ, smul_smul,
      Int.cast_pow, Int.cast_neg, Int.cast_one]

end Motion

theorem orbitContraction : Orbit_Stmt := by
  intro Y _ _ η f h0 h1 x hx
  let rate := (η.val (orbit f x) : ℂ) - 1
  have hn : rate ≠ 0 := sub_ne_zero.mpr (fun he => hx (Units.ext he))
  refine ⟨fun k => rate⁻¹ • prism η f k, fun c => ?_, fun n c => ?_⟩
  · rw [LinearMap.smul_apply, map_smul, prismZero η f h0 h1 x]
    exact inv_smul_smul₀ hn c
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      prismSucc η f h0 h1 x, ← smul_add, sub_add_cancel]
    exact inv_smul_smul₀ hn c

section Rotation

variable (n : ℕ)

private def phase (t : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) / (n : ℂ))

private lemma phase_norm (t : ℝ) : ‖phase n t‖ = 1 := by
  unfold phase
  have he : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) / (n : ℂ) =
      ((2 * Real.pi * t / (n : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.norm_exp_ofReal_mul_I]

private def rotate : C(Sphere3 × ℝ, Sphere3) where
  toFun p := ⟨phase n p.2 • p.1.val, by
    have hx : ‖p.1.val‖ = 1 := by simp
    simp [norm_smul, hx, phase_norm]⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold phase
    fun_prop

private def paths : C(Sphere3, C(ℝ, Lens n)) :=
  (ContinuousMap.comp (⟨Quot.mk (lensRel n), continuous_quot_mk⟩ : C(Sphere3, Lens n))
    (rotate n)).curry

private lemma descends (x y : Sphere3) (h : lensRel n x y) : paths n x = paths n y := by
  obtain ⟨u, hu, hy⟩ := h
  ext t
  apply Quot.sound
  refine ⟨u, hu, ?_⟩
  change phase n t • y.val = u • phase n t • x.val
  rw [hy, smul_comm]

private def motion : C(Lens n × ℝ, Lens n) :=
  (⟨Quot.lift (paths n) (descends n), continuous_quot_lift _ (paths n).continuous⟩ :
    C(Lens n, C(ℝ,Lens n))).uncurry

private lemma motionEnds (s : ℝ) (hs : phase n s ^ n = 1) (x : Lens n) :
    motion n (x,s) = x := by
  induction x using Quot.ind with
  | _ x =>
    symm
    exact Quot.sound (show lensRel n x (rotate n (x,s)) from ⟨phase n s, hs, rfl⟩)

private lemma motionDeck [NeZero n] :
    orbit (motion n) (lensBasePt n) = Hurewicz.pathSimplex (lensDeckLoop n) := by
  ext t
  apply congrArg (Quot.mk (lensRel n))
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [rotate, phase, lensNorthPole]

end Rotation

theorem lensContraction : Lens_Stmt := by
  intro n _ θ hn
  refine orbitContraction (Lens n) θ (motion n) (motionEnds n 0 ?_) (motionEnds n 1 ?_)
    (lensBasePt n) (by rwa [motionDeck])
  · simp [phase]
  · rw [phase, ← Complex.exp_nat_mul]
    have h : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [Complex.ofReal_one, mul_one, mul_div_cancel₀ _ h, Complex.exp_two_pi_mul_I]

/-- Acyclicity with support inside the actual embedded boundary, including
degree zero, is enough for both directions on relative homology. -/
theorem relativeComparison : Pair_Stmt := by
  intro X Y _ _ θ f hf hc
  let B := Set.range f
  obtain ⟨P, h0, h1⟩ := hc
  have inB {k : ℕ} (z : TwistedChains Y ℂ k) : pushTwisted ℂ f k z ∈ twistedWithin ℂ B k :=
    pushTwisted_mem_within f (fun x _ => Set.mem_range_self x)
      (A := Set.univ) (by rw [twistedWithin_univ]; trivial)
  have fill {k : ℕ} (z : TwistedChains X ℂ (k+1)) (hz : z ∈ twistedWithin ℂ B (k+1))
      (hd : θ.boundary k z = 0) :
      ∃ t, t ∈ twistedWithin ℂ B (k+2) ∧ θ.boundary (k+1) t = z := by
    obtain ⟨v, rfl⟩ := exists_pushTwisted_eq_of_range hf hz
    have hdv : (θ.comap f).boundary k v = 0 := pushTwisted_injective hf.injective (k := k) (by
      rw [θ.boundary_pushTwisted, hd, map_zero])
    have hh := h1 k v
    rw [hdv, map_zero, add_zero] at hh
    exact ⟨_, inB (P _ v), by rw [← θ.boundary_pushTwisted, hh]⟩
  intro j
  constructor
  · intro z hz
    have hg : ∃ t, t ∈ twistedWithin ℂ B (j+1) ∧ θ.boundary j t = θ.boundary j z := by
      cases j with
      | zero =>
        obtain ⟨v, hv⟩ := exists_pushTwisted_eq_of_range hf hz
        exact ⟨_, inB (P 0 v), by rw [← θ.boundary_pushTwisted, h0, hv]⟩
      | succ k => exact fill _ hz (θ.boundary_boundary z)
    obtain ⟨t, ht, he⟩ := hg
    exact ⟨z - t, by rw [map_sub, he, sub_self], by rwa [sub_sub_cancel]⟩
  · rintro c hc ⟨u, hu⟩
    obtain ⟨t, -, ht⟩ := fill _ hu (by rw [map_sub, hc, θ.boundary_boundary, sub_self])
    exact ⟨t + u, by rw [map_add, ht, sub_add_cancel]⟩

theorem middle : Middle_Stmt := by
  obtain ⟨h, μ, hh, hμ, HW⟩ := Portfolio07Chains.witness
  refine ⟨h, μ, hh, hμ, ?_⟩
  intro W _ _ _ _ _ hQ e f w
  obtain ⟨ψ, θ, hp, hn, he, hz, hm, hd, hθ, hi, -, -, hr⟩ := HW W hQ e
  have hc : Contracts (θ.comap f) := by
    apply lensContraction
    intro h0
    have hl : label (8 : ZMod 16) 1 = 1 := hd.symm.trans (congrArg Units.val h0)
    have hzero : label (8 : ZMod 16) = 0 := by
      ext x
      rw [show x = x.val • (1 : ZMod 16) by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val],
        AddChar.map_nsmul_eq_pow, hl, one_pow]
      rfl
    have h8 : (8 : ZMod 16) = 0 := AddChar.zmodAddEquiv.injective
      (hzero.trans (map_zero _).symm)
    exact absurd h8 (by decide)
  have hf : Topology.IsEmbedding f := Topology.IsEmbedding.subtypeVal.comp e.isEmbedding
  have hb : Set.range f = manifoldBoundary 4 W := by
    rw [manifoldBoundary_eq_boundary]
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ (e y).prop, fun hx =>
      ⟨e.symm ⟨x,hx⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩⟩
  have hs := relativeComparison W (Lens 16) θ f hf hc
  rw [hb] at hs
  refine ⟨ψ, θ, hp, hn, he, hz, hm, hθ, hi, hc, hs, ?_⟩
  intro ho j hj c hdc
  exact (hs j).2 c hdc (hr ho j hj c (by rw [hdc]; exact zero_mem _))

end Frontier.Portfolio07Prism
