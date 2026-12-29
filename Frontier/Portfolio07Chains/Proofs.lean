module

public import Frontier.Portfolio07Chains.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Chains

open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open Finsupp Hurewicz
open scoped Manifold

variable {X : Type} [TopologicalSpace X] {a b c : X}

private def param : C(unitInterval, ClosedSimplex 1) where
  toFun x := ⟨![(1 : ℝ) - x.val, x.val],
    Fin.forall_fin_two.2 ⟨sub_nonneg.2 x.2.2, x.2.1⟩, by simp⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi (Fin.forall_fin_two.2
    ⟨continuous_const.sub continuous_subtype_val, continuous_subtype_val⟩)) _

private lemma compParam (p : Path a b) :
    (Hurewicz.pathSimplex p).comp param = p.toContinuousMap := by
  ext t
  rfl

private lemma asPath (σ : SingularSimplex X 1) :
    ∃ p : Path (σ (simplexVertex 0)) (σ (simplexVertex 1)), Hurewicz.pathSimplex p = σ := by
  have e₀ : param 0 = simplexVertex 0 := by
    apply Subtype.ext
    funext i
    fin_cases i <;> norm_num [param, simplexVertex]
  have e₁ : param 1 = simplexVertex 1 := by
    apply Subtype.ext
    funext i
    fin_cases i <;> norm_num [param, simplexVertex]
  refine ⟨⟨σ.comp param, congrArg σ e₀, congrArg σ e₁⟩, ?_⟩
  ext t
  apply congrArg σ
  apply Subtype.ext
  funext i
  have he : t.val 0 + t.val 1 = 1 := by simpa using t.2.2
  fin_cases i
  · exact (sub_eq_iff_eq_add.mpr he.symm)
  · rfl

theorem realize : Realize_Stmt := by
  intro Y _ _ h w ψ
  let χ := Group.Abelianization.lift ((ψ.toMonoidHom.comp (h Y w)).toHomUnits)
  let val := fun σ : SingularSimplex Y 1 =>
    χ (Additive.toMul (closeUpMap w (σ.comp param)))
  have ht (σ : SingularSimplex Y 2) : val (σ.face 1) = val (σ.face 2) * val (σ.face 0) := by
    have he (i : Fin 3) : closeUpMap w ((σ.face i).comp param) =
        closeUp w (Path.Homotopic.Quotient.mk ((edge i).map σ.continuous)) :=
      closeUpMap_path w ((edge i).map σ.continuous)
    unfold val
    rw [he, he, he]
    have hm (s t : AbelianizedFundamentalGroup Y w) :
        χ (Additive.toMul (s+t)) = χ (Additive.toMul s) * χ (Additive.toMul t) :=
      map_mul χ (Additive.toMul s) (Additive.toMul t)
    exact (congrArg (fun g => χ (Additive.toMul g))
      (closeUp_eq_of_simplyConnected w σ (edge 2) (edge 0) (edge 1)) ).trans (hm _ _)
  refine ⟨⟨val, ht⟩, fun p => ?_⟩
  change (χ (Additive.toMul (closeUpMap w ((Hurewicz.pathSimplex p).comp param))) : ℂ) = _
  rw [compParam, closeUpMap_path, closeUp_loop]
  rfl

section Integration
variable {θ : EdgeTwist X ℂ} {φ : SingularSimplex X 1 → ℂ}

private lemma triangleRule (hφ : θ.coboundary 1 φ = 0) (σ : SingularSimplex X 2) :
    φ (σ.face 1) = φ (σ.face 2) + (θ.val (σ.face 2) : ℂ) * φ (σ.face 0) := by
  have he : θ.height σ (simplexVertex 1) = θ.val (σ.face 2) := by
    refine congrArg θ.val ?_
    have h : (![simplexVertex (0 : Fin 3), simplexVertex 1] : Fin 2 → ClosedSimplex 2) =
        simplexVertex ∘ (2 : Fin 3).succAbove := by funext i; fin_cases i <;> rfl
    change σ.comp (affineSimplex _) = _
    rw [h, ← affineSimplex_face]
    ext t
    exact congrArg σ (affineSimplex_simplexVertex _)
  have ht := congrFun hφ σ
  rw [EdgeTwist.coboundary_apply, Fin.sum_univ_three,
    show (0 : Fin 3).succAbove (0 : Fin 2) = 1 from rfl,
    show (1 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    show (2 : Fin 3).succAbove (0 : Fin 2) = 0 from rfl,
    θ.height_zero, he] at ht
  simp at ht
  linear_combination -ht

private lemma pathRule (hφ : θ.coboundary 1 φ = 0) (p : Path a b) (q : Path b c) :
    φ (Hurewicz.pathSimplex (p.trans q)) =
      φ (Hurewicz.pathSimplex p) + (θ.val (Hurewicz.pathSimplex p) : ℂ) * φ (Hurewicz.pathSimplex q) := by
  obtain ⟨f, h₁, h₀, h₂⟩ := exists_triangle_trans p q
  rw [← h₁, ← h₀, ← h₂]
  exact triangleRule hφ f

private lemma valTrans (θ : EdgeTwist X ℂ) (p : Path a b) (q : Path b c) :
    θ.val (Hurewicz.pathSimplex (p.trans q)) = θ.val (Hurewicz.pathSimplex p) * θ.val (Hurewicz.pathSimplex q) := by
  obtain ⟨f, h₁, h₀, h₂⟩ := exists_triangle_trans p q
  rw [← h₁, ← h₀, ← h₂]
  exact θ.val_face_one f

private lemma valRefl (θ : EdgeTwist X ℂ) (x : X) :
    θ.val (Hurewicz.pathSimplex (Path.refl x)) = 1 := by
  let f : SingularSimplex X 2 := ContinuousMap.const _ x
  have he : ∀ i : Fin 3, f.face i = Hurewicz.pathSimplex (Path.refl x) := fun _ => by ext; rfl
  have hh := θ.val_face_one f
  rw [he, he, he] at hh
  exact (mul_left_cancel ((mul_one _).trans hh)).symm

private lemma valueRefl (hφ : θ.coboundary 1 φ = 0) (x : X) :
    φ (Hurewicz.pathSimplex (Path.refl x)) = 0 := by
  let f : SingularSimplex X 2 := ContinuousMap.const _ x
  have he : ∀ i : Fin 3, f.face i = Hurewicz.pathSimplex (Path.refl x) := fun _ => by ext; rfl
  have hh := triangleRule hφ f
  rw [he, he, he, valRefl, Units.val_one, one_mul] at hh
  exact (add_left_cancel ((add_zero _).trans hh)).symm

private lemma valueHomotopic (hφ : θ.coboundary 1 φ = 0)
    {p q : Path a b} (h : p.Homotopic q) :
    φ (Hurewicz.pathSimplex p) = φ (Hurewicz.pathSimplex q) := by
  obtain ⟨f, g, h0, h2, k0, k2, h1⟩ := exists_triangles_homotopic h
  have hf := triangleRule hφ f
  have hg := triangleRule hφ g
  change SingularSimplex.face f 0 = _ at h0
  change SingularSimplex.face f 2 = _ at h2
  change SingularSimplex.face g 0 = _ at k0
  change SingularSimplex.face g 2 = _ at k2
  change SingularSimplex.face f 1 = SingularSimplex.face g 1 at h1
  rw [h1, h0, h2, hg, k0, k2, valueRefl hφ, valueRefl hφ, valRefl,
    mul_zero, add_zero, Units.val_one, one_mul, zero_add] at hf
  exact hf.symm

private def loopVal (hφ : θ.coboundary 1 φ = 0) (w : X) (g : FundamentalGroup X w) : ℂ :=
  Quotient.lift (fun p : Path w w => φ (Hurewicz.pathSimplex p))
    (fun _ _ h => valueHomotopic hφ h) (FundamentalGroup.toPath g)

private def pg {w : X} (p : Path w w) : FundamentalGroup X w :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)

private lemma covers (w : X) : Function.Surjective (fun p : Path w w => pg p) := by
  intro g
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  exact ⟨p, congrArg FundamentalGroup.fromPath hp⟩

private def Principal {G : Type} [Group G] (ρ : G → ℂ) : Prop :=
  ∀ z : crossed ρ, ∃ k : ℂ, ∀ g, z.val g = k * (1 - ρ g)

private lemma loopRule {w : X} (ρ : FundamentalGroup X w → ℂ)
    (hm : ∀ p : Path w w, (θ.val (Hurewicz.pathSimplex p) : ℂ) = ρ (pg p))
    (hp : Principal fun g => (ρ g)⁻¹) (hφ : θ.coboundary 1 φ = 0) :
    ∃ k : ℂ, ∀ p : Path w w, φ (Hurewicz.pathSimplex p) =
      k * ((θ.val (Hurewicz.pathSimplex p) : ℂ) - 1) := by
  let z (g : FundamentalGroup X w) := (ρ g)⁻¹ * loopVal hφ w g
  have hz : z ∈ crossed (fun g => (ρ g)⁻¹) := by
    rintro x y
    obtain ⟨p, rfl⟩ := covers w x
    obtain ⟨q, rfl⟩ := covers w y
    have hh : pg p * pg q = pg (q.trans p) := rfl
    rw [hh]
    unfold z
    dsimp only
    rw [← hm, ← hm, ← hm, valTrans, Units.val_mul]
    change _ * φ (Hurewicz.pathSimplex (q.trans p)) = _ * φ (Hurewicz.pathSimplex p) +
      _ * (_ * φ (Hurewicz.pathSimplex q))
    rw [pathRule hφ, mul_inv, mul_add]
    have hq : (θ.val (Hurewicz.pathSimplex q) : ℂ) ≠ 0 := Units.ne_zero _
    have hpp : (θ.val (Hurewicz.pathSimplex p) : ℂ) ≠ 0 := Units.ne_zero _
    field_simp
    ring
  obtain ⟨k, hk⟩ := hp ⟨z,hz⟩
  refine ⟨k, fun p => ?_⟩
  have he : (ρ (pg p))⁻¹ * φ (Hurewicz.pathSimplex p) = _ := hk (pg p)
  dsimp only at he
  rw [← hm] at he
  have hpp : (θ.val (Hurewicz.pathSimplex p) : ℂ) ≠ 0 := Units.ne_zero _
  field_simp at he
  linear_combination he

private lemma endpoints (v : SingularSimplex X 0 → ℂ) (θ : EdgeTwist X ℂ) (p : Path a b) :
    θ.coboundary 0 v (Hurewicz.pathSimplex p) =
      (θ.val (Hurewicz.pathSimplex p) : ℂ) * v (ContinuousMap.const _ b) -
        v (ContinuousMap.const _ a) := by
  have he₀ : Hurewicz.pathSimplex p (simplexVertex 0) = a := by
    change p (0 : unitInterval) = a
    exact p.source
  have he₁ : Hurewicz.pathSimplex p (simplexVertex 1) = b := by
    change p (1 : unitInterval) = b
    exact p.target
  change linearCombination ℂ v (θ.boundary 0 (single (Hurewicz.pathSimplex p) 1)) = _
  rw [θ.boundary_single_ends, he₀, he₁, map_sub, map_smul, linearCombination_single,
    linearCombination_single, one_smul, one_smul, smul_eq_mul]

private lemma exact_one [PathConnectedSpace X] {w : X} (hφ : θ.coboundary 1 φ = 0)
    (k : ℂ) (hk : ∀ p : Path w w, φ (Hurewicz.pathSimplex p) =
      k * ((θ.val (Hurewicz.pathSimplex p) : ℂ) - 1)) :
    ∃ v, θ.coboundary 0 v = φ := by
  let q (x : X) := PathConnectedSpace.somePath x w
  let v (x : X) : ℂ := k * (θ.val (Hurewicz.pathSimplex (q x)) : ℂ) - φ (Hurewicz.pathSimplex (q x))
  refine ⟨fun τ => v (τ (simplexVertex 0)), funext fun σ => ?_⟩
  obtain ⟨p, hp⟩ := asPath σ
  generalize σ (simplexVertex 0) = a at p hp
  generalize σ (simplexVertex 1) = b at p hp
  rw [← hp, endpoints]
  change (θ.val (Hurewicz.pathSimplex p) : ℂ) * v b - v a = _
  let r := (q a).symm
  have h₁ := hk (r.trans (p.trans (q b)))
  have h₂ := hk (r.trans (q a))
  rw [pathRule hφ, pathRule hφ, valTrans, valTrans, Units.val_mul, Units.val_mul] at h₁
  rw [pathRule hφ, valTrans, Units.val_mul] at h₂
  apply mul_left_cancel₀ (Units.ne_zero (θ.val (Hurewicz.pathSimplex r)))
  unfold v
  linear_combination h₂ - h₁

private lemma exact_zero [PathConnectedSpace X] {w : X}
    (p : Path w w) (hp : (θ.val (Hurewicz.pathSimplex p) : ℂ) ≠ 1)
    (v : SingularSimplex X 0 → ℂ) (hv : θ.coboundary 0 v = 0) : v = 0 := by
  have h (x y : X) (q : Path x y) :
      (θ.val (Hurewicz.pathSimplex q) : ℂ) * v (ContinuousMap.const _ y) -
        v (ContinuousMap.const _ x) = 0 := by rw [← endpoints, hv]; rfl
  have hw := h w w p
  rw [← sub_one_mul] at hw
  have hw' := (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr hp)
  funext σ
  have hs := h _ _ (PathConnectedSpace.somePath (σ (simplexVertex 0)) w)
  rw [hw', mul_zero, zero_sub, neg_eq_zero, ← eq_const_vertex] at hs
  exact hs

/- Twisted variant of the separation argument in Canon.CapPairing. -/
private lemma boundaryCriterion {j : ℕ} {z : TwistedChains X ℂ j}
    (h : ∀ b : SingularSimplex X j → ℂ, θ.coboundary j b = 0 → linearCombination ℂ b z = 0) :
    ∃ u, θ.boundary j u = z := by
  by_contra hz
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_le_ker_of_notMem
    (p := LinearMap.range (θ.boundary j)) hz
  have hb : linearCombination ℂ (fun σ ↦ f (single σ 1)) = f := lhom_ext fun σ t ↦ by
    rw [linearCombination_single, ← map_smul, smul_single_one]
  refine hfz ((DFunLike.congr_fun hb z).symm.trans (h _ ?_))
  funext σ
  change linearCombination ℂ (fun σ ↦ f (single σ 1)) _ = 0
  rw [hb]
  exact hf ⟨_, rfl⟩

private lemma lowFromLoops [PathConnectedSpace X] {w : X}
    (ρ : FundamentalGroup X w → ℂ)
    (hm : ∀ p : Path w w, (θ.val (Hurewicz.pathSimplex p) : ℂ) = ρ (pg p))
    (hp : Principal fun g => (ρ g)⁻¹) (hρ : ∃ g, ρ g ≠ 1) : Low θ := by
  obtain ⟨g, hg⟩ := hρ
  obtain ⟨p, rfl⟩ := covers w g
  have h0 := exact_zero (θ := θ) p (by rwa [hm])
  have h1 : ∀ φ, θ.coboundary 1 φ = 0 → ∃ v, θ.coboundary 0 v = φ := by
    intro φ hφ
    obtain ⟨k, hk⟩ := loopRule ρ hm hp hφ
    exact exact_one hφ k hk
  refine ⟨h0, h1, fun z => boundaryCriterion fun φ hφ => ?_,
    fun z hz => boundaryCriterion fun φ hφ => ?_⟩
  · rw [h0 φ hφ]
    simp
  · obtain ⟨v, rfl⟩ := h1 φ hφ
    rw [← θ.linearCombination_boundary, hz, map_zero]
end Integration

private lemma principalFromRank {G : Type} [Group G] {ρ : G → ℂ}
    [FiniteDimensional ℂ (crossed ρ)] (hm : ∀ x y, ρ (x * y) = ρ x * ρ y)
    (hne : ∃ g, ρ g ≠ 1) (hr : Module.finrank ℂ (crossed ρ) - 1 = 0) :
    Principal ρ := by
  obtain ⟨g, hg⟩ := hne
  let u : crossed ρ := ⟨fun x => 1 - ρ x, fun x y => by
    change 1 - ρ (x*y) = (1 - ρ x) + ρ x * (1 - ρ y)
    rw [hm]
    ring⟩
  have hn : u ≠ 0 := by
    intro he
    exact hg (sub_eq_zero.mp (show 1 - ρ g = 0 from
      congrArg (fun v : crossed ρ => v.val g) he)).symm
  have hd : 0 < Module.finrank ℂ (crossed ρ) := Module.finrank_pos_iff.mpr ⟨⟨u, 0, hn⟩⟩
  intro v
  obtain ⟨k, rfl⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℂ) u hn).mp (by omega) v
  exact ⟨k, fun _ => rfl⟩

private lemma principalInv {G : Type} [Group G] {ρ : G → ℂ}
    (hp : Principal ρ) (hu : ∀ g, (starRingEnd ℂ) (ρ g) = (ρ g)⁻¹) :
    Principal (fun g => (ρ g)⁻¹) := by
  intro z
  let a : crossed ρ := ⟨fun g => (starRingEnd ℂ) (z.val g), fun x y => by
    dsimp only
    rw [z.property x y, map_add, map_mul]
    dsimp only
    rw [← hu, Complex.conj_conj]⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨(starRingEnd ℂ) k, fun x => ?_⟩
  have hh := congrArg (starRingEnd ℂ) (hk x)
  dsimp only [a] at hh
  rwa [Complex.conj_conj, map_mul, map_sub, map_one, hu] at hh

private lemma lowBoth [PathConnectedSpace X] {w : X} {θ : EdgeTwist X ℂ}
    (ρ : FundamentalGroup X w → ℂ)
    (hm : ∀ p : Path w w, (θ.val (Hurewicz.pathSimplex p) : ℂ) = ρ (pg p))
    (hp : Principal ρ) (hu : ∀ g, (starRingEnd ℂ) (ρ g) = (ρ g)⁻¹)
    (hne : ∃ g, ρ g ≠ 1) : Low θ ∧ Low θ.inv := by
  refine ⟨lowFromLoops ρ hm (principalInv hp hu) hne,
    lowFromLoops (fun g => (ρ g)⁻¹) (fun p => ?_) ?_ ?_⟩
  · change ((θ.val (Hurewicz.pathSimplex p))⁻¹ : ℂˣ).val = _
    rw [Units.val_inv_eq_inv_val, hm]
  · simpa only [inv_inv] using hp
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, mt inv_eq_one.mp hx⟩

theorem comparison : Comparison_Stmt := by
  intro W _ _ _ _ _ h w ψ θ hh hQ hn hz hm
  have : PathConnectedSpace W := Pillar3.pathConnectedSpace_of_chartedSpace
  have : Finite (H₁ W) := finiteH1Resolved W hQ
  let ρ := fun g => ψ (Multiplicative.toAdd (h W w g))
  have hne : ∃ g, ρ g ≠ 1 := by
    by_contra! hc
    apply hn
    ext x
    obtain ⟨g, hg⟩ := (hh.2.2 W w).1 (Multiplicative.ofAdd x)
    simpa [ρ, hg] using hc g
  have : FiniteDimensional ℂ (crossed ρ) := by
    obtain ⟨m, r, f, R, hsur, hker⟩ := finitePresentationPi1 W w
    exact (Pillar4.crossedEquivKerTranspose (h W w) f R hsur hker ψ).symm.finiteDimensional
  have hp : Principal ρ := principalFromRank (fun x y => by
    simp only [ρ, map_mul, toAdd_mul, AddChar.map_add_eq_mul]) hne hz
  refine lowBoth ρ hm hp (fun g => ?_) hne
  rw [show ρ g = ψ (Multiplicative.toAdd (h W w g)) from rfl,
    ← AddChar.map_neg_eq_conj, AddChar.map_neg_eq_inv]

theorem relative : Relative_Stmt := by
  intro W _ _ _ _ θ ho hθ
  obtain ⟨μ, hμ, hg⟩ := ho
  have : SecondCountableTopology (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  have : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 4) W
  have hX : IsTopologicalManifoldWithBoundary 4 W :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  let inc : C(↥(Set.univ : Set W), W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hac := (θ.comap inc).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    hX isOpen_univ hμ (fun x _ => hg x)
  rintro j (rfl | rfl) z hz
  · obtain ⟨φ, hφ, u, hu⟩ := θ.exists_twistedCap_sub_boundary_mem hμ hac
      (show 1 + (2 + 1) = 3 + 1 from rfl) hz
    obtain ⟨v, rfl⟩ := hθ.2.1 φ hφ
    have he := θ.boundary_cap (m := 3) v μ
    rw [pow_zero, one_smul] at he
    refine ⟨-θ.cap (show 0 + 4 = 4 from rfl) v μ - u, ?_⟩
    rw [map_sub, map_neg]
    have hx := sub_mem (θ.cap_mem_within (show 0 + 3 = 3 from rfl) v hμ) hu
    rw [he]
    convert hx using 1
    abel
  · obtain ⟨φ, hφ, u, hu⟩ := θ.exists_twistedCap_sub_boundary_mem hμ hac
      (show 0 + (3 + 1) = 3 + 1 from rfl) hz
    rw [hθ.1 φ hφ, map_zero, LinearMap.zero_apply, zero_sub] at hu
    refine ⟨-u, ?_⟩
    rw [map_neg, sub_neg_eq_add]
    simpa [sub_eq_add_neg, add_comm] using neg_mem hu

/-- The marked boundary loop remains nontrivial after mapping into the filling.
The pullback local system is evaluated on the actual image of every loop. -/
private lemma lensLow {n : ℕ} [NeZero n] {h : Hur} {μ : ZMod n ≃+ H₁ (Lens n)}
    (hh : IsHurewicz h) (hμ : IsLensMarking n h μ) (f : C(Lens n, X))
    {ψ : AddChar (H₁ X) ℂ} {θ : EdgeTwist X ℂ}
    (hm : Monodromy h (f (lensBasePt n)) ψ θ)
    (hn : ψ (induced f (μ 1)) ≠ 1) :
    (θ.val (Hurewicz.pathSimplex ((lensDeckLoop n).map f.continuous)) : ℂ) = ψ (induced f (μ 1)) ∧
      Low (θ.comap f) ∧ Low (θ.comap f).inv := by
  let y := lensBasePt n
  let χ := ψ.compAddMonoidHom (induced f)
  let ρ := fun g : FundamentalGroup (Lens n) y => χ (Multiplicative.toAdd (h (Lens n) y g))
  have hx (p : Path y y) : (θ.val (Hurewicz.pathSimplex (p.map f.continuous)) : ℂ) = ρ (pg p) := by
    rw [hm]
    change ψ (Multiplicative.toAdd (h X (f y) (FundamentalGroup.map f y (pg p)))) = _
    rw [hh.1 f y]
    rfl
  obtain ⟨e, he, he'⟩ := hμ
  have hd : ρ (pg (lensDeckLoop n)) = ψ (induced f (μ 1)) := by
    change ψ (induced f (Multiplicative.toAdd (h (Lens n) (lensBasePt n)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lensDeckLoop n)))))) = _
    rw [he', he]
    rfl
  have hc : χ ≠ 1 := by
    intro h1
    change χ (μ 1) ≠ 1 at hn
    exact hn (by rw [h1]; rfl)
  have hr := ((lensTopology h hh).2 n 1 (Nat.coprime_one_right n)).2.2.2.2 y χ hc
  have hf : Finite (FundamentalGroup (Lens n) y) := Finite.of_injective e e.injective
  have hf' : Finite (H₁ (Lens n)) := Finite.of_injective μ.symm μ.symm.injective
  have hne : ∃ g, ρ g ≠ 1 := ⟨_, hd ▸ hn⟩
  have hp : Principal ρ := principalFromRank (fun x y => by
    simp only [ρ, map_mul, toAdd_mul, AddChar.map_add_eq_mul]) hne hr
  refine ⟨(hx _).trans hd, lowBoth ρ (fun p => hx p) hp (fun g => ?_) hne⟩
  unfold ρ
  rw [← AddChar.map_neg_eq_conj, AddChar.map_neg_eq_inv]

theorem witness : Witness_Stmt := by
  obtain ⟨h, μ, hh, hμ, -, -, HW⟩ := Portfolio07Top.sixteenWitness
  refine ⟨h, μ, hh, hμ, ?_⟩
  intro W _ _ _ _ _ hQ e f w
  have : PathConnectedSpace W := Pillar3.pathConnectedSpace_of_chartedSpace
  obtain ⟨ψ, hψ, hn, he, hz, -⟩ := HW W w hQ e
  obtain ⟨θ, hm⟩ := realize W h w ψ
  obtain ⟨hθ, hi⟩ := comparison W h w ψ θ hh hQ hn hz hm
  have hn' : ψ (induced f (μ 1)) ≠ 1 := by
    change ψ (MarkedMap e μ 1) ≠ 1
    rw [he]
    intro ht
    have h0 : label (8 : ZMod 16) = 0 := by
      ext x
      rw [show x = x.val • (1 : ZMod 16) by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val],
        AddChar.map_nsmul_eq_pow, ht, one_pow]
      rfl
    have h8 : (8 : ZMod 16) = 0 := AddChar.zmodAddEquiv.injective
      (h0.trans (map_zero _).symm)
    exact absurd h8 (by decide)
  obtain ⟨hd, hb, hb'⟩ := lensLow hh hμ f hm hn'
  exact ⟨ψ, θ, hψ, hn, he, hz, hm, hd.trans (he 1), hθ, hi, hb, hb',
    fun ho => relative W θ ho hi⟩

end Frontier.Portfolio07Chains

-- LOCAL ADAPTATION. This proof uses arguments adapted from Quantum topology in Lean
-- for the Rudolph formalization. See ThirdParty/CHANGES.md and ThirdParty/NOTICE.
