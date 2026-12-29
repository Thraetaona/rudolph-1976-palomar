module

public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.BoundaryFundamentalChain
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapTheoryPoint
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RationalCoefficients
public import Canon.Bridge.Proofs.Manifold3.RelativeCapDuality
public import Frontier.Portfolio07Top.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Top

open Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open scoped Manifold
open Canon Finsupp Set Topology Filter
section Geometry

variable {X : Type} [TopologicalSpace X] {B : Set X}

abbrev CnT (X : Type) [TopologicalSpace X] (k : ℕ) := TwistedChains X ℤ k
abbrev D (k : ℕ) := chainBoundary X ℤ k

lemma torsion (hQ : RationallyAcyclic X) {n : ℕ} (z : CnT X (n+1))
    (hz : D n z = 0) :
    ∃ N : ℤ, 0 < N ∧ ∃ w : CnT X (n+2), D (n+1) w = N • z := by
  let a : singularCycles X n := ⟨ofTwistedInt (n+1) z, by
    change singularBoundary X n _ = 0
    rw [singularBoundary_ofTwistedInt, show (EdgeTwist.trivial X ℤ).boundary n z = 0 from hz,
      map_zero]⟩
  obtain ⟨N, hN, hm⟩ := exists_nsmul_eq_zero_of_rationalHomology_eq_zero
    (x := cycleClass X n a) ((hQ n).elim _ _)
  rw [← map_nsmul, cycleClass_eq_zero_iff] at hm
  obtain ⟨w, hw⟩ := hm
  refine ⟨N, by omega, scalarChain ℤ (n+2) w, ?_⟩
  change (EdgeTwist.trivial X ℤ).boundary _ _ = _
  rw [boundary_scalarChain, hw]
  change scalarChain ℤ (n+1) (N • ofTwistedInt (n+1) z) = _
  rw [map_nsmul, scalarChain_ofTwistedInt, natCast_zsmul]

def Dies (B : Set X) : Prop :=
  ∀ z : CnT X 1, z ∈ twistedWithin ℤ B 1 → D 0 z = 0 →
    ∃ w : CnT X 2, D 1 w = z

lemma cyclesDie (hi : induced (subtypeInclusion B) = 0) : Dies B := by
  intro z hm hd
  obtain ⟨a, rfl⟩ := exists_pushTwisted_eq hm
  rw [D, ← chainBoundary_pushTwisted, ← map_zero (pushTwisted ℤ (subtypeInclusion B) 0)] at hd
  have ha := pushTwisted_subtype_injective B hd
  let b : singularCycles B 0 := ⟨ofTwistedInt 1 a, by
    change singularBoundary B 0 _ = 0
    rw [singularBoundary_ofTwistedInt, ha, map_zero]⟩
  have hb : pushChain (subtypeInclusion B) 1 b.1 ∈ singularCycles X 0 := by
    change singularBoundary X 0 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary B 0 b.1 = 0 from b.2, map_zero]
  have hh : singularHomologyMap 1 (subtypeInclusion B) (cycleClass B 0 b) = 0 :=
    DFunLike.congr_fun hi _
  rw [singularHomologyMap_cycleClass _ b hb, cycleClass_eq_zero_iff] at hh
  obtain ⟨w, hw⟩ := hh
  refine ⟨scalarChain ℤ 2 w, ?_⟩
  change (EdgeTwist.trivial X ℤ).boundary 1 _ = _
  rw [boundary_scalarChain, hw]
  change scalarChain ℤ 1 (pushChain (subtypeInclusion B) 1 (ofTwistedInt 1 a)) = _
  rw [scalarChain_pushChain, scalarChain_ofTwistedInt]

lemma boundaryH1Zero
    (h : ∀ z : CnT X 1, z ∈ twistedWithin ℤ B 1 → D 0 z = 0 →
      ∃ w : CnT X 2, w ∈ twistedWithin ℤ B 2 ∧ D 1 w = z) :
    Subsingleton (H₁ B) := by
  suffices hz : ∀ x : singularHomology 1 B, x = 0 from
    ⟨fun x y => (hz x).trans (hz y).symm⟩
  intro x
  obtain ⟨z, rfl⟩ := cycleClass_surjective (n := 0) x
  apply (cycleClass_eq_zero_iff z).mpr
  let f := subtypeInclusion B
  have hmem : pushTwisted ℤ f 1 (scalarChain ℤ 1 z.1) ∈ twistedWithin ℤ B 1 :=
    pushTwisted_mem_within _ (A := univ) (fun y _ => y.2) (by rw [twistedWithin_univ]; trivial)
  have hd : D 0 (pushTwisted ℤ f 1 (scalarChain ℤ 1 z.1)) = 0 := by
    rw [D, ← chainBoundary_pushTwisted, chainBoundary, boundary_scalarChain,
      show singularBoundary B 0 z.1 = 0 from z.2, map_zero, map_zero]
  obtain ⟨w, hw, eq⟩ := h _ hmem hd
  obtain ⟨w', rfl⟩ := exists_pushTwisted_eq hw
  rw [D, ← chainBoundary_pushTwisted] at eq
  have hw' := pushTwisted_subtype_injective B eq
  refine ⟨ofTwistedInt 2 w', ?_⟩
  rw [singularBoundary_ofTwistedInt, hw', ofTwistedInt_scalarChain]

/-- Choose paths from a common point of B. If all integral boundary cycles
die in X, each edge closed up by two such paths bounds an integral 2-chain.
This single choice works for both the orientation and cap-product arguments. -/
lemma triangles [PathConnectedSpace B] (hd : Dies B) :
    ∃ (P : X → CnT X 1) (F : SingularSimplex X 1 → CnT X 2),
      ∀ σ : SingularSimplex X 1, range σ ⊆ B →
      D 1 (F σ) = single σ 1 - (P (σ (simplexVertex 1)) - P (σ (simplexVertex 0))) := by
  classical
  let b : B := Classical.arbitrary B
  let q := fun x : B => (PathConnectedSpace.somePath b x).map
    (continuous_subtype_val (p := (· ∈ B)))
  let P : X → CnT X 1 := fun x =>
    if h : x ∈ B then single (Hurewicz.pathSimplex (q ⟨x,h⟩)) 1 else 0
  have hs (x : X) (hx : x ∈ B) : P x ∈ twistedWithin ℤ B 1 := by
    simp only [P, dite_eq_left hx]
    refine single_mem_supported _ _ ?_
    rintro _ ⟨t, rfl⟩
    exact Subtype.prop _
  have hp (x : X) (hx : x ∈ B) :
      D 0 (P x) = single (ContinuousMap.const _ x) 1 - single (ContinuousMap.const _ b.val) 1 := by
    simp only [P, dite_eq_left hx, D, chainBoundary, trivial_boundary_pathSimplex]
  have h : ∀ σ : SingularSimplex X 1, ∃ w : CnT X 2, range σ ⊆ B →
      D 1 w = single σ 1 - (P (σ (simplexVertex 1)) - P (σ (simplexVertex 0))) := by
    intro σ
    by_cases hσ : range σ ⊆ B
    · have h0 := hσ (mem_range_self (simplexVertex 0))
      have h1 := hσ (mem_range_self (simplexVertex 1))
      obtain ⟨w, hw⟩ := hd _ (sub_mem (single_mem_supported ℤ 1 hσ)
        (sub_mem (hs _ h1) (hs _ h0))) (by
          rw [map_sub, map_sub, hp _ h0, hp _ h1, D, chainBoundary,
            EdgeTwist.boundary_single_ends]
          simp [EdgeTwist.trivial])
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hσ h).elim⟩
  choose F hF using h
  exact ⟨P, F, hF⟩

lemma orientPotential [PathConnectedSpace B] (hd : Dies B)
    (φ : SingularSimplex X 1 → ZMod 2)
    (hφ : (EdgeTwist.trivial X (ZMod 2)).coboundary 1 φ = 0) :
    ∃ h : X → ZMod 2, ∀ σ : SingularSimplex X 1, range σ ⊆ B →
      φ σ = h (σ (simplexVertex 0)) + h (σ (simplexVertex 1)) := by
  obtain ⟨P, F, hF⟩ := triangles hd
  let L := linearCombination (ZMod 2) φ
  let r := Int.castRingHom (ZMod 2)
  refine ⟨fun x => L (mapCoeffs r 1 (P x)), fun σ hσ => ?_⟩
  have hx := congrArg (fun c => L (mapCoeffs r 1 c)) (hF σ hσ)
  simp only [D, r, mapCoeffs_chainBoundary, L, chainBoundary,
    EdgeTwist.linearCombination_boundary, hφ, map_sub, mapCoeffs_single, map_one,
    linearCombination_single, one_smul] at hx
  have hy : (0 : ZMod 2) = φ σ -
      (L (mapCoeffs r 1 (P (σ (simplexVertex 1)))) -
        L (mapCoeffs r 1 (P (σ (simplexVertex 0))))) := by simpa [L, r] using hx
  rw [sub_eq_zero.mp hy.symm, sub_eq_add_neg, CharTwo.neg_eq, add_comm]

lemma periodZero (hQ : RationallyAcyclic X) (η : SingularSimplex X 2 → ℤ)
    (hη : (EdgeTwist.trivial X ℤ).coboundary 2 η = 0)
    (z : CnT X 2) (hz : D 1 z = 0) : linearCombination ℤ η z = 0 := by
  obtain ⟨N, hN, w, hw⟩ := torsion hQ z hz
  have he := congrArg (linearCombination ℤ η) hw
  rw [D, chainBoundary, EdgeTwist.linearCombination_boundary, hη, map_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp (by simpa using he.symm : N * linearCombination ℤ η z = 0)).resolve_left
    hN.ne'

lemma restrictionExact [PathConnectedSpace B] (hd : Dies B) (hQ : RationallyAcyclic X)
    (η : SingularSimplex X 2 → ℤ) (hη : (EdgeTwist.trivial X ℤ).coboundary 2 η = 0) :
    ∃ v : SingularSimplex X 1 → ℤ, ∀ σ : SingularSimplex X 2, range σ ⊆ B →
      η σ = (EdgeTwist.trivial X ℤ).coboundary 1 v σ := by
  obtain ⟨P, F, hF⟩ := triangles hd
  refine ⟨fun e => linearCombination ℤ η (F e), fun σ hσ => ?_⟩
  let z : CnT X 2 := single σ 1 - (F (σ.face 0) - F (σ.face 1) + F (σ.face 2))
  have hf (i : Fin 3) : range (σ.face i) ⊆ B :=
    (range_comp_subset_range _ σ).trans hσ
  have hv : ∀ (i : Fin 3) (j : Fin 2),
      σ.face i (simplexVertex j) = σ (simplexVertex (i.succAbove j)) := fun i j => by
    simp [SingularSimplex.face, simplexVertex]
  have hz : D 1 z = 0 := by
    simp only [z, map_add, map_sub, hF _ (hf _), hv]
    simp [D, chainBoundary, EdgeTwist.boundary, trivial_height, Fin.sum_univ_three, Fin.succAbove]
    abel
  have hp := periodZero hQ η hη z hz
  rw [EdgeTwist.trivial_coboundary_one]
  simpa only [z, map_sub, map_add, linearCombination_single, one_smul, sub_eq_zero] using hp

/-- Paths between nearby points of a manifold subset, with control of
their ambient support. -/
lemma shortPaths (hB : HasConvexNhds B) (x : X) (hx : x ∈ B)
    (U : Set X) (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ ∀ y ∈ V, y ∈ B → ∃ σ : SingularSimplex X 1,
      range σ ⊆ V ∧ range σ ⊆ B ∧ σ (simplexVertex 0) = x ∧ σ (simplexVertex 1) = y := by
  obtain ⟨A, hAU, hA, hxA, hc⟩ := hB (⟨x,hx⟩ : B) (Subtype.val ⁻¹' U)
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  obtain ⟨V, hv, hV⟩ := isOpen_induced_iff.mp hA
  have hh : x ∈ V := show (⟨x,hx⟩ : B) ∈ (Subtype.val ⁻¹' V : Set B) from hV.symm ▸ hxA
  have := hc.contractibleSpace ⟨_, hxA⟩
  refine ⟨V ∩ U, inter_mem (hv.mem_nhds hh) hU, inter_subset_right, fun y hy hyB => ?_⟩
  have hyA : (⟨y,hyB⟩ : B) ∈ A := by rw [← hV]; exact hy.1
  let p := (PathConnectedSpace.somePath (⟨_,hxA⟩ : A) ⟨_,hyA⟩).map
    (continuous_subtype_val.comp continuous_subtype_val : Continuous fun a : A => a.val.val)
  refine ⟨pathSimplex p.toContinuousMap, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (show ∀ a : A, a.val.val ∈ V ∩ U from fun a =>
      ⟨show a.val ∈ Subtype.val ⁻¹' V by rw [hV]; exact a.prop, hAU a.prop⟩) _
  · rintro _ ⟨t, rfl⟩
    exact Subtype.prop _
  · simp [pathSimplex, simplexVertex]
  · simp [pathSimplex, simplexVertex]

/-- Localize the orientation-cocycle construction of Canon's
FundamentalChain to the boundary. Only the restriction of that cocycle
must have a potential. No vanishing of H¹(X; ℤ/2) is required. -/
lemma boundaryOrientation [T2Space X] [CompactSpace X]
    (hX : IsTopologicalManifoldWithBoundary 4 X) [PathConnectedSpace (manifoldBoundary 4 X)]
    (hdie : Dies (manifoldBoundary 4 X)) :
    ∃ μ : CnT X 4, IsRelCycle (manifoldBoundary 4 X) (manifoldBoundary 4 X) μ ∧
      ∀ x ∈ manifoldBoundary 4 X, IsLocalGenerator (manifoldBoundary 4 X) x μ := by
  classical
  set B := manifoldBoundary 4 X
  have hex : ∀ x : X, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ g : TwistedChains X ℤ 4,
      IsRelCycle B N g ∧ ∀ y ∈ N, IsLocalGenerator B y g := fun x ↦ by
    obtain ⟨N, hN, g, hg, hgen⟩ := hX.exists_nhds_isLocalGenerator x
    obtain ⟨U, hUN, hU, hxU⟩ := mem_nhds_iff.1 hN
    exact ⟨U, hU, hxU, g, hg.mono hUN, fun y hy ↦ hgen y (hUN hy)⟩
  choose N hNo hxN g hg hgen using hex
  let γ : X → TwistedChains X ℤ 4 := fun y ↦ g y
  have hγ : ∀ y, IsLocalGenerator B y (γ y) := fun y ↦ hgen y y (hxN y)
  have hu' : ∀ x y, ∃ u : ℤ, y ∈ N x → u * u = 1 ∧ IsRelNull B {y} (g x - u • γ y) :=
      fun x y ↦ by
    by_cases hy : y ∈ N x
    · exact ((hgen x y hy).exists_sign (hγ y)).imp fun u hu _ ↦ hu
    · exact ⟨0, fun h ↦ absurd h hy⟩
  choose u hu using hu'
  have hloc : ∀ x x' y, y ∈ N x → y ∈ N x' →
      ∀ᶠ z in 𝓝 y, u x z * u x' z = u x y * u x' y := fun x x' y hy hy' ↦ by
    obtain ⟨a, -, hga⟩ := (hgen x y hy).exists_sign (hgen x' y hy')
    obtain ⟨W, hW, hyW, hgW⟩ := hga.exists_isOpen
    have key : ∀ z, z ∈ N x → z ∈ N x' → z ∈ W → u x z * u x' z = a := fun z hz hz' hzW ↦ by
      obtain ⟨-, h⟩ := hu x z hz
      obtain ⟨hs', h'⟩ := hu x' z hz'
      have h2 : IsRelNull B {z} (g x - (a * u x' z) • γ z) := by
        have := (hgW.mono (singleton_subset_iff.2 hzW)).add (h'.smul a)
        rwa [smul_sub, smul_smul, sub_add_sub_cancel] at this
      rw [(hγ z).eq_of_isRelNull_sub h h2, mul_assoc, hs', mul_one]
    filter_upwards [(hNo x).mem_nhds hy, (hNo x').mem_nhds hy',
      hW.mem_nhds (singleton_subset_iff.1 hyW)] with z hz hz' hzW
    rw [key z hz hz' hzW, key y hy hy' (singleton_subset_iff.1 hyW)]
  let c : SingularSimplex X 1 → ZMod 2 := fun σ ↦
    if h : ∃ x, range σ ⊆ N x then
      orientationBit (u h.choose (σ (simplexVertex 0))) +
        orientationBit (u h.choose (σ (simplexVertex 1)))
    else 0
  have hc : ∀ (σ : SingularSimplex X 1) x, range σ ⊆ N x →
      c σ = orientationBit (u x (σ (simplexVertex 0))) +
        orientationBit (u x (σ (simplexVertex 1))) := by
    intro σ x hσ
    have h : ∃ x, range σ ⊆ N x := ⟨x, hσ⟩
    have hσ' := h.choose_spec
    simp only [c, dite_eq_left h]
    have hconst : IsLocallyConstant fun t ↦ u h.choose (σ t) * u x (σ t) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t ↦
        σ.continuous.continuousAt.eventually (hloc _ _ _ (hσ' ⟨t, rfl⟩) (hσ ⟨t, rfl⟩))
    exact orientationBit_add_orientationBit (hu _ _ (hσ' ⟨_, rfl⟩)).1 (hu _ _ (hσ' ⟨_, rfl⟩)).1
      (hu _ _ (hσ ⟨_, rfl⟩)).1 (hu _ _ (hσ ⟨_, rfl⟩)).1
      (hconst.apply_eq_of_preconnectedSpace _ _)
  have hd : (EdgeTwist.trivial X (ZMod 2)).coboundary 1 c ∈
      locallyZero (ZMod 2) (ContinuousMap.id X) univ 2 := by
    refine fun x _ ↦ ⟨N x, (hNo x).mem_nhds (hxN x), fun τ hτ ↦ ?_⟩
    rw [ContinuousMap.id_comp] at hτ
    have hface : ∀ i : Fin 3, range (τ.face i) ⊆ N x := fun i ↦
      (range_comp_subset_range _ τ).trans hτ
    have hv : ∀ (i : Fin 3) (j : Fin 2),
        τ.face i (simplexVertex j) = τ (simplexVertex (i.succAbove j)) := fun i j ↦ by
      simp [SingularSimplex.face, simplexVertex]
    simp [EdgeTwist.coboundary_apply, trivial_height, Fin.sum_univ_three, hc _ x (hface _), hv,
      CharTwo.neg_eq, Fin.succAbove]
    ring_nf
    simp [CharTwo.two_eq_zero]
  obtain ⟨φ, hφ, hcφ⟩ := (EdgeTwist.trivial X (ZMod 2)).exists_cocycle_sub_mem_locallyZero
    (K := univ) (fun _ ↦ trivial) hd
  obtain ⟨h, hδ⟩ := orientPotential hdie φ hφ
  let v : X → ℤ := fun y ↦ if h y = 0 then 1 else -1
  have hv : ∀ y, v y * v y = 1 ∧ orientationBit (v y) = h y := fun y ↦ by
    simp only [v]
    generalize h y = t
    rcases (show t = 0 ∨ t = 1 by revert t; decide) with rfl | rfl <;> simp [orientationBit]

  have hB : HasConvexNhds B :=
    (IsTopologicalManifoldWithBoundary.isTopologicalManifoldWithBoundary_boundary
      (m := 1) hX).hasConvexNhds
  have hlocal : ∀ x ∈ B, ∃ V ∈ 𝓝 x, ∃ c, IsRelCycle B V c ∧
      ∀ y ∈ V, y ∈ B → IsRelNull B {y} (c - v y • γ y) := by
    intro x hx
    obtain ⟨U, hU, hUc⟩ := hcφ x trivial
    obtain ⟨V, hV, hVU, paths⟩ := shortPaths hB x hx (U ∩ N x)
      (inter_mem hU ((hNo x).mem_nhds (hxN x)))
    refine ⟨V, hV, (u x x * v x) • g x, ?_, fun y hy hyB ↦ ?_⟩
    · rw [IsRelCycle, map_smul]
      exact Submodule.smul_mem _ _ ((hg x).mono (hVU.trans inter_subset_right))
    obtain ⟨σ, hσV, hσB, hσ0, hσ1⟩ := paths y hy hyB
    have e : orientationBit (u x x) + orientationBit (u x y) =
        orientationBit (v x) + orientationBit (v y) := by
      have := hUc σ (by rw [ContinuousMap.id_comp]; exact hσV.trans (hVU.trans inter_subset_left))
      rw [Pi.sub_apply, sub_eq_zero, hc σ x (hσV.trans (hVU.trans inter_subset_right)), hδ σ hσB, hσ0,
        hσ1, ← (hv x).2, ← (hv y).2] at this
      exact this
    obtain ⟨hsx, -⟩ := hu x x (hxN x)
    obtain ⟨hsy, hy'⟩ := hu x y (hVU hy).2
    have hprod : u x x * v x * u x y = v y := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hsx with h₁ | h₁ <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hsy with h₂ | h₂ <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one (hv x).1 with h₃ | h₃ <;>
        rcases Int.eq_one_or_neg_one_of_mul_eq_one (hv y).1 with h₄ | h₄ <;>
        simp [h₁, h₂, h₃, h₄, orientationBit] at e ⊢
    have := hy'.smul (u x x * v x)
    rwa [smul_sub, smul_smul, hprod] at this

  have hc : IsCompact B := isClosed_manifoldBoundary.isCompact
  obtain ⟨μ, hμ, hμs⟩ := exists_isRelCycle_of_local hc (fun y ↦ v y • γ y) hlocal
    (fun _ hL _ ↦ hX.isRelAcyclicAbove_compact hL le_rfl)
  exact ⟨μ, hμ, fun x hx ↦ ((hγ x).smul_sign (hv x).1).of_isRelNull_sub
    (by simpa using (hμs x hx).smul (-1))⟩

/-- Absolute local homology vanishes at points of the boundary. This is
where the actual half-space charts enter the orientability argument. -/
lemma wall [T2Space X] (hX : IsTopologicalManifoldWithBoundary 4 X)
    {x : X} (hx : x ∈ manifoldBoundary 4 X) {w : CnT X 4}
    (hw : D 3 w ∈ twistedWithin ℤ {x}ᶜ 3) :
    IsRelNull (manifoldBoundary 4 X) {x} w := by
  obtain ⟨e, he, he0⟩ := hX.mem_manifoldBoundary_iff.mp hx
  let f : C(e.source, EuclideanHalfSpace 4) :=
    ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
  have hf : IsOpenEmbedding f :=
    e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  have hl : IsRelAcyclicAbove ℤ ∅ {e x} 3 := by
    intro c hc
    rw [IsRelCycle, awayChains_empty_left] at hc
    obtain ⟨v, -, hv⟩ := (isRelAcyclic_compl_of_eq_zero (m := 2) (R := ℤ) he0).succ
      3 c (by rw [twistedWithin_univ]; trivial) hc
    exact ⟨v, by rw [awayChains_empty_left]; exact hv⟩
  have hh : IsRelAcyclicAbove ℤ ∅ {x} 3 :=
    IsRelAcyclicAbove.of_isOpenEmbedding (subtypeInclusion e.source)
      e.open_source.isOpenEmbedding_subtypeVal f hf (B' := ∅) rfl (p := ⟨x,he⟩) hl
  obtain ⟨u, hu⟩ := hh w (by rw [IsRelCycle, awayChains_empty_left]; exact hw)
  rw [awayChains_empty_left] at hu
  exact ⟨u, Submodule.mem_sup_left hu⟩

/-- A global relative cycle which is a nonzero multiple of a local
generator at one point determines a coherent integral orientation. -/
lemma normalize {m : ℕ} [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary (m+2) X) (z : CnT X (m+2))
    (hz : IsRelCycle (manifoldBoundary (m+2) X) univ z) (N : ℤ) (hN : N ≠ 0)
    (b : X) (g₀ : CnT X (m+2)) (hg₀ : IsLocalGenerator (manifoldBoundary (m+2) X) b g₀)
    (hb : IsRelNull (manifoldBoundary (m+2) X) {b} (z - N • g₀)) :
    ∃ μ : CnT X (m+2), D (m+1) μ ∈ twistedWithin ℤ (manifoldBoundary (m+2) X) (m+1) ∧
      ∀ x, IsLocalGenerator (manifoldBoundary (m+2) X) x μ := by
  let A := manifoldBoundary (m+2) X
  let P := fun y : X => ∃ g : CnT X (m+2), IsLocalGenerator A y g ∧ IsRelNull A {y} (z - N • g)
  have transport (x y : X) (g : CnT X (m+2)) (a : ℤ) (hg : IsLocalGenerator A x g)
      (hg' : IsLocalGenerator A y g) (hx : IsRelNull A {x} (z - a • g))
      (hy : IsRelNull A {y} (z - a • g)) (h : P x) : P y := by
    obtain ⟨k, hk, hzk⟩ := h
    obtain ⟨u, hu, hku⟩ := hk.exists_sign hg
    have hu' : a = N * u := by
      apply hg.eq_of_isRelNull_sub hx
      have hh := hzk.add (hku.smul N)
      rwa [smul_sub, smul_smul, sub_add_sub_cancel] at hh
    exact ⟨u • g, hg'.smul_sign hu, by rw [smul_smul, ← hu']; exact hy⟩
  have hconst : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨V, hV, g, -, hg⟩ := hX.exists_nhds_isLocalGenerator x
    have hx := hg x (mem_of_mem_nhds hV)
    obtain ⟨a, ha⟩ := hx.exists_smul z (hz.mono (subset_univ _))
    obtain ⟨U, hU, hxU, hu⟩ := ha.exists_isOpen
    filter_upwards [hV, hU.mem_nhds (singleton_subset_iff.mp hxU)] with y hy hyU
    have hy' := hu.mono (singleton_subset_iff.mpr hyU)
    exact propext ⟨transport y x g a (hg y hy) hx hy' ha, transport x y g a hx (hg y hy) ha hy'⟩
  have all : ∀ y, P y := fun y => (hconst.apply_eq_of_preconnectedSpace b y) ▸
    (show P b from ⟨g₀, hg₀, hb⟩)
  unfold P at all
  choose γ hγ hγ' using all
  have loc : ∀ x ∈ (univ : Set X), ∃ V ∈ 𝓝 x, ∃ c, IsRelCycle A V c ∧
      ∀ y ∈ V, y ∈ (univ : Set X) → IsRelNull A {y} (c - γ y) := by
    intro x _
    obtain ⟨U, hU, hxU, hu⟩ := (hγ' x).exists_isOpen
    obtain ⟨V, hV, hxV, hv⟩ := (hγ x).isRelCycle.exists_isOpen
    refine ⟨U ∩ V, inter_mem (hU.mem_nhds (singleton_subset_iff.mp hxU))
      (hV.mem_nhds (singleton_subset_iff.mp hxV)), γ x, hv.mono inter_subset_right, ?_⟩
    intro y hy _
    have hy' := hu.mono (singleton_subset_iff.mpr hy.1)
    obtain ⟨a, ha⟩ := (hγ y).exists_smul _ (hv.mono (singleton_subset_iff.mpr hy.2))
    have he : N = N * a := by
      apply (hγ y).eq_of_isRelNull_sub (hγ' y)
      have hh := hy'.add (ha.smul N)
      rwa [smul_sub, smul_smul, sub_add_sub_cancel] at hh
    have ha1 : a = 1 := mul_left_cancel₀ hN (by rw [mul_one, ← he])
    rwa [ha1, one_smul] at ha
  obtain ⟨μ, hμ, hmg⟩ := exists_isRelCycle_of_local isCompact_univ γ loc
    (fun _ hL _ => hX.isRelAcyclicAbove_compact hL le_rfl)
  exact ⟨μ, isRelCycle_univ_iff.mp hμ, fun x => (hγ x).of_isRelNull_sub
    (by simpa using (hmg x trivial).smul (-1))⟩

lemma orientation [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 4 X) [PathConnectedSpace (manifoldBoundary 4 X)]
    (hd : Dies (manifoldBoundary 4 X)) (hQ : RationallyAcyclic X) :
    ∃ μ : CnT X 4, D 3 μ ∈ twistedWithin ℤ (manifoldBoundary 4 X) 3 ∧
      ∀ x, IsLocalGenerator (manifoldBoundary 4 X) x μ := by
  obtain ⟨g, hg, hg'⟩ := boundaryOrientation hX hd
  let A := manifoldBoundary 4 X
  obtain ⟨x, hx⟩ : A.Nonempty := Set.nonempty_coe_sort.mp inferInstance
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hg
  change a + b = D 3 g at he
  have hab : D 2 a + D 2 b = 0 := by
    rw [← map_add, he, D, D, chainBoundary, chainBoundary, EdgeTwist.boundary_boundary]
  have hda : D 2 a = 0 := by
    have h1 : D 2 a ∈ twistedWithin ℤ Aᶜ 2 :=
      (EdgeTwist.trivial X ℤ).boundary_mem_within ha
    have h2 : D 2 a ∈ twistedWithin ℤ A 2 := by
      rw [eq_neg_of_add_eq_zero_left hab]
      exact neg_mem ((EdgeTwist.trivial X ℤ).boundary_mem_within hb)
    have h : D 2 a ∈ twistedWithin ℤ (Aᶜ ∩ A) 2 := by rw [twistedWithin_inter]; exact ⟨h1,h2⟩
    simpa [twistedWithin_empty] using h
  obtain ⟨N, hN, w, hw⟩ := torsion hQ a hda
  refine normalize (m := 2) hX (N • g - w) ?_ N hN.ne' x g (hg' x hx) ?_
  · apply isRelCycle_univ_iff.mpr
    change D 3 _ ∈ _
    rw [map_sub, map_smul, hw, ← he, smul_add, add_sub_cancel_left]
    exact Submodule.smul_mem _ _ hb
  · have hw' := wall hX hx (w := w) (by
      rw [hw]
      exact Submodule.smul_mem _ _ (twistedWithin_mono
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hx)) ha))
    simpa using hw'.smul (-1)

/-- Under the hypothesis that the boundary map vanishes, capping
with the orientation just constructed makes every boundary 1-cycle
bound in the boundary itself. -/
lemma boundaryTrivial [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 4 X) [PathConnectedSpace (manifoldBoundary 4 X)]
    (hQ : RationallyAcyclic X) (hd : Dies (manifoldBoundary 4 X)) :
    Subsingleton (H₁ (manifoldBoundary 4 X)) := by
  obtain ⟨μ, hμ, hgen⟩ := orientation hX hd hQ
  let A := manifoldBoundary 4 X
  let θ := EdgeTwist.trivial X ℤ
  have hac := (EdgeTwist.trivial (↥(univ : Set X)) ℤ).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    hX isOpen_univ hμ (fun x _ => hgen x)
  apply boundaryH1Zero
  intro z hmem hz
  obtain ⟨t, ht⟩ := hd z hmem hz
  have htA : D 1 t ∈ twistedWithin ℤ A 1 := ht.symm ▸ hmem
  obtain ⟨η, hη, w, hw⟩ := EdgeTwist.exists_relCap_sub_eq_boundary hμ hac
    (show 2 + (1 + 1) = 3 + 1 from rfl) htA
  obtain ⟨v, hv⟩ := restrictionExact hd hQ η hη
  have h0 := θ.cap_eq_zero (show 2 + 1 = 3 from rfl)
    (φ := η - θ.coboundary 1 v) (fun σ h => sub_eq_zero.mpr (hv σ h)) hμ
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
  have h₁ : D 1 (θ.cap (show 2 + 2 = 4 from rfl) η μ) =
      θ.cap (show 2 + 1 = 3 from rfl) η (D 3 μ) := by
    have hh := θ.boundary_cap (m := 1) η μ
    simp only [θ, EdgeTwist.trivial_inv, hη, map_zero, LinearMap.zero_apply, sub_zero,
      even_two.neg_one_pow, one_smul] at hh
    exact hh
  have h₂ : D 1 (θ.cap (show 1 + 2 = 3 from rfl) v (D 3 μ)) =
      θ.cap (show 2 + 1 = 3 from rfl) η (D 3 μ) := by
    rw [h0]
    have hh := θ.boundary_cap (m := 1) v (D 3 μ)
    simp only [D, chainBoundary, θ, EdgeTwist.trivial_inv, EdgeTwist.boundary_boundary,
      map_zero, zero_sub, pow_one, neg_one_smul, neg_neg] at hh
    exact hh
  refine ⟨θ.cap (show 1 + 2 = 3 from rfl) v (D 3 μ) -
    (θ.cap (show 2 + 2 = 4 from rfl) η μ - t - D 2 w),
    sub_mem (θ.cap_mem_within _ _ hμ) hw, ?_⟩
  rw [map_sub, map_sub, map_sub, h₂, h₁, ht, D, D, chainBoundary, chainBoundary,
    EdgeTwist.boundary_boundary]
  abel

end Geometry

theorem boundaryImage : BoundaryImage_Stmt := by
  intro W _ _ _ _ _ hconn hQ hi
  have : SecondCountableTopology (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  have : SecondCountableTopology W := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 4) W
  have hX : IsTopologicalManifoldWithBoundary 4 W :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  change PathConnectedSpace ↥((𝓡∂ 4).boundary W) at hconn
  change induced (subtypeInclusion ((𝓡∂ 4).boundary W)) = 0 at hi
  change Subsingleton (H₁ ↥((𝓡∂ 4).boundary W))
  rw [← manifoldBoundary_eq_boundary] at hconn hi ⊢
  exact boundaryTrivial hX hQ (cyclesDie hi)

lemma indComp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (g : C(Y,Z)) (f : C(X,Y)) (x : H₁ X) :
    induced (g.comp f) x = induced g (induced f x) :=
  singularHomologyMap_comp g f x

lemma indId {X : Type} [TopologicalSpace X] (x : H₁ X) :
    induced (ContinuousMap.id X) x = x := singularHomologyMap_id x

theorem lensGenerator : LensGenerator_Stmt := by
  intro n _ hn μ W _ _ _ _ _ hQ e hi
  have hconn : PathConnectedSpace (Boundary W) := e.surjective.pathConnectedSpace e.continuous
  let f : C(Lens n, Boundary W) := ⟨e, e.continuous⟩
  let g : C(Boundary W, Lens n) := ⟨e.symm, e.symm.continuous⟩
  let j := subtypeInclusion ((𝓡∂ 4).boundary W)
  have hfg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun y => e.apply_symm_apply y
  have hgf : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun y => e.symm_apply_apply y
  have hij : induced j = 0 := by
    ext y
    obtain ⟨a, ha⟩ := μ.surjective (induced g y)
    have hx : MarkedMap e μ a = 0 := by
      nth_rw 1 [← ZMod.natCast_zmod_val a]
      rw [← mul_one (a.val : ZMod n), ← nsmul_eq_mul, map_nsmul, hi, smul_zero]
    change induced (j.comp f) (μ a) = 0 at hx
    rw [indComp, ha] at hx
    change induced j (induced f (induced g y)) = 0 at hx
    rw [← indComp f g y, hfg, indId] at hx
    exact hx
  have hs := boundaryImage W hQ hij
  have heq : induced f (μ 1) = induced f (μ 0) := hs.elim _ _
  have hh := congrArg (induced g) heq
  rw [← indComp, ← indComp, hgf,
    indId, indId] at hh
  have h10 := congrArg ZMod.val (μ.injective hh)
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn, ZMod.val_zero] at h10
  contradiction

/- Character calculations. The single-edge argument below uses the Fox comparison
from Neon 07 and the relative selection theorem of Review 07. -/
lemma central (n p : ℕ) (hn : 0 < n) (hp : p.Prime) (h : p ∣ n) :
    let a := n / p * (p / 2)
    0 < a ∧ a < n ∧ (|defect n 1 a| = 1 → n = 4) := by
  have hp2 := hp.two_le
  have hm := Nat.mul_div_cancel' h
  have ha : n ≤ 3 * (n / p * (p / 2)) := by
    calc
      n = p * (n / p) := hm.symm
      _ ≤ 3 * (p / 2) * (n / p) :=
        Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hb : 2 * (n / p * (p / 2)) ≤ n := by
    calc
      _ = 2 * (p / 2) * (n / p) := by ring
      _ ≤ p * (n / p) := Nat.mul_le_mul_right _ (by omega)
      _ = n := hm
  let a := n / p * (p / 2)
  have h1 : 0 < a := by unfold a; omega
  have h2 : a < n := by unfold a; omega
  refine ⟨h1, h2, ?_⟩
  change |defect n 1 a| = 1 → n = 4
  rw [defectFormula n a h1 h2, abs_eq (by norm_num : (0 : ℚ) ≤ 1)]
  have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
  have h1' : 0 < (a : ℚ) := by exact_mod_cast h1
  have h2' : (a : ℚ) < n := by exact_mod_cast h2
  have ha' : (n : ℚ) ≤ 3 * a := by exact_mod_cast ha
  have hb' : 2 * (a : ℚ) ≤ n := by exact_mod_cast hb
  rintro (he | he) <;> field_simp at he
  · have hl : (4 : ℚ) ≤ n := by
      by_contra! hc
      nlinarith [sq_nonneg ((n : ℚ) - 2*a), mul_lt_mul_of_pos_left hc hn']
    have hu : (n : ℚ) < 5 := by
      by_contra! hc
      nlinarith [mul_nonneg (sub_nonneg.mpr ha')
        (show 0 ≤ 2*(n : ℚ) - 3*a by linarith), mul_le_mul_of_nonneg_left hc hn'.le]
    have : 4 ≤ n := by exact_mod_cast hl
    have : n < 5 := by exact_mod_cast hu
    omega
  · nlinarith [mul_pos h1' (sub_pos.mpr h2')]

theorem centralCharacter : CentralCharacter_Stmt := by
  intro G _ _ n _ i _ p hp hd
  have hn : p ∣ n := hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]))
  let a := n / p * (p / 2)
  obtain ⟨ha, ha', hbound⟩ := central n p (NeZero.pos n) hp hn
  change 0 < a at ha
  change a < n at ha'
  have hv : (a : ZMod n).val = a := ZMod.val_natCast_of_lt ha'
  have hnon : (a : ZMod n) ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hv; omega
  have hpzero : p • label (a : ZMod n) = 0 := by
    unfold label
    rw [← map_nsmul, nsmul_eq_mul, ← Nat.cast_mul]
    have he : p * a = n * (p / 2) := by
      unfold a
      rw [← mul_assoc, Nat.mul_div_cancel' hn]
    rw [he, Nat.cast_mul, ZMod.natCast_self, zero_mul, map_zero]
  refine ⟨hnon, ⟨1, fun x => ?_⟩, ?_, fun he => hbound (by simpa only [ZMod.val_natCast_of_lt ha'] using (show |defect n 1 (a : ZMod n).val| = 1 from he))⟩
  · rw [pow_one, ← AddChar.nsmul_apply, hpzero]
    rfl
  · intro x hx
    have hdv : p ∣ x.val := hd.trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
      rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val, hx]))
    obtain ⟨k, hk⟩ := hdv
    have hxx : x = (p * k) • (1 : ZMod n) := by
      rw [← hk, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [hxx, AddChar.map_nsmul_eq_pow, ← AddChar.nsmul_apply, mul_comm p k, mul_smul, hpzero, smul_zero]
    rfl

lemma nontrivialLabel {n : ℕ} [NeZero n] {a : ZMod n} (ha : a ≠ 0) :
    label a 1 ≠ 1 := by
  intro he
  have h : label a = 0 := by
    ext x
    rw [show x = x.val • (1 : ZMod n) by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val],
      AddChar.map_nsmul_eq_pow, he, one_pow]
    rfl
  exact ha (AddChar.zmodAddEquiv.injective (h.trans (map_zero _).symm))

lemma evalEdge {G : Type} [AddCommGroup G] (χ : AddChar G ℂ) (x : G) :
    evalAt χ (AddMonoidAlgebra.single x 1 - 1) = χ x - 1 := by
  rw [map_sub, map_one, evalAt, AddMonoidAlgebra.liftNCRingHom_single, map_one, one_mul]
  rfl

/-- For a single source edge, its coefficient in the evaluated boundary
map is nonzero. This is the chain argument of Review 07, specialized to
an arbitrary nontrivial label on the image. -/
theorem singleEdge {G : Type} [AddCommGroup G] {n : ℕ} [NeZero n] {i : ZMod n →+ G}
    (C : Cells i) (hedge : OneEdge C) (a : ZMod n) (ha : a ≠ 0)
    (ψ : AddChar G ℂ) (hψ : ∀ x, ψ (i x) = label a x) : C.incoming ψ = 0 := by
  obtain ⟨j, hj, hj'⟩ := hedge
  let E := C.E.map (evalAt ψ)
  have h₀ : E 0 j ≠ 0 := by
    unfold E
    rw [Matrix.map_apply, C.e, evalEdge, hj, hψ, sub_ne_zero]
    exact nontrivialLabel ha
  have hker : LinearMap.ker E.toLin' = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he := congrFun (show E.mulVec x = 0 from hx) 0
    change (∑ k, E 0 k * x k) = 0 at he
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hk =>
      False.elim (hk (hj' k)))] at he
    have hz := (mul_eq_zero.mp he).resolve_left h₀
    exact (show x = 0 from funext (fun k => (congrArg x (hj' k)).trans hz))
  unfold Cells.incoming beta
  exact Nat.eq_zero_of_le_zero (Submodule.finrank_quotient_le _ |>.trans
    (Submodule.finrank_eq_zero.mpr hker).le)

theorem selectedExtension : SelectedExtension_Stmt := by
  intro n _ hn h μ hh hμ W _ _ _ _ _ w hQ e p hp hd
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (H₁ W) := finiteH1Resolved W hQ
  let i := MarkedMap e μ
  let a : ZMod n := ↑((n / p) * (p / 2))
  have hi : i 1 ≠ 0 := lensGenerator n hn μ W hQ e
  obtain ⟨ha, hpa, hk, hr⟩ := centralCharacter n i hi p hp hd
  obtain ⟨C, hC, hβ⟩ := cellularInputResolved n h μ hh hμ W w e
  obtain ⟨ψ, hψ, he, -, hb⟩ := relative p i C (label a) hpa hk
  have hψ' : ψ ≠ 1 := by
    intro ht
    apply nontrivialLabel ha
    rw [← he, ht]
    rfl
  rw [singleEdge C hC a ha ψ he, hβ ψ hψ'] at hb
  exact ⟨ha, hr, ψ, hψ, hψ', he, Nat.eq_zero_of_le_zero hb⟩

lemma order_ne {G : Type} [AddCommGroup G] {n : ℕ}
    {i : ZMod n →+ G} (hi : i 1 ≠ 0) : addOrderOf (i 1) ≠ 1 :=
  mt AddMonoid.addOrderOf_eq_one_iff.mp hi

theorem sixteenWitness : SixteenWitness_Stmt := by
  obtain ⟨h, hh⟩ := hurewiczExists
  obtain ⟨μ, hμ⟩ := (lensTopology h hh).1 16
  refine ⟨h, μ, hh, hμ, sixteen.1, sixteen.2.1, ?_⟩
  intro W _ _ _ _ _ w hQ e
  let i := MarkedMap e μ
  have hi : i 1 ≠ 0 := lensGenerator 16 (by decide) μ W hQ e
  have hd : addOrderOf (i 1) ∣ 2 ^ 4 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
    rw [← map_nsmul, show (2 ^ 4 : ℕ) • (1 : ZMod 16) = 0 by decide, map_zero])
  have h2 : 2 ∣ addOrderOf (i 1) := by
    obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    cases k with
    | zero => exact (order_ne hi hk).elim
    | succ k => rw [hk, pow_succ]; exact dvd_mul_left _ _
  obtain ⟨-, -, ψ, hψ, hn, he, hz⟩ :=
    selectedExtension 16 (by decide) h μ hh hμ W w hQ e 2 Nat.prime_two h2
  refine ⟨ψ, hψ, hn, he, hz, fun hs => ?_⟩
  have := (rankBound hs hz.le).2 rfl rfl
  norm_num [sixteen.2.1] at this

theorem signatureOnly : SignatureOnly_Stmt := by
  intro n _
  obtain ⟨h, hh⟩ := hurewiczExists
  obtain ⟨μ, hμ⟩ := (lensTopology h hh).1 n
  refine ⟨h, μ, hh, hμ, ?_⟩
  rintro hs ⟨W, t, c, ht, hk, hc, hQ, ⟨e⟩⟩
  by_cases hn : n = 1
  · exact Or.inl hn
  have hn' : 1 < n := by have := NeZero.pos n; omega
  have hi := lensGenerator n hn' μ W hQ e
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (order_ne hi)
  obtain ⟨w⟩ := (inferInstance : Nonempty W)
  obtain ⟨ha, hr, ψ, -, -, he, hz⟩ := selectedExtension n hn' h μ hh hμ W w hQ e p hp hd
  exact Or.inr (hr ((rankBound (hs W w hQ e _ ha ψ he) hz.le).2 rfl rfl))

end Frontier.Portfolio07Top

-- LOCAL ADAPTATION. This proof uses arguments adapted from Quantum topology in Lean
-- for the Rudolph formalization. See ThirdParty/CHANGES.md and ThirdParty/NOTICE.
