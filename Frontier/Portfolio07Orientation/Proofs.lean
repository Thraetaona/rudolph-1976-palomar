module

public import Frontier.Portfolio07Orientation.Statements
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed
public import Mathlib.RingTheory.Noetherian.Orzech

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Orientation

open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open Frontier.Portfolio07Chains Frontier.Portfolio07Prism Frontier.Portfolio07Link
open scoped Manifold
open Finsupp Set Filter Topology

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {k n : ℕ}

-- Adapted from the image lemma in Canon's Twisted/FlatBox.
private lemma finiteImage {θ : EdgeTwist X R} {A : Set X} {k : ℕ}
    [h : Module.Finite R (θ.Homology A k)] : θ.IsFiniteImage A A k := by
  classical
  obtain ⟨s, hs⟩ := h.fg_top
  choose z hz using fun a : θ.Homology A k ↦ relClass_surjective a
  refine ⟨Submodule.span R ((fun a ↦ (z a : TwistedChains X R k)) '' (s : Set (θ.Homology A k))),
    Submodule.fg_span (s.finite_toSet.image _), fun c hc ↦ ?_⟩
  have hc' : c ∈ relCycles θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k := by
    cases k with
    | zero => exact hc
    | succ k => exact hc
  have hmem : relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k ⟨c, hc'⟩ ∈
      Submodule.span R (relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k '' (z '' ↑s)) := by
    rw [← Set.image_comp, show (relClass θ.boundary (twistedWithin R A) (fun _ ↦ ⊥) k) ∘ z = id from
      funext hz, Set.image_id, hs]
    trivial
  rw [← Submodule.map_span] at hmem
  obtain ⟨y, hy, he⟩ := hmem
  obtain ⟨w, hw, h0⟩ := relClass_eq_zero.1 (show relClass θ.boundary (twistedWithin R A)
    (fun _ ↦ ⊥) k (⟨c, hc'⟩ - y) = 0 from (map_sub _ _ _).trans (sub_eq_zero.2 he.symm))
  rw [Submodule.mem_bot, sub_eq_zero] at h0
  refine Submodule.mem_sup.2 ⟨y, ?_, θ.boundary k w, ⟨w, hw, rfl⟩, ?_⟩
  · have := Submodule.mem_map_of_mem (f := (relCycles θ.boundary (twistedWithin R A)
      (fun _ ↦ ⊥) k).subtype) hy
    rw [Submodule.map_span, ← Set.image_comp] at this
    exact this
  · rw [← h0, Submodule.coe_sub]
    abel

theorem finiteTwist : FiniteTwist_Stmt := by
  intro X _ _ _ d _ hX A _ _ θ n
  apply EdgeTwist.IsFiniteImage.finite_homology
  apply EdgeTwist.exists_fg_cyclesIn_le (i := id) continuous_id _ n
  intro k y V hV hy
  obtain ⟨U, hUV, hU, hyU, hc⟩ := hX.hasConvexNhds y V (hV.mem_nhds hy)
  have : Module.Finite A (θ.Homology U k) := EdgeTwist.finite_homology_of_isConvexPiece hc k
  exact ⟨U, hU, hyU, hUV, (finiteImage (θ := θ) (A := U) (k := k)).mono subset_rfl hUV⟩

private abbrev F := ZMod 2
private abbrev red (j : ℕ) := mapCoeffs (X := X) (Int.castRingHom F) j
private abbrev D₂ (X : Type) [TopologicalSpace X] := EdgeTwist.trivial X F

private lemma redOnto (z : TwistedChains X F k) : ∃ c, red k c = z := by
  refine ⟨z.mapRange (fun i => (i.val : ℤ)) (by simp), ?_⟩
  ext σ
  simp [red]

private lemma evenChain (z : TwistedChains X ℤ k) (h : red k z = 0) :
    ∃ y, z = (2 : ℤ) • y := by
  refine ⟨z.mapRange (fun i => i / 2) (by simp), ?_⟩
  ext σ
  have hh : ((z σ : ℤ) : ZMod 2) = 0 := DFunLike.congr_fun h σ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hh
  simp only [Finsupp.smul_apply, mapRange_apply, zsmul_eq_mul]
  norm_num at hh ⊢
  omega

private lemma mapNull {B K : Set X} {z : TwistedChains X ℤ k} (h : IsRelNull B K z) :
    IsRelNull B K (red k z) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨red _ w, ?_⟩
  rw [red, red, ← mapCoeffs_chainBoundary, ← map_sub]
  exact mapCoeffs_mem_awayChains hw

private lemma modTwo [CompactSpace X] [T2Space X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hB : manifoldBoundary 3 X = ∅) :
    ∃ μ : TwistedChains X F 3, (D₂ X).boundary 2 μ = 0 ∧
      ∀ x, IsLocalGenerator (manifoldBoundary 3 X) x μ := by
  choose N hN g hg hgen using hX.exists_nhds_isLocalGenerator
  let γ (x : X) := red 3 (g x)
  have hp (x : X) := hgen x x (mem_of_mem_nhds (hN x))
  have hl : ∀ x ∈ (univ : Set X), ∃ U ∈ 𝓝 x, ∃ c, IsRelCycle (manifoldBoundary 3 X) U c ∧
      ∀ y ∈ U, y ∈ (univ : Set X) → IsRelNull (manifoldBoundary 3 X) {y} (c - γ y) := by
    intro x _
    refine ⟨N x, hN x, γ x, ?_, ?_⟩
    · unfold γ
      rw [IsRelCycle, red, ← mapCoeffs_chainBoundary]
      exact mapCoeffs_mem_awayChains (hg x)
    · intro y hy _
      obtain ⟨u, hu, he⟩ := (hgen x y hy).exists_sign (hp y)
      have hu' : (u : F) = 1 := by
        have h : (u : F) * (u : F) = 1 := by rw [← Int.cast_mul, hu, Int.cast_one]
        exact (show ∀ t : ZMod 2, t * t = 1 → t = 1 by decide) _ h
      have hh := mapNull he
      simp only [map_sub, map_smulₛₗ, Int.coe_castRingHom, hu', one_smul] at hh
      exact hh
  obtain ⟨μ, hμ, ht⟩ := exists_isRelCycle_of_local isCompact_univ γ hl
    (fun _ hL _ => hX.isRelAcyclicAbove_compact hL le_rfl)
  have hd := isRelCycle_univ_iff.mp hμ
  rw [hB, twistedWithin_empty, Submodule.mem_bot] at hd
  refine ⟨μ, hd, fun x => (hX.mapCoeffs_isLocalGenerator (R := F) (hp x)).of_isRelNull_sub ?_⟩
  simpa only [neg_one_smul, neg_sub] using (ht x trivial).smul (-1)

private def ev (φ : SingularSimplex X 1 → F) (c : TwistedChains X ℤ 1) : F :=
  linearCombination F φ (red 1 c)

private lemma closedEval {φ : SingularSimplex X 1 → F} (hφ : (D₂ X).coboundary 1 φ = 0)
    (z : Cycles X) (hz : cls z = 0) : ev φ z.val = 0 := by
  obtain ⟨v, hv⟩ := (bounds z).mp hz
  unfold ev
  rw [← hv, red, show (D X).boundary 1 v = chainBoundary X ℤ 1 v from rfl,
    mapCoeffs_chainBoundary, chainBoundary, EdgeTwist.linearCombination_boundary,
    show (EdgeTwist.trivial X F).coboundary 1 φ = 0 from hφ]
  simp

/-- On a space with cyclic H₁ the value on a single integral cycle detects
any one-cocycle mod two, up to a coboundary. -/
private lemma exactEval [PathConnectedSpace X] [NeZero n] (μ : ZMod n ≃+ H₁ X)
    (b : Cycles X) (hb : cls b = μ 1)
    {φ : SingularSimplex X 1 → F} (hφ : (D₂ X).coboundary 1 φ = 0)
    (he : ev φ b.val = 0) : ∃ v, (D₂ X).coboundary 0 v = φ := by
  have hall (z : Cycles X) : ev φ z.val = 0 := by
    obtain ⟨x, hx⟩ := μ.surjective (cls z)
    have hg : cls (z - (x.val : ℤ) • b) = 0 := by
      rw [map_sub, map_zsmul, hb, ← map_zsmul, natCast_zsmul, nsmul_eq_mul,
        mul_one, ZMod.natCast_zmod_val, hx, sub_self]
    have hv := closedEval hφ _ hg
    change ev φ (z.val - (x.val : ℤ) • b.val) = 0 at hv
    unfold ev at hv he ⊢
    rwa [map_sub, map_smulₛₗ, map_sub, map_smul, he, smul_zero, sub_zero] at hv
  let y := Classical.arbitrary X
  let P (x : X) : TwistedChains X ℤ 1 :=
    single (Hurewicz.pathSimplex (PathConnectedSpace.somePath y x)) 1
  have hP (x : X) : (D X).boundary 0 (P x) =
      single (ContinuousMap.const _ x) 1 - single (ContinuousMap.const _ y) 1 :=
    trivial_boundary_pathSimplex _
  let v (τ : SingularSimplex X 0) := ev φ (P (τ (simplexVertex 0)))
  refine ⟨v, funext fun σ => ?_⟩
  let c := single σ (1 : ℤ) - (P (σ (simplexVertex 1)) - P (σ (simplexVertex 0)))
  have hc : (D X).boundary 0 c = 0 := by
    unfold c
    rw [map_sub, map_sub, hP, hP, EdgeTwist.boundary_single_ends]
    simp [D, EdgeTwist.trivial]
  have h := hall ⟨c,hc⟩
  change ev φ c = 0 at h
  unfold ev c at h
  rw [map_sub, map_sub, red, mapCoeffs_single, map_one, map_sub, map_sub,
    linearCombination_single, one_smul, sub_eq_zero] at h
  change linearCombination F v ((D₂ X).boundary 0 (single σ 1)) = _
  rw [EdgeTwist.boundary_single_ends, map_sub, map_smul, linearCombination_single,
    linearCombination_single, one_smul, one_smul, show ((D₂ X).val σ : F) = 1 from rfl, one_smul]
  exact h.symm

private lemma capZero {μ : TwistedChains X F 3} (hμ : (D₂ X).boundary 2 μ = 0)
    {v : SingularSimplex X 0 → F} :
    (D₂ X).cap (show 1 + 2 = 3 from rfl) ((D₂ X).coboundary 0 v) μ ∈
      LinearMap.range ((D₂ X).boundary 2) := by
  refine ⟨-(D₂ X).cap (show 0 + 3 = 3 from rfl) v μ, ?_⟩
  rw [map_neg, EdgeTwist.boundary_cap, pow_zero, one_smul, D₂, EdgeTwist.trivial_inv,
    show (EdgeTwist.trivial X F).boundary 2 μ = 0 from hμ, map_zero, zero_sub, neg_neg]

/-- An integral two-cycle is zero in mod-two homology. If one survived,
duality and cyclic H₁ would make it the unique nonzero class there. But a
chain bounding twice a nonzero element of order two has nonzero Bockstein. -/
private lemma reduceCycle [PathConnectedSpace X] [CompactSpace X] [T2Space X]
    (hX : IsTopologicalManifoldWithBoundary 3 X) (hB : manifoldBoundary 3 X = ∅)
    [NeZero n] (μ : ZMod n ≃+ H₁ X)
    {ν : TwistedChains X F 3} (hν : (D₂ X).boundary 2 ν = 0)
    (hgen : ∀ x, IsLocalGenerator (manifoldBoundary 3 X) x ν)
    (z : TwistedChains X ℤ 2) (hz : (D X).boundary 1 z = 0) :
    red 2 z ∈ LinearMap.range ((D₂ X).boundary 2) := by
  have hm : (D₂ X).boundary 2 ν ∈ twistedWithin F (manifoldBoundary 3 X) 2 := by
    rw [hν]; exact zero_mem _
  have ha := (D₂ (↥(univ : Set X))).capTheory_isAcyclicOn_univ_of_isLocalGenerator hX
    isOpen_univ hm (fun y _ => hgen y)
  let cap := fun φ => (D₂ X).cap (show 1 + 2 = 3 from rfl) φ ν
  let U := LinearMap.range ((D₂ X).boundary 2)
  have rep (c : TwistedChains X F 2) (hc : (D₂ X).boundary 1 c = 0) :
      ∃ φ, (D₂ X).coboundary 1 φ = 0 ∧ cap φ - c ∈ U :=
    EdgeTwist.exists_cap_sub_eq_boundary hν ha (show 1 + (1+1) = 2+1 from rfl) hB hc
  have hc : (D₂ X).boundary 1 (red 2 z) = 0 := by
    change chainBoundary X F 1 (mapCoeffs _ 2 z) = 0
    rw [← mapCoeffs_chainBoundary, show chainBoundary X ℤ 1 z = 0 from hz, map_zero]
  obtain ⟨φ, hφ, he⟩ := rep _ hc
  obtain ⟨b, hb⟩ := onto (μ 1)
  have hcap {f : SingularSimplex X 1 → F} (hf : (D₂ X).coboundary 1 f = 0)
      (h : ev f b.val = 0) : cap f ∈ U := by
    obtain ⟨v, rfl⟩ := exactEval μ b hb hf h
    exact capZero hν
  by_contra h
  have hn : ev φ b.val ≠ 0 := by
    intro hf
    apply h
    simpa only [sub_sub_cancel] using sub_mem (hcap hφ hf) he
  have ne : 2 ∣ n := by
    have hnb : cls ((n : ℤ) • b) = 0 := by
      rw [map_zsmul, hb, ← map_zsmul, natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self,
        zero_mul, map_zero]
    have hv := closedEval hφ _ hnb
    change ev φ ((n : ℤ) • b.val) = 0 at hv
    unfold ev at hn hv
    rw [map_smulₛₗ, map_smul, smul_eq_mul] at hv
    have hcast : (n : ZMod 2) = 0 := by simpa using (mul_eq_zero.mp hv).resolve_right hn
    exact (ZMod.natCast_eq_zero_iff _ _).mp hcast
  let a : ZMod n := ↑(n / 2)
  have ha0 : a ≠ 0 := by
    have hd := NeZero.pos n
    have he := Nat.mul_div_cancel' ne
    intro hh
    have hv := congrArg ZMod.val hh
    rw [show a = (↑(n / 2) : ZMod n) from rfl, ZMod.val_natCast_of_lt (by omega),
      ZMod.val_zero] at hv
    omega
  obtain ⟨y, hy⟩ := onto (μ a)
  have hy2 : cls ((2 : ℤ) • y) = 0 := by
    rw [map_zsmul, hy, ← map_zsmul, zsmul_eq_mul]
    have h2 : ((2 : ℤ) : ZMod n) * a = 0 := by
      simp only [a, Int.cast_ofNat]
      rw [← Nat.cast_ofNat (R := ZMod n) (n := 2), ← Nat.cast_mul, Nat.mul_div_cancel' ne,
        ZMod.natCast_self]
    rw [h2, map_zero]
  obtain ⟨t, ht⟩ := (bounds _).mp hy2
  have hdt : (D X).boundary 1 t = (2 : ℤ) • y.val := ht
  have hct : (D₂ X).boundary 1 (red 2 t) = 0 := by
    change chainBoundary X F 1 (mapCoeffs _ 2 t) = 0
    rw [← mapCoeffs_chainBoundary, show chainBoundary X ℤ 1 t = _ from hdt, map_smulₛₗ,
      show Int.castRingHom F 2 = 0 from by decide, zero_smul]
  obtain ⟨ξ, hξ, hk⟩ := rep _ hct
  have hbound (w : TwistedChains X ℤ 2) (hdw : (D X).boundary 1 w = (2 : ℤ) • y.val)
      (hw : red 2 w ∈ U) : False := by
    obtain ⟨u, hu⟩ := hw
    obtain ⟨u', rfl⟩ := redOnto u
    obtain ⟨v, hv⟩ := evenChain (w - (D X).boundary 2 u') (by
      rw [map_sub, sub_eq_zero, red, show (D X).boundary 2 u' = chainBoundary X ℤ 2 _ from rfl,
        mapCoeffs_chainBoundary]; exact hu.symm)
    have hh := congrArg ((D X).boundary 1) hv
    rw [map_sub, hdw, EdgeTwist.boundary_boundary, sub_zero, map_smul] at hh
    have hev : (D X).boundary 1 v = y.val := smul_right_injective _ (by norm_num : (2 : ℤ) ≠ 0) hh.symm
    have hh' := (bounds y).mpr ⟨v, hev⟩
    exact ha0 (μ.injective (hy.symm.trans (hh'.trans (map_zero μ).symm)))
  by_cases hξ0 : ev ξ b.val = 0
  · apply hbound _ hdt
    simpa only [sub_sub_cancel] using sub_mem (hcap hξ hξ0) hk
  have hcmp : ev (ξ - φ) b.val = 0 := by
    have heq : ev ξ b.val = ev φ b.val :=
      (show ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y by decide) _ _ hξ0 hn
    unfold ev at heq ⊢
    simp only [linearCombination_apply, sum, Pi.sub_apply, smul_sub,
      Finset.sum_sub_distrib] at heq ⊢
    exact sub_eq_zero.mpr heq
  have hc' := hcap (f := ξ-φ) (by rw [map_sub, hξ, hφ, sub_self]) hcmp
  apply hbound (t - z) (by rw [map_sub, hdt, hz, sub_zero])
  rw [map_sub]
  have hd := sub_mem hc' (sub_mem hk he)
  unfold cap at hd
  rw [map_sub, LinearMap.sub_apply] at hd
  convert hd using 1
  abel

/-- Surjectivity of doubling on the finitely generated integral H₂ implies
injectivity. This upgrades the mod-two fundamental class to an integral cycle. -/
private lemma killTwo [CompactSpace X] [T2Space X] (hX : IsTopologicalManifoldWithBoundary 3 X)
    (hr : ∀ z : TwistedChains X ℤ 2, (D X).boundary 1 z = 0 →
      red 2 z ∈ LinearMap.range ((D₂ X).boundary 2))
    {z : TwistedChains X ℤ 2} (hz : (D X).boundary 1 z = 0)
    (u : TwistedChains X ℤ 3) (hu : (D X).boundary 2 u = (2 : ℤ) • z) :
    ∃ w, (D X).boundary 2 w = z := by
  let H := (D X).Homology univ 2
  let Z := relCycles (D X).boundary (twistedWithin ℤ univ) (fun _ => ⊥) 2
  let C : Z →ₗ[ℤ] H := relClass (D X).boundary (twistedWithin ℤ univ) (fun _ => ⊥) 2
  let dbl : H →ₗ[ℤ] H := (2 : ℤ) • LinearMap.id
  have hc {t : TwistedChains X ℤ 2} (ht : (D X).boundary 1 t = 0) : t ∈ Z :=
    ⟨by rw [twistedWithin_univ]; trivial, ht⟩
  have hnull (t : Z) : C t = 0 ↔ ∃ v, (D X).boundary 2 v = t.val := by
    unfold C
    rw [relClass_eq_zero]
    constructor
    · rintro ⟨v, -, hv⟩
      rw [Submodule.mem_bot, sub_eq_zero] at hv
      exact ⟨v,hv.symm⟩
    · rintro ⟨v,hv⟩
      exact ⟨v, by rw [twistedWithin_univ]; trivial, sub_eq_zero.mpr hv.symm⟩
  have surj : Function.Surjective dbl := by
    intro a
    obtain ⟨c, rfl⟩ := (show Function.Surjective C from relClass_surjective) a
    have hd : (D X).boundary 1 c.val = 0 := c.prop.2
    obtain ⟨t, ht⟩ := hr c.val hd
    obtain ⟨d, rfl⟩ := redOnto t
    obtain ⟨y, hy⟩ := evenChain (c.val - (D X).boundary 2 d) (by
      rw [map_sub, sub_eq_zero, red, show (D X).boundary 2 d = chainBoundary X ℤ 2 _ from rfl,
        mapCoeffs_chainBoundary]; exact ht.symm)
    have hdy : (D X).boundary 1 y = 0 := by
      have he := congrArg ((D X).boundary 1) hy
      rw [map_sub, hd, EdgeTwist.boundary_boundary, sub_zero, map_smul] at he
      exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
    let y' : Z := ⟨y,hc hdy⟩
    refine ⟨C y', ?_⟩
    change (2 : ℤ) • C y' = C c
    symm
    rw [← map_smul, ← sub_eq_zero, ← map_sub, hnull]
    refine ⟨d, ?_⟩
    change (D X).boundary 2 d = c.val - (2 : ℤ) • y
    rw [← hy, sub_sub_cancel]
  have : Module.Finite ℤ H := finiteTwist X 3 hX ℤ (D X) 2
  apply (hnull ⟨z,hc hz⟩).mp
  apply IsNoetherian.injective_of_surjective_endomorphism dbl surj
  rw [map_zero]
  change (2 : ℤ) • C ⟨z,hc hz⟩ = 0
  rw [← map_smul, hnull]
  exact ⟨u,hu⟩

theorem closed : Closed_Stmt := by
  intro X _ _ _ _ hX hB n _ μ
  obtain ⟨ν, hd, hg⟩ := modTwo hX hB
  obtain ⟨u, hu⟩ := redOnto ν
  obtain ⟨z, hz⟩ := evenChain ((D X).boundary 2 u) (by
    rw [red, show (D X).boundary 2 u = chainBoundary X ℤ 2 _ from rfl, mapCoeffs_chainBoundary]
    exact (congrArg ((D₂ X).boundary 2) hu).trans hd)
  have hz' : (D X).boundary 1 z = 0 := by
    have he := congrArg ((D X).boundary 1) hz
    rw [EdgeTwist.boundary_boundary, map_smul] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (by norm_num)
  obtain ⟨w, hw⟩ := killTwo hX (reduceCycle hX hB μ hd hg) hz' u hz
  let c := u - (2 : ℤ) • w
  have hdc : (D X).boundary 2 c = 0 := by unfold c; rw [map_sub, map_smul, hw, hz, sub_self]
  have hc : red 3 c = ν := by
    unfold c
    rw [map_sub, hu, map_smulₛₗ, show Int.castRingHom F 2 = 0 from by decide, zero_smul, sub_zero]
  have hrel : IsRelCycle (manifoldBoundary 3 X) univ c := isRelCycle_univ_iff.mpr
    (by rw [show chainBoundary X ℤ 2 c = 0 from hdc]; exact zero_mem _)
  let b := Classical.arbitrary X
  obtain ⟨N, hN, g, -, hgen⟩ := hX.exists_nhds_isLocalGenerator b
  have hb := hgen b (mem_of_mem_nhds hN)
  obtain ⟨a, ha⟩ := hb.exists_smul c (hrel.mono (subset_univ _))
  have hne : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero] at ha
    have ht := mapNull ha
    rw [hc] at ht
    exact one_ne_zero ((hg b).eq_zero 1 (by rw [one_smul]; exact ht))
  obtain ⟨l, hl, hgl⟩ := Portfolio07Top.normalize (m := 1) hX c hrel a hne b g hb ha
  rw [hB, twistedWithin_empty, Submodule.mem_bot] at hl
  rw [hB] at hgl
  exact ⟨l, hX, hB, hl, hgl⟩

private lemma away {B : Set X} (b : B) {v : TwistedChains B ℤ k}
    (h : pushTwisted ℤ (subtypeInclusion B) k v ∈ twistedWithin ℤ {b.val}ᶜ k) :
    v ∈ awayChains ℤ ∅ {b} k := by
  let i := subtypeInclusion B
  have hi : Function.Injective (fun σ : SingularSimplex B k => i.comp σ) := by
    intro σ τ he
    exact ContinuousMap.ext fun t => Subtype.ext (DFunLike.congr_fun he t)
  rw [awayChains, twistedWithin_empty, sup_bot_eq]
  intro σ hσ y hy
  have hs : i.comp σ ∈ (pushTwisted ℤ i k v).support := by
    rw [Finsupp.mem_support_iff]
    change v.mapDomain (fun τ => i.comp τ) (i.comp σ) ≠ 0
    rw [mapDomain_apply_of_injective hi]
    exact Finsupp.mem_support_iff.mp hσ
  obtain ⟨t,rfl⟩ := hy
  exact fun he => h hs (mem_range_self t) (congrArg Subtype.val (show σ t = b from he))

/-- Taking a boundary takes local nullity relative to B to local nullity
on B, here with the equations recorded using support in the ambient space. -/
private lemma wallDegree {B : Set X} (b : B) {ν : TwistedChains B ℤ 3}
    (hg : IsLocalGenerator ∅ b ν) {c : TwistedChains X ℤ 4} {N : ℤ}
    (hc : (D X).boundary 3 c = N • pushTwisted ℤ (subtypeInclusion B) 3 ν)
    (h : IsRelNull B {b.val} c) : N = 0 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp ht
  obtain ⟨v', rfl⟩ := exists_pushTwisted_eq hv
  apply hg.eq_zero N
  refine ⟨v', away b ?_⟩
  have hh := congrArg (chainBoundary X ℤ 3) he
  rw [map_add, map_sub, ← chainBoundary_pushTwisted, chainBoundary, chainBoundary,
    EdgeTwist.boundary_boundary, sub_zero, show (EdgeTwist.trivial X ℤ).boundary 3 c = _ from hc] at hh
  rw [map_sub, map_smul, ← hh, add_sub_cancel_right]
  exact (D X).boundary_mem_within hu

private lemma manifold4 [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [CompactSpace X] : IsTopologicalManifoldWithBoundary 4 X := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 4) X
  exact isTopologicalManifoldWithBoundary_of_chartedSpace

theorem filling : Filling_Stmt := by
  intro W _ _ _ _ _ hconn hQ n _ m
  have hX := manifold4 (X := W)
  change PathConnectedSpace ↥((𝓡∂ 4).boundary W) at hconn
  change ZMod n ≃+ H₁ ↥((𝓡∂ 4).boundary W) at m
  change (∃ ν : TwistedChains (↥((𝓡∂ 4).boundary W)) ℤ 3, Fundamental ν) ∧ _
  rw [← manifoldBoundary_eq_boundary] at hconn m ⊢
  let B := manifoldBoundary 4 W
  have : CompactSpace B := compactSpace_manifoldBoundary
  obtain ⟨ν, hν⟩ := closed B hX.isTopologicalManifoldWithBoundary_boundary
    (manifoldBoundary_eq_empty_iff.mpr hX.manifoldInterior_boundary_eq_univ) n m
  refine ⟨⟨ν,hν⟩, ?_⟩
  let i := subtypeInclusion B
  let z := pushTwisted ℤ i 3 ν
  have hz : chainBoundary W ℤ 2 z = 0 := by
    unfold z
    rw [← chainBoundary_pushTwisted, show chainBoundary B ℤ 2 ν = 0 from hν.2.2.1, map_zero]
  have hs : z ∈ twistedWithin ℤ B 3 :=
    pushTwisted_mem_within i (A := univ) (fun x _ => x.prop) (by rw [twistedWithin_univ]; trivial)
  obtain ⟨N, hN, c, hc⟩ := Portfolio07Top.torsion hQ z hz
  have hr : IsRelCycle B univ c := isRelCycle_univ_iff.mpr (hc.symm ▸ Submodule.smul_mem _ N hs)
  let b := Classical.arbitrary B
  obtain ⟨U, hU, g, -, hg⟩ := hX.exists_nhds_isLocalGenerator b.val
  have hb := hg _ (mem_of_mem_nhds hU)
  obtain ⟨a, ha⟩ := hb.exists_smul c (hr.mono (subset_univ _))
  have hne : a ≠ 0 := by
    intro h0
    rw [h0, zero_smul, sub_zero] at ha
    exact hN.ne' (wallDegree b (hν.2.2.2 b) hc ha)
  obtain ⟨μ, hm, hgen⟩ := Portfolio07Top.normalize (m := 2) hX c hr a hne b.val g hb ha
  refine ⟨⟨μ, hm, hgen⟩, mapCoeffs (Int.castRingHom ℂ) 4 μ, ?_,
    fun x => hX.mapCoeffs_isLocalGenerator (hgen x)⟩
  change chainBoundary W ℂ 3 _ ∈ _
  rw [← mapCoeffs_chainBoundary]
  exact mapCoeffs_mem_within _ hm

theorem actual : Actual_Stmt := by
  obtain ⟨h, μ, hh, hμ, hw⟩ := Portfolio07Prism.middle
  refine ⟨h, μ, hh, hμ, ?_⟩
  intro W _ _ _ _ _ hQ e f w
  let X := Boundary W
  have hconn : PathConnectedSpace (Boundary W) := e.surjective.pathConnectedSpace e.continuous
  have hc : CompactSpace (Boundary W) := e.compactSpace
  have ht : T2Space (Boundary W) := by unfold Boundary; infer_instance
  let i : C(Lens 16,X) := ⟨e,e.continuous⟩
  let j : C(X,Lens 16) := ⟨e.symm,e.symm.continuous⟩
  have hi : j.comp i = ContinuousMap.id _ := ContinuousMap.ext fun x => e.symm_apply_apply x
  have hj : i.comp j = ContinuousMap.id _ := ContinuousMap.ext fun x => e.apply_symm_apply x
  let iso : H₁ (Lens 16) ≃+ H₁ X := {
    toFun := induced i
    invFun := induced j
    left_inv x := by
      have h' := singularHomologyMap_comp (n := 1) j i x
      rw [hi] at h'
      exact h'.symm.trans (singularHomologyMap_id x)
    right_inv x := by
      have h' := singularHomologyMap_comp (n := 1) i j x
      rw [hj] at h'
      exact h'.symm.trans (singularHomologyMap_id x)
    map_add' := map_add _ }
  let m := μ.trans iso
  obtain ⟨⟨ν, hν⟩, -, ho⟩ := filling W hQ 16 m
  obtain ⟨q, hq, hr, hm⟩ := cyclic (Boundary W) ν hν 16 m
  obtain ⟨ψ, θ, hp, hn, he, hz, hmon, hθ, hinv, hb, hs, hg⟩ := hw W hQ e
  exact ⟨ho, ⟨ν, m, q, hq, hν, fun _ => rfl, hr, hm.mpr ⟨4,rfl⟩⟩,
    ψ, θ, hp, hn, he, hz, hmon, hθ, hinv, hb, hs,
    finiteTwist W 4 manifold4 ℂ θ 2, hg ho⟩

end Frontier.Portfolio07Orientation

-- LOCAL ADAPTATION. This proof uses arguments adapted from Quantum topology in Lean
-- for the Rudolph formalization. See ThirdParty/CHANGES.md and ThirdParty/NOTICE.
