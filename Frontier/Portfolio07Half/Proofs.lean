module

public import Frontier.Portfolio07Half.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000

noncomputable section
namespace Frontier.Portfolio07Half

open Canon Frontier.Review07LensCobordism Frontier.Neon07LensCobordism
open Frontier.Portfolio07Link
open scoped Manifold
open Finsupp Set Topology

variable {X : Type} [TopologicalSpace X] {B : Set X} {k n : ℕ}

private abbrev Cn (X : Type) [TopologicalSpace X] (k : ℕ) := TwistedChains X ℤ k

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

private lemma manifold4 [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [CompactSpace X] : IsTopologicalManifoldWithBoundary 4 X := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) := by
    unfold EuclideanHalfSpace
    infer_instance
  have : SecondCountableTopology X := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 4) X
  exact isTopologicalManifoldWithBoundary_of_chartedSpace

private lemma wall [T2Space X] (hX : IsTopologicalManifoldWithBoundary 4 X)
    {x : X} (hx : x ∈ manifoldBoundary 4 X) {w : Cn X 3}
    (hw : chainBoundary X ℤ 2 w ∈ twistedWithin ℤ {x}ᶜ 2) :
    ∃ u, w - chainBoundary X ℤ 3 u ∈ twistedWithin ℤ {x}ᶜ 3 := by
  obtain ⟨e, he, he0⟩ := hX.mem_manifoldBoundary_iff.mp hx
  let f : C(e.source, EuclideanHalfSpace 4) :=
    ⟨e.source.domRestrict e, e.continuousOn.domRestrict⟩
  have hf : IsOpenEmbedding f :=
    e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  have hl : IsRelAcyclicAbove ℤ ∅ {e x} 2 := by
    intro c hc
    rw [IsRelCycle, awayChains_empty_left] at hc
    obtain ⟨v, -, hv⟩ := (isRelAcyclic_compl_of_eq_zero (m := 2) (R := ℤ) he0).succ
      2 c (by rw [twistedWithin_univ]; trivial) hc
    exact ⟨v, by rw [awayChains_empty_left]; exact hv⟩
  have hh : IsRelAcyclicAbove ℤ ∅ {x} 2 :=
    IsRelAcyclicAbove.of_isOpenEmbedding (subtypeInclusion e.source)
      e.open_source.isOpenEmbedding_subtypeVal f hf (B' := ∅) rfl (p := ⟨x,he⟩) hl
  obtain ⟨u, hu⟩ := hh w (by rw [IsRelCycle, awayChains_empty_left]; exact hw)
  rw [awayChains_empty_left] at hu
  exact ⟨u, hu⟩

private lemma localBoundary (b : B) (z : Cn B 3) (t : Cn X 4)
    (h : IsRelNull B {b.val} t)
    (he : pushTwisted ℤ (subtypeInclusion B) 3 z - chainBoundary X ℤ 3 t ∈
      twistedWithin ℤ {b.val}ᶜ 3) : IsRelNull ∅ {b} z := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨u,hu,v,hv,h'⟩ := Submodule.mem_sup.mp hs
  obtain ⟨w,rfl⟩ := exists_pushTwisted_eq hv
  refine ⟨w, away b ?_⟩
  have hh := congrArg (chainBoundary X ℤ 3) h'
  rw [map_add, map_sub, ← chainBoundary_pushTwisted, chainBoundary, chainBoundary,
    EdgeTwist.boundary_boundary, sub_zero] at hh
  rw [chainBoundary, ← hh, ← sub_sub] at he
  rw [map_sub]
  rw [sub_right_comm] at he
  have hy := add_mem he ((D X).boundary_mem_within hu)
  rwa [sub_add_cancel] at hy

/-- Half-space charts give absolute local degree-three vanishing. This makes
the local connecting map onto, hence the boundary has unit local degree. -/
private lemma boundaryDegree [T2Space X] (hX : IsTopologicalManifoldWithBoundary 4 X)
    (v : Cn (manifoldBoundary 4 X) 3) (hv : Fundamental v)
    (u : Cn X 4) (hg : ∀ x, IsLocalGenerator (manifoldBoundary 4 X) x u)
    (ν : Cn (manifoldBoundary 4 X) 3)
    (hν : (D X).boundary 3 u = pushTwisted ℤ (subtypeInclusion (manifoldBoundary 4 X)) 3 ν) :
    Fundamental ν := by
  let A := manifoldBoundary 4 X
  let i := subtypeInclusion A
  have h0 : chainBoundary A ℤ 2 ν = 0 := by
    apply pushTwisted_subtype_injective A
    rw [map_zero, chainBoundary_pushTwisted, ← hν, chainBoundary, D,
      EdgeTwist.boundary_boundary]
  refine ⟨hv.1, hv.2.1, h0, fun b => ?_⟩
  have hw : chainBoundary X ℤ 2 (pushTwisted ℤ i 3 v) = 0 := by
    rw [← chainBoundary_pushTwisted, show chainBoundary A ℤ 2 v = 0 from hv.2.2.1, map_zero]
  obtain ⟨t, ht⟩ := wall hX b.prop (w := pushTwisted ℤ i 3 v) (by rw [hw]; exact zero_mem _)
  have ht' : IsRelCycle A {b.val} t := by
    have hm : pushTwisted ℤ i 3 v ∈ twistedWithin ℤ A 3 :=
      pushTwisted_mem_within i (A := univ) (fun x _ => x.prop) (by rw [twistedWithin_univ]; trivial)
    have hs := sub_mem (show pushTwisted ℤ i 3 v ∈ awayChains ℤ A {b.val} 3 from
      Submodule.mem_sup_right hm) (Submodule.mem_sup_left ht)
    rw [sub_sub_cancel] at hs
    exact hs
  obtain ⟨a, ha⟩ := (hg b.val).exists_smul t ht'
  have hx : IsRelNull ∅ {b} (v - a • ν) := by
    apply localBoundary b _ _ ha
    rw [map_sub, map_smul, map_sub, map_smul, chainBoundary]
    rw [D] at hν
    rw [hν, sub_sub_sub_cancel_right]
    exact ht
  have hgv := hv.2.2.2 b
  obtain ⟨d,hd⟩ := hgv.exists_smul ν (by
    change chainBoundary A ℤ 2 ν ∈ _
    rw [h0]; exact zero_mem _)
  have h1 : a * d = 1 := by
    have hy := hx.add (hd.smul a)
    rw [smul_sub, smul_smul, sub_add_sub_cancel] at hy
    apply hgv.eq_of_isRelNull_sub hy
    rw [one_smul, sub_self]
    exact ⟨0, by rw [map_zero, sub_zero]; exact zero_mem _⟩
  have hu : IsUnit d := isUnit_of_dvd_one (by exact ⟨a, by rw [mul_comm, h1]⟩)
  have h2 : d * d = 1 := by rcases Int.isUnit_iff.mp hu with h | h <;> rw [h] <;> norm_num
  exact (hgv.smul_sign h2).of_isRelNull_sub (by simpa using hd.smul (-1))

theorem boundaryChain : BoundaryChain_Stmt := by
  intro W _ _ _ _ _ hconn hQ n _ m
  obtain ⟨hex, ⟨u,hu,hg⟩, -⟩ := Portfolio07Orientation.filling W hQ n m
  unfold Boundary at hex ⊢
  unfold inclusion
  rw [← manifoldBoundary_eq_boundary] at hex ⊢
  obtain ⟨ν₀,h₀⟩ := hex
  obtain ⟨ν,hν⟩ := exists_pushTwisted_eq hu
  exact ⟨u, ν, hg, boundaryDegree manifold4 ν₀ h₀ u hg ν hν.symm, hν.symm⟩

private def forward {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (z : Cycles X) : Cycles Y :=
  ⟨pushTwisted ℤ f 1 z.val, by
    change chainBoundary Y ℤ 0 _ = 0
    rw [← chainBoundary_pushTwisted, show chainBoundary X ℤ 0 z.val = 0 from z.prop, map_zero]⟩

private lemma natural {Y : Type} [TopologicalSpace Y] (f : C(X,Y)) (z : Cycles X) :
    induced f (cls z) = cls (forward f z) := by
  let a : singularCycles X 0 := ⟨ofTwistedInt 1 z.val, by
    change singularBoundary X 0 _ = 0
    rw [singularBoundary_ofTwistedInt, show chainBoundary X ℤ 0 z.val = 0 from z.prop, map_zero]⟩
  have ha : pushChain f 1 a.val ∈ singularCycles Y 0 := by
    change singularBoundary Y 0 _ = 0
    rw [← pushChain_singularBoundary, show singularBoundary X 0 a.val = 0 from a.2, map_zero]
  change singularHomologyMap 1 f (cycleClass X 0 a) = _
  rw [singularHomologyMap_cycleClass _ a ha]
  refine congrArg (cycleClass Y 0) (Subtype.ext ?_)
  change pushChain f 1 (ofTwistedInt 1 z.val) = ofTwistedInt 1 (pushTwisted ℤ f 1 z.val)
  rw [← ofTwistedInt_scalarChain (pushChain f 1 (ofTwistedInt 1 z.val)), scalarChain_pushChain,
    scalarChain_ofTwistedInt]

private lemma supported (B : Set X) (z : Cn B k) :
    pushTwisted ℤ (subtypeInclusion B) k z ∈ twistedWithin ℤ B k :=
  pushTwisted_mem_within _ (A := univ) (fun y _ => y.2) (by rw [twistedWithin_univ]; trivial)

private def Kills (B : Set X) (d : ℤ) : Prop :=
  ∀ z : Cn X 1, z ∈ twistedWithin ℤ B 1 → chainBoundary X ℤ 0 z = 0 →
    ∃ w : Cn X 2, chainBoundary X ℤ 1 w = d • z

private lemma killsImage {d : ℤ} (h : ∀ x, d • induced (subtypeInclusion B) x = 0) :
    Kills B d := by
  intro z hm hd
  obtain ⟨a,rfl⟩ := exists_pushTwisted_eq hm
  rw [← chainBoundary_pushTwisted, ← map_zero (pushTwisted ℤ (subtypeInclusion B) 0)] at hd
  let c : Cycles B := ⟨a,pushTwisted_subtype_injective B hd⟩
  have he := h (cls c)
  rw [natural, ← map_zsmul] at he
  exact (bounds _).mp he

variable {d : ℤ}
private abbrev bd (k : ℕ) := chainBoundary X ℤ k

private lemma triangles [PathConnectedSpace B] (hd : Kills B d) :
    ∃ (P : X → Cn X 1) (F : SingularSimplex X 1 → Cn X 2),
      ∀ σ : SingularSimplex X 1, range σ ⊆ B →
      bd 1 (F σ) = d • (single σ 1 - (P (σ (simplexVertex 1)) - P (σ (simplexVertex 0)))) := by
  classical
  let b : B := Classical.arbitrary B
  let q := fun x : B => (PathConnectedSpace.somePath b x).map
    (continuous_subtype_val (p := (· ∈ B)))
  let P : X → Cn X 1 := fun x =>
    if h : x ∈ B then single (Hurewicz.pathSimplex (q ⟨x,h⟩)) 1 else 0
  have hs (x : X) (hx : x ∈ B) : P x ∈ twistedWithin ℤ B 1 := by
    simp only [P, dite_eq_left hx]
    refine single_mem_supported _ _ ?_
    rintro _ ⟨t, rfl⟩
    exact Subtype.prop _
  have hp (x : X) (hx : x ∈ B) :
      bd 0 (P x) = single (ContinuousMap.const _ x) 1 - single (ContinuousMap.const _ b.val) 1 := by
    simp only [P, dite_eq_left hx, bd, chainBoundary, trivial_boundary_pathSimplex]
  have h : ∀ σ : SingularSimplex X 1, ∃ w : Cn X 2, range σ ⊆ B →
      bd 1 w = d • (single σ 1 - (P (σ (simplexVertex 1)) - P (σ (simplexVertex 0)))) := by
    intro σ
    by_cases hσ : range σ ⊆ B
    · have h0 := hσ (mem_range_self (simplexVertex 0))
      have h1 := hσ (mem_range_self (simplexVertex 1))
      obtain ⟨w, hw⟩ := hd _ (sub_mem (single_mem_supported ℤ 1 hσ)
        (sub_mem (hs _ h1) (hs _ h0))) (by
          rw [map_sub, map_sub, hp _ h0, hp _ h1, chainBoundary,
            EdgeTwist.boundary_single_ends]
          simp [EdgeTwist.trivial])
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h => (hσ h).elim⟩
  choose F hF using h
  exact ⟨P, F, hF⟩

private lemma periodZero (hQ : RationallyAcyclic X) (η : SingularSimplex X 2 → ℤ)
    (hη : (EdgeTwist.trivial X ℤ).coboundary 2 η = 0)
    (z : Cn X 2) (hz : bd 1 z = 0) : linearCombination ℤ η z = 0 := by
  obtain ⟨N, hN, w, hw⟩ := Portfolio07Top.torsion hQ z hz
  have he := congrArg (linearCombination ℤ η) hw
  change linearCombination ℤ η (chainBoundary X ℤ 2 w) = _ at he
  rw [chainBoundary, EdgeTwist.linearCombination_boundary, hη, map_smul, smul_eq_mul] at he
  exact (mul_eq_zero.mp (by simpa using he.symm : N * linearCombination ℤ η z = 0)).resolve_left
    hN.ne'

private lemma restrictionExact [PathConnectedSpace B] (hd : Kills B d) (hQ : RationallyAcyclic X)
    (η : SingularSimplex X 2 → ℤ) (hη : (EdgeTwist.trivial X ℤ).coboundary 2 η = 0) :
    ∃ v : SingularSimplex X 1 → ℤ, ∀ σ : SingularSimplex X 2, range σ ⊆ B →
      d • η σ = (EdgeTwist.trivial X ℤ).coboundary 1 v σ := by
  obtain ⟨P, F, hF⟩ := triangles hd
  refine ⟨fun e => linearCombination ℤ η (F e), fun σ hσ => ?_⟩
  let z : Cn X 2 := d • single σ 1 - (F (σ.face 0) - F (σ.face 1) + F (σ.face 2))
  have hf (i : Fin 3) : range (σ.face i) ⊆ B :=
    (range_comp_subset_range _ σ).trans hσ
  have hv : ∀ (i : Fin 3) (j : Fin 2),
      σ.face i (simplexVertex j) = σ (simplexVertex (i.succAbove j)) := fun i j => by
    simp [SingularSimplex.face, simplexVertex]
  have hz : bd 1 z = 0 := by
    simp only [z, map_add, map_sub, hF _ (hf _), hv, map_smul, ← smul_sub, ← smul_add]
    rw [show bd 1 (single σ 1) - _ = 0 from ?_, smul_zero]
    simp [bd, chainBoundary, EdgeTwist.boundary, trivial_height, Fin.sum_univ_three, Fin.succAbove]
    abel
  have hp := periodZero hQ η hη z hz
  rw [EdgeTwist.trivial_coboundary_one]
  simpa only [z, map_sub, map_add, map_smul, linearCombination_single, one_smul, sub_eq_zero] using hp

private lemma killsKernel [T2Space X] [CompactSpace X]
    (hX : IsTopologicalManifoldWithBoundary 4 X) [PathConnectedSpace (manifoldBoundary 4 X)]
    (hQ : RationallyAcyclic X) (μ : Cn X 4)
    (hμ : bd 3 μ ∈ twistedWithin ℤ (manifoldBoundary 4 X) 3)
    (hgen : ∀ x, IsLocalGenerator (manifoldBoundary 4 X) x μ)
    (hd : Kills (manifoldBoundary 4 X) d) (x : H₁ (manifoldBoundary 4 X))
    (hx : induced (subtypeInclusion (manifoldBoundary 4 X)) x = 0) : d • x = 0 := by
  let A := manifoldBoundary 4 X
  let θ := EdgeTwist.trivial X ℤ
  have hac := (EdgeTwist.trivial (↥(univ : Set X)) ℤ).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    hX isOpen_univ hμ (fun x _ => hgen x)
  obtain ⟨c,rfl⟩ := onto x
  rw [natural] at hx
  obtain ⟨t,ht⟩ := (bounds _).mp hx
  have htA : bd 1 t ∈ twistedWithin ℤ A 1 := ht.symm ▸ supported A c.val
  obtain ⟨η, hη, w, hw⟩ := EdgeTwist.exists_relCap_sub_eq_boundary hμ hac
    (show 2 + (1 + 1) = 3 + 1 from rfl) htA
  obtain ⟨v,hv⟩ := restrictionExact hd hQ η hη
  have h0 := θ.cap_eq_zero (show 2 + 1 = 3 from rfl)
    (φ := d • η - θ.coboundary 1 v) (fun σ h => sub_eq_zero.mpr (hv σ h)) hμ
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, map_smul, LinearMap.smul_apply] at h0
  have h₁ : bd 1 (θ.cap (show 2 + 2 = 4 from rfl) η μ) =
      θ.cap (show 2 + 1 = 3 from rfl) η (bd 3 μ) := by
    have hh := θ.boundary_cap (m := 1) η μ
    simp only [θ, EdgeTwist.trivial_inv, hη, map_zero, LinearMap.zero_apply, sub_zero,
      even_two.neg_one_pow, one_smul] at hh
    exact hh
  have h₂ : bd 1 (θ.cap (show 1 + 2 = 3 from rfl) v (bd 3 μ)) =
      d • θ.cap (show 2 + 1 = 3 from rfl) η (bd 3 μ) := by
    rw [h0]
    have hh := θ.boundary_cap (m := 1) v (bd 3 μ)
    simp only [bd, chainBoundary, θ, EdgeTwist.trivial_inv, EdgeTwist.boundary_boundary,
      map_zero, zero_sub, pow_one, neg_one_smul, neg_neg] at hh
    exact hh
  have hm := sub_mem (θ.cap_mem_within (show 1 + 2 = 3 from rfl) v hμ)
    (Submodule.smul_mem _ d hw)
  obtain ⟨s,hs⟩ := exists_pushTwisted_eq hm
  rw [← map_zsmul, bounds]
  refine ⟨s,pushTwisted_subtype_injective A ?_⟩
  change pushTwisted ℤ (subtypeInclusion A) 1 (chainBoundary A ℤ 1 s) =
    pushTwisted ℤ (subtypeInclusion A) 1 (d • c.val)
  rw [chainBoundary_pushTwisted, hs, map_sub, map_smul, map_smul, map_sub, map_sub,
    h₂, h₁, ht, chainBoundary, EdgeTwist.boundary_boundary]
  change _ - d • (_ - pushTwisted ℤ (subtypeInclusion A) 1 c.val - 0) = _
  rw [sub_zero, smul_sub, sub_sub_cancel]

private lemma evalClosed [NeZero n] (μ : ZMod n ≃+ H₁ X)
    {f : SingularSimplex X 1 → ℤ} (hf : (D X).coboundary 1 f = 0) (z : Cycles X) :
    linearCombination ℤ f z.val = 0 := by
  have ht : cls ((n : ℤ) • z) = 0 := by
    obtain ⟨x, hx⟩ := μ.surjective (cls z)
    rw [map_zsmul, ← hx, ← map_zsmul, natCast_zsmul, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, map_zero]
  obtain ⟨w, hw⟩ := (bounds _).mp ht
  have hv : (n : ℤ) • linearCombination ℤ f z.val = 0 := by
    rw [← map_smul]
    change linearCombination ℤ f (((n : ℤ) • z : Cycles X).val) = 0
    rw [← hw, (D X).linearCombination_boundary, hf]
    simp
  rw [zsmul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne n))

/-- Closing edges by paths to a common point gives a retraction onto cycles. -/
private lemma project [PathConnectedSpace X] :
    ∃ π : TwistedChains X ℤ 1 →ₗ[ℤ] Cycles X, ∀ z : Cycles X, π z.val = z := by
  let b := Classical.arbitrary X
  let P (x : X) : TwistedChains X ℤ 1 := single (Hurewicz.pathSimplex
    (PathConnectedSpace.somePath b x)) 1
  let R : TwistedChains X ℤ 0 →ₗ[ℤ] TwistedChains X ℤ 1 :=
    linearCombination ℤ (fun σ => P (σ (simplexVertex 0)))
  let J : TwistedChains X ℤ 1 →ₗ[ℤ] TwistedChains X ℤ 1 :=
    LinearMap.id - R.comp ((D X).boundary 0)
  have hJ : ∀ c, J c ∈ Cycles X := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
    | single σ a =>
      rw [← smul_single_one σ a, map_smul]
      apply Submodule.smul_mem
      simp only [LinearMap.mem_ker, J, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      rw [map_sub, EdgeTwist.boundary_single_ends]
      have hterm (x : X) : (D X).boundary 0 (P x) =
          single (ContinuousMap.const _ x) 1 - single (ContinuousMap.const _ b) 1 :=
        trivial_boundary_pathSimplex _
      have hu : ((D X).val σ : ℤ) = 1 := rfl
      rw [hu, one_smul, map_sub, map_sub]
      simp only [R, linearCombination_single, one_smul, ContinuousMap.const_apply, hterm]
      abel
  refine ⟨J.codRestrict _ hJ, fun z => Subtype.ext ?_⟩
  change z.val - R ((D X).boundary 0 z.val) = _
  rw [show (D X).boundary 0 z.val = 0 from z.prop, map_zero, sub_zero]

/-- An integral lift of the chosen one-cocycle modulo n. -/
private lemma lift [PathConnectedSpace X] [NeZero n] (χ : H₁ X →+ ZMod n) :
    ∃ g : SingularSimplex X 1 → ℤ,
      ∀ z : Cycles X, ((linearCombination ℤ g z.val : ℤ) : ZMod n) = χ (cls z) := by
  obtain ⟨π,hπ⟩ := project (X := X)
  let f := χ.comp (cls.comp π.toAddMonoidHom)
  let g (σ : SingularSimplex X 1) : ℤ := (f (single σ 1)).val
  have h : ∀ c, ((linearCombination ℤ g c : ℤ) : ZMod n) = f c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Int.cast_add, map_add, ha, hb]
    | single σ a =>
      rw [← smul_single_one σ a, map_zsmul, map_zsmul, linearCombination_single, one_smul]
      simp [zsmul_eq_mul, g]
  exact ⟨g, fun z => (h _).trans (congrArg (fun y => χ (cls y)) (hπ z))⟩

private lemma bockstein [PathConnectedSpace X] [NeZero n] (χ : H₁ X →+ ZMod n) :
    ∃ (g : SingularSimplex X 1 → ℤ) (η : SingularSimplex X 2 → ℤ),
      (D X).coboundary 2 η = 0 ∧ (D X).coboundary 1 g = (n : ℤ) • η ∧
      ∀ z : Cycles X, ((linearCombination ℤ g z.val : ℤ) : ZMod n) = χ (cls z) := by
  obtain ⟨g, hg⟩ := lift χ
  have hd (σ : SingularSimplex X 2) : (n : ℤ) ∣ (D X).coboundary 1 g σ := by
    let z : Cycles X := ⟨(D X).boundary 1 (single σ 1), (D X).boundary_boundary _⟩
    have hz : cls z = 0 := (bounds z).mpr ⟨single σ 1, rfl⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change ((linearCombination ℤ g z.val : ℤ) : ZMod n) = 0
    rw [hg, hz, map_zero]
  choose η hη using hd
  have he : (D X).coboundary 1 g = (n : ℤ) • η := funext hη
  have hc : (D X).coboundary 2 η = 0 := by
    have hh := (D X).coboundary_coboundary g
    rw [he, map_smul] at hh
    exact (smul_eq_zero.mp hh).resolve_left (Int.natCast_ne_zero.mpr (NeZero.ne n))
  exact ⟨g,η,hc,he,hg⟩

private lemma pushCap {Y : Type} [TopologicalSpace Y] (i : C(X,Y))
    (η : SingularSimplex Y 2 → ℤ) (ν : Cn X 3) :
    pushTwisted ℤ i 1 ((D X).cap (show 2 + 1 = 3 from rfl) (fun σ => η (i.comp σ)) ν) =
      (D Y).cap (show 2 + 1 = 3 from rfl) η (pushTwisted ℤ i 3 ν) := by
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,map_add,ha,hb]
  | single σ a =>
    rw [← smul_single_one σ a, map_smul, map_smul, map_smul, map_smul,
      pushTwisted_single, EdgeTwist.cap_single, EdgeTwist.cap_single,
      EdgeTwist.realize_single, EdgeTwist.realize_single, map_smul, map_smul, map_smul,
      pushTwisted_single]
    simp only [D,trivial_height]
    rfl

private lemma pushEval {Y : Type} [TopologicalSpace Y] (i : C(X,Y))
    (g : SingularSimplex Y 1 → ℤ) (z : Cn X 1) :
    linearCombination ℤ (fun σ => g (i.comp σ)) z =
      linearCombination ℤ g (pushTwisted ℤ i 1 z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single σ a => rw [pushTwisted_single, linearCombination_single, linearCombination_single]

private lemma evalDivisible [NeZero n] (μ : ZMod n ≃+ H₁ X)
    {g v : SingularSimplex X 1 → ℤ} (r : ℕ)
    (h : (D X).coboundary 1 (d • g - (r : ℤ) • v) = 0) (z : Cycles X) :
    d • ((linearCombination ℤ g z.val : ℤ) : ZMod r) = 0 := by
  have he := evalClosed μ h z
  have hv : linearCombination ℤ (d • g - (r : ℤ) • v) z.val =
      d * linearCombination ℤ g z.val - (r : ℤ) * linearCombination ℤ v z.val := by
    simp only [linearCombination_apply, sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv,sub_eq_zero] at he
  rw [zsmul_eq_mul, ← Int.cast_mul, he]
  simp

/-- A character on the filling restricts on the boundary to the inverse
Bockstein of a cycle in the kernel. Killing the kernel kills that character. -/
private lemma killsCharacter [T2Space B] [CompactSpace B] [PathConnectedSpace X]
    [NeZero n] (μ : ZMod n ≃+ H₁ B) (u : Cn X 4) (ν : Cn B 3) (hν : Fundamental ν)
    (hu : (D X).boundary 3 u = pushTwisted ℤ (subtypeInclusion B) 3 ν)
    (hd : ∀ x, induced (subtypeInclusion B) x = 0 → d • x = 0)
    (r : ℕ) [NeZero r] (χ : H₁ X →+ ZMod r) (x : H₁ B) :
    χ (d • induced (subtypeInclusion B) x) = 0 := by
  let i := subtypeInclusion B
  obtain ⟨g,η,hη,hg,hev⟩ := bockstein χ
  let g' := fun σ : SingularSimplex B 1 => g (i.comp σ)
  let η' := fun σ : SingularSimplex B 2 => η (i.comp σ)
  have hη' : (D B).coboundary 2 η' = 0 := by
    change ((D X).comap i).coboundary 2 (fun σ => η (i.comp σ)) = 0
    rw [EdgeTwist.coboundary_comap,hη]; rfl
  have hg' : (D B).coboundary 1 g' = (r : ℤ) • η' := by
    change ((D X).comap i).coboundary 1 (fun σ => g (i.comp σ)) = _
    rw [EdgeTwist.coboundary_comap,hg]; rfl
  obtain ⟨hB, hE, h0, hgen⟩ := hν
  let c : Cycles B := ⟨(D B).cap (show 2 + 1 = 3 from rfl) η' ν, by
    rw [LinearMap.mem_ker, EdgeTwist.boundary_cap, D, EdgeTwist.trivial_inv, h0,
      hη', map_zero, map_zero, LinearMap.zero_apply, sub_zero, smul_zero]⟩
  have hc : induced i (cls c) = 0 := by
    rw [natural, bounds]
    refine ⟨(D X).cap (show 2 + 2 = 4 from rfl) η u,?_⟩
    change _ = pushTwisted ℤ i 1 ((D B).cap _ (fun σ => η (i.comp σ)) ν)
    rw [pushCap, ← hu, EdgeTwist.boundary_cap]
    simp [D, hη]
  have hm : (D B).boundary 2 ν ∈ twistedWithin ℤ (manifoldBoundary 3 B) 2 := by
    rw [h0]; exact zero_mem _
  have ha := (D (↥(Set.univ : Set B))).capTheory_isAcyclicOn_univ_of_isLocalGenerator hB
    isOpen_univ hm (fun y _ => by rw [hE]; exact hgen y)
  have hp : (D B).cap (show 2 + 1 = 3 from rfl) (d • η') ν ∈ LinearMap.range ((D B).boundary 1) := by
    rw [map_smul, LinearMap.smul_apply]
    exact (bounds (d • c)).mp (by rw [map_zsmul]; exact hd _ hc)
  obtain ⟨v, hv⟩ := EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary h0 ha
    (show 1 + 1 + 1 = 2 + 1 from rfl) (φ := d • η') (by rw [map_smul,hη',smul_zero]) hp
  have hh : (D B).coboundary 1 (d • g' - (r : ℤ) • v) = 0 := by
    rw [map_sub,map_smul,map_smul,hg',hv,smul_comm,sub_self]
  obtain ⟨z, rfl⟩ := onto x
  rw [map_zsmul, natural, ← hev]
  change d • ((linearCombination ℤ g (pushTwisted ℤ i 1 z.val) : ℤ) : ZMod r) = 0
  rw [← pushEval]
  exact evalDivisible μ r hh z

private lemma separated {G : Type} [AddCommGroup G] [Finite G] (x : G)
    (h : ∀ (r : ℕ) [NeZero r] (χ : G →+ ZMod r), χ x = 0) : x = 0 := by
  obtain ⟨ι,_,l,hl,⟨u⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  apply u.injective
  rw [map_zero]
  apply DirectSum.ext_component ℤ
  intro j
  rw [map_zero]
  have : NeZero (l j) := ⟨by have := hl j; omega⟩
  exact h _ ((DirectSum.component ℤ ι (fun a => ZMod (l a)) j).toAddMonoidHom.comp u.toAddMonoidHom)

/-- Compare annihilators in both directions. Cyclicity makes each
annihilator bound sharp, even when the filling has additional torsion. -/
private lemma arithmetic {G : Type} [AddCommGroup G] [Finite G] [NeZero n] (i : ZMod n →+ G)
    (h₁ : ∀ d : ℤ, (∀ x, d • i x = 0) → ∀ y, i y = 0 → d • y = 0)
    (h₂ : ∀ d : ℤ, (∀ x, i x = 0 → d • x = 0) → ∀ y, d • i y = 0) :
    Nat.card i.ker * Nat.card i.ker = n := by
  let k := Nat.card i.ker
  let s := Nat.card i.range
  have hk : 0 < k := Nat.card_pos
  have hs : 0 < s := Nat.card_pos
  have hks : k * s = n := by
    have he : i.ker.index = s := by
      rw [AddSubgroup.index_eq_card]
      exact Nat.card_congr (QuotientAddGroup.quotientKerEquivRange i).toEquiv
    change Nat.card i.ker * s = n
    rw [← he, AddSubgroup.card_mul_index, Nat.card_eq_fintype_card,ZMod.card]
  have step (m : ℕ) (hm : 0 < m) (ha : ∀ x, (m : ℤ) • i x = 0)
      (hb : ∀ y, i y = 0 → (m : ℤ) • y = 0) : k * s ≤ m * m := by
    have hy := hb ((m : ℤ) • 1) (by rw [map_zsmul]; exact ha 1)
    rw [natCast_zsmul, natCast_zsmul, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hy
    rw [hks]
    exact Nat.le_of_dvd (Nat.mul_pos hm hm) hy
  have hkill : ∀ x, i x = 0 → (k : ℤ) • x = 0 := by
    intro x hx
    rw [natCast_zsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨x,hx⟩ : i.ker)))
  have skill : ∀ x, (s : ℤ) • i x = 0 := by
    intro x
    rw [natCast_zsmul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := i.rangeRestrict x))
  have le₁ := Nat.le_of_mul_le_mul_left (step k hk (h₂ _ hkill) hkill) hk
  have le₂ := Nat.le_of_mul_le_mul_right (step s hs skill (h₁ _ skill)) hs
  change k * k = n
  exact (congrArg (k * ·) (le_antisymm le₂ le₁)).trans hks

private lemma geom [PathConnectedSpace X] [T2Space X] [CompactSpace X] [Finite (H₁ X)]
    (hX : IsTopologicalManifoldWithBoundary 4 X) [PathConnectedSpace (manifoldBoundary 4 X)]
    (hQ : RationallyAcyclic X) [NeZero n] (μ : ZMod n ≃+ H₁ (manifoldBoundary 4 X))
    (u : Cn X 4) (ν : Cn (manifoldBoundary 4 X) 3)
    (hg : ∀ x, IsLocalGenerator (manifoldBoundary 4 X) x u) (hν : Fundamental ν)
    (hu : (D X).boundary 3 u = pushTwisted ℤ (subtypeInclusion (manifoldBoundary 4 X)) 3 ν) :
    let i := (induced (subtypeInclusion (manifoldBoundary 4 X))).comp μ.toAddMonoidHom
    Nat.card i.ker * Nat.card i.ker = n := by
  let A := manifoldBoundary 4 X
  have : CompactSpace A := compactSpace_manifoldBoundary
  have hm : bd 3 u ∈ twistedWithin ℤ A 3 := hu.symm ▸ supported _ ν
  apply arithmetic
  · intro d hd y hy
    apply μ.injective
    rw [map_zsmul,map_zero]
    apply killsKernel hX hQ u hm hg _ _ hy
    apply killsImage
    intro x
    obtain ⟨x,rfl⟩ := μ.surjective x
    exact hd x
  · intro d hd y
    apply separated
    intro r _ χ
    refine killsCharacter μ u ν hν hu ?_ r χ (μ y)
    intro x hx
    obtain ⟨x,rfl⟩ := μ.surjective x
    rw [← map_zsmul, hd x hx, map_zero]

theorem cyclicKernel : CyclicKernel_Stmt := by
  intro W _ _ _ _ _ hconn hQ n _ m
  have : PathConnectedSpace W := Pillar3.pathConnectedSpace_of_chartedSpace
  have : Finite (H₁ W) := finiteH1Resolved W hQ
  have hb := boundaryChain W hQ n m
  unfold Boundary at hb hconn m
  unfold inclusion at hb ⊢
  unfold Boundary
  revert hb
  revert m
  rw [← manifoldBoundary_eq_boundary] at hconn ⊢
  rintro m ⟨u,ν,hg,hν,hu⟩
  exact geom manifold4 hQ m u ν hg hν hu

theorem metabolizer : Metabolizer_Stmt := by
  intro W _ _ _ _ _ hconn hQ n _ m i
  have : Finite (H₁ W) := finiteH1Resolved W hQ
  have hc : CompactSpace (Boundary W) := by
    unfold Boundary
    rw [← manifoldBoundary_eq_boundary]
    exact compactSpace_manifoldBoundary
  have ht : T2Space (Boundary W) := by unfold Boundary; infer_instance
  obtain ⟨u,ν,hg,hν,hu⟩ := boundaryChain W hQ n m
  obtain ⟨q,hq,hr,-⟩ := Portfolio07Link.cyclic (Boundary W) ν hν n m
  have hl := (cyclicLagFromCard n i (cyclicKernel W hQ n m)).1
  have hunit : IsUnit (q : ZMod n) := (ZMod.isUnit_iff_coprime q n).mpr hq.symm
  refine ⟨u,ν,q,hq,hg,hν,hu,hr,fun x => ?_⟩
  simp only [Pillar5.lensLinkingForm_eq_zero_iff, mul_assoc, hunit.mul_right_eq_zero]
  exact hl x

theorem half : Half_Stmt := by
  intro n _ μ W _ _ _ _ _ hQ e
  have : PathConnectedSpace (Lens n) := Pillar2.pathConnectedSpace_lens n
  let X := Boundary W
  have hconn : PathConnectedSpace (Boundary W) := e.surjective.pathConnectedSpace e.continuous
  let i : C(Lens n,X) := ⟨e,e.continuous⟩
  let j : C(X,Lens n) := ⟨e.symm,e.symm.continuous⟩
  have hi : j.comp i = ContinuousMap.id _ := ContinuousMap.ext fun x => e.symm_apply_apply x
  have hj : i.comp j = ContinuousMap.id _ := ContinuousMap.ext fun x => e.apply_symm_apply x
  let iso : H₁ (Lens n) ≃+ H₁ X := {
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
  have he : MarkedMap e μ = (induced (inclusion W)).comp (μ.trans iso).toAddMonoidHom := by
    ext x
    exact singularHomologyMap_comp (n := 1) (inclusion W) i (μ x)
  rw [he]
  exact cyclicKernel W hQ n (μ.trans iso)

theorem duality : Duality_Stmt := by
  exact fun n _ μ => dualityFromHalfOrder n μ (half n μ)

theorem square : Square_Stmt := by
  intro n _ hb
  obtain ⟨h,hh⟩ := hurewiczExists
  obtain ⟨μ,-⟩ := (lensTopology h hh).1 n
  obtain ⟨W,_,_,_,_,_,hQ,⟨e⟩⟩ := hb
  exact ⟨_,(half n μ W hQ e).symm⟩

end Frontier.Portfolio07Half
