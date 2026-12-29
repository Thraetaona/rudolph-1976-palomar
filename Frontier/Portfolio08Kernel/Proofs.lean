module

public import Frontier.Portfolio08Kernel.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

noncomputable section
namespace Frontier.Portfolio08Kernel
open Canon Frontier.Review07LensCobordism Frontier.Portfolio07Link
open Frontier.Portfolio02Characters Frontier.Portfolio08Link Frontier.Portfolio08Extension
open Finsupp Set Topology FurtherTheory.CassonGordonTau

variable {X : Type} [TopologicalSpace X] {k n : ℕ}

-- The local boundary calculation, push and cap formulas are adapted from
-- Portfolio07Half. Here the input at b is only a local orientation near b.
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

private lemma localBoundary {B : Set X} (b : B) (z : Cn B 3) (t : Cn X 4)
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
  have hA : IsTopologicalManifoldWithBoundary 3 A := hX.isTopologicalManifoldWithBoundary_boundary
  have he : manifoldBoundary 3 A = ∅ :=
    manifoldBoundary_eq_empty_iff.mpr hX.manifoldInterior_boundary_eq_univ
  refine ⟨hA, he, h0, fun b => ?_⟩
  obtain ⟨U,hU,v,-,hv⟩ := hA.exists_nhds_isLocalGenerator b
  have hgv := hv b (mem_of_mem_nhds hU)
  rw [he] at hgv
  have hw : chainBoundary X ℤ 2 (pushTwisted ℤ i 3 v) ∈ twistedWithin ℤ {b.val}ᶜ 2 := by
    have hh := hgv.isRelCycle
    rw [IsRelCycle,awayChains_empty_left] at hh
    rw [← chainBoundary_pushTwisted]
    exact pushTwisted_mem_within i (A := {b}ᶜ) (B := {b.val}ᶜ) (fun x hx h => hx (Subtype.ext h)) hh
  obtain ⟨t, ht⟩ := wall hX b.prop (w := pushTwisted ℤ i 3 v) hw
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


theorem inducedCycle : Induced_Stmt := by
  intro X _ _ _ hX u hu
  obtain ⟨ν,hν⟩ := exists_pushTwisted_eq hu.1
  exact ⟨ν,boundaryDegree hX u hu.2 ν hν.symm,hν.symm⟩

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
    (g : SingularSimplex Y k → ℤ) (z : Cn X k) :
    linearCombination ℤ (fun σ => g (i.comp σ)) z =
      linearCombination ℤ g (pushTwisted ℤ i k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single σ a => rw [pushTwisted_single, linearCombination_single, linearCombination_single]

private lemma torsion (hQ : Middle X) (z : Cn X 2)
    (hz : chainBoundary X ℤ 1 z = 0) :
    ∃ N : ℤ, 0 < N ∧ ∃ w : Cn X 3, chainBoundary X ℤ 2 w = N • z := by
  let a : singularCycles X 1 := ⟨ofTwistedInt 2 z, by
    change singularBoundary X 1 _ = 0
    rw [singularBoundary_ofTwistedInt, show (EdgeTwist.trivial X ℤ).boundary 1 z = 0 from hz,
      map_zero]⟩
  obtain ⟨N, hN, hm⟩ := exists_nsmul_eq_zero_of_rationalHomology_eq_zero
    (x := cycleClass X 1 a) (hQ.elim _ _)
  rw [← map_nsmul, cycleClass_eq_zero_iff] at hm
  obtain ⟨w, hw⟩ := hm
  refine ⟨N, by omega, scalarChain ℤ 3 w, ?_⟩
  change (EdgeTwist.trivial X ℤ).boundary _ _ = _
  rw [boundary_scalarChain, hw]
  change scalarChain ℤ 2 (N • ofTwistedInt 2 z) = _
  rw [map_nsmul, scalarChain_ofTwistedInt, natCast_zsmul]

private lemma period (hQ : Middle X) {η : SingularSimplex X 2 → ℤ} (hη : (D X).coboundary 2 η = 0)
    (z : Cn X 2) (hz : (D X).boundary 1 z = 0) : linearCombination ℤ η z = 0 := by
  obtain ⟨N,hN,w,hw⟩ := torsion hQ z hz
  have he := congrArg (linearCombination ℤ η) hw
  rw [chainBoundary,EdgeTwist.linearCombination_boundary,hη,map_smul,smul_eq_mul] at he
  exact (mul_eq_zero.mp (by simpa using he.symm : N * linearCombination ℤ η z = 0)).resolve_left
    hN.ne'

private lemma annihilate (hQ : Middle X) {η : SingularSimplex X 2 → ℤ}
    (hη : (D X).coboundary 2 η = 0)
    {g : SingularSimplex (B X) 1 → ℤ} (hn : 0 < n)
    (hg : (D (B X)).coboundary 1 g = (n:ℤ) • (fun σ => η ((inc X).comp σ)))
    (c : Cycles (B X)) (hc : n • cls c = 0)
    (hd : induced (inc X) (cls c) = 0) : value n g c.val = 0 := by
  obtain ⟨w, hw⟩ := (bounds ((n:ℤ) • c)).mp (by rw [map_zsmul,natCast_zsmul,hc])
  rw [natural] at hd
  obtain ⟨v,hv⟩ := (bounds _).mp hd
  let t := pushTwisted ℤ (inc X) 2 w - (n:ℤ) • v
  have ht : (D X).boundary 1 t = 0 := by
    change chainBoundary X ℤ 1 _ = 0
    rw [show t = _ - _ from rfl,map_sub,← chainBoundary_pushTwisted,map_smul,chainBoundary,
      chainBoundary,hw,hv,Submodule.coe_smul_of_tower,map_smul]
    exact sub_self _
  have hp := period hQ hη t ht
  unfold t at hp
  rw [map_sub,map_smul,← pushEval,sub_eq_zero] at hp
  let η' := fun σ : SingularSimplex (B X) 2 => η ((inc X).comp σ)
  have he := (D (B X)).linearCombination_boundary (k := 1) g w
  rw [hw,hg,Submodule.coe_smul_of_tower,map_smul] at he
  have hs : linearCombination ℤ ((n:ℤ) • η') w = (n:ℤ) • linearCombination ℤ η' w := by
    simp only [linearCombination_apply,sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hx : linearCombination ℤ g c.val = linearCombination ℤ η' w :=
    mul_left_cancel₀ (Int.natCast_ne_zero.mpr hn.ne') (he.trans hs)
  rw [value,hx,show linearCombination ℤ η' w = _ from hp,smul_eq_mul,Int.cast_mul,Int.cast_natCast,
    mul_div_cancel_left₀ _ (by positivity)]
  exact (AddCircle.coe_eq_zero_iff _).mpr ⟨_,zsmul_one _⟩

/-- Every class killed in the filling comes from the restriction of a
degree-two integral cocycle, using the actual induced orientation. -/
private lemma capped [T2Space X] [CompactSpace X] (hX : IsTopologicalManifoldWithBoundary 4 X)
    {u : Cn X 4} (hu : Orientation X u) {ν : Cn (B X) 3} (hν : Fundamental ν)
    (he : (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν)
    {x : H₁ (B X)} (hx : induced (inc X) x = 0) :
    ∃ η, (D X).coboundary 2 η = 0 ∧
      ∃ z : Cycles (B X), z.val = capOne (fun σ => η ((inc X).comp σ)) ν ∧ cls z = x := by
  have : CompactSpace (B X) := compactSpace_manifoldBoundary
  have ha := (D (↥(univ : Set X))).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    hX isOpen_univ hu.1 (fun x _ => hu.2 x)
  obtain ⟨c,hc⟩ := onto x
  rw [← hc,natural] at hx
  obtain ⟨v,hv⟩ := (bounds _).mp hx
  have hm : (D X).boundary 1 v ∈ twistedWithin ℤ (manifoldBoundary 4 X) 1 :=
    hv.symm ▸ supported _ c.val
  obtain ⟨η,hη,w,hw⟩ := EdgeTwist.exists_relCap_sub_eq_boundary hu.1 ha
    (show 2 + (1+1) = 3+1 from rfl) hm
  let ξ := fun σ : SingularSimplex (B X) 2 => η ((inc X).comp σ)
  have hξ : (D (B X)).coboundary 2 ξ = 0 := by
    change ((D X).comap (inc X)).coboundary 2 (fun σ => η ((inc X).comp σ)) = 0
    rw [EdgeTwist.coboundary_comap,hη]; rfl
  let z : Cycles (B X) := ⟨capOne ξ ν,capCycle hν.2.2.1 hξ⟩
  have hz : cls z = x := by
    obtain ⟨s,hs⟩ := exists_pushTwisted_eq hw
    rw [← hc,← sub_eq_zero,← map_sub,bounds]
    refine ⟨s,pushTwisted_subtype_injective _ ?_⟩
    change pushTwisted ℤ (inc X) 1 (chainBoundary (B X) ℤ 1 s) =
      pushTwisted ℤ (inc X) 1 ((D (B X)).cap _ (fun σ => η ((inc X).comp σ)) ν - c.val)
    rw [chainBoundary_pushTwisted,hs,map_sub (pushTwisted ℤ (inc X) 1),pushCap,← he,chainBoundary,map_sub,map_sub,
      EdgeTwist.boundary_boundary,sub_zero,hv,EdgeTwist.boundary_cap]
    simp only [D,EdgeTwist.trivial_inv,hη,map_zero,LinearMap.zero_apply,sub_zero,
      even_two.neg_one_pow,one_smul]
    rfl
  exact ⟨η,hη,z,rfl,hz⟩

variable {A : Type} [AddCommGroup A] [Finite A]

private lemma vanish [T2Space X] [CompactSpace X]
    (hX : IsTopologicalManifoldWithBoundary 4 X) (hQ : Middle X)
    {u : Cn X 4} (hu : Orientation X u) {ν : Cn (B X) 3} (hν : Fundamental ν)
    (he : (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν)
    {i : A →+ H₁ (B X)} {l : A →+ A →+ QZ} (hl : Geometric ν i l)
    {x y : A} (hx : induced (inc X) (i x) = 0) (hy : induced (inc X) (i y) = 0) :
    l x y = 0 := by
  have : CompactSpace (B X) := compactSpace_manifoldBoundary
  obtain ⟨η,hη,z,heq,hz⟩ := capped hX hu hν he hx
  let ξ := fun σ : SingularSimplex (B X) 2 => η ((inc X).comp σ)
  have hξ : (D (B X)).coboundary 2 ξ = 0 := by
    change ((D X).comap (inc X)).coboundary 2 (fun σ => η ((inc X).comp σ)) = 0
    rw [EdgeTwist.coboundary_comap,hη]; rfl
  have hz0 : Nat.card A • cls z = 0 := by rw [hz, ← map_nsmul,killed,map_zero]
  obtain ⟨g,hg⟩ := primitive hν hξ z heq hz0
  obtain ⟨d,hd⟩ := onto (i y)
  rw [hl.2.2 x y _ Nat.card_pos g ⟨ξ,hξ,hg,z,heq,hz⟩ d hd]
  apply annihilate hQ hη Nat.card_pos hg d
  · rw [hd,← map_nsmul,killed,map_zero]
  · rwa [hd]

omit [Finite A] in
private lemma restriction [PathConnectedSpace X] {u : Cn X 4} {ν : Cn (B X) 3}
    (hν : Fundamental ν) (he : (D X).boundary 3 u = pushTwisted ℤ (inc X) 3 ν)
    {i : A →+ H₁ (B X)} (hi : Marks i) {l : A →+ A →+ QZ} (hl : Geometric ν i l)
    [NeZero n] (χ : H₁ X →+ ZMod n) :
    ∃ a, induced (inc X) (i a) = 0 ∧
      ∀ x, l a x = fraction n (χ (induced (inc X) (i x))) := by
  obtain ⟨g,η,hη,hg,hev⟩ := bockstein χ
  let g' := fun σ : SingularSimplex (B X) 1 => g ((inc X).comp σ)
  let ξ := fun σ : SingularSimplex (B X) 2 => η ((inc X).comp σ)
  have hξ : (D (B X)).coboundary 2 ξ = 0 := by
    change ((D X).comap (inc X)).coboundary 2 (fun σ => η ((inc X).comp σ)) = 0
    rw [EdgeTwist.coboundary_comap,hη]; rfl
  have hg' : (D (B X)).coboundary 1 g' = (n:ℤ) • ξ := by
    change ((D X).comap (inc X)).coboundary 1 (fun σ => g ((inc X).comp σ)) = _
    rw [EdgeTwist.coboundary_comap,hg]; rfl
  let f := (fraction n).comp (χ.comp ((induced (inc X)).comp i))
  obtain ⟨a,ha,hl'⟩ := linkOfCharacter hν.2.2.1 hi hl hg' hξ f (by
    intro x z hz
    change value n (fun σ => g ((inc X).comp σ)) z.val = fraction n (χ (induced (inc X) (i x)))
    rw [← hz,natural,← hev,fraction_apply,value,pushEval]
    rfl)
  refine ⟨a,?_, fun x => DFunLike.congr_fun hl' x⟩
  rw [ha,natural,bounds]
  refine ⟨(D X).cap (show 2 + 2 = 4 from rfl) η u,?_⟩
  change _ = pushTwisted ℤ (inc X) 1 ((D (B X)).cap _ (fun σ => η ((inc X).comp σ)) ν)
  rw [pushCap,← he,EdgeTwist.boundary_cap]
  simp [D,hη]

-- Dual size argument after Canon.Bridge.Proofs.CassonGordon.SliceMetabolizer.KernelPerp.
private lemma metabolic {A : Type} [AddCommGroup A] [Finite A]
    (l : A →+ A →+ AddCircle (1 : ℚ))
    (hnd : ∀ a, (∀ b, l a b = 0) → a = 0) (L : AddSubgroup A)
    (h : ∀ x, x ∈ L ↔ ∀ y ∈ L, l x y = 0) : AddMonoidHom.IsMetabolizer l L := by
  refine ⟨inferInstance, fun x hx => (h x).1 hx, ?_⟩
  -- the quotient embeds into the dual of the subgroup
  let f : A ⧸ L →+ L →+ AddCircle (1 : ℚ) :=
    QuotientAddGroup.lift L (AddMonoidHom.mk' (fun a => (l a).comp L.subtype)
        fun a b => by rw [map_add, AddMonoidHom.add_comp])
      fun a ha => AddMonoidHom.ext fun y => (h a).1 ha y.1 y.2
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun q hq => by
    induction q using QuotientAddGroup.induction_on with
    | H a =>
      exact (QuotientAddGroup.eq_zero_iff a).2
        ((h a).2 fun y hy => DFunLike.congr_fun hq ⟨y, hy⟩)
  -- the subgroup embeds into the dual of the quotient
  let g : L →+ A ⧸ L →+ AddCircle (1 : ℚ) :=
    AddMonoidHom.mk' (fun y => QuotientAddGroup.lift L (l y.1) fun a ha => (h y.1).1 y.2 a ha)
      fun a b => by
        refine AddMonoidHom.ext fun q => ?_
        induction q using QuotientAddGroup.induction_on with
        | H c => exact DFunLike.congr_fun (map_add l a.1 b.1) c
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun y hy =>
    Subtype.ext (hnd y.1 fun b => DFunLike.congr_fun hy (b : A ⧸ L))
  obtain ⟨-, hL⟩ := dualSize L
  obtain ⟨-, hQ⟩ := dualSize (A ⧸ L)
  have := (dualSize L).1
  have := (dualSize (A ⧸ L)).1
  rw [pow_two, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup L,
    ((Nat.card_le_card_of_injective f hf).trans hL).antisymm
      ((Nat.card_le_card_of_injective g hg).trans hQ)]

theorem kernel : Kernel_Stmt := by
  intro X _ _ _ _ _ hX hQ u hu ν hν he A _ _ i hi l hl j
  have : CompactSpace (B X) := compactSpace_manifoldBoundary
  obtain ⟨bij,hs⟩ := perfect _ ν hν A i hi l hl
  have : AddGroup.FG (H₁ X) := generation X 4 hX
  have ho : ortho l j.ker := by
    intro x
    constructor
    · exact fun hx y hy => vanish hX hQ hu hν he hl hx hy
    intro h
    have : Finite j.range := Finite.of_surjective j.rangeRestrict j.rangeRestrict_surjective
    have hz : j.rangeRestrict x = 0 := by
      apply separated
      intro r _ χ
      let f := (fraction r).comp χ
      obtain ⟨n,_,ψ,hψ⟩ := finiteExtend j.range.subtype f (by
        rw [AddMonoidHom.ker_eq_bot _ Subtype.val_injective]; exact bot_le)
      obtain ⟨a,ha,hχ⟩ := restriction hν he hi hl ψ
      apply fraction_injective r
      change f (j.rangeRestrict x) = _
      rw [← hψ,map_zero]
      change fraction n (ψ (induced (inc X) (i x))) = 0
      rw [← hχ,hs]; exact h a ha
    exact congrArg Subtype.val hz
  have hmet := metabolic l (fun a ha => bij.1 ((AddMonoidHom.ext ha).trans (map_zero l).symm))
    j.ker ho
  refine ⟨bij,hs,ho,hmet,?_⟩
  apply Nat.mul_right_cancel (Nat.card_pos (α := j.ker))
  rw [← Frontier.Review02Levine.Data.order_product j,← pow_two,hmet.2.2]

theorem filling : Filling_Stmt := by
  intro X _ _ _ _ _ hX hQ u hu A _ _ i hi
  have : CompactSpace (B X) := compactSpace_manifoldBoundary
  obtain ⟨ν,hν,he⟩ := inducedCycle X hX u hu
  obtain ⟨l,hl,-⟩ := linking _ ν hν A i
  obtain ⟨hb,hs,-,hm,-⟩ := kernel X hX hQ u hu ν hν he A i hi l hl
  exact ⟨ν,l,hν,he,hl,hb,hs,hm⟩

end Frontier.Portfolio08Kernel

-- LOCAL ADAPTATION. This proof uses arguments adapted from Quantum topology in Lean
-- for the Rudolph formalization. See ThirdParty/CHANGES.md and ThirdParty/NOTICE.
