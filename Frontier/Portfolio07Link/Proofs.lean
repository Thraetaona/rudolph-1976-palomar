module

public import Frontier.Portfolio07Link.Statements
public import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000

noncomputable section
namespace Frontier.Portfolio07Link

open Canon Finsupp Frontier.Review07LensCobordism Frontier.Neon07LensCobordism

variable {X : Type} [TopologicalSpace X] {n : ℕ}

lemma onto : Function.Surjective (cls (X := X)) := by
  intro x
  obtain ⟨a, rfl⟩ := cycleClass_surjective (n := 0) x
  have ha : (D X).boundary 0 (scalarChain ℤ 1 a.val) = 0 := by
    rw [D, boundary_scalarChain, show singularBoundary X 0 a.val = 0 from a.2, map_zero]
  refine ⟨⟨_, ha⟩, congrArg (cycleClass X 0) (Subtype.ext ?_)⟩
  exact ofTwistedInt_scalarChain a.val

lemma bounds (z : Cycles X) :
    cls z = 0 ↔ ∃ w, (D X).boundary 1 w = z.val := by
  let a : singularCycles X 0 := ⟨ofTwistedInt 1 z.val, by
    change singularBoundary X 0 _ = 0
    rw [singularBoundary_ofTwistedInt, show chainBoundary X ℤ 0 z.val = 0 from z.prop, map_zero]⟩
  change cycleClass X 0 a = 0 ↔ _
  rw [cycleClass_eq_zero_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨scalarChain ℤ 2 w, by rw [D, boundary_scalarChain, hw]; exact scalarChain_ofTwistedInt _⟩
  · rintro ⟨w, hw⟩
    refine ⟨ofTwistedInt 2 w, ?_⟩
    rw [singularBoundary_ofTwistedInt, show chainBoundary X ℤ 1 w = z.val from hw]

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

theorem independence : Independence_Stmt := by
  intro X _ _ _ ν hν n _ μ x g f hg hf z
  obtain ⟨hX, hB, hd, hgen⟩ := hν
  obtain ⟨η, hη, hδ, c, hc, hcx⟩ := hg
  obtain ⟨ξ, hξ, hδ', b, hb, hbx⟩ := hf
  have hm : (D X).boundary 2 ν ∈ twistedWithin ℤ (manifoldBoundary 3 X) 2 := by
    rw [hd]; exact zero_mem _
  have ha := (D (↥(Set.univ : Set X))).capTheory_isAcyclicOn_univ_of_isLocalGenerator hX
    isOpen_univ hm (fun y _ => by rw [hB]; exact hgen y)
  have ht := (bounds (c-b)).mp (by rw [map_sub, hcx, hbx, sub_self])
  have hp : (D X).cap (show 2 + 1 = 3 from rfl) (η-ξ) ν ∈ LinearMap.range ((D X).boundary 1) := by
    rw [map_sub, LinearMap.sub_apply, ← hc, ← hb]
    exact ht
  obtain ⟨v, hv⟩ := EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary hd ha
    (show 1 + 1 + 1 = 2 + 1 from rfl) (φ := η-ξ) (by rw [map_sub, hη, hξ, sub_self]) hp
  have hh : (D X).coboundary 1 (g - f - (n : ℤ) • v) = 0 := by
    rw [map_sub, map_sub, map_smul, hδ, hδ', hv, smul_sub, sub_self]
  have he := evalClosed μ hh z
  have hv' : linearCombination ℤ (g - f - (n : ℤ) • v) z.val =
      linearCombination ℤ g z.val - linearCombination ℤ f z.val -
        (n : ℤ) * linearCombination ℤ v z.val := by
    simp only [linearCombination_apply, sum, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hv', sub_eq_zero] at he
  rw [← sub_eq_zero, ← Int.cast_sub, he]
  simp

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

/-- An integral lift of the tautological one-cocycle modulo n. -/
private lemma lift [PathConnectedSpace X] [NeZero n] (μ : ZMod n ≃+ H₁ X) :
    ∃ g : SingularSimplex X 1 → ℤ,
      ∀ z : Cycles X, ((linearCombination ℤ g z.val : ℤ) : ZMod n) = μ.symm (cls z) := by
  obtain ⟨π,hπ⟩ := project (X := X)
  let f := μ.symm.toAddMonoidHom.comp (cls.comp π.toAddMonoidHom)
  let g (σ : SingularSimplex X 1) : ℤ := (f (single σ 1)).val
  have h : ∀ c, ((linearCombination ℤ g c : ℤ) : ZMod n) = f c := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Int.cast_add, map_add, ha, hb]
    | single σ a =>
      rw [← smul_single_one σ a, map_zsmul, map_zsmul, linearCombination_single, one_smul]
      simp [zsmul_eq_mul, g]
  exact ⟨g, fun z => (h _).trans (congrArg (fun y => μ.symm (cls y)) (hπ z))⟩

private lemma dualExists [PathConnectedSpace X] [NeZero n] (μ : ZMod n ≃+ H₁ X)
    {ν : TwistedChains X ℤ 3} (hν : Fundamental ν) :
    ∃ (a : ZMod n) (g : SingularSimplex X 1 → ℤ), Dual ν n (μ a) g ∧
      ∀ z : Cycles X, ((linearCombination ℤ g z.val : ℤ) : ZMod n) = μ.symm (cls z) := by
  obtain ⟨g, hg⟩ := lift μ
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
  let c : Cycles X := ⟨(D X).cap (show 2 + 1 = 3 from rfl) η ν, by
    rw [LinearMap.mem_ker, EdgeTwist.boundary_cap, D, EdgeTwist.trivial_inv, hν.2.2.1,
      hc, map_zero, map_zero, LinearMap.zero_apply, sub_zero, smul_zero]⟩
  exact ⟨μ.symm (cls c), g, ⟨η,hc,he,c,rfl,(μ.apply_symm_apply _).symm⟩, hg⟩

private lemma dualMul (μ : ZMod n ≃+ H₁ X) {ν : TwistedChains X ℤ 3}
    {x : ZMod n} {g : SingularSimplex X 1 → ℤ} (h : Dual ν n (μ x) g) (k : ℤ) :
    Dual ν n (μ ((k : ZMod n) * x)) (k • g) := by
  obtain ⟨η, hη, hδ, c, hc, hcx⟩ := h
  refine ⟨k • η, by rw [map_smul, hη, smul_zero], by rw [map_smul, hδ, smul_comm], k • c, ?_, ?_⟩
  · rw [map_smul, LinearMap.smul_apply, ← hc]
    rfl
  · rw [map_zsmul, hcx, ← map_zsmul, zsmul_eq_mul]

private lemma evalMul (k : ℤ) (g : SingularSimplex X 1 → ℤ) (z : Cycles X) :
    linearCombination ℤ (k • g) z.val = k * linearCombination ℤ g z.val := by
  simp only [linearCombination_apply, sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

private lemma frac [NeZero n] {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n)) :
    (QuotientAddGroup.mk ((a : ℚ) / (n : ℚ)) : QModZ) =
      QuotientAddGroup.mk ((b : ℚ) / (n : ℚ)) := by
  have h' : (n : ℤ) ∣ a - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]
  obtain ⟨k, hk⟩ := h'
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-k, ?_⟩)
  have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hs : (a : ℚ) - b = (n : ℚ) * k := by exact_mod_cast hk
  rw [zsmul_eq_mul, Int.cast_neg, mul_one]
  field_simp
  linarith

theorem cyclic : Cyclic_Stmt := by
  intro X _ _ _ _ ν hν n _ μ
  obtain ⟨a, g, hd, hg⟩ := dualExists μ hν
  have hmul (x : ZMod n) : Dual ν n (μ (x * a)) ((x.val : ℤ) • g) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using dualMul μ hd x.val
  have hinj : Function.Injective (fun x => x * a) := by
    intro x y h
    change x * a = y * a at h
    obtain ⟨z, hz⟩ := onto (μ 1)
    have eq := independence X ν hν n μ _ _ _ (hmul x)
      (show Dual ν n (μ (x*a)) ((y.val : ℤ) • g) from h.symm ▸ hmul y) z
    simpa only [evalMul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      hg, hz, μ.symm_apply_apply, mul_one] using eq
  obtain ⟨r, hr⟩ := (Finite.surjective_of_injective hinj) 1
  change r * a = 1 at hr
  have hc : Nat.Coprime n r.val := ((ZMod.isUnit_iff_coprime r.val n).mp
    (by rw [ZMod.natCast_zmod_val]; exact ⟨⟨r, a, hr, (mul_comm a r).trans hr⟩, rfl⟩)).symm
  refine ⟨r.val, hc, ?_, ?_⟩
  · have hgg (x : ZMod n) : Dual ν n (μ x) (((r*x).val : ℤ) • g) := by
      have hh := hmul (r * x)
      rw [mul_right_comm, hr, one_mul] at hh
      exact hh
    refine ⟨onto, fun x => ⟨_, hgg x⟩, fun x f hf c => ?_⟩
    have hh := independence X ν hν n μ _ _ _ hf (hgg x) c
    rw [evalMul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, hg] at hh
    change (QuotientAddGroup.mk (((((r.val : ZMod n) * x * μ.symm (cls c)).val) : ℚ) / (n : ℚ)) :
      QModZ) = _
    rw [ZMod.natCast_zmod_val]
    let b : ℤ := (r*x*μ.symm (cls c)).val
    have he := frac (n := n) (a := b) (b := linearCombination ℤ f c.val)
      (by rw [hh]; simp [b])
    simpa only [b, Int.cast_natCast] using he
  · constructor
    · intro h
      by_contra hn
      exact linkingWittMetabolic.2.1 n r.val hc hn h
    · rintro ⟨m, rfl⟩
      have : NeZero m := ⟨fun he => NeZero.ne (m*m) (by rw [he, zero_mul])⟩
      exact linkingWittMetabolic.1 m r.val hc

theorem lensSixteen : LensSixteen_Stmt := by
  intro X _ _ _ ν hν e
  have : PathConnectedSpace X := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨h, hh⟩ := hurewiczExists
  obtain ⟨μ, hμ⟩ := (lensTopology h hh).1 16
  let f : C(Lens 16,X) := ⟨e,e.continuous⟩
  let g : C(X,Lens 16) := ⟨e.symm,e.symm.continuous⟩
  have hf : g.comp f = ContinuousMap.id _ := ContinuousMap.ext fun x => e.symm_apply_apply x
  have hg : f.comp g = ContinuousMap.id _ := ContinuousMap.ext fun x => e.apply_symm_apply x
  let iso : H₁ (Lens 16) ≃+ H₁ X := {
    toFun := induced f
    invFun := induced g
    left_inv x := by
      have hh := singularHomologyMap_comp (n := 1) g f x
      rw [hf] at hh
      exact hh.symm.trans (singularHomologyMap_id x)
    right_inv x := by
      have hh := singularHomologyMap_comp (n := 1) f g x
      rw [hg] at hh
      exact hh.symm.trans (singularHomologyMap_id x)
    map_add' := map_add _ }
  obtain ⟨q, hq, hr, hm⟩ := cyclic X ν hν 16 (μ.trans iso)
  exact ⟨h, μ, μ.trans iso, q, hq, hh, hμ, fun _ => rfl, hr, hm.mpr ⟨4, rfl⟩⟩

end Frontier.Portfolio07Link
