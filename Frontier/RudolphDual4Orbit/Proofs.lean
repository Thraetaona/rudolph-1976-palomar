module

public import Frontier.RudolphDual4Orbit.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Orbit
open Canon Set Topology Frontier.RudolphDual4Compact Frontier.RudolphDual4Gauge
  Frontier.RudolphDual4Tails Frontier.RudolphDual4Cover Frontier.RudolphDual4Pullback
  Frontier.RudolphSingular Frontier.RudolphSpace Frontier.RudolphHeightBoundary
  Frontier.RudolphCoverRank Frontier.RudolphPageDual
noncomputable section

theorem descend {D Y M : Type} [TopologicalSpace D] [TopologicalSpace Y] [TopologicalSpace M]
    {p : C(D,Y)} {q : C(Y,M)} (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    (hf : IsLocalHomeomorph (q.comp p)) : IsLocalHomeomorph q := by
  apply IsLocalHomeomorph.mk
  intro y
  obtain ⟨x,rfl⟩ := hs y
  obtain ⟨a,hx,ha⟩ := hp x
  obtain ⟨b,hb,hf'⟩ := hf x
  refine ⟨a.symm.trans b,?_,?_⟩
  · rw [ha]
    exact ⟨a.map_source hx,by change a.symm (a x) ∈ b.source; rwa [a.left_inv hx]⟩
  intro z hz
  change q z = b (a.symm z)
  rw [← hf',ContinuousMap.comp_apply,ha,a.right_inv hz.1]

theorem factor : Factor_Stmt := by
  intro D M _ _ _ t h f ht l ch strip cover down
  have : T2Space D := by
    constructor
    intro x y neq
    by_cases e : f x = f y
    · exact cover.isSeparatedMap x y e neq
    obtain ⟨U,V,ou,ov,hx,hy,d⟩ := t2_separation e
    exact ⟨_,_,ou.preimage f.continuous,ov.preimage f.continuous,hx,hy,d.preimage f⟩
  have : WeaklyLocallyCompactSpace D := by
    constructor
    intro x
    exact ⟨_,strip (h x - 1) (h x + 1),ch.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith))⟩
  let : AddAction ℤ D := {
    vadd := fun n x => t n x
    zero_vadd := ht.zero
    add_vadd := fun n m x => (ht.add n m x).symm }
  have : ContinuousConstVAdd ℤ D := ⟨fun n => (t n).continuous⟩
  have can (a b : ℤ) (x : D) (e : t a x = t b x) : a = b := by
    have v := congrArg h e
    rw [l,l,sub_right_inj] at v
    exact_mod_cast v
  have : IsCancelVAdd ℤ D := { right_cancel' := can }
  have : ProperlyDiscontinuousVAdd ℤ D := by
    constructor
    intro K L hk hl
    obtain ⟨a,ha⟩ := hk.bddBelow_image ch.continuousOn
    obtain ⟨b,hb⟩ := hk.bddAbove_image ch.continuousOn
    obtain ⟨c,hc⟩ := hl.bddBelow_image ch.continuousOn
    obtain ⟨d,hd⟩ := hl.bddAbove_image ch.continuousOn
    apply (finite_Icc ⌊a-d⌋ ⌊b-c⌋).subset
    rintro n ⟨_,⟨z,hz,rfl⟩,hw⟩
    have e : a ≤ h z := ha ⟨z,hz,rfl⟩
    have e' : h z ≤ b := hb ⟨z,hz,rfl⟩
    have j : c ≤ h (t n z) := hc ⟨_,hw,rfl⟩
    have j' : h (t n z) ≤ d := hd ⟨_,hw,rfl⟩
    rw [l] at j j'
    exact ⟨(Int.floor_mono (show a-d ≤ n by linarith)).trans_eq (Int.floor_intCast n),
      Int.le_floor.mpr (by linarith)⟩
  let Y := Quotient (AddAction.orbitRel ℤ D)
  let p : C(D,Y) := ⟨Quotient.mk _,continuous_quot_mk⟩
  have hp : IsAddQuotientCoveringMap p ℤ := isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd
  have cy : Cyclic p t := by
    refine ⟨ht,hp.isCoveringMap p ℤ,hp.surjective,fun n _ => hp.map_vadd n,?_⟩
    intro x y e
    obtain ⟨n,hn⟩ := hp.apply_eq_iff_mem_orbit.mp e.symm
    exact ⟨n,hn,fun m hm => can _ _ x (hm.trans hn.symm)⟩
  have cmp : CompactSpace Y := by
    have full : p '' (h ⁻¹' Icc 0 1) = univ := by
      apply eq_univ_of_forall
      intro y
      obtain ⟨x,rfl⟩ := cy.onto y
      refine ⟨t ⌊h x⌋ x,?_,cy.down _ _⟩
      rw [mem_preimage,l]
      exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (h x)]⟩
    exact ⟨full ▸ ((strip 0 1).image p.continuous)⟩
  have fac : Function.FactorsThrough f p := by
    intro x y e
    obtain ⟨n,rfl,_⟩ := cy.orbit x y e
    exact (down n x).symm
  let q := hp.toIsQuotientMap.lift f fac
  have eq : q.comp p = f := hp.toIsQuotientMap.lift_comp f fac
  exact ⟨Y,_,inferInstance,cmp,p,q,cy,descend cy.cover.isLocalHomeomorph cy.onto
    (by rw [eq]; exact cover.isLocalHomeomorph),eq⟩

theorem orbit : Orbit_Stmt := by
  intro X G _ _ _ K A x ρ W l h u reg deg hh hk hm bd cl
  have := hm.t2Space
  let f : C(↥(W.proj ⁻¹' K),↥K) := ⟨K.restrictPreimage W.proj,
    (reg.cover.restrictPreimage K).continuous⟩
  have height : Level (turns reg K u) (fun y => h y.val) := by
    intro n y
    change h (deck W (n • u) y.val) = _
    rw [hh.1.2.1,map_zsmul,deg,smul_eq_mul,mul_one]
  have strip (a b : ℝ) : IsCompact ((fun y : ↥(W.proj ⁻¹' K) => h y.val) ⁻¹' Icc a b) := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    change IsCompact (Subtype.val '' (Subtype.val ⁻¹' (h ⁻¹' Icc a b) : Set ↥(W.proj ⁻¹' K)))
    rw [image_preimage_eq_inter_range,Subtype.range_val,inter_comm]
    exact hh.1.2.2.1 _ hk a b
  obtain ⟨Y,_,_,_,p,q,cy,hq,eq⟩ := factor (f := f) (RudolphDual4Cover.group reg K u) height
    (hh.1.1.comp continuous_subtype_val) strip (reg.cover.restrictPreimage K) (fun _ _ => rfl)
  have go := quotient cy hq hm cl
  rw [eq,bd] at go
  exact go

end
end Frontier.RudolphDual4Orbit
