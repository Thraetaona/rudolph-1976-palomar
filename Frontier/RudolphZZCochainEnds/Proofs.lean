module

public import Frontier.RudolphZZCochainEnds.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphCochainEnds
open Frontier.RudolphZEnds
noncomputable section
variable {k σ U W C Y : Type} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup W] [Module k W] [AddCommGroup C] [Module k C] [AddCommGroup Y] [Module k Y]

private theorem iterate_val (e : σ ≃ σ) (z : Cochains k σ) (i : σ) (n : ℕ) :
    val ((pull k e)^[n] z) i = val z (e^[n] i) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply (f := ⇑e)]
    change ((pull k e)^[n] z) (push k e (Finsupp.single i 1)) = _
    unfold push
    rw [Finsupp.domLCongr_single]
    exact ih (e i)

theorem escape : Escape_Stmt := by
  intro k σ _ e h he z hz c
  obtain ⟨m,hm⟩ := hz
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0,fun _ _ => map_zero _⟩
  | add c d hc hd =>
    obtain ⟨a,ha⟩ := hc
    obtain ⟨b,hb⟩ := hd
    refine ⟨max a b,fun n hn => ?_⟩
    rw [map_add,ha n (le_trans (le_max_left _ _) hn),hb n (le_trans (le_max_right _ _) hn),
      zero_add]
  | single i a =>
    have step (n : ℕ) : h (e^[n] i) = h i - n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply',he,ih]; omega
    refine ⟨(h i - m + 1).toNat,fun n hn => ?_⟩
    have hv : val ((pull k e)^[n] z) i = 0 := by
      rw [iterate_val]
      exact hm _ (by rw [step]; omega)
    have eq : Finsupp.single i a = a • Finsupp.single i (1:k) := by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [eq,map_smul]
    exact (congrArg (a • ·) hv).trans (smul_zero _)

private theorem factors {b : Chains k σ →ₗ[k] U} (z : Cochains k σ)
    (vanish : ∀ c, b c = 0 → z c = 0) : ∃ g : U →ₗ[k] k, z = g.comp b := by
  obtain ⟨s,hs⟩ := b.rangeRestrict.exists_rightInverse_of_surjective b.range_rangeRestrict
  obtain ⟨g,hg⟩ := (z.comp s).exists_extend
  refine ⟨g,LinearMap.ext fun c => ?_⟩
  have eq : b (s (b.rangeRestrict c)) = b c :=
    congrArg Subtype.val (LinearMap.ext_iff.mp hs (b.rangeRestrict c))
  have t := vanish (c - s (b.rangeRestrict c)) (by rw [map_sub,eq,sub_self])
  rw [map_sub, sub_eq_zero] at t
  exact t.trans (LinearMap.ext_iff.mp hg (b.rangeRestrict c)).symm

private theorem quotientSection (M : Type) [AddCommGroup M] [Module k M] (s : Submodule k M) :
    ∃ a : factor M s →ₗ[k] M, ∀ c, c - a (s.mkQ c) ∈ s := by
  obtain ⟨a,ha⟩ := s.mkQ.exists_rightInverse_of_surjective s.range_mkQ
  refine ⟨a,fun c => ?_⟩
  have e : s.mkQ (a (s.mkQ c)) = s.mkQ c := LinearMap.ext_iff.mp ha (s.mkQ c)
  exact (Submodule.Quotient.mk_eq_zero (p := s)).mp
    (show s.mkQ (c - a (s.mkQ c)) = 0 by rw [map_sub,e,sub_self])

private theorem testsExist (b : Chains k σ →ₗ[k] U) (p : W →ₗ[k] Chains k σ)
    [FiniteDimensional k (Homology b p)] :
    ∃ cyc : Fin (Module.finrank k (Homology b p)) → LinearMap.ker b,
      ∀ z : Cochains k σ, (∀ w, z (p w) = 0) → (∀ i, z (cyc i) = 0) →
      ∀ c, b c = 0 → z c = 0 := by
  obtain ⟨a,ha⟩ := quotientSection (k := k) (LinearMap.ker b) (denom b p)
  let F := Module.finBasis k (Homology b p)
  refine ⟨fun i => a (F i),fun z hz ht c hc => ?_⟩
  let y : LinearMap.ker b := ⟨c,hc⟩
  have eq : (z.comp (LinearMap.ker b).subtype).comp a = 0 :=
    F.ext (fun i => ht i)
  let q := Submodule.mkQ (R := k) (M := LinearMap.ker b) (denom b p) y
  have hc' : z (a q) = 0 := LinearMap.ext_iff.mp eq q
  have mem : c - (a q : Chains k σ) ∈ LinearMap.range p := ha y
  obtain ⟨w,hw⟩ := mem
  have he := hz w
  rw [hw,map_sub,hc',sub_zero] at he
  exact he

variable {b : Chains k σ →ₗ[k] U} {p : W →ₗ[k] Chains k σ}
  {D : Cochains k σ →ₗ[k] C} {read : Cochains k σ →ₗ[k] Y} {e : σ ≃ σ}

private theorem reverseComplex (H : Complex b p D read e) :
    Complex b p D read e.symm := by
  refine ⟨H.chain,H.closed,H.exactAt,fun c => ?_,fun c => ?_⟩
  · have he := H.cycles ((push k e).symm c)
    rw [LinearEquiv.apply_symm_apply] at he
    exact he.symm
  · have he := H.boundaries ((push k e).symm c)
    rw [LinearEquiv.apply_symm_apply] at he
    exact he.symm

private theorem closedPull (H : Complex b p D read e) (z : Cochains k σ)
    (hz : D z = 0) : D (pull k e z) = 0 := by
  apply (H.closed _).mpr
  intro w
  obtain ⟨v,hv⟩ := (H.boundaries _).mpr (LinearMap.mem_range_self p w)
  change z (push k e (p w)) = 0
  rw [← hv]
  exact (H.closed _).mp hz _

private def ends {ι : Type} (H : Complex b p D read e) (h : σ → ℤ)
    (he : ∀ i, h (e i) = h i - 1)
    (cyc : ι → LinearMap.ker b) (detect : ∀ z : Cochains k σ, (∀ w, z (p w) = 0) →
      (∀ i, z (cyc i) = 0) → ∀ c, b c = 0 → z c = 0) :
    EndTests ι D read (side k h) where
  test i := {toFun z := z (cyc i), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  T := pull k e
  detect z hz ht := (H.exactAt _ hz).mpr
    (factors z (detect z ((H.closed _).mp hz) ht))
  closed := closedPull H
  faithful z hz ht := by
    obtain ⟨g,hg⟩ := (H.exactAt _ (closedPull H z hz)).mp ht
    apply (H.exactAt _ hz).mpr
    apply factors
    intro c hc
    obtain ⟨w,rfl⟩ := (push k e).surjective c
    change pull k e z w = 0
    rw [hg,LinearMap.comp_apply,(H.cycles w).mp hc,map_zero]
  leave z hz i := escape e h he z hz (cyc i)

private def clip (k : Type) [Field k] (h : σ → ℤ) : Cochains k σ →ₗ[k] Cochains k σ :=
  let u : (σ → k) →ₗ[k] (σ → k) :=
    { toFun := fun z i => if 0 ≤ h i then z i else 0
      map_add' := by intro a b; funext i; by_cases t : 0 ≤ h i <;> simp [t]
      map_smul' := by intro c a; funext i; by_cases t : 0 ≤ h i <;> simp [t] }
  let E := Finsupp.llift k k k σ
  E.toLinearMap.comp (u.comp E.symm.toLinearMap)

theorem tests : Tests_Stmt := by
  intro k σ U W C Y _ _ _ _ _ _ _ _ _ b p D read _ e h H he
  obtain ⟨cyc,hcyc⟩ := testsExist b p
  have hinv (i : σ) : (-h) (e.symm i) = (-h) i - 1 := by
    have t := he (e.symm i)
    rw [Equiv.apply_symm_apply] at t
    simp only [Pi.neg_apply]
    omega
  have hv (z : Cochains k σ) (i : σ) :
      val (clip k h z) i = if 0 ≤ h i then val z i else 0 := by
    unfold val clip
    simp
  refine ⟨ends H h he cyc hcyc,ends (reverseComplex H) (-h) hinv cyc hcyc,
    clip k h,rfl,rfl,rfl,fun i => ⟨cyc i,(cyc i).property,fun _ => rfl⟩,hv,?_,?_⟩
  · intro z
    exact ⟨0,fun i hi => by rw [hv, ite_eq_right (not_le.mpr hi)]⟩
  · intro z
    refine ⟨0,fun i hi => ?_⟩
    change val (clip k h z) i - val z i = 0
    rw [hv,ite_eq_left,sub_self]
    change -h i < 0 at hi
    omega

theorem line : Line_Stmt := by
  intro k _ ρ lo hi hlo hhi m _ n u hu hn
  rw [Finset.sum_range_sub (fun j => ρ (u + (j:ℤ) * (m:ℤ))) n]
  simp only [Nat.cast_zero,zero_mul,add_zero,hlo u hu,hhi _ hn,sub_zero]

end
end Frontier.RudolphCochainEnds
