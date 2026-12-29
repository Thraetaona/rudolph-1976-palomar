module

public import Frontier.RudolphReturn7A.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7A
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem rootNear (f : C(X,Circle)) {n : ℕ} (hn : 0 < n) (x : X) :
    ∀ᶠ y in 𝓝 x, f y ^ n = f x ^ n → f y = f x := by
  have h := hasStrictDerivAt_pow n (f x : ℂ)
  have nz : (n:ℂ) * (f x : ℂ)^(n-1) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ (Circle.coe_ne_zero _))
  have cf : Continuous (fun y => (f y : ℂ)) := by fun_prop
  have inv := (cf.continuousAt (x := x)).tendsto.eventually (h.eventually_left_inverse nz)
  filter_upwards [inv] with y ey eq
  apply Circle.ext
  have e : (f y : ℂ)^n = (f x : ℂ)^n := by rw [← Circle.coe_pow,← Circle.coe_pow,eq]
  rw [e] at ey
  exact ey.symm.trans inv.self_of_nhds

theorem patch : Patch_Stmt := by
  rintro X Y _ _ _ _ A D n j V W ⟨ij,c,phase,go⟩ hn sep free s t hs x hxs hxt
  have ce := j.continuous.isClosedEmbedding ij
  by_cases mem : x ∈ range j
  · obtain ⟨u,rfl⟩ := mem
    have equiv (t : ℝ) (v : X) : Fix D t (j v) ↔ Fix A (t/n) v := by
      unfold Fix
      rw [go,ij.eq_iff]
    rcases sep (s/n) (t/n) (div_ne_zero hs (by exact_mod_cast hn.ne')) u
        ((equiv _ _).mp hxs) ((equiv _ _).mp hxt) with reg|⟨av,isol⟩
    · left
      rw [ce.isInducing.nhds_eq_comap u,eventually_comap] at reg
      filter_upwards [reg] with y hy mem
      obtain ⟨v,rfl⟩ := mem
      exact fun h => (equiv _ _).mpr (hy v rfl ((equiv _ _).mp h))
    right
    obtain ⟨op,out⟩ := free u av
    refine ⟨out,?_⟩
    have step := isol.and (rootNear A.phase hn u)
    rw [ce.isInducing.nhds_eq_comap u,eventually_comap] at step
    filter_upwards [step,mem_interior_iff_mem_nhds.mp op] with y hy mem eq fix
    obtain ⟨v,rfl⟩ := mem
    rw [phase,phase,mul_right_inj] at eq
    exact congrArg j ((hy v rfl).1 ((hy v rfl).2 eq) ((equiv _ _).mp fix))
  left
  filter_upwards [ce.isClosed_range.isOpen_compl.mem_nhds mem] with y hy m
  exact (hy m).elim

theorem combine : Combine_Stmt := by
  intro X _ D W L R l r cover s t hs x h k
  rcases l s t hs x h k with a|a
  · rcases r s t hs x h k with b|b
    · left
      filter_upwards [a,b] with y ha hb
      exact (cover y).elim ha hb
    exact Or.inr b
  exact Or.inr a

end Frontier.RudolphReturn7A
end
