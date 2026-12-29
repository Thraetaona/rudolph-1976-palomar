module

public import Frontier.RudolphWeigh8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphWeigh8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
theorem transfer : Pull_Stmt := by
  rintro E F _ _ _ _ ω u r ⟨H,a,b,c,η,t,p,J,ps,nd,cp,form,act,tr⟩ f v fs eq
  exact ⟨H,a,b,c,η,t,p.comp f,J,ps.comp fs,nd,cp,fun x y => form (f x) (f y),
    fun x => by rw [LinearMap.comp_apply,LinearMap.comp_apply,eq,act],tr⟩

private theorem pos {ω : LinearMap.BilinForm ℝ E} {u : Module.End ℝ E}
    (r : Reads ω u 0) (c : ℝ) (hc : 0 < c) : Reads (c • ω) u 0 := by
  obtain ⟨H,a,b,d,η,t,p,J,ps,nd,cp,form,act,tr⟩ := r
  refine ⟨H,a,b,d,c • η,t,p,J,ps,?_,?_,?_,act,tr⟩
  · constructor
    · intro x h
      exact nd.1 x (fun y => (mul_eq_zero.mp (show c * η x y = 0 from h y)).resolve_left hc.ne')
    intro x h
    exact nd.2 x (fun y => (mul_eq_zero.mp (show c * η y x = 0 from h y)).resolve_left hc.ne')
  · exact ⟨cp.square,fun x ne => mul_pos hc (cp.positive x ne),cp.equivariant⟩
  exact fun x y => congrArg (c * ·) (form x y)

theorem scale : Scale_Stmt := by
  intro E _ _ ω u r c hc
  rcases lt_or_gt_of_ne hc with h|h
  · have n := RudolphTrace8A.neg (pos r (-c) (neg_pos.mpr h))
    have eq : -((-c) • ω) = c • ω := by
      apply LinearMap.ext; intro x; apply LinearMap.ext; intro y
      change -(-c * ω x y) = c * ω x y
      ring
    rwa [eq,neg_zero] at n
  exact pos r c h

theorem chains : Chains_Stmt := by
  rintro X _ d a ω v rd read ⟨m,k,hm,hk,b,eq⟩ η ev
  let q := (exacts ℝ X).mkQ
  have base := transfer read q (pre ℝ v) (Submodule.mkQ_surjective _) (fun _ => rfl)
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast hk
  have hn' : (m:ℝ) ≠ 0 := by exact_mod_cast hm
  have e : η = ((m:ℝ) / k) • (ω.comp q q) := by
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro w
    change η z w = ((m:ℝ) / k) * ω (Submodule.Quotient.mk z) (Submodule.Quotient.mk w)
    rw [ev,rd]
    have pair : cup z w (m • d - k • a) = 0 := by
      rw [eq]
      exact DFunLike.congr_fun (RudolphOriented.chain z w) b
    rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul] at pair
    field_simp
    linarith
  rw [e]
  exact scale base _ (div_ne_zero hn' hn)

end Frontier.RudolphWeigh8
end
