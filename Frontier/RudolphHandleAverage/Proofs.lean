module

public import Frontier.RudolphHandleAverage.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleAverage
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphHandleCups Frontier.RudolphHandleCharacters
  Frontier.RudolphWedge Frontier.RudolphWeights
variable {N g p M s : ℕ} [Fact p.Prime] {D : Forest N}
  {E V U k : Type} [Field k] [Algebra (ZMod p) k] [AddCommGroup E] [Module (ZMod p) E]
  [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  {T : E ≃ₗ[ZMod p] E} {A : Fin g × Bool → E}
  {r : U →ₗ[k] V} {op : V →ₗ[k] V} {rows : V →ₗ[k] (Fin g × Bool → k)}

theorem stabilizes (q : V ≃ₗ[k] Space D k) (b : LinearMap.BilinForm k (Space D k))
    (ρ : ℕ → k)
    (diag : ∀ v, q (op v) = time D ρ (q v))
    (iso : ∀ u v, b (q (op u)) (q (op v)) = b (q u) (q v))
    (x : Fin N → k) (u v : V) :
    b (q (op u)) (weight D x (q (op v))) = b (q u) (weight D x (q v)) := by
  let y := q.symm (weight D x (q v))
  have e : q y = weight D x (q v) := q.apply_symm_apply _
  have action : weight D x (q (op v)) = q (op y) := by
    rw [diag,diag,e]
    exact funext fun _ => mul_left_comm _ _ _
  rw [action,iso,e]

def rotated (T : E ≃ₗ[ZMod p] E) (f : E →+ ZMod p) (j : ℕ) : E →+ ZMod p :=
  f.comp (T^j).toLinearMap.toAddMonoidHom

theorem mass_eval (node : Fin g → Fin N) (i : Fin N) (χ ξ : E →+ ZMod p) :
    mass D node T M s A i χ ξ = (s : ZMod p)⁻¹ *
      ∑ j ∈ Finset.range s, ∑ a, if D.Below i (node a) then
        formAt g (rotated T χ (M*j) ∘ A) (rotated T ξ (M*j) ∘ A) a else 0 := by
  simp only [mass,Finset.sum_apply]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : D.Below i (node a)
  · rw [Finset.sum_ite_irrel,ite_eq_left ha,ite_eq_left ha]
    rfl
  · simp [ha]

theorem mass_bridge : Mass_Stmt := by
  intro N g p M s _ D E V U k _ _ _ _ _ _ _ _ T A r op rows H node q b ρ nz diag iso
    formula f i χ ξ
  let x : Fin N → k := indicator D i
  let u (χ : E →+ ZMod p) := r (H.test χ)
  let W := fun χ ξ => b (q (u χ)) (weight D x (q (u ξ)))
  have step (χ) (j : ℕ) : u (rotated T χ (j+1)) = op (u (rotated T χ j)) := by
    unfold rotated
    rw [pow_succ]
    exact H.shift (rotated T χ j)
  have same (j : ℕ) : W (rotated T χ j) (rotated T ξ j) = W χ ξ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      dsimp only [W] at ih ⊢
      rw [step,step,stabilizes q b ρ diag iso,ih]
  let L := algebraMap (ZMod p) k
  have each (l f : E →+ ZMod p) :
      L (∑ j, if D.Below i (node j) then formAt g (l ∘ A) (f ∘ A) j else 0) = W l f := by
    dsimp only [W,u]
    rw [map_sum,formula]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : D.Below i (node j)
    · simp [x,indicator,formAt,H.pairing,L]
      rw [ite_eq_left hj,ite_eq_left hj,map_sub,map_mul,map_mul]
    · simp [x,indicator,hj]
  change L _ = W χ ξ
  rw [mass_eval,map_mul,map_sum]
  simp only [each,same,Finset.sum_const,Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul k,smul_eq_mul,← mul_assoc,← map_natCast L,
    ← map_mul,inv_mul_cancel₀ nz,map_one,one_mul]

theorem detect : Detect_Stmt := by
  intro N p _ D E U k _ _ _ _ _ test b r m span val x
  let L := algebraMap (ZMod p) k
  let w : Fin N → k := ∑ i, L (x i) • indicator D i
  let B := b.comp r ((weight D w).comp r)
  have eq : (∑ i, L (x i) • label D (cups D b r) i) = cups D b r w := by
    simp only [w,map_sum,map_smul,RudolphWeights.label]
  rw [eq]
  have e (f g) : L ((∑ i, x i • m i) f g) = B (test f) (test g) := by
    change _ = cups D b r w (test f) (test g)
    rw [← eq]
    simp only [Finset.sum_apply,map_sum,Pi.smul_apply,smul_eq_mul,map_mul]
    exact Finset.sum_congr rfl fun j _ => congrArg (L (x j) * ·) (val j f g)
  constructor
  · intro h
    have hb : B = 0 := by
      apply LinearMap.ext_on span
      rintro _ ⟨f,rfl⟩
      apply LinearMap.ext_on span
      rintro _ ⟨g,rfl⟩
      rw [← e,h]
      exact map_zero _
    exact funext fun u => funext fun v => LinearMap.congr_fun (LinearMap.congr_fun hb u) v
  · intro h
    funext f g
    apply L.injective
    rw [e]
    change cups D b r w (test f) (test g) = L 0
    rw [h,map_zero]
    rfl

end
end Frontier.RudolphHandleAverage
