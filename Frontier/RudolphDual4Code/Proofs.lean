module

public import Frontier.RudolphDual4Code.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Code
open Canon Frontier.RudolphDual4Gauge Frontier.RudolphDual4Coordinates
  Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphFlux
  Frontier.RudolphDual4Tails Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
open scoped LaurentPolynomial
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
  {p : C(X,Y)} {t : ℤ → C(X,X)} {n : ℕ}

variable {G : Gauge p t} {θ : EdgeTwist Y k[T;T⁻¹]} {c : Coordinates}
open LaurentPolynomial

theorem vertex (a : SingularSimplex X (n+1)) (i : Fin (n+2)) :
    a.face i (simplexVertex 0) = a (simplexVertex (i.succAbove 0)) := by
  have h := congrArg (fun f : SingularSimplex (ClosedSimplex (n+1)) n => f (simplexVertex 0))
    (affineSimplex_face (fun i : Fin (n+2) => simplexVertex i) i)
  dsimp only [SingularSimplex.face,ContinuousMap.comp_apply] at h
  rw [affineSimplex_simplexVertex,affineSimplex_vertex] at h
  exact congrArg a h

theorem differential : Differential_Stmt := by
  intro X Y k _ _ _ p t G θ w n a
  rw [P,EdgeTwist.boundary,Finsupp.linearCombination_single,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [w,P,vertex,← mul_smul,mul_left_comm,← T_add,add_sub_cancel, Finsupp.smul_single,
    smul_eq_mul,mul_one,Finsupp.smul_single,smul_eq_mul]
  rfl

theorem dec (G : Gauge p t) (c : Coordinates) (φ : SingularSimplex Y 2 → k[T;T⁻¹])
    (a : SingularSimplex X 2) : decode G c φ (r2 c a) =
    (φ (p.comp a)).coeff (G.index (a (simplexVertex 0))) := by
  have h : (r2 c a).comp (⟨c.two.symm,c.two.symm.continuous⟩ : C(ClosedSimplex 2,Δ2)) = a :=
    ContinuousMap.ext fun _ => congrArg a (c.two.apply_symm_apply _)
  simp only [decode,h]

theorem dec_short (cy : Cyclic p t) (G : Gauge p t) (c : Coordinates)
    (φ : SingularSimplex Y 2 → k[T;T⁻¹]) : Short t (decode G c φ) := by
  intro a
  let b := a.comp (⟨c.two.symm,c.two.symm.continuous⟩ : C(ClosedSimplex 2,Δ2))
  let j := G.index (b (simplexVertex 0))
  refine (((φ (p.comp b)).coeff.support.finite_toSet).preimage (f := fun n : ℤ => n+j)
    (Equiv.addRight j).injective.injOn).subset ?_
  intro i hi
  have e : p.comp ((t i).comp b) = p.comp b := ContinuousMap.ext fun _ => cy.down _ _
  change (φ (p.comp ((t i).comp b))).coeff (G.index (t i (b (simplexVertex 0)))) ≠ 0 at hi
  rw [e,G.shift] at hi
  exact Finsupp.mem_support_iff.mpr hi

theorem decode_face (w : Weight G θ) (φ : SingularSimplex Y 2 → k[T;T⁻¹])
    (c : Coordinates) (a : SingularSimplex X 3) (i : Fin 4) :
    ((θ.inv.height (p.comp a) (simplexVertex (i.succAbove 0))).val *
      φ (SingularSimplex.face (p.comp a) i)).coeff (G.index (a (simplexVertex 0))) =
      decode G c φ (r2 c (a.face i)) := by
  have inv : ∀ y, (θ.inv.height (p.comp a) y).val =
      T (G.index (a (simplexVertex 0)) - G.index (a y)) := by
    intro y
    apply mul_left_cancel₀ (θ.height (p.comp a) y).ne_zero
    rw [EdgeTwist.inv_height,Units.mul_inv,w,← T_add,sub_add_sub_cancel,sub_self,T_zero]
  rw [inv,dec,vertex,T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul]
  rw [show -(G.index (a (simplexVertex 0)) - G.index (a (simplexVertex (i.succAbove 0)))) +
    G.index (a (simplexVertex 0)) = G.index (a (simplexVertex (i.succAbove 0))) by omega]
  rfl

theorem decoded : Decode_Stmt := by
  intro X Y k _ _ _ p t G θ c cy hc w φ cl
  refine ⟨dec_short cy G c φ,fun d => ?_⟩
  let a := d.comp (⟨c.three.symm,c.three.symm.continuous⟩ : C(ClosedSimplex 3,Δ3))
  have ha : r3 c a = d := ContinuousMap.ext fun _ => congrArg d (c.three.symm_apply_apply _)
  have e := congrFun cl (p.comp a)
  rw [EdgeTwist.coboundary_apply,Fin.sum_univ_four] at e
  norm_num at e
  have eq := congrArg (fun f : k[T;T⁻¹] => f.coeff (G.index (a (simplexVertex 0)))) e
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_neg,
    Finsupp.add_apply,Finsupp.neg_apply,AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at eq
  obtain ⟨e0,e1,e2,e3⟩ := hc.tri a
  rw [← ha,delta,← e0,← e1,← e2,← e3,← decode_face w,← decode_face w,
    ← decode_face w,← decode_face w]
  simp only [sub_eq_add_neg] at eq ⊢
  norm_num
  exact eq

end
end Frontier.RudolphDual4Code
