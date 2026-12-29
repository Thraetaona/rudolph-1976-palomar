module

public import Frontier.RudolphDual4Transfer.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Transfer
open Frontier.RudolphDual4Code Canon Frontier.RudolphDual4Gauge Frontier.RudolphDual4Coordinates
  Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphFlux
  Frontier.RudolphDual4Tails Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
open scoped LaurentPolynomial
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
  {p : C(X,Y)} {t : ℤ → C(X,X)} {n : ℕ}

open Frontier.RudolphActualPair

variable {G : Gauge p t} {θ : EdgeTwist Y k[T;T⁻¹]} {c : Coordinates}
open Finsupp

theorem atP (z : Tri X → k) (a : SingularSimplex X 2) :
    evaluate G c z (P k G a) = z (r2 c a) := by
  simp only [evaluate,P,lsum_single,LinearMap.comp_apply,LinearEquiv.coe_coe]
  change linearCombination k _ (single (G.index (a (simplexVertex 0))) 1) = _
  rw [linearCombination_single,one_smul,G.recover]

theorem testP (cy : Cyclic p t) (G : Gauge p t)
    (f : TwistedChains Y k[T;T⁻¹] n →ₗ[k] k) (v : TwistedChains Y k[T;T⁻¹] n)
    (h : ∀ a : SingularSimplex X n, p.comp a ∈ v.support → f (P k G a) = 0) :
    f v = 0 := by
  classical
  rw [← sum_single v]
  rw [Finsupp.sum,map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  have e (i : ℤ) : f (single a (LaurentPolynomial.T i)) = 0 := by
    let b := (t i).comp (G.normalized a)
    have eq : p.comp b = a := (ContinuousMap.ext (fun _ => cy.down _ _)).trans (G.proj a)
    have hb := h b (by rwa [eq])
    rw [P,eq] at hb
    simpa only [b,ContinuousMap.comp_apply,G.shift,G.zero,add_zero] using hb
  generalize v a = g
  let Z := (AddMonoidAlgebra.coeffLinearEquiv k (S := k) (M := ℤ)).symm
  obtain ⟨w,rfl⟩ := Z.surjective g
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,single_add,map_add,hx,hy,add_zero]
  | single i r =>
    have eq : Z (single i r) = r • LaurentPolynomial.T i := by
      apply LaurentPolynomial.ext
      intro n
      change (single i r) n = _
      rw [AddMonoidAlgebra.coeff_smul,LaurentPolynomial.T,AddMonoidAlgebra.coeff_single,
        smul_single,smul_eq_mul,mul_one]
    rw [eq,← smul_single,map_smul,e,smul_zero]

def push {D : Type} [TopologicalSpace D] (G : Gauge p t) (B : Set Y)
    (r : D ≃ₜ ClosedSimplex n) :
    Chains k (RudolphCochainCover.Rel (p ⁻¹' B) D) →ₗ[k]
      TwistedChains Y k[T;T⁻¹] n :=
  linearCombination k fun a => P k G (a.val.comp ⟨r.symm,r.symm.continuous⟩)

theorem pushgen {D : Type} [TopologicalSpace D] (G : Gauge p t) (B : Set Y)
    (r : D ≃ₜ ClosedSimplex n) (a : SingularSimplex X n) :
    push G B r (gen k (p ⁻¹' B) (a.comp ⟨r,r.continuous⟩)) - P k G a ∈
      twistedWithin k[T;T⁻¹] B n := by
  unfold gen
  split
  next all =>
    rw [map_zero,zero_sub]
    apply Submodule.neg_mem
    apply single_mem_supported
    rintro _ ⟨x,rfl⟩
    simpa only [ContinuousMap.comp_apply,ContinuousMap.coe_mk,r.apply_symm_apply,
      Set.mem_preimage] using all (r.symm x)
  next no =>
    have eq : (a.comp (⟨r,r.continuous⟩ : C(D,_))).comp ⟨r.symm,r.symm.continuous⟩ = a :=
      ContinuousMap.ext fun _ => congrArg a (r.apply_symm_apply _)
    simp only [push,linearCombination_single,one_smul,eq,sub_self,Submodule.zero_mem]

theorem descend (G : Gauge p t) (B : Set Y) (hc : Matches c) (w : Weight G θ)
    (x) (hx : rel2 k (p ⁻¹' B) x = 0) :
    θ.boundary 1 (push G B c.two x) ∈ twistedWithin k[T;T⁻¹] B 1 := by
  let D := twistedWithin k[T;T⁻¹] B 1
  let Q := D.mkQ.restrictScalars k
  let F := Q.comp ((θ.boundary 1).restrictScalars k)
  have eq : F.comp (push G B c.two) = (Q.comp (push G B c.one)).comp (rel2 k (p ⁻¹' B)) := by
    apply RudolphPairRank.onGenerators
    intro u
    let a : SingularSimplex X 2 := u.comp (⟨c.two.symm,c.two.symm.continuous⟩ : C(ClosedSimplex 2,Δ2))
    have e : r2 c a = u := ContinuousMap.ext fun _ => congrArg u (c.two.symm_apply_apply _)
    rw [← e]
    have C : ∀ i, Q (push G B c.one (gen k (p ⁻¹' B) (r1 c (a.face i)))) = Q (P k G (a.face i)) :=
      fun _ => (Submodule.Quotient.eq _).mpr (pushgen G B c.one _)
    have h : F (push G B c.two (gen k (p ⁻¹' B) (r2 c a))) = F (P k G a) := by
      apply (Submodule.Quotient.eq _).mpr
      rw [← map_sub]
      exact θ.boundary_mem_within (pushgen G B c.two _)
    obtain ⟨e0,e1,e2⟩ := hc.edge a
    simp only [LinearMap.comp_apply,RudolphPairRank.normal,←e0,←e1,←e2,h,map_sub,map_add,C]
    change Q (θ.boundary 1 (P k G a)) = _
    rw [RudolphDual4Code.differential w,Fin.sum_univ_three]
    norm_num
    abel
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change (F.comp (push G B c.two)) x = 0
  rw [eq,LinearMap.comp_apply,hx,map_zero]

theorem transfer : Transfer_Stmt := by
  intro X Y k _ _ _ p t G θ c cy hc w B x hx
  let A := p ⁻¹' B
  refine ⟨push G B c.two x,descend G B hc w x hx,?_⟩
  intro z hz f
  have read (a : SingularSimplex X 2) : f (P k G a) = z (gen k A (r2 c a)) := atP _ _
  have kill (b : TwistedChains Y k[T;T⁻¹] 2) (hb : b ∈ twistedWithin k[T;T⁻¹] B 2) : f b = 0 := by
    apply testP cy G
    intro a ha
    have all : ∀ u, r2 c a u ∈ A :=
      fun u => ((Finsupp.mem_supported _ _).mp hb ha : Set.range (p.comp a) ⊆ B)
        ⟨c.two u,rfl⟩
    rw [read,gen,dite_eq_left all,map_zero]
  refine ⟨?_,?_,kill⟩
  · have eq : f.comp (push G B c.two) = z := by
      apply RudolphPairRank.onGenerators
      intro u
      let a : SingularSimplex X 2 := u.comp ⟨c.two.symm,c.two.symm.continuous⟩
      have e : r2 c a = u := ContinuousMap.ext fun _ => congrArg u (c.two.symm_apply_apply _)
      have hh := kill _ (pushgen (k := k) G B c.two a)
      rw [map_sub,sub_eq_zero,read] at hh
      rw [← e]
      exact hh
    exact LinearMap.congr_fun eq x
  intro v
  change (f.comp ((θ.boundary 2).restrictScalars k)) v = 0
  apply testP cy G
  intro a _
  change f (θ.boundary 2 (P k G a)) = 0
  rw [RudolphDual4Code.differential w,Fin.sum_univ_four]
  norm_num
  have eq : z (rel3 k A (gen k A (r3 c a))) = 0 := LinearMap.congr_fun hz _
  obtain ⟨q0,q1,q2,q3⟩ := hc.tri a
  rw [RudolphPairRank.tetra,map_sub,map_add,map_sub,← q0,← q1,← q2,← q3] at eq
  simpa only [read,sub_eq_add_neg] using eq

end
end Frontier.RudolphDual4Transfer
