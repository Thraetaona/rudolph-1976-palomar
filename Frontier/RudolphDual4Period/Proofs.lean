module

public import Frontier.RudolphDual4Period.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphDual4Period
open Frontier.RudolphDual4Code Canon Frontier.RudolphDual4Gauge Frontier.RudolphDual4Coordinates
  Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphFlux
  Frontier.RudolphDual4Tails Frontier.RudolphCochainCover Frontier.RudolphCochainEnds
open scoped LaurentPolynomial
noncomputable section
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]
  {p : C(X,Y)} {t : ℤ → C(X,X)} {n : ℕ}

open Frontier.RudolphDual4Transfer

open Finsupp
variable {G : Gauge p t} {θ : EdgeTwist Y k[T;T⁻¹]} {c : Coordinates}
  {I : (ℤ → k) →ₗ[k] k}

theorem sum_map (k : Type) [Field k] : ∃ I : (ℤ → k) →ₗ[k] k, Sums I := by
  let j : (ℤ →₀ k) →ₗ[k] ℤ → k := lcoeFun
  have hj : Function.Injective j := fun _ _ h => Finsupp.ext (congrFun h)
  obtain ⟨g,hg⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  refine ⟨(linearCombination k (fun _ : ℤ => (1:k))).comp g,?_⟩
  intro v hv
  let a := Finsupp.ofSupportFinite v hv
  have ha : g v = a := LinearMap.congr_fun hg a
  rw [LinearMap.comp_apply,ha,linearCombination_apply,finsum_eq_sum_of_support_subset v
    (s := a.support) (fun _ h => Finsupp.mem_support_iff.mpr h)]
  exact Finset.sum_congr rfl fun i _ => mul_one (a i)

theorem lifted (cy : Cyclic p t) (G : Gauge p t) (s : Sums I)
    (v : SingularSimplex X n → k) (a : SingularSimplex X n)
    (hv : (Function.support (fun i => v ((t i).comp a))).Finite) :
    period G I v (p.comp a) = I (fun i => v ((t i).comp a)) := by
  let j := G.index (a (simplexVertex 0))
  have e (i : ℤ) : (t i).comp a = (t (i+j)).comp (G.normalized (p.comp a)) := by
    have h : (t i).comp ((t j).comp (G.normalized (p.comp a))) =
        (t (i+j)).comp (G.normalized (p.comp a)) := ContinuousMap.ext fun _ => cy.add _ _ _
    exact (congrArg (t i).comp (G.recover a)).symm.trans h
  have fin : (Function.support (fun i => v ((t i).comp (G.normalized (p.comp a))))).Finite := by
    apply (hv.image (fun i => i+j)).subset
    intro i hi
    refine ⟨i-j,?_,sub_add_cancel _ _⟩
    show v ((t (i-j)).comp a) ≠ 0
    rwa [e,sub_add_cancel]
  rw [period,s _ fin,s _ hv]
  exact (finsum_eq_of_bijective _ (Equiv.addRight j).bijective
    (fun i => congrArg v (e i))).symm

theorem stokes : Stokes_Stmt := by
  intro X Y k _ _ _ p t G c B cy mc μ hμ
  obtain ⟨I,hI⟩ := sum_map k
  let L : (Four X → k) →ₗ[k] k := {
    toFun := total G c I μ
    map_add' := by
      intro a b
      simp only [total,period,linearCombination_apply,Finsupp.sum,Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← smul_add,← map_add]
      rfl
    map_smul' := by
      intro r v
      simp only [total,period,linearCombination_apply,Finsupp.sum,Pi.smul_apply,
        RingHom.id_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_comm r,← map_smul I r]
      rfl }
  refine ⟨I,L,hI,fun _ => rfl,?_⟩
  intro v short rel
  let d := RudolphDual4Cap.differential v
  let f := period G I (fun a => v (r3 c a))
  have eq (a : SingularSimplex X 4) : period G I (fun u => d (r4 c u)) (p.comp a) =
      f (p.comp (a.face 0)) - f (p.comp (a.face 1)) + f (p.comp (a.face 2)) -
        f (p.comp (a.face 3)) + f (p.comp (a.face 4)) := by
    let b := G.normalized (p.comp a)
    have e (i : Fin 5) :
        f (p.comp (a.face i)) = I (fun n => v (r3 c ((t n).comp (b.face i)))) := by
      have e' : p.comp (a.face i) = p.comp (b.face i) :=
        congrArg (fun u : SingularSimplex Y 4 => u.face i) (G.proj (p.comp a)).symm
      rw [e']
      exact lifted cy G hI (fun u => v (r3 c u)) (b.face i) (short (r3 c (b.face i)))
    rw [e,e,e,e,e,← map_sub,← map_add,← map_sub,← map_add]
    apply congrArg I
    funext n
    obtain ⟨e0,e1,e2,e3,e4⟩ := mc.tet ((t n).comp b)
    subst b
    simp only [d,RudolphDual4Cap.differential,← e0,← e1,← e2,← e3,← e4,Pi.add_apply,Pi.sub_apply]
    rfl
  have step (m : TwistedChains Y ℤ 4) :
      total G c I m d = linearCombination ℤ f (chainBoundary Y ℤ 3 m) := by
    induction m using Finsupp.induction_linear with
    | zero => simp [total]
    | add a b ha hb => simp only [total,map_add] at ha hb ⊢; rw [ha,hb]
    | single a r =>
      rw [total,linearCombination_single,chainBoundary,EdgeTwist.boundary,
        linearCombination_single,map_zsmul,Fin.sum_univ_five]
      have hh : period G I (fun u => d (r4 c u)) a =
          f (a.face 0) - f (a.face 1) + f (a.face 2) - f (a.face 3) + f (a.face 4) := by
        have h := eq (G.normalized a)
        change period G I _ (p.comp (G.normalized a)) =
          f (SingularSimplex.face (p.comp (G.normalized a)) 0) -
          f (SingularSimplex.face (p.comp (G.normalized a)) 1) +
          f (SingularSimplex.face (p.comp (G.normalized a)) 2) -
          f (SingularSimplex.face (p.comp (G.normalized a)) 3) +
          f (SingularSimplex.face (p.comp (G.normalized a)) 4) at h
        rwa [G.proj] at h
      rw [hh]
      norm_num [trivial_height,sub_eq_add_neg]
  change total G c I μ d = 0
  rw [step,Finsupp.linearCombination_apply,Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  have av : Set.range a ⊆ B := (Finsupp.mem_supported _ _).mp hμ ha
  have z : f a = 0 := by
    unfold f period
    suffices e : (fun n => v (r3 c ((t n).comp (G.normalized a)))) = 0 by rw [e,map_zero]
    funext n
    apply rel
    intro x
    change p (t n (G.normalized a (c.three x))) ∈ B
    rw [cy.down,← ContinuousMap.comp_apply,G.proj]
    exact av ⟨_,rfl⟩
  rw [z,smul_zero]

theorem polynomial (cy : Cyclic p t) (G : Gauge p t) (c : Coordinates) (s : Sums I)
    (z : Tri X → k) (a : SingularSimplex X 2) (q : k[T;T⁻¹]) :
    evaluate G c z (q • P k G a) =
      I (fun i => q.coeff i * z (r2 c ((t i).comp a))) := by
  let Z := (AddMonoidAlgebra.coeffLinearEquiv k (S := k) (M := ℤ)).symm
  obtain ⟨w,rfl⟩ := Z.surjective q
  induction w using Finsupp.induction_linear with
  | zero => simp; exact (map_zero I).symm
  | add x y hx hy =>
    rw [map_add,add_smul,map_add,hx,hy,← map_add]
    congr 1
    funext i
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Pi.add_apply,add_mul]
  | single j r =>
    have eq : Z (single j r) = r • LaurentPolynomial.T j := by
      apply LaurentPolynomial.ext
      intro n
      change (single j r) n = _
      rw [AddMonoidAlgebra.coeff_smul,LaurentPolynomial.T,AddMonoidAlgebra.coeff_single,
        smul_single,smul_eq_mul,mul_one]
    have pp : (LaurentPolynomial.T j : k[T;T⁻¹]) • P k G a = P k G ((t j).comp a) := by
      have proj : p.comp ((t j).comp a) = p.comp a := ContinuousMap.ext fun _ => cy.down _ _
      rw [P,P,proj,ContinuousMap.comp_apply,G.shift,LaurentPolynomial.T_add,smul_single,
        smul_eq_mul]
    rw [eq,smul_assoc,pp,map_smul,atP]
    let f := fun i => ((r • LaurentPolynomial.T j : k[T;T⁻¹]).coeff i) * z (r2 c ((t i).comp a))
    have zf (i) (h : i ≠ j) : f i = 0 := by
      simp [f,-LaurentPolynomial.single_eq_C_mul_T,LaurentPolynomial.T,Ne.symm h]
    have fs : (Function.support f).Finite := (Set.finite_singleton j).subset (fun i hi =>
      Classical.byContradiction fun h => hi (zf i h))
    rw [s f fs,finsum_eq_single _ j zf]
    simp [f,-LaurentPolynomial.single_eq_C_mul_T,LaurentPolynomial.T]

theorem simplex (cy : Cyclic p t) (mc : Matches c) (wt : Weight G θ) (s : Sums I)
    (σ : SingularSimplex Y 4) (φ : SingularSimplex Y 2 → k[T;T⁻¹]) (z : Tri X → k) :
    evaluate G c z (θ.cap (show 2 + 2 = 4 from rfl) φ (single σ 1)) =
      period G I (fun a => RudolphDual4Cap.product (decode G c φ) z (r4 c a)) σ := by
  let a := G.normalized σ
  let f := simplexVertex ∘ frontIndex (show 2 ≤ 4 by decide)
  let b := simplexVertex ∘ backIndex (show 2+2=4 from rfl)
  let u := a.comp (affineSimplex f)
  let v := a.comp (affineSimplex b)
  have hp : p.comp a = σ := G.proj _
  have h : θ.cap (show 2 + 2 = 4 from rfl) φ (single σ 1) =
      φ (p.comp u) • P k G v := by
    rw [← hp,EdgeTwist.cap_single,EdgeTwist.realize_single,one_smul,wt]
    have e : G.index (a (simplexVertex 0)) = 0 := G.zero _
    have hv : v (simplexVertex 0) = a (b 0) := congrArg a (affineSimplex_vertex b 0)
    rw [e,sub_zero,P,hv,Finsupp.smul_single,smul_eq_mul,mul_one]
    rfl
  rw [h,polynomial cy G c s]
  apply congrArg I
  funext i
  dsimp only
  rw [RudolphDual4Cap.product,← mc.initial,← mc.final,dec]
  have proj : p.comp ((t i).comp u) = p.comp u := ContinuousMap.ext fun _ => cy.down _ _
  have eu : u (simplexVertex 0) = a (simplexVertex 0) := congrArg a (affineSimplex_vertex f 0)
  change _ = (φ (p.comp ((t i).comp u))).coeff (G.index (t i (u (simplexVertex 0)))) *
    z (r2 c ((t i).comp v))
  rw [proj,eu,G.shift,G.zero,add_zero]

theorem pair : Pair_Stmt := by
  intro X Y k _ _ _ p t G θ c I cy mc wt s μ φ z
  induction μ using Finsupp.induction_linear with
  | zero => simp [total]
  | add a b ha hb => simp only [total,map_add] at ha hb ⊢; rw [ha,hb]
  | single σ r =>
    rw [total,linearCombination_single,mapCoeffs_single,Int.coe_castRingHom,
      ← Finsupp.smul_single_one, Int.cast_smul_eq_zsmul,map_zsmul,map_zsmul,simplex cy mc wt s]

end
end Frontier.RudolphDual4Period
