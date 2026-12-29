module

public import Frontier.RudolphPair5.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Canon Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap Frontier.RudolphStokes
  Frontier.RudolphDual4Coordinates Frontier.RudolphOriented FreeAddCommGroup
open scoped unitInterval
variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k]

namespace Frontier.RudolphPair5

open Finsupp Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5
variable {c : Coordinates}

lemma ends (mc : Matches c) : c.one 0 = simplexVertex 0 ∧ c.one 1 = simplexVertex 1 := by
  let a : SingularSimplex (ClosedSimplex 2) 2 := ContinuousMap.id (ClosedSimplex 2)
  obtain ⟨p,q,r⟩ := mc.edge a
  have h₀ : a.face 1 (c.one 0) = a.face 2 (c.one 0) :=
    (DFunLike.congr_fun q 0).trans (DFunLike.congr_fun r 0).symm
  have h₁ : a.face 1 (c.one 1) = a.face 0 (c.one 1) :=
    (DFunLike.congr_fun q 1).trans (DFunLike.congr_fun p 1).symm
  have ev (i : Fin 3) (t : I) (j : Fin 2) :
      (a.face i (c.one t)).val (i.succAbove j) = (c.one t).val j :=
    stdSimplex_map_apply_of_injective Fin.succAbove_right_injective _ _
  have out (i : Fin 3) (t : I) : (a.face i (c.one t)).val i = 0 :=
    stdSimplex_map_apply_of_notMem _ (Fin.succAbove_ne i)
  have z : (c.one 0).val 1 = 0 := (ev 1 0 1).symm.trans (by rw [h₀]; exact out 2 0)
  have u : (c.one 1).val 0 = 0 := (ev 1 1 0).symm.trans (by rw [h₁];exact out 0 1)
  have ez := (c.one 0).prop.2
  have eu := (c.one 1).prop.2
  rw [Fin.sum_univ_two,z,add_zero] at ez
  rw [Fin.sum_univ_two,u,zero_add] at eu
  constructor <;> apply Subtype.ext <;> funext i <;> fin_cases i <;>
    first | exact ez | exact z | exact u | exact eu

def readEdge (c : Coordinates) (z : closed k X) :=
  linearCombination k (fun a => z.val (r1 c a))

lemma read_null (mc : Matches c) (z : closed k X) (y : TwistedChains X k 2) :
    readEdge c z (chainBoundary X k 1 y) = 0 := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h j => rw [map_add,map_add,h,j,zero_add]
  | single a r =>
    obtain ⟨p,q,u⟩ := mc.edge a
    rw [← smul_single_one a r,map_smul,map_smul,bnd,Fin.sum_univ_three,readEdge]
    norm_num [linearCombination_single,p,q,u]
    rw [← z.property (r2 c a)]
    right
    ring

lemma exact_of_all (mc : Matches c) (z : closed k X)
    (h : ∀ v, chainBoundary X k 0 v = 0 → readEdge c z v = 0) : z ∈ exacts k X := by
  let A : C₁ X →+ TwistedChains X k 1 := lift fun e => single (simplex c.one e) 1
  let B : C₀ X →+ TwistedChains X k 0 := lift fun x => single (ContinuousMap.const _ x) 1
  have e : (chainBoundary X k 0).toAddMonoidHom.comp A = B.comp boundary1 := by
    apply lift_ext
    intro v
    simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,A,lift_apply_of,
      chainBoundary,EdgeTwist.boundary_single_ends,B,boundary1,map_sub]
    rw [show simplex c.one v (simplexVertex 1) = v 1 from
      congrArg v (c.one.symm_apply_eq.mpr (ends mc).2.symm),
      show simplex c.one v (simplexVertex 0) = v 0 from
      congrArg v (c.one.symm_apply_eq.mpr (ends mc).1.symm)]
    exact congrArg (· - _) (one_smul k _)
  obtain ⟨s,hs⟩ := RudolphHandle4Tests.closeUp X
  refine ⟨fun x => readEdge c z (A (s (of x))),?_⟩
  intro v
  have cl : chainBoundary X k 0 (A (of v - s (boundary1 (of v)))) = 0 :=
    (DFunLike.congr_fun e _).trans (by rw [AddMonoidHom.comp_apply,hs,map_zero])
  have he := h _ cl
  have m : readEdge c z (A (of v)) = z.val v := by
    unfold A
    rw [lift_apply_of,readEdge,linearCombination_single,one_smul,
      show r1 c (simplex c.one v) = v from
        ContinuousMap.ext fun x => congrArg v (c.one.symm_apply_apply x)]
  rw [map_sub,map_sub,m,sub_eq_zero,boundary1,lift_apply_of,map_sub,map_sub,map_sub] at he
  exact he

lemma last (mc : Matches c) (a : SingularSimplex X 3) :
    r1 c (a.edge 2 3) = e12 (f0 (r3 c a)) := by
  rw [← (mc.tri a).1,← (mc.edge _).1]
  have h : affineSimplex (simplexVertex (n := 3)) = ContinuousMap.id (ClosedSimplex 3) :=
    ContinuousMap.ext affineSimplex_simplexVertex
  have t : (a.face 0).face 0 = a.comp (affineSimplex
      ((simplexVertex ∘ (0:Fin 4).succAbove) ∘ (0:Fin 3).succAbove)) := by
    rw [← affineSimplex_face,← affineSimplex_face,h]
    rfl
  rw [t]
  apply congrArg (r1 c)
  refine ContinuousMap.ext fun x => congrArg a ?_
  rw [show (simplexVertex ∘ (0:Fin 4).succAbove) ∘ (0:Fin 3).succAbove =
    (simplexVertex ∘ (![2,3] : Fin 2 → Fin 4)) from by funext i;fin_cases i <;> rfl]
  exact map_eq_affineSimplex _ x

theorem pair : Pair_Stmt := by
  intro X _ _ _ c mc M y hy localgen z hz
  let μ := mapCoeffs (Int.castRingHom ℝ) 3 (encode c.three y)
  let θ := EdgeTwist.trivial X ℝ
  have d : θ.boundary 2 μ = 0 := by
    change chainBoundary X ℝ 2 _ = _
    unfold μ
    rw [← mapCoeffs_chainBoundary,sync mc,hy,map_zero,map_zero]
  have rel : θ.boundary 2 μ ∈ twistedWithin ℝ (manifoldBoundary 3 X) 2 := d ▸ zero_mem _
  have ac := (θ.comap (subtypeInclusion Set.univ)).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    M.1 isOpen_univ rel (fun x _ => by rw [M.2];exact localgen x)
  apply exact_of_all mc
  intro v hv
  have mem : θ.boundary 0 v ∈ twistedWithin ℝ (manifoldBoundary 3 X) 0 := by
    rw [show θ.boundary 0 v = 0 from hv];exact zero_mem _
  obtain ⟨φ,p,b,hb⟩ := θ.exists_twistedCap_sub_boundary_mem rel ac
    (show 2 + (0 + 1) = 2 + 1 from rfl) mem
  rw [M.2,twistedWithin_empty,Submodule.mem_bot,sub_eq_zero] at hb
  let f := fun d : Tri X => φ (simplex c.two d)
  have h (a : SingularSimplex X 2) : f (r2 c a) = φ a := by
    unfold f r2
    rw [simple]
  have df (t : Tet X) : delta f t = 0 := by
    let a := simplex c.three t
    have he := congrFun p a
    unfold θ at he
    rw [EdgeTwist.trivial_inv,EdgeTwist.coboundary_apply,Fin.sum_univ_four] at he
    norm_num [trivial_height] at he
    obtain ⟨i,j,l,m⟩ := mc.tri a
    rw [← show r3 c a = t from read3 c t,delta,← i,← j,← l,← m,h,h,h,h]
    simpa only [sub_eq_add_neg] using he
  have ev : readEdge c z (θ.cap (show 2 + 1 = 3 from rfl) φ μ) = 0 := by
    rw [readEdge,linearCombination_cap_trivial]
    have e : (fun a : SingularSimplex X 3 => φ (a.face 3) * z.val (r1 c (a.edge 2 3))) =
        fun a => back f z.val (r3 c a) := by
      funext a
      rw [back,last mc,← (mc.tri a).2.2.2,h]
    rw [e]
    exact (eval3 c _ y).trans (hz f df)
  have u := congrArg (readEdge c z) hb
  rw [map_sub,ev,read_null mc,zero_sub,neg_eq_zero] at u
  exact u

theorem page : Page_Stmt := by
  intro X _ _ _ c mc M a ha nz b rd
  have null (z : closed ℝ X) (h : ∀ w, cup w z a = 0) : z ∈ exacts ℝ X := by
    obtain ⟨u,hu⟩ := pair mc M (prism₂ (spin X) a) (by rw [prismLaw₂,sub_self,ha,map_zero,sub_self])
      (fun x => (generator M _ (sweeps mc a ha) x (nz x)).1) (pre ℝ (project X) z)
      (fun f hf => by
        obtain ⟨w,_,e⟩ := slant f hf
        exact (e z a).trans (h w))
    exact ⟨fun x => u (x,1),fun e => hu ((insert X).comp e)⟩
  constructor
  · intro v h
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).mpr (null z fun w => by
      rw [skew _ ha,← rd,h,neg_zero])
  intro v h
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (Submodule.Quotient.mk_eq_zero _).mpr (null z fun w => (rd w z).symm.trans (h _))

end Frontier.RudolphPair5
end
