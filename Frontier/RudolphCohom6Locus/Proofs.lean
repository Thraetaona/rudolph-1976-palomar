module

public import Frontier.RudolphCohom6Locus.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Locus

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Frontier.RudolphPageCups Frontier.RudolphFlux Frontier.RudolphDual4Cap
  Frontier.RudolphStokes Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphPair5

variable {c : Coordinates}

theorem edgeRead (mc : Matches c) (g : SingularSimplex S 1 → ℝ) (d : Tri S) :
    (EdgeTwist.trivial S ℝ).coboundary 1 g (simplex c.two d) =
      g (simplex c.one (e12 d)) - g (simplex c.one (e02 d)) + g (simplex c.one (e01 d)) := by
  let a := simplex c.two d
  have eq : r2 c a = d :=
    ContinuousMap.ext fun t => congrArg d (c.two.symm_apply_apply t)
  change (EdgeTwist.trivial S ℝ).coboundary 1 g a = _
  rw [EdgeTwist.coboundary_apply,Fin.sum_univ_three,← eq,
    ← (mc.edge a).1,← (mc.edge a).2.1,← (mc.edge a).2.2]
  simp only [r1,simple]
  norm_num [trivial_height]
  ring

theorem slant : Slant_Stmt := by
  rintro X S _ _ c mc i φ ⟨g,hg⟩ w hw
  let v (x : S) : Edge (S × Circle) := ⟨fun t => (x,turn t),by fun_prop⟩
  let a (e : Edge (S × Circle)) := g (simplex c.one e)
  refine ⟨fun x => -a (v x),?_⟩
  intro e
  let s : Tri (S × Circle) := ⟨fun u => (e u.val.2,turn u.val.1),by fun_prop⟩
  let t : Tri (S × Circle) := ⟨fun u => (e u.val.1,turn u.val.2),by fun_prop⟩
  have eq : e12 s = e01 t := by
    apply ContinuousMap.ext
    intro j
    exact Prod.ext rfl (turn.target.trans turn.source.symm)
  change w.val (i.comp e) = -a (v (e 1)) - -a (v (e 0))
  rw [hw]
  simp only [RudolphPrism5.slab,prism₁,lift_apply_of,map_sub]
  change φ ((tube i).comp (simplex c.two s)) - φ ((tube i).comp (simplex c.two t)) = _
  rw [← congrFun hg (simplex c.two s),← congrFun hg (simplex c.two t),
    edgeRead mc,edgeRead mc,eq]
  change a (e01 t) - a (e02 s) + a (v (e 0)) -
    (a (v (e 1)) - a (e02 s) + a (e01 t)) = _
  ring

theorem nat (c : Coordinates) (z : closed ℝ X) (i : C(S,X)) (y : TwistedChains S ℝ 1) :
    readEdge c z (pushTwisted ℝ i 1 y) = readEdge c (pre ℝ i z) y := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,a,b,map_add]
  | single a r =>
    rw [readEdge,pushTwisted_single,linearCombination_single,readEdge,linearCombination_single]
    rfl

/- Pair5's conversion between ordered simplices and Canon simplices, now with support. -/
theorem locus : Locus_Stmt := by
  intro X _ _ _ c mc M a ha nz b rd A comp x hx
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  apply (Submodule.Quotient.mk_eq_zero (exacts ℝ ↥Aᶜ)).mpr
  apply exact_of_all mc (pre ℝ (inc Aᶜ) z)
  intro v hv
  let i := (RudolphPrism5.insert X).comp (inc Aᶜ)
  let μ := mapCoeffs (Int.castRingHom ℝ) 3 (sweep c a)
  let K : Set (X × Circle) := A ×ˢ univ
  let y := pushTwisted ℝ i 1 v
  have vy : chainBoundary _ ℝ 0 y = 0 := by
    rw [show y = _ from rfl,← chainBoundary_pushTwisted,hv,map_zero]
  have hy : y ∈ twistedWithin ℝ Kᶜ 1 :=
    pushTwisted_mem_within i (A := univ) (B := Kᶜ) (fun u _ h => u.property h.1)
      (twistedWithin_univ.ge trivial)
  have hμ : chainBoundary _ ℝ 2 μ = 0 := by
    unfold μ
    rw [← mapCoeffs_chainBoundary,sweeps mc a ha,map_zero]
  obtain ⟨φ,p,⟨q,hq⟩,ex⟩ := RudolphCohom6Support.dual M μ hμ
    (fun x => (generator M _ (sweeps mc a ha) x (nz x)).1)
    K (comp.prod isCompact_univ) y vy hy
  let f := fun d : Tri (X × Circle) => φ (simplex c.two d)
  have h (d : SingularSimplex (X × Circle) 2) : f (r2 c d) = φ d := by
    unfold f r2
    rw [simple]
  have df (t : Tet (X × Circle)) : delta f t = 0 := by
    let d := simplex c.three t
    have he := congrFun p d
    rw [EdgeTwist.coboundary_apply,Fin.sum_univ_four] at he
    norm_num [trivial_height] at he
    obtain ⟨j,k,l,m⟩ := mc.tri d
    rw [← show r3 c d = t from read3 c t,delta,← j,← k,← l,← m,h,h,h,h]
    simpa only [sub_eq_add_neg] using he
  obtain ⟨w,hw,ev⟩ := RudolphPrism5.slant f df
  have clear : (Submodule.Quotient.mk w : H1 ℝ X) ∈ vanishing A :=
    (Submodule.Quotient.mk_eq_zero _).mpr
      (slant mc (inc A) φ (ex _ (fun t => ⟨t.1.property,trivial⟩)) w hw)
  let z' := pre ℝ (project X) z
  have zero : readEdge c z' ((EdgeTwist.trivial _ ℝ).cap (show 2+1=3 from rfl) φ μ) = 0 := by
    rw [readEdge,linearCombination_cap_trivial]
    have e : (fun d : SingularSimplex (X × Circle) 3 => φ (d.face 3) * z'.val (r1 c (d.edge 2 3))) =
        fun d => back f z'.val (r3 c d) := by
      funext d
      rw [back,RudolphPair5.last mc,← (mc.tri d).2.2.2,h]
    rw [e]
    exact (eval3 c _ _).trans ((ev z a).trans ((rd w z).symm.trans (hx _ clear)))
  have u := congrArg (readEdge c z') hq
  rw [map_sub,zero,read_null mc,zero_sub,neg_eq_zero] at u
  exact (nat c z' i v).symm.trans u

end Frontier.RudolphCohom6Locus
end
