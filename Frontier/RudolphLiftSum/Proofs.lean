module

public import Frontier.RudolphLiftSum.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphLiftSum
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphFour Frontier.RudolphStokes Frontier.RudolphShiftHomology Frontier.RudolphSpace Frontier.RudolphHeightBoundary Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageH1 Frontier.RudolphPageDual Frontier.RudolphMonodromy Frontier.RudolphOriented Frontier.RudolphSweep FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G] [Finite G]
    {p : C(Y,X)} {T : G → C(Y,Y)}

section
variable {B : Type} [TopologicalSpace B] {a : B}
    (E : (ContinuousMap.const B a).Homotopy (ContinuousMap.id B))
    (pr : Principal p T)

omit [AddGroup G] [Finite G] in
theorem total [Fintype G] (c : FreeAddCommGroup C(B,Y)) :
    norm T c = ∑ g, FreeAddCommGroup.map (fun u => (T g).comp u) c := by
  rw [norm,finsum_eq_sum_of_fintype,AddMonoidHom.finsetSum_apply]

include pr E in
theorem descend : ∃ L : FreeAddCommGroup C(B,X) →+ FreeAddCommGroup C(B,Y),
    ∀ c, L (FreeAddCommGroup.map (fun v => p.comp v) c) = norm T c := by
  let _ := Fintype.ofFinite G
  choose s hs using liftMap E pr.cover pr.onto
  let L := FreeAddCommGroup.lift (fun u => norm T (of (s u)))
  refine ⟨L,?_⟩
  suffices e : L.comp (FreeAddCommGroup.map (fun v => p.comp v)) = norm T from
    fun c => DFunLike.congr_fun e c
  apply lift_ext
  intro u
  change L (of (p.comp u)) = _
  rw [show L (of (p.comp u)) = norm T (of (s (p.comp u))) from lift_apply_of _ _]
  obtain ⟨g,hg⟩ := pr.orbit (u a) (s (p.comp u) a) (DFunLike.congr_fun (hs (p.comp u)) a).symm
  have r : (T g).comp u = s (p.comp u) :=
    sameLift E pr.cover _ _ (by rw [hs]; exact ContinuousMap.ext fun t => pr.above g (u t)) a hg
  rw [← r,total,total]
  apply Fintype.sum_equiv (Equiv.addRight g)
  intro j
  exact congrArg of (show (T j).comp ((T g).comp u) = (T (j+g)).comp u from
    ContinuousMap.ext fun t => pr.mul j g (u t))

end

theorem lifts : RudolphLiftSum.Lift_Stmt := by
  intro X Y G _ _ _ _ p T pr
  let _ := Fintype.ofFinite G
  obtain ⟨e,he⟩ := descend expandI pr
  obtain ⟨a,ha⟩ := descend RudolphSmall.blow pr
  obtain ⟨b,hb⟩ := descend expandTet pr
  obtain ⟨d,hd⟩ := descend expandFour pr
  change ∀ c, e (push₁ p c) = _ at he
  change ∀ c, a (push₂ p c) = _ at ha
  change ∀ c, b (push₃ p c) = _ at hb
  change ∀ c, d (push₄ p c) = _ at hd
  refine ⟨⟨e,a,b,d,he,ha,hb,hd,?_,?_,?_⟩⟩
  · intro c
    obtain ⟨v,hv⟩ := liftChains (fun u : Tri Y => p.comp u)
      (liftMap RudolphSmall.blow pr.cover pr.onto) c
    change push₂ p v = c at hv
    rw [← hv,natural₂,ha,he,total,total,map_sum]
    exact Finset.sum_congr rfl fun g _ => natural₂ (T g) v
  · intro c
    obtain ⟨v,hv⟩ := liftChains (fun u : Tet Y => p.comp u)
      (liftMap expandTet pr.cover pr.onto) c
    change push₃ p v = c at hv
    rw [← hv,natural₃,hb,ha,total,total,map_sum]
    exact Finset.sum_congr rfl fun g _ => natural₃ (T g) v
  · intro c
    obtain ⟨v,hv⟩ := liftChains (fun u : Four Y => p.comp u)
      (liftMap expandFour pr.cover pr.onto) c
    change push₄ p v = c at hv
    rw [← hv,natural₄,hd,hb,total,total,map_sum]
    exact Finset.sum_congr rfl fun g _ => natural₄ (T g) v

theorem equivariant : Equivariant_Stmt := by
  rintro X Y G _ _ _ _ p T pr L g f β over twist c ⟨b,hb⟩
  let _ := Fintype.ofFinite G
  let i : C(Y,Y) := ⟨f,f.continuous⟩
  let j : C(X,X) := ⟨g,g.continuous⟩
  have e : push₂ i (L.tri c) = L.tri (push₂ j c) := by
    obtain ⟨v,hv⟩ := liftChains (fun u : Tri Y => p.comp u)
      (liftMap RudolphSmall.blow pr.cover pr.onto) c
    change push₂ p v = c at hv
    have cp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        (f : C(Y,Z)) (g : C(X,Y)) (u : C₂ X) :
        push₂ f (push₂ g u) = push₂ (f.comp g) u :=
      (map_comp_apply (f := fun a => g.comp a) (g := fun a => f.comp a) u).symm
    rw [← hv,cp j p,show j.comp p = p.comp i from ContinuousMap.ext fun y => (over y).symm,
      ← cp,L.a,L.a,total,total,map_sum]
    apply Fintype.sum_equiv β
    intro k
    change push₂ i (push₂ (T k) v) = push₂ (T (β k)) (push₂ i v)
    rw [cp,cp,show i.comp (T k) = (T (β k)).comp i from ContinuousMap.ext (twist k)]
  refine ⟨L.tet b,?_⟩
  change push₂ i _ - _ = _
  rw [e,← map_sub,L.two,← hb]

theorem support : Support_Stmt := by
  intro X Y G _ _ _ _ p T pr L H
  let _ := Fintype.ofFinite G
  change away H ≤ (away (H ∘ p)).comap L.tet
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨a,ha⟩ := liftMap expandTet pr.cover pr.onto v
  change L.tet (of v) ∈ away (H ∘ p)
  rw [← ha,show of (p.comp a) = push₃ p (of a) from rfl,L.b,total]
  apply AddSubgroup.sum_mem
  intro g _
  apply AddSubgroup.subset_closure
  refine ⟨(T g).comp a,?_,rfl⟩
  intro u
  rw [Function.comp_apply,ContinuousMap.comp_apply,pr.above]
  exact (DFunLike.congr_fun ha u).symm ▸ hv u

end
end Frontier.RudolphLiftSum
