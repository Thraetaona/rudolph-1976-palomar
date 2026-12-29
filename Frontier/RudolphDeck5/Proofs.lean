module

public import Frontier.RudolphDeck5.Statements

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

namespace Frontier.RudolphDeck5

open Finsupp Frontier.RudolphPrism5 Frontier.RudolphLocal5 Frontier.RudolphCross5
  Frontier.RudolphLiftSum Frontier.RudolphShiftHomology
variable {G : Type} [AddGroup G] [Finite G] {p : C(Y,X)} {T : G → C(Y,Y)}

theorem comp {W : Type} [TopologicalSpace W] (p : C(Y,X)) (q : C(W,Y)) (d : C₂ W) :
    push₂ p (push₂ q d) = push₂ (p.comp q) d :=
  (map_comp_apply (f := fun a => q.comp a) (g := fun a => p.comp a) d).symm

theorem normLaw : Norm_Stmt := by
  intro X Y G _ _ _ _ p T pr L a
  let _ := Fintype.ofFinite G
  obtain ⟨b,hb⟩ := liftChains (fun u : Tri Y => p.comp u)
    (RudolphSweep.liftMap RudolphSmall.blow pr.cover pr.onto) a
  change push₂ p b = a at hb
  rw [← hb,L.a,RudolphLiftSum.total]
  constructor
  · rw [map_sum,Nat.card_eq_fintype_card]
    have e (g) : push₂ p (push₂ (T g) b) = push₂ p b := by
      rw [comp,show p.comp (T g) = p from ContinuousMap.ext (pr.above g)]
    change (∑ g, push₂ p (push₂ (T g) b)) = _
    simp only [e,Finset.sum_const,Finset.card_univ]
  intro g
  rw [map_sum]
  apply Fintype.sum_equiv (Equiv.addLeft g)
  intro j
  change push₂ (T g) (push₂ (T j) b) = push₂ (T (g+j)) b
  rw [comp,show (T g).comp (T j) = T (g+j) from ContinuousMap.ext (pr.mul g j)]

theorem transport (c : Coordinates) (p : C(Y,X)) (a : C₂ Y) :
    pushTwisted ℤ (extend p) 3 (sweep c a) = sweep c (push₂ p a) := by
  induction a using FreeAddCommGroup.induction_on with
  | zero => simp [sweep]
  | add _ _ h j => simp only [sweep,map_add] at h j ⊢;rw [h,j]
  | neg _ h => simp only [sweep,map_neg] at h ⊢; rw [h]
  | of d =>
    rw [show push₂ p (of d) = of (p.comp d) from rfl]
    simp only [sweep,encode,prism₂,lift_apply_of,map_add,map_sub,pushTwisted_single]
    rfl

omit [Finite G] in
theorem inject (pr : Principal p T) (g : G) : Function.Injective (extend (T g)) := by
  have id (y) : T 0 y = y := by
    obtain ⟨j,hj⟩ := pr.orbit y y rfl
    exact (congrArg (T 0) hj.symm).trans ((pr.mul 0 j _).trans (by rw [zero_add];exact hj))
  intro a b h
  have e : T g a.1 = T g b.1 := congrArg Prod.fst h
  have h' := congrArg (T (-g)) e
  rw [pr.mul,pr.mul,neg_add_cancel,id,id] at h'
  have v := congrArg Prod.snd h
  exact Prod.ext h' v

theorem whole : Whole_Stmt := by
  intro X Y G k _ _ _ _ _ _ _ _ _ _ p T pr U V L a ha w z ne
  obtain ⟨c,mc⟩ := coordinates
  have h : boundary2 (L.tri a) = 0 := by rw [L.one,ha,map_zero]
  apply RudolphPair5.page mc V _ h
  have ny : ∃ y, ¬ IsRelNull ∅ {y} (sweep c (L.tri a)) := by
    by_contra! all
    obtain ⟨d,hd⟩ := RudolphLocal5.zero V _ (sweeps mc _ h) all
    have e := congrArg (pushTwisted ℤ (extend p) 3) hd
    rw [chainBoundary_pushTwisted,transport,(normLaw pr L a).1,sweep,map_nsmul,map_nsmul,
      ← natCast_zsmul] at e
    apply visible mc a w z ne
    apply RudolphLocal5.zero U _ (sweeps mc _ ha)
    intro x
    by_contra bad
    apply (generator U _ (sweeps mc _ ha) x bad).2.1 (Nat.card G)
      (Int.natCast_ne_zero.mpr Nat.card_pos.ne')
    exact ⟨_,by rw [e,sweep,sub_self]; exact zero_mem _⟩
  obtain ⟨⟨y,t⟩,hy⟩ := ny
  rintro ⟨x,u⟩ hx
  let path := PathConnectedSpace.somePath (p y) (p x)
  let q := pr.cover.liftPath path.toContinuousMap y path.source
  have last : p (q 1) = p x :=
    (congrFun (pr.cover.liftPath_lifts _ _ path.source) 1).trans path.target
  obtain ⟨g,hg⟩ := pr.orbit x (q 1) last.symm
  have joined : Joined (y,t) (q 1,u) :=
    ⟨(⟨q,pr.cover.liftPath_zero _ _ path.source,rfl⟩ : Path y (q 1)).prod
      (PathConnectedSpace.somePath t u)⟩
  apply (generator V _ (sweeps mc _ h) _ hy).2.2 _ joined
  have eq : extend (T g) (x,u) = (q 1,u) := Prod.ext hg rfl
  have hh := hx.pushTwisted (extend (T g)) (B' := ∅) (L := {(q 1,u)}) (by simp)
    (fun _ bad he => bad (inject pr g (Eq.trans he eq.symm)))
  rwa [transport,(normLaw pr L a).2 g] at hh

end Frontier.RudolphDeck5
end
