module

public import Frontier.RudolphHandleCups.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphHandleCups
open Frontier.RudolphTowers Frontier.RudolphWinding Frontier.RudolphZRoots
  Frontier.RudolphXPage Frontier.RudolphSmoothSigned Frontier.RudolphSmooth
  Frontier.RudolphLagFinish Frontier.RudolphPageH1 Frontier.RudolphSingular
open scoped Classical
noncomputable section

open Frontier.RudolphHandlePeriods Frontier.RudolphPageCups Frontier.RudolphCircle
  Frontier.RudolphOriented Frontier.RudolphZHolonomy FreeAddCommGroup
variable {N : ℕ} {D : Forest N} {X : Type} [TopologicalSpace X] {x : X} {h : C(X,X)}
  {k : Type} [Field k]

theorem representative (g : Travel x) : ∃ r, cls r = g := by
  obtain ⟨r,hr⟩ := Path.Homotopic.Quotient.mk_surjective g.toMul.unop.toPath
  exact ⟨r,congrArg (fun w => Additive.ofMul (MulOpposite.op (FundamentalGroup.fromPath w))) hr⟩

theorem triangle (a b r : Path x x) (eq : cls a + cls b = cls r) :
    ∃ c : C₂ X, boundary2 c = of a.toContinuousMap + of b.toContinuousMap - of r.toContinuousMap ∧
      (∀ {k : Type} [Field k] (z w : closed k X),
        cup z w c = z.val a.toContinuousMap * w.val b.toContinuousMap) ∧
      ∀ {k : Type} [Field k] (z : closed k X),
        z.val a.toContinuousMap + z.val b.toContinuousMap = z.val r.toContinuousMap := by
  obtain ⟨d,u,v,t⟩ := (fill a b r).mp
    (Path.Homotopic.Quotient.exact (congrArg (fun g : Travel x => g.toMul.unop.toPath) eq))
  refine ⟨of d,?_,?_,?_⟩
  · simp only [boundary2,lift_apply_of,u,v,t]
  · intro k _ z w
    simp only [cup,lift_apply_of,u,v]
  · intro k _ z
    rw [← u,← v,← t]
    exact z.property d

theorem handle (a b r : Path x x) (eq : cls a + cls b - (cls b + cls a) = cls r) :
    ∃ c : C₂ X, boundary2 c = -of r.toContinuousMap ∧
      (∀ {k : Type} [Field k] (z w : closed k X),
        cup z w c = z.val a.toContinuousMap * w.val b.toContinuousMap -
          z.val b.toContinuousMap * w.val a.toContinuousMap) ∧
      ∀ {k : Type} [Field k] (z : closed k X), z.val r.toContinuousMap = 0 := by
  obtain ⟨d,bd,vd,ad⟩ := triangle a b (a.trans b) rfl
  obtain ⟨e,be,ve,ae⟩ := triangle b a (b.trans a) rfl
  obtain ⟨f,bf,vf,af⟩ := triangle r (b.trans a) (a.trans b)
    (eq.symm ▸ sub_add_cancel _ _)
  have zero {k : Type} [Field k] (z : closed k X) : z.val r.toContinuousMap = 0 := by
    have hz := af z
    rw [← ad,← ae,add_comm (z.val b.toContinuousMap)] at hz
    exact add_right_cancel (hz.trans (zero_add _).symm)
  refine ⟨d-e-f,?_,?_,@zero⟩
  · rw [map_sub,map_sub,bd,be,bf]
    abel
  · intro k _ z w
    rw [map_sub,map_sub,vd,ve,vf,zero,zero_mul,sub_zero]

theorem polygon : Polygon_Stmt := by
  intro X _ x g
  induction g with
  | zero =>
    intro a b r eq
    change 0 = cls r at eq
    obtain ⟨d,bd,vd,ad⟩ := triangle r r r (by rw [← eq,zero_add])
    refine ⟨-d,?_,?_⟩
    · rw [map_neg,bd,add_sub_cancel_right]
    · intro k _ z w
      have hz : z.val r.toContinuousMap = 0 := add_right_cancel ((ad z).trans (zero_add _).symm)
      rw [map_neg,vd,hz,zero_mul,neg_zero,Fin.sum_univ_zero]
  | succ g ih =>
    intro a b r eq
    rw [List.ofFn_succ,word] at eq
    obtain ⟨s,hs⟩ := representative (cls (a 0) + cls (b 0) - (cls (b 0) + cls (a 0)))
    obtain ⟨t,ht⟩ := representative (word (List.ofFn fun i : Fin g =>
      (cls (a i.succ),cls (b i.succ))))
    obtain ⟨d,bd,vd,zd⟩ := handle _ _ _ hs.symm
    obtain ⟨e,be,ve⟩ := ih (fun i => a i.succ) (fun i => b i.succ) t ht.symm
    obtain ⟨f,bf,vf,_⟩ := triangle s t r (by rw [hs,ht]; exact eq)
    refine ⟨d+e+f,?_,?_⟩
    · rw [map_add,map_add,bd,be,bf]
      abel
    · intro k _ z w
      rw [map_add,map_add,vd,ve,vf,zd,zero_mul,add_zero,Fin.sum_univ_succ]

theorem cycle : Cycle_Stmt := by
  intro N D X _ P rel
  obtain ⟨c,bc,vc⟩ := polygon P.g P.a P.b (Path.refl P.home) rel
  obtain ⟨d,bd,vd,ad⟩ := triangle (Path.refl P.home) (Path.refl P.home) (Path.refl P.home)
    (zero_add 0)
  refine ⟨c+d,?_,?_⟩
  · rw [map_add,bc,bd,add_sub_cancel_right,neg_add_cancel]
  · intro k _ z w
    have hz : z.val (Path.refl P.home).toContinuousMap = 0 :=
      add_right_cancel ((ad z).trans (zero_add _).symm)
    rw [map_add,vc,vd,hz,zero_mul,add_zero]
    rfl

theorem coordinates {P : Handles D X} {c : C₂ X} (ev : Evaluates P c)
    {ω : LinearMap.BilinForm k (H1 k X)} (read : reads c ω) (u v : H1 k X) :
    ω u v = ∑ i, formAt P.g (P.rows k u) (P.rows k v) i := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  exact (read z w).trans (ev z w)

theorem pairing : Pairing_Stmt := by
  intro N D X _ P c ev k _ bij ω read
  have value := coordinates ev read
  constructor
  · let _ := FiniteDimensional.of_injective _ bij.1
    rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot]
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply bij.1
    rw [map_zero]
    funext t
    obtain ⟨i,b⟩ := t
    obtain ⟨w,hw⟩ := bij.2 (Pi.single (i,!b) 1)
    have e := value v w
    rw [hv,LinearMap.zero_apply,hw,Finset.sum_eq_single i] at e
    · cases b <;> simp [formAt] at e <;> first | exact e | exact e.symm
    · intro j _ ne
      simp [formAt,ne]
    · simp
  intro q turn b
  have left (x u v) : b (weight D x (q u)) (q v) =
      ∑ i, x (P.node i) * formAt P.g (P.rows k u) (P.rows k v) i := by
    dsimp only [b]
    rw [LinearMap.BilinForm.congr_apply,q.symm_apply_apply,value]
    apply Finset.sum_congr rfl
    intro i _
    simp only [formAt,turn]
    ring
  have right (x u v) : b (q u) (weight D x (q v)) =
      ∑ i, x (P.node i) * formAt P.g (P.rows k u) (P.rows k v) i := by
    dsimp only [b]
    rw [LinearMap.BilinForm.congr_apply,q.symm_apply_apply,value]
    apply Finset.sum_congr rfl
    intro i _
    simp only [formAt,turn]
    ring
  refine ⟨?_,right⟩
  intro x u v
  obtain ⟨u,rfl⟩ := q.surjective u
  obtain ⟨v,rfl⟩ := q.surjective v
  rw [left,right]

end
end Frontier.RudolphHandleCups
