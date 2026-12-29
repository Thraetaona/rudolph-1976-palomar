module

public import Frontier.RudolphIncidence.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace Frontier.RudolphIncidence
open Frontier.RudolphSingular Frontier.RudolphCocycles Frontier.RudolphCochainEnds Frontier.RudolphStep Frontier.RudolphCoverRank Frontier.RudolphActualPair Frontier.RudolphStokes Frontier.RudolphCrossing Frontier.RudolphFlux FreeAddCommGroup
open scoped unitInterval
noncomputable section

variable {X Y k : Type} [TopologicalSpace X] [TopologicalSpace Y] [Field k] {A : Set X}
    {H : X → ℝ} {j : C(Y,X)} {g : ℕ} {a b : Fin g → Edge Y}

theorem bounding : Bound_Stmt := by
  intro X k _ _ c hz
  by_contra hn
  unfold bounds at hn
  obtain ⟨f,nz,le⟩ := Submodule.exists_le_ker_of_notMem hn
  let z : closed k X :=
    ⟨fun e => f (Finsupp.single e 1),fun a => by
      have hf : f (face k a) = 0 := le (Submodule.subset_span ⟨a,rfl⟩)
      rw [face,map_sub,map_add,sub_eq_zero] at hf
      exact hf⟩
  have eq : integrate z.val = f := by
    apply Finsupp.lhom_ext
    intro e t
    rw [show Finsupp.single e t = t • Finsupp.single e (1:k) from by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,RudolphFlux.unit]
  exact nz (eq ▸ hz z : f c = 0)

theorem reverse : Reverse_Stmt := by
  intro X Y k _ _ _ A H j g a b hc det inj norm gen ω exp P v hv
  obtain ⟨J,test⟩ := norm
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
  let u := fun i => j.comp (a i)
  let t := fun i => j.comp (b i)
  let c : Chains k (Edge X) := ∑ i, (w.val (b i) • Finsupp.single (u i) (1:k) -
    w.val (a i) • Finsupp.single (t i) (1:k))
  have ev (f : Edge X → k) :
      integrate f c = ∑ i, (f (u i)*w.val (b i) - f (t i)*w.val (a i)) := by
    simp only [c,map_sum,map_sub,map_smul,smul_eq_mul,RudolphFlux.unit,mul_comm]
  have bc : bounds c := by
    apply bounding
    intro z
    rw [ev]
    apply (exp (pull j z) w).symm.trans
    exact hv _ ⟨Submodule.Quotient.mk z,rfl⟩
  have low (d : Tet X) : integrate (fun e => J.lower e d) c = 0 := by
    rw [ev]
    apply Finset.sum_eq_zero
    intro i _
    rw [J.rel _ (fun x => inj _) d,J.rel _ (fun x => inj _) d]
    ring
  let G : allowed k A := ∑ i, (w.val (b i) • (⟨_,(test i).1⟩ : allowed k A) -
    w.val (a i) • (⟨_,(test i).2.1⟩ : allowed k A))
  have ge (e : Edge X) : G.val e = integrate (fun y => J.trace y e) c := by
    rw [ev]
    simp only [G,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_sub,Submodule.coe_smul,
      Pi.sub_apply,Pi.smul_apply,smul_eq_mul,u,t,mul_comm]
  obtain ⟨z,hz⟩ := RudolphFlux.transfer hc det J c bc low G ge
  have eq (e : Edge Y) : (pull j z).val e = integrate (fun y => J.trace y (j.comp e)) c := by
    rw [← ge]
    let j' : C(Y,↥A) := ⟨fun y => ⟨j y,inj y⟩,by fun_prop⟩
    exact congrFun (congrArg Subtype.val hz) (j'.comp e)
  refine ⟨Submodule.Quotient.mk z,?_⟩
  change Submodule.Quotient.mk (pull j z) = _
  apply (Submodule.Quotient.eq _).mpr
  apply gen
  · intro l
    change (pull j z).val (a l) - w.val (a l) = 0
    rw [eq,ev]
    simp [u,t,fun i => ((test i).2.2 l).1,fun i => ((test i).2.2 l).2.2.1]
  · intro l
    change (pull j z).val (b l) - w.val (b l) = 0
    rw [eq,ev]
    simp [u,t,fun i => ((test i).2.2 l).2.1,fun i => ((test i).2.2 l).2.2.2]

end
end Frontier.RudolphIncidence
