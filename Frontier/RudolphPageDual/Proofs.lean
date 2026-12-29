module

public import Frontier.RudolphPageDual.Statements
public import Frontier.RudolphCrossing.Proofs
public import Frontier.RudolphStokes.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphPageDual
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCoverRank Frontier.RudolphCrossing Frontier.RudolphCircle
  Frontier.RudolphPageH1 Frontier.RudolphFlight Frontier.RudolphPhase
noncomputable section

variable {k X Y : Type} [Field k] [TopologicalSpace X] [TopologicalSpace Y]
  {A K : Set X} {p : Y → X} {h : Y → ℝ} {F : Motion ↥A}

open FreeAddCommGroup

theorem vanishing {B : Type} [TopologicalSpace B] (z w : closed k B) (H : B → ℝ) (D : C₄ B) :
    vol z (secondRaw H w.val) D = 0 := by
  suffices e : vol z (secondRaw H w.val) = 0 from DFunLike.congr_fun e D
  apply lift_ext
  intro d
  simp only [RudolphStokes.vol,lift_apply_of,secondRaw,dg,w.property (f0 (d0 d)),sub_self,mul_zero,
    AddMonoidHom.zero_apply]

theorem page : Page_Stmt := by
  intro k _ X Y _ _ A K p h F le L hc H c hb
  obtain ⟨ω,eq,skew,alt⟩ := RudolphPageCups.form k _ c hb
  refine ⟨ω,eq,skew,alt,?_⟩
  intro D fill t P
  have ev := RudolphStokes.stokes L (sub p le) H (hc.comp continuous_subtype_val) (fun _ => rfl)
    c hb D fill ω eq
  have isoP : P ≤ ω.orthogonal P := by
    rintro _ ⟨v,rfl⟩ _ ⟨u,rfl⟩
    obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ u
    obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ v
    have e := ev z w.val (pre k (sub p le) w) (fun _ => rfl) t
    rw [vanishing,eq_comm,neg_eq_zero] at e
    exact e
  refine ⟨isoP,fun det inj => le_antisymm ?_ isoP⟩
  intro v hv
  obtain ⟨e,rep⟩ := RudolphPageH1.iso k L
  obtain ⟨u,rfl⟩ := e.surjective v
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  change e.toLinearMap (Submodule.Quotient.mk w) ∈ P
  change e.toLinearMap (Submodule.Quotient.mk w) ∈ ω.orthogonal P at hv
  rw [rep t] at hv ⊢
  let S := inside p K A
  let j : C(↥S,↥(p ⁻¹' A)) := ⟨fun v => ⟨v.val.val,v.property⟩,by fun_prop⟩
  let i : C(↥(p ⁻¹' A),↥S) := ⟨fun v => ⟨sub p le v,v.property⟩,by fun_prop⟩
  obtain ⟨g,hg⟩ := RudolphActualPair.onto (RudolphCocycles.pull j w)
  have ext (a : Edge ↥(p ⁻¹' A)) : g.val ((sub p le).comp a) = w.val a :=
    congrFun (congrArg Subtype.val hg) (i.comp a)
  have zero (z : closed k ↥(p ⁻¹' K)) : vol z (secondRaw H g.val) D = 0 := by
    rw [ev z _ w ext t,neg_eq_zero]
    exact hv _ ⟨Submodule.Quotient.mk z,rfl⟩
  obtain ⟨z,hz⟩ := cross k S H (hc.comp continuous_subtype_val) det D inj g zero
  have same : pre k (sub p le) z = w := by
    refine Subtype.ext (funext fun a => ?_)
    exact congrFun (congrArg Subtype.val (hz.trans hg)) (i.comp a)
  refine ⟨Submodule.Quotient.mk z,?_⟩
  change pull k (slice L t) (Submodule.Quotient.mk (pre k (sub p le) z)) = _
  rw [same]

end
end Frontier.RudolphPageDual
