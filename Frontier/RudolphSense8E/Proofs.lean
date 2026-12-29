module

public import Frontier.RudolphSense8E.Statements

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 2200000

noncomputable section
open Frontier.RudolphModel5
open Canon Set Topology FreeAddCommGroup
open scoped unitInterval
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphPageCups Frontier.RudolphDual4Coordinates Frontier.RudolphOriented
  Frontier.RudolphLocal5 Frontier.RudolphCross5 Frontier.RudolphLocal6
  Frontier.RudolphDeck5 Frontier.RudolphLiftSum Frontier.RudolphCaps5Glue
  Frontier.RudolphCohom6Radial Frontier.RudolphCohom6Restrict
  Frontier.RudolphCohom6Collar Frontier.RudolphCohom6Blocks
  Frontier.RudolphPatch7 Frontier.RudolphAcross7 Frontier.RudolphRetain7
namespace Frontier.RudolphSense8E

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y]


open Frontier.RudolphTowers Frontier.RudolphBookAnnuli Frontier.RudolphBookCyclic
  Frontier.RudolphBookLoops Frontier.RudolphBookGlue Frontier.RudolphMonodromy
  Frontier.RudolphPhase Frontier.RudolphCaps5Actual Frontier.RudolphFlight

variable {A : Set X} {F : Book ↥A} {Z : FiberBundleCore X X ℤ} {h : Z.TotalSpace → ℝ} {x : X}
    {n : ℕ} {D : Forest n} {R : Return F.flow Z h (AddMonoidHom.id ℤ) 1 x}

private def interpolate (t : I) : Radial :=
  ⟨1/2 - (t:ℝ)/4,by constructor <;> linarith [t.2.1,t.2.2]⟩

theorem cylinders : Cylinders_Stmt := by
  rintro X _ A F Z h x n D R V ⟨j₀,hj⟩
  let m : Radial := ⟨3/8,by norm_num⟩
  have lo : m ≠ RudolphBookCyclic.inner := by
    intro he
    have hh : (3:ℝ)/8 = 1/4 := congrArg Subtype.val he
    norm_num at hh
  have hi : m ≠ outerRim := by
    intro he
    have hh : (3:ℝ)/8 = 1/2 := congrArg Subtype.val he
    norm_num at hh
  have removed (j : Fin n) (a : Fin (D.copies j)) (z : Circle) :
      (V j).circles (a,z,m) ∉ trim V := fun h => h ⟨j,a,z,m,lo,hi,rfl⟩
  have outside (j : Fin n) (a : Fin (D.copies j)) (z : Circle) (r : Radial) :
      (V j).circles (a,z,r) ∉ interior (trim V) := by
    let f (t : Radial) := (V j).circles (a,z,t)
    have cf : Continuous f := by unfold f; fun_prop
    let U := f ⁻¹' interior (trim V)
    have sub : U ⊆ {RudolphBookCyclic.inner,outerRim} := by
      intro s hs
      by_contra bad
      exact (interior_subset (show f s ∈ interior (trim V) from hs))
        ⟨j,a,z,s,fun e => bad (Or.inl e),fun e => bad (Or.inr e),rfl⟩
    have fin : U.Finite := ((Set.finite_singleton _).insert _).subset sub
    have cl : IsClopen U := ⟨fin.isClosed,isOpen_interior.preimage cf⟩
    let _ : PreconnectedSpace Radial := Subtype.preconnectedSpace isPreconnected_Icc
    intro hr
    have mem : m ∈ U := (cl.eq_univ ⟨r,hr⟩).symm ▸ mem_univ _
    exact removed j a z (interior_subset (show f m ∈ interior (trim V) from mem))
  refine ⟨⟨_,removed j₀ ⟨0,hj⟩ 1⟩,outside,?_⟩
  intro w hw
  let U := (interior (trim V))ᶜ
  let ring (j : Fin n) (a : Fin (D.copies j)) (r : Radial) : C(Circle,↥U) :=
    ⟨fun z => ⟨(V j).circles (a,z,r),outside j a z r⟩,by fun_prop⟩
  let H (j : Fin n) (a : Fin (D.copies j)) :
      (ring j a outerRim).Homotopy (ring j a RudolphBookCyclic.inner) := {
    toFun := fun x => ring j a (interpolate x.1) x.2
    continuous_toFun := by
      unfold ring interpolate
      simp only [ContinuousMap.coe_mk]
      fun_prop
    map_zero_left := fun z => by rw [show interpolate 0 = outerRim by
      apply Subtype.ext; change (1:ℝ)/2 - 0/4 = 1/2;ring]
    map_one_left := fun z => by rw [show interpolate 1 = RudolphBookCyclic.inner by
      apply Subtype.ext;change (1:ℝ)/2 - 1/4 = 1/4;ring] }
  have read (j a r) (v : C₁ Circle) : push₁ (inc U) (push₁ (ring j a r) v) =
      push₁ (seam (V j) r a) v :=
    (map_comp_apply (f := fun q => (ring j a r).comp q) (g := fun q => (inc U).comp q) v).symm
  refine ⟨∑ j, ∑ a, prism₁ (H j a) (w j a),?_⟩
  change push₁ (inc U) _ = _
  simp only [ends,map_sum,prismLaw₁,hw,map_zero,sub_zero,map_sub,read]

end Frontier.RudolphSense8E
end
