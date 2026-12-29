module

public import Frontier.RudolphTile8.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphPageH1 Frontier.RudolphPageCups
  Frontier.RudolphModel5 Frontier.RudolphCohom6Extend FreeAddCommGroup Set
open scoped Classical unitInterval
namespace Frontier.RudolphTile8


variable {X : Type} [TopologicalSpace X]

open Frontier.RudolphTrace8A Frontier.RudolphTrace8B Frontier.RudolphXHodge
  Frontier.RudolphOriented Frontier.RudolphCircle
variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Frontier.RudolphStar8 Frontier.RudolphWeigh8
variable {ι : Type} [Fintype ι] {A B u : Equiv.Perm ι} {p n : ι → Tri X}
theorem cupEq : Cup_Stmt := by
  intro X ι _ _ A B p n glued z w
  simp only [cycle,map_sub,map_sum,cup,lift_apply_of,
    fun i => (glued i).1,fun i => (glued i).2.1]
  rfl

theorem tile : Tile_Stmt := by
  intro X ι _ _ A B u p n d w ω rd zero tiled
  obtain ⟨_,both,_,_,tr,rel⟩ := tiled
  let R : Module.End ℝ (Rows ι) := {
    toFun := fun x => (rot u x.1,rot u x.2.1,rot u x.2.2)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have step (z : closed ℝ X) : R (ev p z) = ev p (pre ℝ w z) := by
    refine Prod.ext (funext ?_) (Prod.ext (funext ?_) (funext ?_))
    · intro i
      change z.val (e01 (p (u.symm i))) = z.val (e01 (w.comp (p i)))
      rw [tr]
    · intro i
      change z.val (e12 (p (u.symm i))) = z.val (e12 (w.comp (p i)))
      rw [tr]
    intro i
    change -z.val (e02 (p (u.symm i))) = -z.val (e02 (w.comp (p i)))
    rw [tr]
  let U : Module.End ℝ ↥(Sheet p) := R.restrict (p := Sheet p) (by
    rintro _ ⟨z,rfl⟩
    exact ⟨pre ℝ w z,(step z).symm⟩)
  have com (z) : U ((ev p).rangeRestrict z) = (ev p).rangeRestrict (pre ℝ w z) :=
    Subtype.ext (step z)
  refine ⟨U,fun _ => rfl,com,?_⟩
  intro r read
  have sur : Function.Surjective (ev p).rangeRestrict := by
    rintro ⟨x,z,eq⟩
    exact ⟨z,Subtype.ext eq⟩
  have via := RudolphWeigh8.transfer read (ev p).rangeRestrict (pre ℝ w)
    sur (fun z => (com z).symm)
  exact RudolphTrace8B.unique via (chains rd zero rel _ (cupEq both))

end Frontier.RudolphTile8
end
