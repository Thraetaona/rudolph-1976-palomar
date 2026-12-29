module

public import Frontier.RudolphWeight9D.Statements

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
namespace Frontier.RudolphWeight9D
open Frontier.RudolphSense8F

open Frontier.RudolphWeight9B Frontier.RudolphWeight9C Frontier.RudolphCaps5Arcs
  Frontier.RudolphPhase Frontier.RudolphMonodromy Frontier.RudolphTogether Frontier.RudolphSpace Frontier.RudolphFlight
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddGroup G]


theorem free : Free_Stmt := by
  intro X G _ _ _ A F x W k l u R y g h e
  have f (b : l.ker) : deck W b.val y.val = (action0 R b y).val := by
    have a := R.split b.val y 0
    rw [show l b.val = 0 from b.property,Int.cast_zero,sub_zero,R.lines.atZero,R.lines.atZero] at a
    exact a
  have eq := ((f g).trans (congrArg Subtype.val e)).trans (f h).symm
  exact Subtype.ext (add_right_cancel (show g.val + (show G from y.val.snd) = h.val + (show G from y.val.snd) from
    congrArg (fun z : W.TotalSpace => (show G from z.snd)) eq))

theorem edge : Edge_Stmt := by
  classical
  intro X Y G _ _ _ _ i T pr fr L a _ inj p hp s f hf
  let _ := Fintype.ofFinite G
  let H := Part i a × Fin p
  let d (b : H) : Edge Y := (f b.1).comp (arc p s b.2.val)
  have above (b : H) (t : I) : i (d b t) = a (turn t) := by
    change i (f b.1 (cis (((b.2.val:ℝ) + t) / winding p s))) = _
    rw [(hf b.1).2.2,mul_div_cancel₀ _ (neq hp s),cis_add,
      show cis (b.2.val:ℝ) = 1 by exact_mod_cast cis_int (b.2.val:ℤ),one_mul]
    change a (Circle.exp ((t:ℝ)*(2*Real.pi))) = a (Circle.exp (2*Real.pi*(t:ℝ)))
    rw [mul_comm]
  have start (b : H) : i (d b 0) = a 1 := by rw [above,turn.source]
  have hit (y : Y) (hy : i y = a 1) : ∃ b : H, d b 0 = y := by
    obtain ⟨b,hb⟩ := RudolphCohom6Actual.components pr.cover a y ⟨1,hy.symm⟩
    rw [← (hf b).2.1] at hb
    obtain ⟨z,rfl⟩ := hb
    obtain ⟨t,rfl⟩ := RudolphCaps5Arcs.onto z
    rw [(hf b).2.2] at hy
    obtain ⟨j,hj⟩ := (roots hp s).2 t (inj hy)
    exact ⟨(b,j),congrArg (f b) hj⟩
  have uniq : Function.Injective (fun b => d b 0) := by
    rintro ⟨b,j⟩ ⟨c,k⟩ e
    change f b (arc p s j.val 0) = f c (arc p s k.val 0) at e
    have h : b = c := RudolphCaps5Arcs.same (x := f b (arc p s j.val 0))
      (by rw [← (hf b).2.1]; exact mem_range_self _)
      (by rw [e,← (hf c).2.1]; exact mem_range_self _)
    subst c
    exact Prod.ext rfl ((roots hp s).1 ((hf b).1 e))
  obtain ⟨y,hy⟩ := pr.onto (a 1)
  obtain ⟨b,hb⟩ := hit y hy
  choose κ hκ using fun g => hit (T g y) ((pr.above _ _).trans hy)
  have bij : Function.Bijective κ := by
    constructor
    · intro g h e
      apply fr y
      change T g y = T h y
      rw [← hκ,e,hκ]
    intro c
    obtain ⟨g,hg⟩ := pr.orbit y (d c 0) (hy.trans (start c).symm)
    exact ⟨g,uniq ((hκ g).trans hg)⟩
  have path (g : G) : (T g).comp (d b) = d (κ g) := by
    apply ContinuousMap.ext
    intro t
    exact congrFun (pr.cover.eq_of_comp_eq ((T g).continuous.comp (d b).continuous)
      (d (κ g)).continuous (by
        funext t
        change i (T g (d b t)) = i (d (κ g) t)
        rw [pr.above,above,above]) 0 (by
          change T g (d b 0) = d (κ g) 0
          rw [hb,hκ])) t
  have eq : push₁ a loop = push₁ i (of (d b)) := congrArg of
    (show a.comp turn.toContinuousMap = i.comp (d b) from ContinuousMap.ext fun t => (above b t).symm)
  rw [eq,L.e,RudolphLiftSum.total]
  calc
    _ = ∑ b : H, of (d b) := Fintype.sum_equiv (Equiv.ofBijective κ bij) _ _ fun g =>
      congrArg of (path g)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [arcs,map_sum]
      rfl

end Frontier.RudolphWeight9D
end
