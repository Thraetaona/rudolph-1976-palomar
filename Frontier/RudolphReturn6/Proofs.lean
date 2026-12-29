module

public import Frontier.RudolphReturn6.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn6
open Frontier.RudolphStride Frontier.RudolphMonodromy Frontier.RudolphFlight
  Frontier.RudolphBookCyclic Frontier.RudolphBookGlue Frontier.RudolphCaps5Actual
  Frontier.RudolphOnSheets Frontier.RudolphGerm6 Frontier.RudolphSplit6
  Frontier.RudolphFull6 Frontier.RudolphExamine6 Frontier.RudolphMarked5
  Frontier.RudolphTowers Frontier.RudolphCaps5Moves Frontier.RudolphYLine
  Frontier.RudolphZSurface Frontier.RudolphSingular Set Function
open scoped Classical
open Frontier.RudolphCircle Frontier.RudolphStokes Frontier.RudolphPageCups Frontier.RudolphOriented

theorem degree : Degree_Stmt := by
  intro G _ l t z one zero p r d
  unfold motion
  rw [map_add,map_nsmul,map_nsmul,zero,smul_zero,zero_add,one,nsmul_eq_mul,mul_one]

theorem gap : Gap_Stmt := by
  intro X _ A F Z h x n L D _ V s hs compact reg Y E Q _ _ _ p r hp _ T K M _ _ _ B f j i a v P y G _ l t z one zero test bad
  apply or_iff_not_imp_left.mpr
  intro no
  apply missing test bad
  have per (b) (hb : b ∈ trim V) : (D.act 1)^[s] b = b := by
    rw [iterateAct,nsmul_eq_mul,mul_one]
    exact reg.2.2 b hb
  have all := powers compact (D.act 1).continuous reg.2.1 hs per
    (fun b => Classical.byContradiction fun h => no ⟨b,h⟩)
  rw [degree l one zero]
  have eq (k : ℕ) : (D.act 1)^[k] = (D.act (k : ℤ) : Slice Z A h → Slice Z A h) := by
    funext b
    rw [iterateAct,nsmul_eq_mul,mul_one]
  rw [← eq]
  exact all _

end Frontier.RudolphReturn6
end
