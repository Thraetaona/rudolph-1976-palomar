module

public import Frontier.RudolphReturn7N.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1800000
noncomputable section
namespace Frontier.RudolphReturn7N
open Set Function Topology Filter Frontier.RudolphPhase Frontier.RudolphBookGlue
  Frontier.RudolphPatternChart Frontier.RudolphPatternFlow Frontier.RudolphBookSatellite
  Frontier.RudolphHandles5Socket Frontier.RudolphBookBasis Frontier.RudolphSmooth
open scoped Classical
open Frontier.RudolphReturn7A

open Frontier.RudolphPhase Frontier.RudolphZSurface Frontier.RudolphYLine
  Frontier.RudolphEichler Frontier.RudolphCaps5Mount Frontier.RudolphCaps5Atlas
  Frontier.RudolphCaps5Moves Frontier.RudolphCaps5Glue Frontier.RudolphTowers
  Frontier.RudolphEichlerDivisors Frontier.RudolphBranches6 Frontier.RudolphAtlas6
  Set Function Topology Filter
open scoped Classical
open Frontier.RudolphDisk6 Frontier.RudolphSurvey6

open Frontier.RudolphSplit6 Frontier.RudolphList6 Frontier.RudolphReturn7J
open Frontier.RudolphReturn7L
open Frontier.RudolphReturn7M Frontier.RudolphCohom6Collar

theorem reverse : Reverse_Stmt := by
  rintro Z _ w x q ⟨u,S,cu,z,m,i,e⟩ b
  cases b
  · let v := fun y => (starRingEnd ℂ) (u y)
    have cv : ContinuousAt v x := (show Continuous (starRingEnd ℂ) from by
      exact Complex.continuous_conj).continuousAt.comp cu
    refine ⟨v,S,cv,by simp [v,z],m,fun a ha b hb eq => i ha hb ((starRingEnd ℂ).injective eq),?_⟩
    filter_upwards [e] with y hy
    change (starRingEnd ℂ) (u _) = ((q⁻¹ : Circle) : ℂ) * (starRingEnd ℂ) (u y)
    rw [hy,map_mul,Circle.coe_inv_eq_conj]
  exact ⟨u,S,cu,z,m,i,e⟩

theorem geometry : Geometry_Stmt := by
  intro X Y E Q _ _ _ _ p s r n hp _ T K M _ _ _ L f l i a v P A g _ D cov sc pol C fin
  let _ := sep D.γ
  let key (x : Space D.γ) := x ∈ exceptional D.w ∧ ∀ k, x ≠ disk D.γ k zero
  have chooseRot (x) : ∃ q : Circle, key x → q ≠ 1 ∧ TurnsAt D.w x q := by
    by_cases hx : key x
    · obtain ⟨q,hq⟩ := RudolphReturn7M.off D cov sc pol C.joint fin x hx.1 hx.2
      exact ⟨q,fun _ => hq⟩
    exact ⟨1,fun h => (hx h).elim⟩
  choose μ hμ using chooseRot
  refine ⟨μ,fun x h off => hμ x ⟨h,off⟩,?_⟩
  intro ε
  let q := fun x => sense (ε x) (μ x)
  have chooseArg (x) : ∃ t : ℝ, cis t = q x := by
    obtain ⟨a,ha⟩ := Circle.exp_surjective (q x)
    refine ⟨a/(2*Real.pi),?_⟩
    change Circle.exp (a/(2*Real.pi)*(2*Real.pi)) = _
    rwa [div_mul_cancel₀ _ (by positivity)]
  choose θ eq using chooseArg
  refine ⟨fun x _ => θ x,?_⟩
  intro I R use u j
  let x := (R.row u).point j
  let b := R.b u j
  let N := (R.row u).n
  have hn : 1 < N := (R.row u).nontrivial
  have join : Joined (I.root u) x := (R.row u).same j
  have clk : Clock D.w x N := by
    intro t
    rw [← (R.row u).clock t]
    exact ⟨fun h y hy => h y (join.symm.trans hy),fun h y hy => h y (join.trans hy)⟩
  have size : minimalPeriod D.w x * b.e = N := by rw [← show b.d = _ from R.period u j];exact b.size
  intro _ _ outside
  constructor
  · intro reg
    have hdiv := (clk (minimalPeriod D.w x)).mp
      (reg _ (isPeriodicPt_minimalPeriod _ _))
    have hd : 0 < minimalPeriod D.w x := Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at size;omega)
    have le : N ≤ minimalPeriod D.w x := Nat.le_of_dvd hd hdiv
    have le' : minimalPeriod D.w x ≤ N := Nat.le_of_dvd (by omega) ⟨_,size.symm⟩
    have one : b.e = 1 := Nat.eq_of_mul_eq_mul_left hd (by rw [size,mul_one];omega)
    refine ⟨one,?_⟩
    have pow := b.primitive.pow_eq_one
    rw [one,pow_one,RudolphDisk6.inverse] at pow
    exact Circle.coe_injective ((starRingEnd ℂ).injective
      (pow.trans (by rw [Circle.coe_one,map_one])))
  intro nonreg
  have hx : x ∈ exceptional D.w := ⟨around (I.fixed u) join,nonreg⟩
  have chart : TurnsAt D.w x (q x) := reverse (hμ x ⟨hx,outside⟩).2 _
  have prim := primitive fin hx chart (show 0 < N by omega) clk size
  have trueAngle : IsPrimitiveRoot (inverseTurn (θ x)) b.e := by
    rw [RudolphDisk6.inverse,eq]
    exact IsPrimitiveRoot.map_of_injective prim (starRingEnd ℂ).injective
  have e : cis b.angle = q x := (congrArg cis (use u j outside trueAngle)).trans (eq x)
  exact ⟨e,by rw [e];exact chart⟩

end Frontier.RudolphReturn7N
end
