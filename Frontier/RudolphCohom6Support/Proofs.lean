module

public import Frontier.RudolphCohom6Support.Statements

@[expose] public section


set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1500000
noncomputable section
open Frontier.RudolphSingular Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphSmall Frontier.RudolphModel5 Frontier.RudolphCaps5Glue
  FreeAddCommGroup Set Topology
open scoped unitInterval
namespace Frontier.RudolphCohom6Support

variable {X S B : Type} [TopologicalSpace X] [TopologicalSpace S]
open Canon Finsupp Filter Frontier.RudolphLocal5

open EdgeTwist

def toAll (X : Type) [TopologicalSpace X] : C(X,(univ : Set X)) :=
  ⟨fun x => ⟨x,trivial⟩,by fun_prop⟩

/- The whole-space change of variables and the cone calculation below adapt the
   Canon RelativeCapDuality and CapDualityIso proofs to an arbitrary compact locus. -/
theorem cap_all (φ : SingularSimplex X 2 → ℝ) (c : TwistedChains X ℝ 3) :
    (EdgeTwist.trivial (univ : Set X) ℝ).cap (show 2 + 1 = 3 from rfl)
        (fun a => φ ((inc univ).comp a)) (restrictChain ℝ univ 3 c) =
      pushTwisted ℝ (toAll X) 1 ((EdgeTwist.trivial X ℝ).cap (show 2 + 1 = 3 from rfl) φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s a =>
    rw [show s = inclSimplex univ ((toAll X).comp s) from rfl,restrictChain_incl,
      ← smul_single_one _ a,← smul_single_one (inclSimplex univ _) a]
    simp only [map_smul,cap_single,realize_single,one_zsmul,pushTwisted_single]
    rfl

theorem avoid_subdivide {μ : TwistedChains X ℝ 3} (hμ : chainBoundary X ℝ 2 μ = 0)
    {K : Set X} {φ : SingularSimplex X 2 → ℝ}
    (p : (EdgeTwist.trivial X ℝ).coboundary 2 φ = 0) (av : away μ K φ) (r : ℕ) :
    let θ := EdgeTwist.trivial (univ : Set X) ℝ
    ∃ w, θ.cap (show 2+1=3 from rfl) (fun a => φ ((inc univ).comp a))
      (restrictChain ℝ univ 3 (subdivisions μ r)) - θ.boundary 1 w ∈
      twistedWithin ℝ (Subtype.val ⁻¹' Kᶜ) 1 := by
  intro θ
  obtain ⟨w,hw⟩ := av
  have h : (EdgeTwist.trivial X ℝ).boundary 2 μ = 0 := hμ
  have e := (EdgeTwist.trivial X ℝ).boundary_iterateHomotopy r μ
  rw [h,map_zero,add_zero] at e
  have m : (EdgeTwist.trivial X ℝ).cap (show 2+1=3 from rfl) φ μ -
      (EdgeTwist.trivial X ℝ).cap (show 2+1=3 from rfl) φ (subdivisions μ r) ∈
        LinearMap.range ((EdgeTwist.trivial X ℝ).boundary 1) := by
    rw [← map_sub,subdivisions,← e]
    refine ⟨(EdgeTwist.trivial X ℝ).cap (show 2 + (1+1) = 4 from rfl) φ ((EdgeTwist.trivial X ℝ).iterateHomotopy 3 r μ),?_⟩
    rw [boundary_cap,trivial_inv,p,map_zero,LinearMap.zero_apply,sub_zero]
    norm_num
  obtain ⟨v,hv⟩ := m
  have hc : (EdgeTwist.trivial X ℝ).cap (show 2+1=3 from rfl) φ (subdivisions μ r) -
      (EdgeTwist.trivial X ℝ).boundary 1 (w - v) ∈ twistedWithin ℝ Kᶜ 1 := by
    rw [map_sub,hv]
    convert hw using 1
    change _ = _ - (EdgeTwist.trivial X ℝ).boundary 1 w
    abel
  have hp := pushTwisted_mem_within (toAll X) (B := Subtype.val ⁻¹' Kᶜ) (fun _ hx => hx) hc
  rw [map_sub,← cap_all φ] at hp
  refine ⟨pushTwisted ℝ (toAll X) 2 (w-v),?_⟩
  rw [← θ.boundary_pushTwisted]
  exact hp

theorem support : Support_Stmt := by
  intro X _ _ _ M μ hμ gen K hk φ p av S _ i hi
  let θ := EdgeTwist.trivial (univ : Set X) ℝ
  let φ' : SingularSimplex (univ : Set X) 2 → ℝ := fun a => φ ((inc univ).comp a)
  have rel : (EdgeTwist.trivial X ℝ).boundary 2 μ ∈ twistedWithin ℝ (manifoldBoundary 3 X) 2 :=
    (show (EdgeTwist.trivial X ℝ).boundary 2 μ = 0 from hμ) ▸ zero_mem _
  have ac := θ.capTheory_isAcyclicOn isOpen_univ rel M.1.exists_local_coordinates
    (fun x hx => θ.isAcyclicOn_singleton_of_isLocalGenerator isOpen_univ rel M.1.hasConvexNhds hx
      (M.1.not_isOpen_singleton x) (fun _ h => M.1.isRelAcyclicAbove_singleton x h)
      (by rw [M.2]; exact gen x)) hk
  have hφ' : φ' ∈ θ.supportedCocycles 2 :=
    ⟨by rw [compl_univ,locallyZero_empty]; trivial,LinearMap.mem_ker.2 (by
      unfold θ
      rw [trivial_inv]
      exact funext fun a => (coboundary_trivial_comp (inc univ) φ a).trans (congrFun p _))⟩
  have hΦ := extendDegree_mem_coneCochains θ hφ'
  obtain ⟨r,hr⟩ := θ.eventually_coneDefect_mem (c := (0,0)) isOpen_univ rel hk.isClosed hΦ
    (by rw [totalCoboundary_alternate_extendDegree θ hφ']; simp)
  obtain ⟨w,hw⟩ := avoid_subdivide hμ p av r
  obtain ⟨z,hz⟩ := θ.exists_coneSeq_eq (μ := μ) (extendDegree 2 φ') (-inclDegree 2 w) r
  have hzero : ∀ s, θ.coneSeq μ ((0,0) : (AnySimplex (univ : Set X) → ℝ) ×
      TotalChains (univ : Set X) ℝ) s = 0 := fun _ => by simp [coneSeq]
  have hdef : ∀ s, θ.coneDefect μ (0,0) (extendDegree 2 φ',z) s =
      -(θ.totalBoundary (θ.coneSeq μ (extendDegree 2 φ',z) s) +
        θ.totalCap 3 (extendDegree 2 φ') (subdivisions μ s)) := fun _ => by
    simp only [coneDefect,hzero,zero_sub]
    abel
  have base : θ.coneDefect μ (0,0) (extendDegree 2 φ',z) r ∈
      offChains ℝ univ (manifoldBoundary 3 X) K := by
    rw [hdef,hz,map_neg,totalBoundary_inclDegree_succ,totalCap_extendDegree θ
      (show 2+1=3 from rfl),← map_neg,← map_add,neg_mem_iff,neg_add_eq_sub]
    exact fun _ ha => Or.inl (inclDegree_mem_within hw ha)
  obtain ⟨d,_,hd,_⟩ := ac (extendDegree 2 φ',z) ⟨hΦ,
    by rw [totalCoboundary_alternate_extendDegree θ hφ']; exact zero_mem _,
    eventually_atTop.2 ⟨r,fun s hs => neg_mem_iff.1
      (hdef s ▸ hr z K subset_rfl r le_rfl s hs base)⟩⟩
  have hd' := component_mem_locallyZero (k := 1+1) hd
  unfold θ at hd'
  simp only [Pi.sub_apply,extendDegree_apply,totalCoboundary_succ,trivial_inv] at hd'
  let g : SingularSimplex (univ : Set X) 1 → ℝ := fun a => alternate d.1 ⟨1,a⟩
  let f := (toAll X).comp i
  let ψ : SingularSimplex S 1 → ℝ := fun a => g (f.comp a)
  let ψ₂ : SingularSimplex S 2 → ℝ := fun a => φ (i.comp a)
  have lz : ψ₂ - (EdgeTwist.trivial S ℝ).coboundary 1 ψ ∈ locallyZero ℝ i K 2 := by
    intro x hx
    obtain ⟨U,hU,hv⟩ := hd' x hx
    refine ⟨U,hU,fun a ha => ?_⟩
    rw [Pi.sub_apply,coboundary_trivial_comp f g]
    refine hv (f.comp a) ?_
    rintro _ ⟨t,rfl⟩
    exact ha ⟨t,rfl⟩
  have dc : (EdgeTwist.trivial S ℝ).coboundary 2 ψ₂ = 0 :=
    funext fun a => (coboundary_trivial_comp i φ a).trans (congrFun p _)
  obtain ⟨v,_,hv⟩ := (EdgeTwist.trivial S ℝ).exists_locallyZero_coboundary_eq hi lz (by
    rw [map_sub,dc,coboundary_coboundary,sub_zero])
  exact ⟨v + ψ,by rw [map_add,hv,sub_add_cancel]⟩

theorem dual : Dual_Stmt := by
  intro X _ _ _ M μ hμ gen K hk z hz hZ
  let θ := EdgeTwist.trivial X ℝ
  have rel : θ.boundary 2 μ ∈ twistedWithin ℝ (manifoldBoundary 3 X) 2 :=
    (show θ.boundary 2 μ = 0 from hμ) ▸ zero_mem _
  have ac := (θ.comap (subtypeInclusion Set.univ)).capTheory_isAcyclicOn_univ_of_isLocalGenerator
    M.1 isOpen_univ rel (fun x _ => by rw [M.2]; exact gen x)
  have mem : θ.boundary 0 z ∈ twistedWithin ℝ (manifoldBoundary 3 X) 0 :=
    (show θ.boundary 0 z = 0 from hz) ▸ zero_mem _
  obtain ⟨φ,p,w,hw⟩ := θ.exists_twistedCap_sub_boundary_mem rel ac
    (show 2+(0+1)=2+1 from rfl) mem
  rw [M.2,twistedWithin_empty,Submodule.mem_bot,sub_eq_zero] at hw
  unfold θ at p
  rw [trivial_inv] at p
  refine ⟨φ,p,⟨w,hw⟩,support M μ hμ gen K hk _ p ?_⟩
  refine ⟨w,?_⟩
  change θ.cap _ φ μ - θ.boundary 1 w ∈ _
  rw [← hw,sub_sub_cancel]
  exact hZ

end Frontier.RudolphCohom6Support
end
