module

public import Frontier.RudolphRealCut.Statements
public import Frontier.RudolphOriented.Proofs
public import Frontier.RudolphLagFinish.Proofs

@[expose] public section

set_option autoImplicit false
set_option warningAsError true
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace Frontier.RudolphRealCut
open Frontier.RudolphSingular Frontier.RudolphStokes Frontier.RudolphPageCups
  Frontier.RudolphCrossing Frontier.RudolphCircle Frontier.RudolphPageH1
  Frontier.RudolphFlight Frontier.RudolphPhase Frontier.RudolphPageDual
  Frontier.RudolphMonodromy Frontier.RudolphMeasured Frontier.RudolphOriented
  Frontier.RudolphLagFinish Frontier.RudolphXHodge Frontier.RudolphReduction
  Frontier.RudolphTowers Frontier.RudolphZSurface Frontier.RudolphEichler
  Frontier.RudolphEichlerDivisors
open scoped Classical
noncomputable section

theorem real : Real_Stmt := by
  intro X G _ _ _ K A F W l u h x le R tot c hc g pres H₀ D fill inj V
  obtain ⟨b,turn,read,refl,eq,act,stable,lag⟩ := oriented le R tot c hc g pres D fill inj
  refine ⟨b,read,?_⟩
  intro nd N B k E _ _ _ f i p S hp Y Z _ _ _ _ _ _ s r T P div nz H _ _ _ ω J U compat
    surgery m atl L a e angles
  have cop : p.Coprime s :=
    hp.out.coprime_iff_not_dvd.mpr (fun h => nz ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have positive : ω.Nondegenerate := by
    constructor
    · intro y hy
      by_contra ne
      exact (compat.positive y ne).ne' (hy _)
    intro y hy
    let v := J.symm y
    have jv : J v = y := J.apply_symm_apply _
    by_contra ne
    have hv : v ≠ 0 := fun h0 => ne (jv.symm.trans (by rw [h0,map_zero]))
    exact (compat.positive v hv).ne' (by rw [jv]; exact hy v)
  let r₀ := restriction ℝ le R.lines 0
  let q := (LinearMap.comp b r₀).flip
  let M := ↥(LinearMap.range q)
  let _ : Module.Finite ℝ V := tot.1
  obtain ⟨proj,hproj⟩ := surgery.proj.exists_extend
  have agree (y) (hy : y ∈ b.orthogonal surgery.seam) :
      proj y = surgery.proj ⟨y,hy⟩ := LinearMap.congr_fun hproj ⟨y,hy⟩
  have inv (y) : turn y ∈ surgery.seam ↔ y ∈ surgery.seam := by
    change turn.toLinearMap y ∈ surgery.seam ↔ _
    rw [eq]
    exact surgery.invariant y
  have motion (v) (hv : v ∈ b.orthogonal surgery.seam) : turn v ∈ b.orthogonal surgery.seam := by
    intro w hw
    obtain ⟨y,rfl⟩ := turn.surjective w
    change b (turn y) (turn v) = 0
    rw [act]
    exact hv y ((inv y).mp hw)
  have cut : Cutting (H1 ℝ ↥(W.proj ⁻¹' K)) V M ω U := by
    refine ⟨b,_,r₀,_,surgery.seam,turn,proj,seqOfLag b r₀ lag,nd,refl,surgery.iso,
      act,inv,stable,?_,?_,?_⟩
    · intro y
      obtain ⟨v,rfl⟩ := surgery.onto y
      exact ⟨v.val,v.property,agree v.val v.property⟩
    · intro v hv w hw
      rw [agree _ hv,agree _ hw]
      exact surgery.cap _ _
    · intro v hv
      rw [agree _ hv,agree _ (motion _ hv)]
      exact surgery.motion _ _ (LinearMap.congr_fun eq.symm v)
  exact ⟨Y,Z,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    s,r,T,P,div,cop,H1 ℝ ↥(W.proj ⁻¹' K),V,M,H,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ω,J,U,
    positive,compat,⟨cut⟩,m,atl,a,e,angles⟩

end
end Frontier.RudolphRealCut
